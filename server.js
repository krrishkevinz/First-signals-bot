import express from "express";
import cors from "cors";
import rateLimit from "express-rate-limit";
import crypto from "node:crypto";
import path from "node:path";
import { fileURLToPath } from "node:url";

const app = express();
const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

// ---- Config ----------------------------------------------------------------
const APP_PASSWORD = process.env.APP_PASSWORD;
if (!APP_PASSWORD) {
  throw new Error("APP_PASSWORD environment variable is required.");
}

const PORT = process.env.PORT || 3000;
const TIMEFRAMES = ["1min", "5min", "15min", "30min", "1h", "4h", "1day"];
const CACHE_MS = 90_000;              // 90s per (symbol, timeframe)
const SESSION_MS = 24 * 60 * 60 * 1000;

// ---- Middleware ------------------------------------------------------------
app.use(cors({ origin: process.env.CORS_ORIGIN || true }));
app.use(express.json({ limit: "1mb" }));
app.use(express.static(path.join(__dirname, "public")));

const loginLimiter = rateLimit({
  windowMs: 60_000,
  max: 10,
  standardHeaders: true,
  legacyHeaders: false,
  message: { error: "Too many login attempts. Try again in a minute." }
});

const apiLimiter = rateLimit({
  windowMs: 60_000,
  max: 30,
  standardHeaders: true,
  legacyHeaders: false,
  message: { error: "Too many requests. Slow down." }
});

// ---- Sessions --------------------------------------------------------------
const sessions = new Map(); // token -> expiry ms

function requireAuth(req, res, next) {
  const token = (req.headers.authorization || "").replace(/^Bearer\s+/i, "");
  const exp = sessions.get(token);
  if (!exp || exp < Date.now()) {
    sessions.delete(token);
    return res.status(401).json({ error: "Unauthorized" });
  }
  next();
}

// ---- Cache -----------------------------------------------------------------
const candleCache = new Map(); // key -> { data, exp }

function cacheGet(key) {
  const hit = candleCache.get(key);
  if (hit && hit.exp > Date.now()) return hit.data;
  if (hit) candleCache.delete(key);
  return null;
}

function cacheSet(key, data) {
  candleCache.set(key, { data, exp: Date.now() + CACHE_MS });
  if (candleCache.size > 500) {
    // drop oldest
    const firstKey = candleCache.keys().next().value;
    candleCache.delete(firstKey);
  }
}

// ---- Indicators ------------------------------------------------------------
function ema(values, period) {
  if (!values.length) return 0;
  const k = 2 / (period + 1);
  let result = values[0];
  for (let i = 1; i < values.length; i++) {
    result = values[i] * k + result * (1 - k);
  }
  return result;
}

function wilderRsi(values, period = 14) {
  if (values.length <= period) return 50;
  let gains = 0;
  let losses = 0;
  for (let i = 1; i <= period; i++) {
    const change = values[i] - values[i - 1];
    if (change > 0) gains += change;
    else losses -= change;
  }
  let avgGain = gains / period;
  let avgLoss = losses / period;

  for (let i = period + 1; i < values.length; i++) {
    const change = values[i] - values[i - 1];
    const gain = change > 0 ? change : 0;
    const loss = change < 0 ? -change : 0;
    avgGain = (avgGain * (period - 1) + gain) / period;
    avgLoss = (avgLoss * (period - 1) + loss) / period;
  }

  if (avgLoss === 0) return 100;
  const rs = avgGain / avgLoss;
  return 100 - 100 / (1 + rs);
}

function getPipValue(symbol) {
  const s = symbol.toUpperCase();
  if (s.includes("JPY")) return 0.01;
  if (s.includes("XAU") || s.includes("BTC")) return 0;
  return 0.0001;
}

function getTargetPips(timeframe) {
  if (timeframe === "1min" || timeframe === "5min") return { tp: 20, sl: 10 };
  if (timeframe === "15min" || timeframe === "30min") return { tp: 30, sl: 15 };
  if (timeframe === "1h") return { tp: 40, sl: 20 };
  return { tp: 50, sl: 25 };
}

function analyse(candles, symbol = "EUR/USD") {
  const data = [...candles].reverse();
  const closes = data.map(c => Number(c.close));
  const highs = data.map(c => Number(c.high));
  const lows = data.map(c => Number(c.low));

  if (closes.length < 55 || closes.some(v => !Number.isFinite(v))) {
    throw new Error("Not enough valid candle data");
  }

  const fast = ema(closes, 20);
  const slow = ema(closes, 50);
  const momentum = closes.at(-1) - closes.at(-6);
  const rsi = wilderRsi(closes, 14);
  const last = closes.at(-1);

  let atr = 0;
  for (let i = Math.max(1, data.length - 14); i < data.length; i++) {
    atr += Math.max(
      highs[i] - lows[i],
      Math.abs(highs[i] - closes[i - 1]),
      Math.abs(lows[i] - closes[i - 1])
    );
  }
  atr /= 14;

  const emaGap = Math.abs(fast - slow);
  const deadFlat = emaGap < atr * 0.05;
  const rsiBlocksBuy = rsi > 75;
  const rsiBlocksSell = rsi < 25;

  let score = 0;
  if (fast > slow) score += 2;
  if (fast < slow) score -= 2;
  if (last > fast) score++;
  if (last < fast) score--;
  if (momentum > 0) score += 2;
  if (momentum < 0) score -= 2;
  if (rsi > 52 && rsi < 70) score++;
  if (rsi < 48 && rsi > 30) score--;

  let direction = "MIXED";
  if (score > 0 && !rsiBlocksBuy) direction = "BUY";
  if (score < 0 && !rsiBlocksSell) direction = "SELL";
  if (deadFlat) direction = "MIXED";

  const recentHigh = Math.max(...highs.slice(-20));
  const recentLow = Math.min(...lows.slice(-20));

  return {
    direction, score, last, fast, slow,
    momentum, rsi, atr,
    recentHigh, recentLow,
    deadFlat
  };
}

// ---- Twelve Data -----------------------------------------------------------
async function getCandles(symbol, interval, apiKey) {
  const cacheKey = `${symbol}|${interval}`;
  const cached = cacheGet(cacheKey);
  if (cached) return cached;

  const url = new URL("https://api.twelvedata.com/time_series");
  url.searchParams.set("symbol", symbol);
  url.searchParams.set("interval", interval);
  url.searchParams.set("outputsize", "100");
  url.searchParams.set("apikey", apiKey);

  const controller = new AbortController();
  const timeout = setTimeout(() => controller.abort(), 15000);

  try {
    const response = await fetch(url, { signal: controller.signal });
    const data = await response.json();

    if (!response.ok || data.status === "error" || !data.values) {
      const msg = data.message || `Data unavailable for ${interval}`;
      const err = new Error(msg);
      err.status = response.status;
      throw err;
    }
    cacheSet(cacheKey, data.values);
    return data.values;
  } finally {
    clearTimeout(timeout);
  }
}

// ---- Routes ----------------------------------------------------------------
app.get("/api/health", (req, res) => {
  res.json({ status: "online", time: new Date().toISOString() });
});

app.post("/api/login", loginLimiter, (req, res) => {
  const pass = String(req.body.password || "");
  const a = Buffer.from(pass);
  const b = Buffer.from(APP_PASSWORD);
  const ok = a.length === b.length && crypto.timingSafeEqual(a, b);

  if (!ok) {
    return res.status(401).json({ error: "Wrong password" });
  }

  const token = crypto.randomBytes(24).toString("hex");
  sessions.set(token, Date.now() + SESSION_MS);
  res.json({ ok: true, token });
});

app.post("/api/logout", requireAuth, (req, res) => {
  const token = (req.headers.authorization || "").replace(/^Bearer\s+/i, "");
  sessions.delete(token);
  res.json({ ok: true });
});

app.post("/api/signal", apiLimiter, requireAuth, async (req, res) => {
  try {
    const symbol = req.body.symbol;
    const selected = req.body.timeframe || req.body.interval || "1h";
    const apiKey = req.body.apiKey || req.body.apikey ||
                   process.env.TWELVE_DATA_API_KEY;

    if (!symbol || !apiKey) {
      return res.status(400).json({ error: "Symbol and Twelve Data API key are required" });
    }
    if (!TIMEFRAMES.includes(selected)) {
      return res.status(400).json({ error: "Unsupported timeframe" });
    }

    const settled = await Promise.allSettled(
      TIMEFRAMES.map(async timeframe => {
        const candles = await getCandles(symbol, timeframe, apiKey);
        return { timeframe, analysis: analyse(candles, symbol) };
      })
    );

    const results = settled
      .filter(r => r.status === "fulfilled")
      .map(r => r.value);

    if (results.length < 3) {
      return res.status(422).json({
        error: "Insufficient timeframe data. Market feed is incomplete."
      });
    }

    const selectedResult = results.find(x => x.timeframe === selected) || results[0];
    const a = selectedResult.analysis;

    const buys = results.filter(x => x.analysis.direction === "BUY").length;
    const sells = results.filter(x => x.analysis.direction === "SELL").length;
    const mixed = results.filter(x => x.analysis.direction === "MIXED").length;

    let signal = "NO SETUP";
    if (a.direction === "BUY" && buys >= 3) signal = "BUY";
    else if (a.direction === "SELL" && sells >= 3) signal = "SELL";
    else if (a.direction === "MIXED") {
      if (buys > sells && buys >= 3) signal = "BUY";
      else if (sells > buys && sells >= 3) signal = "SELL";
    } else {
      if (!a.deadFlat && (a.direction === "BUY" ? buys : sells) >= 2) {
        signal = a.direction;
      }
    }

    if (signal === "NO SETUP") {
      return res.status(422).json({
        error: "No confirmed setup. Market is flat or timeframes disagree."
      });
    }

    const alignedCount = signal === "BUY" ? buys : sells;
    const confidence = Math.min(
      95,
      Math.max(
        40,
        Math.round(40 + alignedCount * 5 + Math.abs(a.score) * 3)
      )
    );

    const entry = a.last;
    const pip = getPipValue(symbol);
    const target = getTargetPips(selected);

    let stopDistance, rewardDistance;
    if (pip > 0) {
      stopDistance = target.sl * pip;
      rewardDistance = target.tp * pip;
    } else {
      stopDistance = Math.max(a.atr * 1.8, entry * 0.001);
      rewardDistance = stopDistance * 2;
    }

    const stopLoss = signal === "BUY" ? entry - stopDistance : entry + stopDistance;
    const takeProfit = signal === "BUY" ? entry + rewardDistance : entry - rewardDistance;

    const precision = entry > 500 ? 2 : entry > 50 ? 3 : entry > 5 ? 4 : 5;

    const readings = [
      { name: "Trend", value: a.direction === "MIXED" ? "Mixed" : a.direction },
      { name: "EMA 20/50", value: a.fast > a.slow ? "Bullish" : "Bearish" },
      { name: "Momentum", value: a.momentum > 0 ? "Positive" : "Negative" },
      { name: "RSI", value: a.rsi.toFixed(1) },
      { name: "Move in selected timeframe", value: ((a.momentum / a.last) * 100).toFixed(3) + "%" },
      { name: "Level above / below", value: a.recentHigh.toFixed(precision) + " / " + a.recentLow.toFixed(precision) },
      { name: "Session", value: "Session information not supplied by feed" },
      { name: "Summary", value: `${buys} bullish / ${sells} bearish / ${mixed} mixed timeframes` }
    ];

    const forecasts = results.map(item => {
      const x = item.analysis;
      return {
        timeframe: item.timeframe,
        direction: x.direction,
        score: x.score,
        rsi: x.rsi
      };
    });

    res.json({
      symbol,
      signal,
      confidence,
      entry: entry.toFixed(precision),
      stopLoss: stopLoss.toFixed(precision),
      takeProfit: takeProfit.toFixed(precision),
      readings,
      forecasts
    });

  } catch (error) {
    console.error("[signal]", error.message);
    res.status(502).json({ error: "Market data request failed" });
  }
});

// ---- Backtest --------------------------------------------------------------
async function runBacktest(req, res) {
  try {
    const symbol = req.body.symbol || "EUR/USD";
    const interval = req.body.timeframe || "1h";
    const style = req.body.style || "swing";
    const apiKey = req.body.apiKey || req.body.apikey ||
                   process.env.TWELVE_DATA_API_KEY;

    if (!apiKey) {
      return res.status(400).json({ error: "API key required" });
    }
    if (!TIMEFRAMES.includes(interval)) {
      return res.status(400).json({ error: "Unsupported timeframe" });
    }

    const url = new URL("https://api.twelvedata.com/time_series");
    url.searchParams.set("symbol", symbol);
    url.searchParams.set("interval", interval);
    url.searchParams.set("outputsize", "500");
    url.searchParams.set("apikey", apiKey);

    const response = await fetch(url);
    const data = await response.json();

    if (!response.ok || data.status === "error" || !data.values) {
      console.error("[backtest]", data.message);
      return res.status(502).json({ error: "Market data unavailable" });
    }

    const candles = [...data.values].reverse();
    const pip = getPipValue(symbol);
    const target = getTargetPips(interval);

    let trades = [];
    let wins = 0, losses = 0, timeouts = 0;

    const maxHoldCandles =
      interval === "1min" ? 30 :
      interval === "5min" ? 40 :
      interval === "15min" ? 40 :
      interval === "30min" ? 40 :
      interval === "1h" ? 60 :
      interval === "4h" ? 60 : 50;

    for (let i = 55; i < candles.length - maxHoldCandles; i++) {
      const slice = candles.slice(0, i + 1);
      const closes = slice.map(c => Number(c.close));
      const highs = slice.map(c => Number(c.high));
      const lows = slice.map(c => Number(c.low));

      const fast = ema(closes, 20);
      const slow = ema(closes, 50);
      const momentum = closes.at(-1) - closes.at(-6);
      const rsiVal = wilderRsi(closes, 14);
      const last = closes.at(-1);

      let atr = 0;
      for (let j = Math.max(1, slice.length - 14); j < slice.length; j++) {
        atr += Math.max(
          highs[j] - lows[j],
          Math.abs(highs[j] - closes[j - 1]),
          Math.abs(lows[j] - closes[j - 1])
        );
      }
      atr /= 14;

      const emaGap = Math.abs(fast - slow);
      const deadFlat = emaGap < atr * 0.05;
      const rsiBlocksBuy = rsiVal > 75;
      const rsiBlocksSell = rsiVal < 25;

      let score = 0;
      if (fast > slow) score += 2;
      if (fast < slow) score -= 2;
      if (last > fast) score++;
      if (last < fast) score--;
      if (momentum > 0) score += 2;
      if (momentum < 0) score -= 2;
      if (rsiVal > 52 && rsiVal < 70) score++;
      if (rsiVal < 48 && rsiVal > 30) score--;

      let direction = "MIXED";
      if (score > 0 && !rsiBlocksBuy) direction = "BUY";
      if (score < 0 && !rsiBlocksSell) direction = "SELL";
      if (deadFlat) direction = "MIXED";

      if (direction === "MIXED") continue;

      const entry = last;
      let stopDistance, rewardDistance;
      if (pip > 0) {
        stopDistance = target.sl * pip;
        rewardDistance = target.tp * pip;
      } else {
        stopDistance = Math.max(atr * 1.8, entry * 0.001);
        rewardDistance = stopDistance * 2;
      }

      const sl = direction === "BUY" ? entry - stopDistance : entry + stopDistance;
      const tp = direction === "BUY" ? entry + rewardDistance : entry - rewardDistance;

      let outcome = "TIMEOUT";
      for (let k = i + 1; k <= i + maxHoldCandles && k < candles.length; k++) {
        const h = Number(candles[k].high);
        const l = Number(candles[k].low);

        if (direction === "BUY") {
          if (l <= sl) { outcome = "LOSS"; break; }
          if (h >= tp) { outcome = "WIN"; break; }
        } else {
          if (h >= sl) { outcome = "LOSS"; break; }
          if (l <= tp) { outcome = "WIN"; break; }
        }
      }

      if (outcome === "WIN") wins++;
      else if (outcome === "LOSS") losses++;
      else timeouts++;

      trades.push({ direction, entry, sl, tp, outcome });
    }

    const total = trades.length;
    const winRate = total > 0 ? ((wins / total) * 100).toFixed(1) : "0.0";

    res.json({
      symbol,
      timeframe: interval,
      style,
      totalTrades: total,
      wins,
      losses,
      timeouts,
      winRate: winRate + "%"
    });

  } catch (error) {
    console.error("[backtest]", error.message);
    res.status(502).json({ error: "Backtest failed" });
  }
}

app.post("/api/backtest", apiLimiter, requireAuth, runBacktest);

// ---- Start -----------------------------------------------------------------
app.listen(PORT, "0.0.0.0", () => {
  console.log(`GPT Trade Pro running on port ${PORT}`);
});
