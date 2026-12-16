"""
test_strategies_hi.py - unit + parity tests for Strategy H (RenkoFRAMA,
research phase 34) and Strategy I (RenkoReassess, research phase 48) in
bot.py.

WHAT "PARITY" MEANS HERE
------------------------
bot.py's LIVE causal loops (run_strategy_h / run_strategy_i, fed hour by
hour exactly like the 5-minute workflow does) are compared against an
INDEPENDENT reference built on the research engine of record
(engine_v2.build_renko / tema_np / alma_np) plus a verbatim re-implementation
of the phase-34 FRAMA and the phase-48 decision layer. The reference computes
over the FULL series in one pass; the live code recomputes incrementally
from persisted state. Any warm-up, look-ahead or state-continuity bug shows
up as an event or position mismatch.

NOTE ON THE WARM-UP INDEX2 (documented, deliberate): the research
phase-30 dir_price / phase-46 fast_dir_hourly start evaluating at brick
index `warm` (0-based). The live H/I runners use the same boundary:
H evaluates from brick index `H_WARM`, and I from brick index `I_WARM`.
The indicator VALUES are identical at every brick (proved by the engine
parity tests below), and both sides use the same confirmation boundary.

COVERAGE
--------
unit:      FRAMA math, ATR%, gap, reassess rule, wiring, A-G-untouched
parity:    bricks/indicators == engine_v2; H signal path; I state machine
causal:    prefix invariance (zero look-ahead), chunk-size invariance
restart:   mid-series state JSON round-trip resumes the identical path
hygiene:   no writes to state.json / trades.log / trades_journal.csv
deploy:    every bot.MARKETS code is wired in run.yml + reconcile.yml, and
           every (strategy, symbol) pair exists in reconcile_3commas.BOT_CONFIG
           and journal.BOT_NAME_TO_STRATEGY (the H/I wiring gap of 65c9e04d5)

Offline and deterministic (seeded synthetic prices). No network, no
webhooks, no state writes. Exit code 0 == all tests pass.

Run:  python test_strategies_hi.py        (from the crypto-bot folder)
"""

import json
import math
import os
import random
import re
import sys
import tempfile
import unittest

BOT_DIR = os.path.dirname(os.path.abspath(__file__))
RESEARCH_DIR = r"C:\crypto\research\v2_2026-12-15"
for _p in (BOT_DIR, RESEARCH_DIR):
    if _p not in sys.path:
        sys.path.insert(0, _p)

# bot.MARKETS for E/F/G is built from SYMBOLS, and SYMBOLS comes from the
# RH_SYMBOLS env var. Both workflows set "SOLUSDT,XRPUSDT", so pin the same
# value BEFORE importing bot: the deployment-wiring tests then describe
# production (18 strategy/symbol pairs) instead of a 12-coin local run.
os.environ["RH_SYMBOLS"] = "SOLUSDT,XRPUSDT"

import engine_v2 as E
import numpy as np

import bot
import check_secrets

H_BOX, H_FRAMA, H_ALMA, H_CONFIRM = (
    bot.H_BOX_PCT,
    bot.H_FRAMA_LEN,
    bot.H_ALMA_LEN,
    bot.H_CONFIRM_N,
)
I_BOX, I_TEMA, I_ALMA = bot.I_BOX_PCT, bot.I_TEMA_LEN, bot.I_ALMA_LEN
I_MULT, I_SAFE, I_ATR = bot.I_TARGET_MULT, bot.I_SAFETY_THRESHOLD, bot.I_ATR_PERIOD
H_WARM, I_WARM = bot.H_WARM, bot.I_WARM
SYMBOL = "SOLUSDT"
H_NAMES = ("H_SOL_ENTER_LONG", "H_SOL_ENTER_SHORT", "")
I_NAMES = ("I_SOL_ENTER_LONG", "I_SOL_ENTER_SHORT", "I_SOL_EXIT_ALL")

N_BARS = 3000  # synthetic hourly bars (both strategies)
SEED = 20261216


# ---------------------------------------------------------------------------
# synthetic market data (deterministic)
# ---------------------------------------------------------------------------
def make_series(n=N_BARS, seed=SEED):
    """Hourly bars [(open, high, low, close), ...] - continuous (open = the
    previous close), realistic intrabar range, quiet trend + noise so Renko
    bricks, crossovers, ATR targets and reassesses all actually happen."""
    rng = random.Random(seed)
    closes, p = [], 100.0
    for i in range(n):
        p *= math.exp(0.0004 + 0.0015 * math.sin(i / 317.0) + rng.gauss(0.0, 0.006))
        closes.append(p)
    bars = []
    for i in range(n):
        o = closes[i - 1] if i else closes[0]
        c = closes[i]
        hi = max(o, c) * (1.0 + rng.random() * 0.006)
        lo = min(o, c) * (1.0 - rng.random() * 0.006)
        bars.append((o, hi, lo, c))
    return bars


def minute_candles(bars, start_hour=0):
    """1m OHLC candles that fold back into EXACTLY these hourly bars.

    Minute 0 carries the hour's open/high/low and minute 59 its close.
    One sentinel minute from the following hour is appended so the final
    requested hour can complete; it is never evaluated as a bar itself.
    """
    out = []
    for i, (o, h, l, c) in enumerate(bars):
        base = (start_hour + i) * 3_600_000
        for m in range(60):
            px_close = c if m == 59 else o
            out.append((base + m * 60_000, o, h, l, px_close))
    if out:
        sentinel_ts = (start_hour + len(bars)) * 3_600_000
        last_close = out[-1][4]
        out.append((sentinel_ts, last_close, last_close, last_close, last_close))
    return out


# ---------------------------------------------------------------------------
# reference implementations (research-engine based, INDEPENDENT of bot.py)
# ---------------------------------------------------------------------------
def ref_frama(x, n):
    """Verbatim re-implementation of the research frama_f (phase34/37)."""
    x = np.asarray(x, dtype=float)
    if n % 2:
        n += 1
    half = n // 2
    L = len(x)
    out = np.full(L, np.nan)
    if L <= n:
        return out
    wins = np.lib.stride_tricks.sliding_window_view(x, n)
    n1 = (wins[:, :half].max(axis=1) - wins[:, :half].min(axis=1)) / half
    n2 = (wins[:, half:].max(axis=1) - wins[:, half:].min(axis=1)) / half
    n3 = (wins.max(axis=1) - wins.min(axis=1)) / n
    d = np.where(
        (n1 > 0) & (n2 > 0) & (n3 > 0),
        (np.log(n1 + n2) - np.log(n3)) / np.log(2.0),
        1.0,
    )
    alpha = np.clip(np.exp(-4.6 * (d - 1.0)), 0.01, 1.0)
    prev = x[n - 1]
    out[n - 1] = prev
    for t in range(n, L):
        a = alpha[t - n]
        prev = a * x[t] + (1.0 - a) * prev
        out[t] = prev
    return out


def ref_bricks(closes, box):
    br, _d, bidx = E.build_renko(closes, box, reversal=2, standard=False)
    return np.asarray(br), np.asarray(bidx)


def ref_atr_series(bars, period=I_ATR):
    """SMA(TR)/close - the phase47/48/49 ATR definition (not Wilder)."""
    trs, pc, out = [], None, []
    for _o, h, l, c in bars:
        tr = h - l if pc is None else max(h - l, abs(h - pc), abs(l - pc))
        pc = c
        trs.append(tr)
        out.append(
            (sum(trs[-period:]) / len(trs[-period:])) / c
            if len(trs) >= period
            else None
        )
    return out


def ref_h_positions(closes):
    """Phase-34 signal path: FRAMA/ALMA crossover on engine_v2 bricks,
    8-brick confirmation, evaluated from canonical brick index H_WARM.
    Returns the desired position per BAR."""
    br, bidx = ref_bricks(closes, H_BOX)
    f = ref_frama(br, H_FRAMA)
    a = E.alma_np(br, H_ALMA, offset=0.85, sigma=1.0)
    n = len(closes)
    d_bar = np.zeros(n, np.int8)
    if len(br) < H_WARM + 5:
        return d_bar
    d = np.where(f > a, 1, -1).astype(np.int8)
    cur, streak_dir, streak_len = 0, 0, 0
    for k in range(H_WARM, len(bidx)):
        if d[k] == streak_dir:
            streak_len += 1
        else:
            streak_dir, streak_len = d[k], 1
        if streak_len == H_CONFIRM and d[k] != cur:
            cur = d[k]
            d_bar[bidx[k] :] = cur
    return d_bar


def ref_i_path(bars):
    """Phase-48 decision layer on engine_v2 pieces. Returns
    (events, positions, targets): events = [(bar, kind, dir)], one
    positions/targets entry per bar. Mirrors run_strategy_i's order:
    ATR-target exit -> crossover flip -> flat-branch entry rules, with
    the reassess allowed ONLY on the bar the target exit happened."""
    closes = [b[3] for b in bars]
    br, bidx = ref_bricks(closes, I_BOX)
    t = E.tema_np(br, I_TEMA)
    a = E.alma_np(br, I_ALMA, offset=0.85, sigma=1.0)
    d = np.where(t > a, 1, -1).astype(np.int8)
    with np.errstate(divide="ignore", invalid="ignore"):
        gap_b = np.abs(t - a) / br
    atr = ref_atr_series(bars)
    n = len(bars)

    f_bar = np.zeros(n, np.int8)
    g_bar = np.zeros(n)
    ki, last_d, last_g = 0, 0, 0.0
    for bar_i in range(n):
        while ki < len(bidx) and bidx[ki] <= bar_i:
            if ki >= I_WARM:
                last_d, last_g = int(d[ki]), float(gap_b[ki])
            ki += 1
        f_bar[bar_i], g_bar[bar_i] = last_d, last_g

    events, positions, targets = [], [0] * n, [0.0] * n
    pos, tgt, waiting, reassess_bar = 0, 0.0, 0, -1
    for i in range(n):
        hi, lo, c = bars[i][1], bars[i][2], bars[i][3]
        f, g, a_i = int(f_bar[i]), float(g_bar[i]), atr[i]
        reassess_now = i == reassess_bar

        if pos != 0 and ((pos == 1 and hi >= tgt) or (pos == -1 and lo <= tgt)):
            events.append((i, "EXIT", 0))
            waiting, reassess_bar = pos, i
            reassess_now = True
            pos = 0
        if pos != 0 and f != 0 and f != pos:
            events.append((i, "EXIT", 0))
            events.append((i, "ENTER", f))
            pos, waiting = f, 0
            tgt = c * (1.0 + f * I_MULT * a_i)
        if pos == 0 and f != 0:
            safe = reassess_now and a_i is not None and a_i > 0 and (g / a_i) >= I_SAFE
            allow = waiting == 0 or f != waiting or safe
            if allow and a_i is not None and a_i > 0:
                events.append((i, "ENTER", f))
                pos, waiting = f, 0
                tgt = c * (1.0 + f * I_MULT * a_i)
        positions[i], targets[i] = pos, tgt
    return events, positions, targets


# ---------------------------------------------------------------------------
# live-loop drivers (feed the runners exactly like the workflow does)
# ---------------------------------------------------------------------------
class Recorder:
    """Capture webhook events, silence file writes, and restore globals."""

    def __init__(self, bar_fn=None):
        self.events = []  # (kind, direction, label, bar)
        self.logs = []
        self.bar_fn = bar_fn

    def __enter__(self):
        self._send = bot.send_signal
        self._verify = bot.verify_entry_accepted
        self._log = bot.log
        self._dry = bot.DRY_RUN

        def send(strategy, symbol, code, label, amount=None, d_dir=None):
            act = "ENTER" if "ENTER" in label else "EXIT" if "EXIT" in label else "?"
            bar = self.bar_fn() if self.bar_fn is not None else None
            self.events.append((act, d_dir, label, bar))
            return True

        bot.send_signal = send
        bot.verify_entry_accepted = lambda s, y, **k: True
        bot.log = lambda msg: self.logs.append(msg)
        bot.DRY_RUN = True
        return self

    def __exit__(self, *exc):
        bot.send_signal = self._send
        bot.verify_entry_accepted = self._verify
        bot.log = self._log
        bot.DRY_RUN = self._dry
        return False


def new_h_state():
    """The exact state shape produced by warmup_h(), ready for the runner."""
    return {
        "bricks": [],
        "anchor": None,
        "direction": 0,
        "position": 0,
        "trades": 0,
        "streak_dir": 0,
        "streak_len": 0,
        "streak_fired": False,
        "frama": {"prev": None, "count": 0},
    }


def new_i_state():
    """The exact state shape produced by warmup_i(), ready for the runner."""
    return {
        "bricks": [],
        "anchor": None,
        "direction": 0,
        "position": 0,
        "waiting": 0,
        "reassess_bucket": None,
        "target_lvl": 0.0,
        "entry_px": 0.0,
        "trades": 0,
        "atr": {"prev_close": None, "trs": []},
        "tema": {"e1": None, "e2": None, "e3": None},
        "last_gap": None,
        "last_atr_pct": None,
        "hour_bucket": None,
        "hour_open": None,
        "hour_high": None,
        "hour_low": None,
        "hour_close": None,
        "hour_minutes": 0,
        "hour_closes": [],
    }


def run_h(closes, chunk=1, state=None):
    """Drive run_strategy_h with hourly closes.

    Returns (events, positions_per_bar, final_state). Positions are exact
    for chunk=1; chunked runs are checked through events and final state.
    """
    st = state if state is not None else new_h_state()
    events, positions = [], []
    with Recorder() as rec:
        i = 0
        while i < len(closes):
            batch = closes[i : i + chunk]
            before = len(rec.events)
            bot.run_strategy_h(SYMBOL, H_NAMES, st, batch, batch[-1])
            for kind, d_dir, _label, _bar in rec.events[before:]:
                events.append((i, kind, d_dir))
            positions.extend([st["position"]] * len(batch))
            i += chunk
    return events, positions, st


def run_i(bars, chunk=1, state=None, start_hour=0, candles=None):
    """Drive run_strategy_i with causal 1m candle feeds.

    Each call carries `chunk` hours plus the first minute of the following
    hour, which is the fold trigger. The trigger stays seeded in state, so
    the next call starts after it. `start_hour` and `candles` allow an exact
    mid-series JSON restart without shifting timestamps.
    """
    st = state if state is not None else new_i_state()
    if candles is None:
        candles = minute_candles(bars, start_hour=start_hour)
    if st.get("hour_bucket") is None:
        next_minute = start_hour * 60
    else:
        next_minute = st["hour_bucket"] * 60 + st.get("hour_minutes", 0)

    events, positions = [], []
    current_bar = {"value": None}
    with Recorder(bar_fn=lambda: current_bar["value"]) as rec:
        orig_fold = bot.rh_fold_hours

        def counting_fold(stt, new):
            for row in orig_fold(stt, new):
                current_bar["value"] = row["bucket"]
                yield row

        bot.rh_fold_hours = counting_fold
        try:
            hour = start_hour
            end_hour = start_hour + len(bars)
            while hour < end_hour:
                count = min(chunk, end_hour - hour)
                stop = (hour + count) * 60 + 1
                batch = candles[next_minute:stop]
                if not batch:
                    break
                before = len(rec.events)
                bot.run_strategy_i(SYMBOL, I_NAMES, st, batch)
                for kind, d_dir, _label, bar in rec.events[before:]:
                    events.append((bar, kind, d_dir))
                positions.extend([st["position"]] * count)
                next_minute = stop
                hour += count
        finally:
            bot.rh_fold_hours = orig_fold
    while len(positions) < len(bars):
        positions.append(positions[-1] if positions else 0)
    return events, positions, st


# The exact warm-state keys the live state.json carries after warmup_h /
# warmup_i (the runners are written for that shape, like A-D).
COLD_H = {"bricks": [], "anchor": None, "direction": 0, "position": 0,
          "trades": 0, "streak_dir": 0, "streak_len": 0,
          "streak_fired": False, "frama": {"prev": None, "count": 0}}
COLD_I = {"bricks": [], "anchor": None, "direction": 0, "position": 0,
          "waiting": 0, "reassess_bucket": None, "target_lvl": 0.0,
          "entry_px": 0.0, "trades": 0,
          "atr": {"prev_close": None, "trs": []},
          "tema": {"e1": None, "e2": None, "e3": None},
          "last_gap": None, "last_atr_pct": None}


def json_roundtrip(state):
    """Exactly what state.json does between runs."""
    return json.loads(json.dumps(state))


def pairs(events):
    return [(kind, d) for _bar, kind, d in events]


# ---------------------------------------------------------------------------
# deployment-wiring helpers (workflows + reconcile + journal + secrets)
# ---------------------------------------------------------------------------
WORKFLOW_DIR = os.path.join(BOT_DIR, ".github", "workflows")

# one `NAME: ${{ secrets.NAME }}` env line (or `NAME: ${{ secrets.OTHER }}`)
_SECRET_ENV_LINE = re.compile(
    r"^\s+([A-Z][A-Z0-9_]*):\s*\$\{\{\s*secrets\.([A-Z][A-Z0-9_]*)\s*\}\}\s*$",
    re.MULTILINE,
)


def read_workflow(name):
    with open(os.path.join(WORKFLOW_DIR, name), encoding="utf-8") as f:
        return f.read()


def secret_env_map(text):
    """{ENV_NAME: SECRET_NAME} for every `${{ secrets.X }}` env line."""
    return {m.group(1): m.group(2) for m in _SECRET_ENV_LINE.finditer(text)}


def all_market_codes():
    """Every non-empty webhook code name referenced in bot.MARKETS."""
    return sorted(
        {
            code
            for _strategy, markets in bot.MARKETS.items()
            for _symbol, names in markets.items()
            for code in names
            if code
        }
    )


def market_pairs():
    """Every (strategy, symbol) pair registered in bot.MARKETS."""
    return sorted(
        (strategy, symbol)
        for strategy, markets in bot.MARKETS.items()
        for symbol in markets
    )


# ---------------------------------------------------------------------------
# the suite
# ---------------------------------------------------------------------------
class TestStrategiesHI(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bars = make_series()
        cls.closes = [b[3] for b in cls.bars]
        cls.candles = minute_candles(cls.bars)
        cls._files = {
            f: (
                os.path.getmtime(os.path.join(BOT_DIR, f))
                if os.path.exists(os.path.join(BOT_DIR, f))
                else None
            )
            for f in ("state.json", "trades.log", "trades_journal.csv")
        }

    @classmethod
    def tearDownClass(cls):
        # hygiene: the runners must never touch the live files
        for f, mtime in cls._files.items():
            path = os.path.join(BOT_DIR, f)
            now = os.path.getmtime(path) if os.path.exists(path) else None
            if mtime is None:
                if now is not None:
                    raise AssertionError(f"{f} was created by the tests")
            elif now is None or not math.isclose(mtime, now, rel_tol=0.0, abs_tol=1e-6):
                raise AssertionError(f"{f} was modified by the tests")

    # ------------------------------- unit ---------------------------------

    def test_01_frama_step_equals_series_and_reference(self):
        xs = [100.0 * math.exp(0.01 * math.sin(i * 0.31)) for i in range(800)]
        series = bot.frama_series(xs, H_FRAMA)
        ref = ref_frama(xs, H_FRAMA)
        fs = {"prev": None, "count": 0}
        walk = [bot.frama_step(xs[: t + 1], H_FRAMA, fs)[0] for t in range(len(xs))]
        for t in range(len(xs)):
            if series[t] is None:
                self.assertIsNone(walk[t])
                self.assertTrue(math.isnan(ref[t]))
                continue
            self.assertEqual(walk[t], series[t])  # bitwise identical
            self.assertAlmostEqual(walk[t], ref[t], places=9)

    def test_02_frama_forced_even_and_alpha_bounds(self):
        # n=15 -> 16 internally; a flat window (zero ranges) gives d=1 ->
        # alpha=1 -> full tracking
        xs = [100.0] * 40
        out = bot.frama_series(xs, 15)
        self.assertEqual(out[15], 100.0)  # seed
        self.assertEqual(out[-1], 100.0)  # alpha=1 tracks exactly
        ramp = [100.0 + i for i in range(40)]
        self.assertAlmostEqual(
            bot.frama_series(ramp, 15)[-1], ref_frama(ramp, 15)[-1], places=9
        )

    def test_03_bricks_and_indicators_match_engine_v2(self):
        closes = self.closes[:1500]
        b_bot, _a_bot, _d_bot = bot.build_bricks(closes, I_BOX, bot.REVERSAL)
        b_eng, _d_eng, _i_eng = E.build_renko(
            closes, I_BOX, reversal=bot.REVERSAL, standard=False
        )
        self.assertEqual(len(b_bot), len(b_eng))
        self.assertEqual(max(abs(x - y) for x, y in zip(b_bot, b_eng)), 0.0)
        br = b_eng
        t_bot = bot.tema_list(br, I_TEMA)
        t_eng = E.tema_np(br, I_TEMA)
        self.assertLess(max(abs(a - b) for a, b in zip(t_bot, t_eng)), 1e-9)
        for w in (H_ALMA, I_ALMA):
            a_live = bot.alma_last(br, w, 0.85, 1.0)
            a_ref = E.alma_np(br, w, offset=0.85, sigma=1.0)[-1]
            self.assertAlmostEqual(a_live, a_ref, places=9)

    def test_04_atr_pct_step_matches_reference(self):
        bars = self.bars[:400]
        st = {"prev_close": None, "trs": []}
        got = [bot.atr_pct_step(list(b), st) for b in bars]
        want = ref_atr_series(bars)
        for g, w in zip(got, want):
            if w is None:
                self.assertIsNone(g)
            else:
                self.assertAlmostEqual(g, w, places=12)
        # the first bar uses h-l only (no previous close)
        st2 = {"prev_close": None, "trs": []}
        self.assertIsNone(bot.atr_pct_step(list(bars[0]), st2))
        self.assertEqual(st2["trs"], [bars[0][1] - bars[0][2]])

    def test_05_reassess_rule_boundaries(self):
        self.assertTrue(bot.reassess_step({"last_gap": 0.02, "last_atr_pct": 0.02}))
        self.assertFalse(bot.reassess_step({"last_gap": 0.019, "last_atr_pct": 0.02}))
        self.assertFalse(bot.reassess_step({"last_gap": 0.0, "last_atr_pct": 0.02}))
        self.assertFalse(bot.reassess_step({"last_gap": 0.02, "last_atr_pct": None}))
        self.assertFalse(bot.reassess_step({}))

    def test_06_wiring_and_ag_untouched(self):
        # H/I wiring
        for st in ("H", "I"):
            for sym in ("SOLUSDT", "XRPUSDT"):
                self.assertIn(sym, bot.MARKETS[st])
                self.assertEqual(len(bot.MARKETS[st][sym]), 3)
                self.assertEqual(bot.TRADE_AMOUNTS[st][sym], 1000)
                self.assertEqual(
                    bot._BOT_NAME_PREFIX[(st, sym)], f"{st}-{sym.removesuffix('USDT')}"
                )
        self.assertEqual(
            bot.MARKETS["H"]["XRPUSDT"], ("H_XRP_ENTER_LONG", "H_XRP_ENTER_SHORT", "")
        )
        self.assertEqual(
            bot.MARKETS["I"]["SOLUSDT"],
            ("I_SOL_ENTER_LONG", "I_SOL_ENTER_SHORT", "I_SOL_EXIT_ALL"),
        )
        required_names = {
            code_name
            for _strategy, _symbol, code_name in check_secrets.get_required_codes()
        }
        for strategy in ("H", "I"):
            for symbol in ("SOL", "XRP"):
                self.assertIn(f"{strategy}_{symbol}_ENTER_LONG", required_names)
                self.assertIn(f"{strategy}_{symbol}_ENTER_SHORT", required_names)
        for symbol in ("SOL", "XRP"):
            self.assertIn(f"I_{symbol}_EXIT_ALL", required_names)
            self.assertNotIn(f"H_{symbol}_EXIT_ALL", required_names)
        # A-G tripwire: nothing above was touched
        self.assertEqual(
            bot.MARKETS["A"]["SOLUSDT"],
            ("SOL_ENTER_LONG", "SOL_ENTER_SHORT", "SOL_EXIT_ALL"),
        )
        self.assertEqual(
            bot.MARKETS["B"]["XRPUSDT"],
            ("B_XRP_ENTER_LONG", "B_XRP_ENTER_SHORT", "B_XRP_EXIT_ALL"),
        )
        self.assertEqual(
            bot.MARKETS["C"]["XRPUSDT"],
            ("C_XRP_ENTER_LONG", "C_XRP_ENTER_SHORT", "C_XRP_EXIT_ALL"),
        )
        self.assertEqual(
            bot.MARKETS["D"]["SOLUSDT"],
            ("D_SOL_ENTER_LONG", "D_SOL_ENTER_SHORT", "D_SOL_EXIT_ALL"),
        )
        self.assertEqual((bot.A_BOX, bot.A_BREAKOUT_N, bot.A_TRAIL), (2.7, 160, 3.0))
        self.assertEqual(
            (bot.B_FAST_BOX, bot.B_SLOW_BOX, bot.B_TEMA, bot.B_ALMA, bot.B_TRAIL),
            (2.0, 7.8, 15, 17, 8.5),
        )
        self.assertEqual(
            (bot.D_BOX, bot.D_TEMA, bot.D_ALMA, bot.D_CONFIRM_N), (0.3, 30, 13, 8)
        )
        self.assertEqual(
            (
                bot.E_BOX_LONG_PCT,
                bot.E_BOX_SHORT_PCT,
                bot.E_RENKO_PAIR,
                bot.E_HA_PAIR,
                bot.E_FLIP_GATE_PCT,
            ),
            (1.00, 1.00, (21, 21), (13, 21), 2.50),
        )
        self.assertEqual(
            (bot.F_BOX_PCT, bot.F_PAIR, bot.F_CONFIRM, bot.F_FLIP_GATE_PCT),
            (0.30, (30, 13), 1, 0.75),
        )
        self.assertEqual(
            (bot.G_BOX_LONG_PCT, bot.G_BOX_SHORT_PCT, bot.G_RENKO_PAIR, bot.G_HA_PAIR),
            (1.00, 1.00 * 4.0 / 3.0, (21, 21), (13, 21)),
        )

    # ------------------------------ H parity -------------------------------

    def test_10_h_signal_path_matches_reference(self):
        want = ref_h_positions(self.closes)
        _events, got, st = run_h(self.closes)
        self.assertEqual(len(got), len(want))
        mism = [i for i in range(len(want)) if got[i] != int(want[i])]
        self.assertEqual(mism, [], f"H position mismatch at bars {mism[:10]}")
        # a live path with zero flips would not prove anything
        self.assertGreater(st["trades"], 0, "no H entries in this series")

    def test_11_h_prefix_invariance_zero_lookahead(self):
        ev_full, pos_full, _st = run_h(self.closes)
        cuts = list(range(150, N_BARS, 150)) + list(range(N_BARS - 25, N_BARS))
        for t in cuts:
            ev_t, pos_t, _s = run_h(self.closes[:t])
            self.assertEqual(
                pos_t[-1], pos_full[t - 1], f"H look-ahead: position at bar {t} changed"
            )
            for k, (bar, kind, d) in enumerate(ev_t):
                self.assertEqual(
                    (kind, d),
                    (ev_full[k][1], ev_full[k][2]),
                    f"H event {k} differs when truncated at {t}",
                )

    def test_12_h_restart_from_json_state(self):
        ev_full, pos_full, st_full = run_h(self.closes)
        half = N_BARS // 2
        ev1, _p1, st_half = run_h(self.closes[:half])
        ev2, pos2, st_end = run_h(self.closes[half:], state=json_roundtrip(st_half))
        self.assertEqual(pairs(ev1) + pairs(ev2), pairs(ev_full))
        self.assertEqual(pos2, pos_full[half:])
        self.assertEqual(st_end["position"], st_full["position"])
        self.assertEqual(st_end["trades"], st_full["trades"])

    def test_13_h_chunk_size_invariance(self):
        ev1, _p1, st1 = run_h(self.closes, chunk=1)
        ev7, _p7, st7 = run_h(self.closes, chunk=7)
        self.assertEqual(pairs(ev1), pairs(ev7))
        self.assertEqual(st1["position"], st7["position"])
        self.assertEqual(st1["trades"], st7["trades"])

    # ------------------------------ I parity -------------------------------

    def test_20_i_state_machine_matches_reference(self):
        ev_ref, pos_ref, _tgt = ref_i_path(self.bars)
        ev_live, pos_live, st = run_i(self.bars, candles=self.candles)
        self.assertEqual(
            ev_live, ev_ref, "I event sequence differs from the phase-48 reference"
        )
        self.assertEqual(pos_live, pos_ref, "I positions differ from the reference")
        self.assertGreater(st["trades"], 0, "no I trades in this series")
        if st["position"] != 0:
            self.assertGreater(st["target_lvl"], 0.0)
        self.assertEqual(st["position"], pos_ref[-1])

    def test_21_i_prefix_invariance_zero_lookahead(self):
        ev_full, pos_full, _st = run_i(self.bars, candles=self.candles)
        cuts = list(range(150, N_BARS, 150)) + list(range(N_BARS - 25, N_BARS))
        for t in cuts:
            ev_t, pos_t, _s = run_i(self.bars[:t], candles=self.candles)
            self.assertEqual(
                pos_t[t - 1],
                pos_full[t - 1],
                f"I look-ahead: position at bar {t} changed",
            )
            for k, (bar, kind, d) in enumerate(ev_t):
                self.assertEqual(
                    (kind, d),
                    (ev_full[k][1], ev_full[k][2]),
                    f"I event {k} differs when truncated at {t}",
                )

    def test_22_i_restart_from_json_state(self):
        ev_full, pos_full, st_full = run_i(self.bars, candles=self.candles)
        half = N_BARS // 2
        ev1, _p1, st_half = run_i(self.bars[:half], candles=self.candles)
        ev2, pos2, st_end = run_i(
            self.bars[half:],
            state=json_roundtrip(st_half),
            start_hour=half,
            candles=self.candles,
        )
        self.assertEqual(ev1 + ev2, ev_full)
        self.assertEqual(pos2, pos_full[half:])
        self.assertEqual(st_end["position"], st_full["position"])
        self.assertEqual(st_end["trades"], st_full["trades"])

    def test_23_i_chunk_size_invariance(self):
        ev1, _p1, st1 = run_i(self.bars, chunk=1, candles=self.candles)
        ev5, _p5, st5 = run_i(self.bars, chunk=5, candles=self.candles)
        self.assertEqual(pairs(ev1), pairs(ev5))
        self.assertEqual(st1["position"], st5["position"])
        self.assertEqual(st1["trades"], st5["trades"])

    def test_24_i_atr_target_hand_computed(self):
        """The stored target after an entry is exactly
        entry x (1 +- target_mult x ATR%_at_entry)."""
        events, _positions, _targets = ref_i_path(self.bars)
        enters = [event for event in events if event[1] == "ENTER"]
        self.assertTrue(enters, "no I entry in the deterministic series")
        bar_in, _kind, direction = enters[0]

        _events, _positions, state = run_i(
            self.bars[: bar_in + 1], candles=self.candles
        )
        atr_at_entry = ref_atr_series(self.bars[: bar_in + 1])[-1]
        want = self.bars[bar_in][3] * (1.0 + direction * I_MULT * atr_at_entry)
        self.assertEqual(state["position"], direction)
        self.assertAlmostEqual(state["target_lvl"], want, places=9)
        self.assertAlmostEqual(state["entry_px"], self.bars[bar_in][3], places=9)
        self.assertEqual(state["waiting"], 0)


class TestDeploymentWiring(unittest.TestCase):
    """The wiring gap commit 65c9e04d5 left behind: a strategy that exists in
    bot.MARKETS but has no secret env in a workflow can never send a signal,
    and a pair missing from BOT_CONFIG / BOT_NAME_TO_STRATEGY is invisible to
    reconciliation and to the journal collector. Nothing here talks to the
    network - it only checks that the four files agree with bot.MARKETS.
    """

    HI_CODES = (
        "H_SOL_ENTER_LONG",
        "H_SOL_ENTER_SHORT",
        "H_XRP_ENTER_LONG",
        "H_XRP_ENTER_SHORT",
        "I_SOL_ENTER_LONG",
        "I_SOL_ENTER_SHORT",
        "I_SOL_EXIT_ALL",
        "I_XRP_ENTER_LONG",
        "I_XRP_ENTER_SHORT",
        "I_XRP_EXIT_ALL",
    )

    def test_30_run_workflow_wires_every_market_code(self):
        env = secret_env_map(read_workflow("run.yml"))
        codes = all_market_codes()
        self.assertEqual(len(codes), 50, "bot.MARKETS code count changed")
        self.assertEqual(
            [c for c in codes if c not in env],
            [],
            "run.yml env: does not map every bot.MARKETS code",
        )
        wrong = {c: env[c] for c in codes if env.get(c) != c}
        self.assertEqual(wrong, {}, f"run.yml wires these to the wrong secret: {wrong}")
        for code in self.HI_CODES:
            self.assertEqual(env.get(code), code, f"run.yml: {code} is not wired")
        # H is swing mode: no EXIT_ALL code exists, so no such secret either
        self.assertNotIn("H_SOL_EXIT_ALL", env)
        self.assertNotIn("H_XRP_EXIT_ALL", env)

    def test_31_reconcile_workflow_wires_every_market_code(self):
        text = read_workflow("reconcile.yml")
        env = secret_env_map(text)
        codes = all_market_codes()
        self.assertEqual(
            [c for c in codes if c not in env],
            [],
            "reconcile.yml env: does not map every bot.MARKETS code",
        )
        wrong = {c: env[c] for c in codes if env.get(c) != c}
        self.assertEqual(
            wrong, {}, f"reconcile.yml wires these to the wrong secret: {wrong}"
        )
        for code in self.HI_CODES:
            self.assertEqual(env.get(code), code, f"reconcile.yml: {code} not wired")
        # check_secrets.py must keep gating this step (that gate is what
        # caught the original missing-webhook incident).
        self.assertIn("run: python check_secrets.py", text)
        # All 4 H/I bots and 10 secrets exist live, so CHECK_SECRETS_WARN_STRATEGIES
        # must stay removed and reconcile.yml must fail closed on missing secrets.
        warn = re.search(r"CHECK_SECRETS_WARN_STRATEGIES:\s*(\S+)", text)
        self.assertIsNone(
            warn,
            "reconcile.yml must not set CHECK_SECRETS_WARN_STRATEGIES once deployed",
        )

    def test_36_run_workflow_has_timeout(self):
        text = read_workflow("run.yml")
        m = re.search(r"timeout-minutes:\s*(\d+)", text)
        self.assertIsNotNone(m, "run.yml must define timeout-minutes to avoid 6h hangs")
        self.assertLessEqual(int(m.group(1)), 30)

    def test_32_reconcile_bot_config_covers_every_market_pair(self):
        import reconcile_3commas as R

        expected = {f"{strategy}:{symbol}" for strategy, symbol in market_pairs()}
        self.assertEqual(len(expected), 18, "bot.MARKETS pair count changed")
        self.assertEqual(set(R.BOT_CONFIG), expected)
        for strategy, symbol in market_pairs():
            key = f"{strategy}:{symbol}"
            cfg = R.BOT_CONFIG[key]
            self.assertEqual(
                cfg["name_substr"],
                bot._BOT_NAME_PREFIX[(strategy, symbol)],
                f"BOT_CONFIG[{key}] disagrees with bot._BOT_NAME_PREFIX",
            )
            base = symbol.removesuffix("USDT")
            self.assertEqual(cfg["pair"], f"USDT_{base}")
            self.assertEqual(R.normalize_pair(cfg["pair"]), symbol)
            deal = {
                "signalBot": {"name": f"{cfg['name_substr']} - custom suffix"},
                "pair": cfg["pair"],
            }
            self.assertTrue(R.deal_matches_strategy(deal, cfg), key)
            # the pair gate is real: same bot name, another coin -> no match
            self.assertFalse(
                R.deal_matches_strategy(dict(deal, pair="USDT_BTC"), cfg), key
            )
        # swing-mode confirmation counts must stay in step with bot.py
        self.assertEqual(
            R.CONFIRM_N_BY_STRATEGY, {"D": bot.D_CONFIRM_N, "H": bot.H_CONFIRM_N}
        )

    def test_33_journal_bot_name_map_covers_every_market_pair(self):
        import journal

        by_prefix = {}
        for name, info in journal.BOT_NAME_TO_STRATEGY.items():
            by_prefix.setdefault(name.split(" - ")[0], set()).add(info)
        for strategy, symbol in market_pairs():
            prefix = bot._BOT_NAME_PREFIX[(strategy, symbol)]
            self.assertEqual(
                by_prefix.get(prefix),
                {(strategy, symbol)},
                f"journal.BOT_NAME_TO_STRATEGY: {prefix} must map to exactly "
                f"{(strategy, symbol)}",
            )
            exact = next(
                name
                for name in journal.BOT_NAME_TO_STRATEGY
                if name.startswith(prefix + " - ")
            )
            self.assertEqual(
                journal._parse_bot_name({"signalBot": {"name": exact}}),
                (strategy, symbol),
            )
            # a custom suffix after the prefix still resolves: 3Commas bot
            # names are free text, only the prefix is contractual
            self.assertEqual(
                journal._parse_bot_name(
                    {"signalBot": {"name": f"{prefix} - my own suffix 2026"}}
                ),
                (strategy, symbol),
            )
        self.assertIsNone(
            journal._parse_bot_name({"signalBot": {"name": "Z-SOL - unknown bot"}})
        )

    def test_34_check_secrets_required_codes_exact(self):
        expected = set()
        for symbol in ("SOLUSDT", "XRPUSDT"):
            base = symbol.removesuffix("USDT")
            for code in (
                f"{base}_ENTER_LONG",
                f"{base}_ENTER_SHORT",
                f"{base}_EXIT_ALL",
            ):
                expected.add(("A", symbol, code))
            for letter in ("B", "C", "D", "E", "G"):
                for code in (
                    f"{letter}_{base}_ENTER_LONG",
                    f"{letter}_{base}_ENTER_SHORT",
                    f"{letter}_{base}_EXIT_ALL",
                ):
                    expected.add((letter, symbol, code))
            for letter in ("F", "H"):
                for code in (
                    f"{letter}_{base}_ENTER_LONG",
                    f"{letter}_{base}_ENTER_SHORT",
                ):
                    expected.add((letter, symbol, code))
            for code in (
                f"I_{base}_ENTER_LONG",
                f"I_{base}_ENTER_SHORT",
                f"I_{base}_EXIT_ALL",
            ):
                expected.add(("I", symbol, code))
        got = set(check_secrets.get_required_codes())
        self.assertEqual(got, expected)
        self.assertEqual(len(got), 50)
        self.assertFalse([c for _s, _y, c in got if c.startswith("H_SOL_EXIT")])

    def test_35_check_secrets_warn_only_contract(self):
        """The default stays strict (exit 1); only the strategies named in
        CHECK_SECRETS_WARN_STRATEGIES are downgraded to a reported warning."""
        codes = all_market_codes()
        saved_env = {c: os.environ.get(c) for c in codes}
        saved_warn = os.environ.get("CHECK_SECRETS_WARN_STRATEGIES")
        saved_log = check_secrets.LOG_FILE
        try:
            with tempfile.TemporaryDirectory() as td:
                log_path = os.path.join(td, "trades.log")
                check_secrets.LOG_FILE = log_path  # never touch the real log
                for c in codes:
                    os.environ[c] = "present-for-test"  # presence only, never sent
                os.environ.pop("CHECK_SECRETS_WARN_STRATEGIES", None)
                self.assertEqual(check_secrets.main(), 0)  # nothing missing
                for strategy, _symbol, code in check_secrets.get_required_codes():
                    if strategy in ("H", "I"):
                        os.environ.pop(code, None)
                self.assertEqual(check_secrets.main(), 1)  # strict default
                os.environ["CHECK_SECRETS_WARN_STRATEGIES"] = "H,I"
                self.assertEqual(check_secrets.main(), 0)  # 10 H/I downgraded
                with open(log_path, encoding="utf-8") as f:
                    self.assertIn("WARN - 10 code(s) missing", f.read())
                os.environ.pop("SOL_ENTER_LONG", None)  # a required A-G code
                self.assertEqual(check_secrets.main(), 1)
                with open(log_path, encoding="utf-8") as f:
                    self.assertIn("SOL_ENTER_LONG", f.read())
        finally:
            check_secrets.LOG_FILE = saved_log
            for c, v in saved_env.items():
                if v is None:
                    os.environ.pop(c, None)
                else:
                    os.environ[c] = v
            if saved_warn is None:
                os.environ.pop("CHECK_SECRETS_WARN_STRATEGIES", None)
            else:
                os.environ["CHECK_SECRETS_WARN_STRATEGIES"] = saved_warn

    def _run_warmup_parity_case(self, omit_last_closed_1h=False):
        bars_all = make_series(n=1500, seed=77)
        start_hour = 480_000
        candles_all = minute_candles(bars_all, start_hour=start_hour)[:-1]
        open_bucket = start_hour + 1498
        cut_ts = open_bucket * 3_600_000 + 26 * 60_000
        warm_1m = [c for c in candles_all if c[0] <= cut_ts]
        cont_1m = [c for c in candles_all if c[0] > cut_ts]
        tail_1m = warm_1m[-180:]
        closed_end = open_bucket if omit_last_closed_1h else open_bucket + 1

        raw_1h = []
        for idx, (o, h, l, c) in enumerate(bars_all[:1499]):
            b = start_hour + idx
            if omit_last_closed_1h and b == open_bucket - 1:
                continue
            if b >= closed_end and b != open_bucket:
                continue
            if b == open_bucket:
                o_cur = tail_1m[-27][1]
                h_cur = max(x[2] for x in tail_1m[-27:])
                l_cur = min(x[3] for x in tail_1m[-27:])
                c_cur = tail_1m[-1][4]
                raw_1h.append([b * 3_600_000, repr(o_cur), repr(h_cur), repr(l_cur), repr(c_cur)])
            else:
                raw_1h.append([b * 3_600_000, repr(o), repr(h), repr(l), repr(c)])
        raw_tail_1m = [[ts, repr(o), repr(h), repr(l), repr(c)] for ts, o, h, l, c in tail_1m]

        orig_get = bot.http_get
        orig_log = bot.log
        orig_cache = dict(bot._HISTORY_CACHE)
        bot._HISTORY_CACHE.clear()
        bot.log = lambda _msg: None
        bot.http_get = lambda url, tries=3: raw_tail_1m if "interval=1m" in url else raw_1h
        try:
            st_h = bot.warmup_h(SYMBOL, {})
            st_i = bot.warmup_i(SYMBOL, {})
        finally:
            bot.http_get = orig_get
            bot.log = orig_log
            bot._HISTORY_CACHE.clear()
            bot._HISTORY_CACHE.update(orig_cache)
        return bars_all, warm_1m, cont_1m, st_h, st_i

    def test_40_warmup_h_hourly_matches_minute_reference(self):
        for omit_seam in (False, True):
            _bars, warm_1m, cont_1m, st_h, _st_i = self._run_warmup_parity_case(
                omit_last_closed_1h=omit_seam
            )
            self.assertIsNotNone(st_h)
            pairs_warm = [(c[0], c[4]) for c in warm_1m]
            ref_seed = {}
            ref_hourly = bot.to_hourly(pairs_warm, ref_seed)
            ref_bricks, ref_anchor, ref_dir = bot.build_bricks(
                ref_hourly, H_BOX, bot.REVERSAL
            )
            ref_frama = bot.frama_series(ref_bricks, H_FRAMA)
            self.assertEqual(st_h["bricks"], ref_bricks[-bot.H_KEEP :])
            self.assertEqual(st_h["anchor"], ref_anchor)
            self.assertEqual(st_h["direction"], ref_dir)
            self.assertEqual(st_h["frama"], {"prev": ref_frama[-1], "count": len(ref_bricks)})
            self.assertEqual(st_h["hour_bucket"], ref_seed["hour_bucket"])
            self.assertEqual(st_h["hour_close"], ref_seed["hour_close"])
            self.assertEqual(st_h["last_ms"], warm_1m[-1][0])
            pairs_cont = [(c[0], c[4]) for c in cont_1m]
            ref_hourly_cont = bot.to_hourly(pairs_cont, ref_seed)
            got_hourly_cont = bot.to_hourly(pairs_cont, st_h)
            self.assertEqual(got_hourly_cont, ref_hourly_cont)
            self.assertTrue(len(got_hourly_cont) >= 1)

    def test_41_warmup_i_hourly_matches_minute_reference(self):
        for omit_seam in (False, True):
            _bars, warm_1m, cont_1m, _st_h, st_i = self._run_warmup_parity_case(
                omit_last_closed_1h=omit_seam
            )
            self.assertIsNotNone(st_i)
            ref = new_i_state()
            ref_hours = list(bot.rh_fold_hours(ref, warm_1m))
            ref.pop("hour_ohlc", None)
            ref_bricks, ref_anchor, ref_dir = bot.build_bricks(
                [r["c"] for r in ref_hours], I_BOX, bot.REVERSAL
            )
            for br in ref_bricks:
                bot.tema_step(br, ref["tema"], I_TEMA)
            ref_atr = None
            for rec in ref_hours:
                v = bot.atr_pct_step([rec["o"], rec["h"], rec["l"], rec["c"]], ref["atr"])
                if v is not None:
                    ref_atr = v
            ref["last_atr_pct"] = ref_atr
            ref["bricks"] = ref_bricks[-bot.I_KEEP :]
            ref["anchor"] = ref_anchor
            ref["direction"] = ref_dir
            _, gap = bot.tema_alma_gap(ref["bricks"], I_TEMA, I_ALMA, ref["tema"])
            ref["last_gap"] = gap
            ref["last_ms"] = warm_1m[-1][0]

            self.assertEqual(st_i, ref)
            with Recorder():
                c_got = bot.run_strategy_i(SYMBOL, I_NAMES, st_i, cont_1m)
                c_ref = bot.run_strategy_i(SYMBOL, I_NAMES, ref, cont_1m)
            self.assertIsNotNone(c_got)
            self.assertEqual(c_got, c_ref)
            self.assertEqual(st_i, ref)


if __name__ == "__main__":
    unittest.main(verbosity=2)
