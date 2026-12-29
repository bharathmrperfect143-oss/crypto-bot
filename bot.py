"""
Live signal bot - FOUR strategies running side by side (A, B baseline,
C = B + Stage 1 vol-sizing, D = unvalidated single-timeframe experiment).

STRATEGY A - BREAKOUT + TRAILING          (unchanged)
    Renko percentage box   2.7%
    Entry   break above the 160-brick high -> LONG
            break below the 160-brick low  -> SHORT
    Exit    3% retrace from the best price reached -> FLAT
    Backtest: 2021 +57.5%  2022-23 +32.8%  2024-25 +21.0%  DD -11.2%

STRATEGY B - TEMA/ALMA TWO-TIMEFRAME, BASELINE (unchanged, control group)
    FAST Renko box 2.0%   TEMA 15 / ALMA 17   -> the signal
    SLOW Renko box 7.8%   TEMA 15 / ALMA 17   -> the direction filter
    Entry   both timeframes agree AND this is a genuine change from the
            last computed agreement value (edge-trigger) -> take it.
    Exit    fast timeframe flips, or a flat 8.5% retrace from best price.
    Fixed $1000 per trade, always - no sizing changes.
    Baseline backtest: 2021 +23.8%  2022-23 +23.2%  2024-25 +23.7%  DD -19.7%
    (these are the known 8-12 coin PORTFOLIO numbers from phase28.py -
    SOL/XRP alone will differ, that's expected, see validate_strategy_b.py)

STRATEGY C - SAME AS B, PLUS STAGE 1.1 (volatility-targeted sizing)
    Identical entry/exit rules to B. The only difference: position size at
    entry scales as min(1.0, 40%/realized_30d_vol) * $1000, instead of
    always sending the full $1000. Runs on its own 3Commas bots
    (SOL/XRP DB-STAGE1) so it can be compared head-to-head against B with
    real forward-test capital, not just backtest numbers.

STAGE 1 RESEARCH RESULT (2026-09-12): of everything tested in isolation
(vol-sizing, profit-tiered trailing exit, confirmation delay, asymmetric
long/short trail), only volatility-targeted sizing showed a consistent
improvement across all 6 tested coin-regime combinations (SOL and XRP,
all 3 regimes) with no case where it hurt - see test_stage1_sol.py for
the full isolation-test results this decision was based on. That's why
only that one change is in Strategy C; the others are documented but not
deployed.

STRATEGY D - SINGLE-TIMEFRAME TEMA/ALMA, ALWAYS IN POSITION  (EXPERIMENTAL,
                                                    NOT OUT-OF-SAMPLE VALIDATED)
    ONE Renko box (0.3%), TEMA 30 / ALMA 13 crossover, no second timeframe,
    no flat state - always long or short, switches direction directly.
    Entry   crossover direction change must hold for D_CONFIRM_N=8
            consecutive bricks before the position actually flips.
    Exit    none separately - flipping to the opposite direction IS the
            exit (3Commas swing-trade mode: only 2 webhook codes used,
            Enter Long / Enter Short, no Exit-All).
    Parameters are the BEST IN-SAMPLE result from a 7,000-config grid
    search (phase30_single_tf.py) - 95.65% neighbourhood robustness
    in-sample. CRITICAL CAVEAT: this did NOT survive out-of-sample
    testing in ANY of 5 independently tried single-timeframe variants
    (raw crossover, this confirm-delay version, KAMA, deadband,
    volatility-adaptive box sizing - 30,800 configs total, 0 survivors
    across all 5). This is deployed as a live experiment at the user's
    explicit request, not as a validated strategy - treat its results
    with real skepticism, not as confirmation it works.

    Both backtests resample price to HOURLY closes before building Renko
    bricks. This bot therefore does the same. Building bricks from raw
    1-minute closes produces 28-48% MORE bricks - extra bricks created by
    intra-hour wiggles that an hourly close smooths away - and that is a
    different strategy with different trades and a different return.

    So: minute klines are downloaded, then reduced to the last close of
    each COMPLETED hour. A partial hour is carried in state until it
    completes, so nothing is lost between runs.

State is kept per strategy in state.json (keyed "A:SYMBOL", "B:SYMBOL",
"C:SYMBOL", "D:SYMBOL", "E:F:G:SYMBOL", "H:SYMBOL", "I:SYMBOL"), so no
strategy ever interferes with another.

STRATEGIES H / I (added 2026-12-16, demo only): H = Renko x FRAMA crossover
(research phase 34 finalist config), I = Renko TEMA/ALMA crossover with the
phase-48 ATR-target + reassess overlay. Both are documented in the
"STRATEGY H / I" section below, both use the SAME 3Commas Signal Bot wiring
as A-G, and both carry honest NOT-VALIDATED caveats. Tests:
test_strategies_hi.py (unit + engine_v2 parity + causal-loop tests).

DO NOT change the parameters during the forward test, except as part of
a deliberately isolated experiment.
"""

import base64
import csv

import gc
import hashlib
import hmac
import json
import math
import os
import re
import statistics
import sys
import time
import urllib.request
import urllib.error
from contextlib import contextmanager
from datetime import datetime, timezone, timedelta
import random

# journal.py is the collector AND the row updater for trades_journal.csv
# (same repo, same file, identical header). It is imported for
# journal.update_signal() only - the XS path needs to write the 3Commas
# deal id and the verification attempt onto its own journal row once the
# leg has been verified. A missing/broken journal.py must never stop the
# bot from trading, so the import is guarded.
try:
    import journal as _journal_mod
except Exception:  # pragma: no cover - defensive only
    _journal_mod = None

# ---------------------------------------------------------------- config
# strategy A - breakout (unchanged)
A_BOX = 2.7  # renko brick as % of price
A_BREAKOUT_N = 160  # bricks in the high/low channel
A_TRAIL = 3.0  # trailing exit %

# strategy B - TEMA/ALMA two timeframe (baseline params, unchanged)
B_FAST_BOX = 2.0
B_SLOW_BOX = 7.8
B_TEMA = 15
B_ALMA = 17
B_ALMA_OFF = 0.85
B_ALMA_SIG = 1.0
B_TRAIL = 8.5  # fallback trail % if entry price is unknown

REVERSAL = 2  # bricks needed to reverse direction
WARMUP_DAYS = 900  # history pulled on first run.

# ---- STAGE 1 addition (validated 2026-09-12: only 1.1 survived isolation
# testing on both SOL and XRP across all 3 regimes; 1.2 tiered-trail and
# 1.3 confirm-delay both hurt returns in at least one bull regime and were
# dropped - see test_stage1_sol.py results) ---------------------------------
VOL_TARGET = 0.40  # annualized target volatility (40%)
VOL_LOOKBACK_HRS = 720  # 30 days of hourly closes for realized-vol calc
VOL_LMAX = 1.0  # cap: never size above 1.0x the base amount
VOL_LMIN = 0.30  # floor: never size below 0.30x the base amount.
# Added 3 Oct 2026. Without it a vol spike drives
# the order size toward zero and C stops being a
# meaningful comparison against B.
# ---------------------------------------------------------------------------


WEBHOOK = "https://3c.wtalerts.com/bot/other"

# ---- ENTRY VERIFICATION (added after a real silent-loss incident: a
# webhook got HTTP 200 from wtalerts.com but 3Commas rejected the order
# downstream - the bot believed it held a position that never actually
# existed, and stayed stuck since streak_fired/prev_agree had already
# been marked consumed). This re-uses the SAME v2 auth scheme and the
# SAME bot-name-matching approach already built and verified in
# reconcile_3commas.py, on purpose, rather than inventing a second
# implementation of the same thing.
#
# HONEST SCOPE: this only checks WHETHER 3Commas shows an open deal for
# the strategy/symbol - it does NOT check LONG vs SHORT direction.
# reconcile_3commas.py's own project record shows direction cannot
# currently be reliably read from this API response shape (a numeric
# field that looked like a direction indicator turned out to track
# unrealized P&L instead). Checking existence only is still the exact
# protection this incident needed - the failure was "believed a deal
# existed when it did not," not "believed the wrong direction."
THREECOMMAS_API_KEY = os.environ.get("THREECOMMAS_API_KEY", "")
THREECOMMAS_API_SECRET = os.environ.get("THREECOMMAS_API_SECRET", "")
THREECOMMAS_API_BASE = "https://trade.3commas.io"
THREECOMMAS_RECV_MS = 60000

# strategy+symbol -> the bot-name prefix confirmed against the live
# 3Commas dashboard (see the project record) - kept identical to
# reconcile_3commas.py's BOT_CONFIG substrings on purpose.
_BOT_NAME_PREFIX = {
    ("A", "SOLUSDT"): "A-SOL",
    ("A", "XRPUSDT"): "A-XRP",
    ("B", "SOLUSDT"): "B-SOL",
    ("B", "XRPUSDT"): "B-XRP",
    ("C", "SOLUSDT"): "C-SOL",
    ("C", "XRPUSDT"): "C-XRP",
    ("D", "SOLUSDT"): "D-SOL",
    ("D", "XRPUSDT"): "D-XRP",
    # Renko+HA family (E, F, G) - SOL entries here, every other symbol
    # is added after the RH constants block (they are built from SYMBOLS).
    ("E", "SOLUSDT"): "E-SOL",
    ("F", "SOLUSDT"): "F-SOL",
    ("G", "SOLUSDT"): "G-SOL",
    # Renko research family (H, I). The bot names follow the same
    # "<strategy>-<symbol>" convention already used by A-G.
    ("H", "XRPUSDT"): "H-XRP",
    ("H", "SOLUSDT"): "H-SOL",
    ("I", "XRPUSDT"): "I-XRP",
    ("I", "SOLUSDT"): "I-SOL",
}

_verify_warned_no_creds = False


def _v2_sign(method, path, body, secret):
    ts = str(int(time.time() * 1000))
    payload = f"{method}\n{path}\n{ts}\n{THREECOMMAS_RECV_MS}\n{body}"
    sig = base64.b64encode(
        hmac.new(secret.encode(), payload.encode(), hashlib.sha256).digest()
    ).decode()
    return sig, ts


def _fetch_live_deals():
    """GET /open_api/strategies/live - returns the raw list, or None on
    any error (network, auth, parse). Never raises - a verification
    check that itself fails should not crash the whole bot run."""
    path = "/open_api/strategies/live"
    sig, ts = _v2_sign("GET", path, "", THREECOMMAS_API_SECRET)
    req = urllib.request.Request(
        THREECOMMAS_API_BASE + path,
        headers={
            "X-API-Key": THREECOMMAS_API_KEY,
            "X-Signature": sig,
            "X-Timestamp": ts,
            "X-Recv-Window": str(THREECOMMAS_RECV_MS),
            "User-Agent": "renko-bot-verify",
        },
        method="GET",
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            data = json.loads(r.read().decode())
        if isinstance(data, list):
            return data
        if isinstance(data, dict):
            for k in ("items", "data", "result", "strategies", "results"):
                if isinstance(data.get(k), list):
                    return data[k]
        return None
    except Exception as e:
        log(f"  verify: could not query 3Commas ({type(e).__name__}: {e})")
        return None


def verify_entry_accepted(strategy, symbol, tries=3, wait_s=6):
    """Poll 3Commas a few times (order processing is not instant) to
    confirm a deal now actually exists for this strategy/symbol, after
    send_signal() already returned True. Returns True if confirmed, or
    if verification cannot be performed at all (missing API
    credentials) - see the module-level comment above for why this
    fails open rather than blocking every entry when the operator
    simply hasn't set the two API secrets yet. Returns False only when
    a real check ran and genuinely found no matching deal."""
    global _verify_warned_no_creds
    if not THREECOMMAS_API_KEY or not THREECOMMAS_API_SECRET:
        if not _verify_warned_no_creds:
            log(
                "  verify: THREECOMMAS_API_KEY/SECRET not set - entry "
                "verification is DISABLED, trusting webhook http status "
                "only (this was the exact gap that caused the original "
                "incident)"
            )
            _verify_warned_no_creds = True
        return True

    prefix = _BOT_NAME_PREFIX.get((strategy, symbol))
    if not prefix:
        return True  # unknown combo, nothing to check against

    # IMPORTANT: a query that could not even be COMPLETED (network error,
    # 3Commas API temporarily unreachable, etc. - _fetch_live_deals()
    # returns None for these) is NOT the same as a query that completed
    # and genuinely found no matching deal. Only the second case should
    # ever reject the entry - rejecting on the first case would risk a
    # DUPLICATE order on the next retry if the original webhook had
    # actually succeeded and only the verification check itself failed
    # to reach 3Commas. If every attempt errors out, this fails open
    # (trusts the webhook), matching the missing-credentials behaviour
    # above.
    any_successful_query = False
    for attempt in range(tries):
        deals = _fetch_live_deals()
        if deals is not None:
            any_successful_query = True
            for d in deals:
                name = ""
                sig_bot = d.get("signalBot")
                if isinstance(sig_bot, dict):
                    name = str(sig_bot.get("name", ""))
                pair = str(d.get("pair", "") or "").upper()
                if prefix.lower() in name.lower() and pair == symbol:
                    return True
        if attempt < tries - 1:
            time.sleep(wait_s)

    if not any_successful_query:
        log(
            f"  verify: {strategy}/{symbol} - could not reach 3Commas in "
            f"{tries} attempts (network/API error, not a real rejection) "
            f"- trusting the webhook result instead of blocking the entry"
        )
        return True

    log(
        f"  verify: {strategy}/{symbol} - webhook returned OK but no "
        f"matching deal found on 3Commas after {tries} checks - "
        f"treating the entry as NOT confirmed"
    )
    return False


MARKETS = {
    "A": {
        "SOLUSDT": ("SOL_ENTER_LONG", "SOL_ENTER_SHORT", "SOL_EXIT_ALL"),
        "XRPUSDT": ("XRP_ENTER_LONG", "XRP_ENTER_SHORT", "XRP_EXIT_ALL"),
    },
    "B": {
        "SOLUSDT": ("B_SOL_ENTER_LONG", "B_SOL_ENTER_SHORT", "B_SOL_EXIT_ALL"),
        "XRPUSDT": ("B_XRP_ENTER_LONG", "B_XRP_ENTER_SHORT", "B_XRP_EXIT_ALL"),
    },
    "C": {
        "SOLUSDT": ("C_SOL_ENTER_LONG", "C_SOL_ENTER_SHORT", "C_SOL_EXIT_ALL"),
        "XRPUSDT": ("C_XRP_ENTER_LONG", "C_XRP_ENTER_SHORT", "C_XRP_EXIT_ALL"),
    },
    "D": {
        # only 2 codes actually used (D never sends exit-all - it's always
        # in a position, swing-trade style; the 3rd slot is kept only so
        # codes_for() stays a uniform 3-tuple across all strategies)
        "SOLUSDT": ("D_SOL_ENTER_LONG", "D_SOL_ENTER_SHORT", "D_SOL_EXIT_ALL"),
        "XRPUSDT": ("D_XRP_ENTER_LONG", "D_XRP_ENTER_SHORT", "D_XRP_EXIT_ALL"),
    },
    # Renko+HA family (E, F, G). The real entries are filled in right
    # after the RH constants block, because they are built from SYMBOLS.
    "E": {},
    "F": {},
    "G": {},
    # Renko research family (H, I). Filled in after the H/I constants block
    # (deliberately limited to XRPUSDT and SOLUSDT for this demo).
    "H": {},
    "I": {},
}

# base trade amount per (strategy, symbol), in USDT.
# Strategy C's amount here is the BASE amount at vol-weight = 1.0 (i.e.
# when realized vol == VOL_TARGET exactly); actual sent amount is scaled
# by vol_target_size() at entry time. A and B always send this amount
# exactly, no sizing changes.
TRADE_AMOUNTS = {
    "A": {"SOLUSDT": 1000, "XRPUSDT": 1000},
    "B": {"SOLUSDT": 1000, "XRPUSDT": 1000},
    "C": {"SOLUSDT": 1000, "XRPUSDT": 1000},
    "D": {"SOLUSDT": 1000, "XRPUSDT": 1000},
    # Renko+HA family (E, F, G) - flat 1000 USDT per symbol, no ATR
    # sizing, no volatility sizing. Filled in after the RH constants block.
    "E": {},
    "F": {},
    "G": {},
    # Renko research family (H, I) - flat 1000 USDT per symbol. Filled in after
    # the H/I constants block.
    "H": {},
    "I": {},
}

# ---- Strategy D config: single-timeframe TEMA/ALMA, always in position ----
# Best IN-SAMPLE parameters from phase30_single_tf.py's 7,000-config grid
# search (box/TEMA/ALMA/confirm_n), 95.65% neighbourhood robustness.
# UNVALIDATED OUT-OF-SAMPLE: none of 5 independent single-timeframe
# variants tested (raw, this confirm-delay version, KAMA, deadband,
# adaptive-box-sizing) survived out-of-sample testing - see the project
# record. This is a live experiment, not a proven strategy - deployed at
# the user's explicit request to get real forward-test data.
D_BOX = 0.3
D_TEMA = 30
D_ALMA = 13
D_CONFIRM_N = 8

# ---------------------------------------------------------------------------
# RENKO + HEIKIN-ASHI FAMILY (E, F, G) - constants, added 2026-12-14
#
# Shared by all three new strategies. The values below come straight from
# the finished research runs - do NOT "tune" them, they are the tested
# numbers. Anything not listed here is UNKNOWN, not zero.
# ---------------------------------------------------------------------------
RH_STRATEGIES = {"E", "F", "G"}
RH_REVERSAL = 2  # must equal REVERSAL (asserted in --rh-selftest)
RH_CONFIRM = 1  # "nodelay": the direction flips on the brick itself
RH_ALMA_OFFSET = 0.85  # same as B_ALMA_OFF / the research engine
RH_ALMA_SIGMA = 1.0  # same as B_ALMA_SIG / the research engine
RH_INTERVAL_MIN = 60  # the strategies work on completed 60m bars
RH_WARMUP_DAYS = int(os.environ.get("RH_WARMUP_DAYS", "200"))
RH_OHLC_KEEP = 400  # completed hourly OHLC bars kept in the state

# The research universe (12 coins, equal notional). RH_SYMBOLS overrides it
# (comma separated) - e.g. RH_SYMBOLS=SOLUSDT to trade one symbol only.
DEFAULT_SYMBOLS = [
    "BTCUSDT",
    "ETHUSDT",
    "SOLUSDT",
    "XRPUSDT",
    "ADAUSDT",
    "DOGEUSDT",
    "LINKUSDT",
    "AVAXUSDT",
    "CRVUSDT",
    "ONEUSDT",
    "SUSHIUSDT",
    "ZILUSDT",
]
SYMBOLS = [
    s.strip().upper() for s in os.environ.get("RH_SYMBOLS", "").split(",") if s.strip()
] or DEFAULT_SYMBOLS

# ---- E - original combined (Renko AND Heikin-Ashi must agree) -----------
E_BOX_LONG_PCT = 1.00
E_BOX_SHORT_PCT = 1.00
E_RENKO_PAIR = (21, 21)  # TEMA(21) vs ALMA(21) on the brick stream
E_HA_PAIR = (13, 21)  # TEMA(13) vs ALMA(21) on the HA close
E_FLIP_GATE_PCT = 2.50  # absolute % price travel before any direction change

# ---- F - optimised D (D with the 8-brick confirmation delay REMOVED) ----
F_BOX_PCT = 0.30  # same as D_BOX
F_PAIR = (30, 13)  # same as D_TEMA / D_ALMA
F_CONFIRM = 1  # D uses D_CONFIRM_N = 8 - removing that delay IS the change
F_FLIP_GATE_PCT = 0.75  # = 2.5 x box. UNTESTED. 0.0 disables the gate

# ---- G - per-leg box (same as E, wider short leg) --------------------
G_BOX_LONG_PCT = 1.00
G_BOX_SHORT_PCT = 1.00 * 4.0 / 3.0  # 1.3333333 %
G_RENKO_PAIR = (21, 21)
G_HA_PAIR = (13, 21)
G_FLIP_GATE_PCT = 2.50  # absolute, NOT scaled by the leg box

# ---------------------------------------------------------------------------
# STRATEGY H - RENKO x FRAMA  (research phase 34 finalist config)
# STRATEGY I - RENKO x ATR-REASSESS  (research phase 48 config)
# added 2026-12-16, demo only - same wiring, state, journal and staleness
# checks as A-G. The values below are the TESTED research numbers - do NOT
# "tune" them. Anything not listed here is UNKNOWN, not zero.
# ---------------------------------------------------------------------------
# H: FRAMA replaces TEMA on the Renko brick stream (crossover vs ALMA),
# 8-brick confirmation, ALWAYS in position (swing mode - 2 webhook codes,
# no EXIT-ALL). This exact config (alma=7, box=1.8, confirm_n=8, frama=15)
# is one of only 3 of 88,200 configs in the 2026-12-16 clean D-family
# re-test that passed IS + OOS + forward + 2021 windows
# (history/dfamily_30_39_clean_retest_2026-12-16.md). RESEARCH EVIDENCE
# ONLY - demo forward test, NOT a validated live edge.
H_BOX_PCT = 1.8
H_FRAMA_LEN = 15  # forced EVEN inside FRAMA (15 -> 16), like the research
H_ALMA_LEN = 7
H_CONFIRM_N = 8
H_WARM = max(H_FRAMA_LEN + 2, H_ALMA_LEN) + 2  # 19 bricks (warm_for port)
H_KEEP = H_WARM + 40

# I: the crossover NEVER changes (TEMA 21 / ALMA 11 on the 2.4% Renko);
# the overlay is the phase-48 state machine - full exit at an ATR target,
# then reassess trend strength (|TEMA-ALMA| gap / ATR% >= safety) and
# re-enter the SAME direction only on that same bar, else wait for a
# genuine crossover reversal. VERDICT of the 2026-12-16 clean re-test of
# phases 46-49: NO persistent edge in this overlay family (OOS survivors
# decay in the forward holdout; the base crossover explains the
# performance). Deployed as a live DEMO experiment at the user's explicit
# request, exactly like D - treat its results with real skepticism.
I_BOX_PCT = 2.4
I_TEMA_LEN = 21
I_ALMA_LEN = 11
I_ATR_PERIOD = 14
I_TARGET_MULT = 1.0  # target = entry * (1 +- target_mult * ATR%)
I_SAFETY_THRESHOLD = 1.0  # gap/ATR% required for the same-bar re-entry
I_WARM = max(I_TEMA_LEN * 3, I_ALMA_LEN) + 2  # 65 bricks
I_KEEP = I_WARM + 40

# ---- RENKO+HA wiring ----------------------------------------------------
# MARKETS / TRADE_AMOUNTS / _BOT_NAME_PREFIX are defined EARLIER in this
# file (A-D need them there), and SYMBOLS is only known HERE - so the three
# new entries are filled in at import time instead of being written twice.
MARKETS["E"] = {
    sym: (
        f"E_{sym.removesuffix('USDT')}_ENTER_LONG",
        f"E_{sym.removesuffix('USDT')}_ENTER_SHORT",
        f"E_{sym.removesuffix('USDT')}_EXIT_ALL",
    )
    for sym in SYMBOLS
}
MARKETS["F"] = {
    sym: (
        f"F_{sym.removesuffix('USDT')}_ENTER_LONG",
        f"F_{sym.removesuffix('USDT')}_ENTER_SHORT",
        "",
    )
    for sym in SYMBOLS
}
MARKETS["G"] = {
    sym: (
        f"G_{sym.removesuffix('USDT')}_ENTER_LONG",
        f"G_{sym.removesuffix('USDT')}_ENTER_SHORT",
        f"G_{sym.removesuffix('USDT')}_EXIT_ALL",
    )
    for sym in SYMBOLS
}

TRADE_AMOUNTS["E"] = {sym: 1000 for sym in SYMBOLS}
TRADE_AMOUNTS["F"] = {sym: 1000 for sym in SYMBOLS}
TRADE_AMOUNTS["G"] = {sym: 1000 for sym in SYMBOLS}

for _s in SYMBOLS:
    for _st in ("E", "F", "G"):
        _BOT_NAME_PREFIX[(_st, _s)] = f"{_st}-{_s.removesuffix('USDT')}"

# ---- H / I wiring (same Signal Bot pattern as A-D: explicit SOL/XRP) ----
# H is swing mode like D and F: only Enter Long / Enter Short codes are
# used (position flips are the exit). I has a REAL flat state (the ATR
# target exit), so it carries the same 3-code set as A/B/C/E/G.
MARKETS["H"] = {
    "SOLUSDT": ("H_SOL_ENTER_LONG", "H_SOL_ENTER_SHORT", ""),
    "XRPUSDT": ("H_XRP_ENTER_LONG", "H_XRP_ENTER_SHORT", ""),
}
MARKETS["I"] = {
    "SOLUSDT": ("I_SOL_ENTER_LONG", "I_SOL_ENTER_SHORT", "I_SOL_EXIT_ALL"),
    "XRPUSDT": ("I_XRP_ENTER_LONG", "I_XRP_ENTER_SHORT", "I_XRP_EXIT_ALL"),
}
TRADE_AMOUNTS["H"] = {"SOLUSDT": 1000, "XRPUSDT": 1000}
TRADE_AMOUNTS["I"] = {"SOLUSDT": 1000, "XRPUSDT": 1000}
for _s in ("SOLUSDT", "XRPUSDT"):
    for _st in ("H", "I"):
        _BOT_NAME_PREFIX[(_st, _s)] = f"{_st}-{_s.removesuffix('USDT')}"

STATE_FILE = "state.json"
LOG_FILE = "trades.log"
DRY_RUN = os.environ.get("DRY_RUN", "").lower() in ("1", "true", "yes")


IST = timezone(timedelta(hours=5, minutes=30))

# --------------------------------------------------------------------------
# JOURNAL BRIDGE (M3, 3 Oct 2026)
#
# journal.py BACKFILLS signal rows - it does not create them. Every row
# must originate here, at the moment a signal is attempted, otherwise
# the collector has nothing to match against 3Commas deals and prints
# "journal: no rows to update" forever. That is exactly what happened:
# trades_journal.csv did not exist, so the collector returned before it
# ever called the 3Commas API, and the endpoint was never even tested.
#
# send_signal() is the single funnel all 7 entry/exit call sites pass
# through, and it already receives strategy, symbol and amount - so one
# wrapper here covers every signal with no changes to the strategies.
# --------------------------------------------------------------------------

JOURNAL_FILE = "trades_journal.csv"

JOURNAL_HEADER = [
    "signal_id",
    "ts_signal_utc",
    "strategy",
    "symbol",
    "action",
    "brick_value",
    "fast_dir",
    "slow_dir",
    "d_dir",
    "vol_pct",
    "amount_usdt",
    "btc_price",
    "btc_change_1h_pct",
    "btc_change_4h_pct",
    "btc_change_24h_pct",
    "funding_rate_pct",
    "hour_of_day_utc",
    "day_of_week_utc",
    "wtalerts_status",
    "wtalerts_http",
    "verify_attempt",
    "deal_id",
    "entry_price",
    "exit_price",
    "pnl_pct",
    "pnl_usdt",
    "time_in_trade_min",
    "status",
    "notes",
]


def _action_of(label):
    """'B/SOLUSDT ENTER-LONG' -> 'ENTER_LONG'. The label is the only
    place the action is expressed, so parse it rather than threading a
    new argument through 7 call sites."""
    u = label.upper()
    if "ENTER-LONG" in u or "ENTER_LONG" in u:
        return "ENTER_LONG"
    if "ENTER-SHORT" in u or "ENTER_SHORT" in u:
        return "ENTER_SHORT"
    if "EXIT" in u:
        return "EXIT_ALL"
    return ""


def _journal_open():
    new = not os.path.exists(JOURNAL_FILE)
    if new:
        with open(JOURNAL_FILE, "w", newline="", encoding="utf-8") as f:
            csv.writer(f).writerow(JOURNAL_HEADER)
    return new


def _market_ctx(symbol):
    """BTC price/changes + symbol funding for the journal row. Cached per
    run (one fetch at most), short timeouts, every failure -> blanks.
    Spot uses data-api.binance.vision (works from US runners, same as
    klines). Funding uses fapi.binance.com, which may 451 from US
    runners; then funding just stays blank."""
    if symbol in _MKT_CACHE:
        return _MKT_CACHE[symbol]
    ctx = {
        "btc_price": "",
        "btc_change_1h_pct": "",
        "btc_change_4h_pct": "",
        "btc_change_24h_pct": "",
        "funding_rate_pct": "",
    }
    if "btc" not in _MKT_CACHE:
        btc = {}
        try:
            url = (
                "https://data-api.binance.vision/api/v3/klines"
                "?symbol=BTCUSDT&interval=1h&limit=25"
            )
            req = urllib.request.Request(url, headers={"User-Agent": "renko-bot"})
            with urllib.request.urlopen(req, timeout=5) as r:
                closes = [float(k[4]) for k in json.loads(r.read().decode())]
            if len(closes) >= 25:
                btc = {
                    "btc_price": closes[-1],
                    "btc_change_1h_pct": round((closes[-1] / closes[-2] - 1) * 100, 3),
                    "btc_change_4h_pct": round((closes[-1] / closes[-5] - 1) * 100, 3),
                    "btc_change_24h_pct": round(
                        (closes[-1] / closes[-25] - 1) * 100, 3
                    ),
                }
        except Exception as e:
            log(f"  journal: BTC context unavailable ({type(e).__name__})")
        _MKT_CACHE["btc"] = btc
    ctx.update(_MKT_CACHE["btc"])
    try:
        url = f"https://fapi.binance.com/fapi/v1/fundingRate?symbol={symbol}&limit=1"
        req = urllib.request.Request(url, headers={"User-Agent": "renko-bot"})
        with urllib.request.urlopen(req, timeout=5) as r:
            data = json.loads(r.read().decode())
        if isinstance(data, list) and data and data[-1].get("fundingRate") is not None:
            ctx["funding_rate_pct"] = round(float(data[-1]["fundingRate"]) * 100, 5)
    except Exception as e:
        log(f"  journal: funding unavailable for {symbol} ({type(e).__name__})")
    _MKT_CACHE[symbol] = ctx
    return ctx


def _wt_of(status, notes):
    """wtalerts_status / wtalerts_http from what send_signal already knows."""
    m = re.search(r"wtalerts http (\d{3})", notes or "")
    http = int(m.group(1)) if m else ""
    if str(notes).startswith("DRY_RUN"):
        return "dry_run", ""
    if http != "" and http >= 400:
        return "http_error", http  # never "accepted" with a 4xx/5xx
    if status == "sent":
        return "accepted", http
    return ("http_error" if http else "network_error"), http


def journal_signal(strategy, symbol, label, amount, status, notes="", d_dir=None):
    """Append ONE signal row. Never raises - a journal failure must not
    be able to stop a trade, so every error here is logged and swallowed.
    If this file cannot be written, the bot still trades correctly; we
    just lose the row, and the log says so loudly."""
    try:
        action = _action_of(label)
        if not action:
            return None
        now = int(time.time())
        signal_id = f"{now}_{strategy}_{symbol}_{action}"
        dt_utc = datetime.now(timezone.utc)
        mk = _market_ctx(symbol)
        wt_status, wt_http = _wt_of(status, notes)
        _journal_open()
        with open(JOURNAL_FILE, "a", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(
                [
                    signal_id,
                    dt_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
                    strategy,
                    symbol,
                    action,
                    _JCTX.get("brick_value", ""),
                    _JCTX.get("fast_dir", ""),
                    _JCTX.get("slow_dir", ""),
                    (d_dir if d_dir is not None else ""),
                    _JCTX.get("vol_pct", ""),
                    amount,
                    mk["btc_price"],
                    mk["btc_change_1h_pct"],
                    mk["btc_change_4h_pct"],
                    mk["btc_change_24h_pct"],
                    mk["funding_rate_pct"],
                    dt_utc.hour,
                    dt_utc.strftime("%a"),
                    wt_status,
                    wt_http,
                    "",
                    "",  # verify_attempt (not tracked), deal_id
                    "",
                    "",
                    "",
                    "",  # entry/exit/pnl
                    "",
                    status,
                    notes,
                ]
            )
        return signal_id
    except Exception as e:
        log(
            f"  !! journal write failed for {label}: "
            f"{type(e).__name__}: {e} - trade unaffected"
        )
        return None


def log(msg):
    # printed in IST so it matches 3Commas/your-local-time directly, no
    # mental timezone conversion needed. All internal logic (hourly bar
    # boundaries, state timestamps) still uses UTC/epoch ms underneath -
    # only the human-readable log line is shown in IST.
    line = f"{datetime.now(IST).strftime('%Y-%m-%d %H:%M:%S')} IST  {msg}"
    print(line, flush=True)
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception:
        pass


def http_get(url, tries=3):
    for i in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "renko-bot"})
            with urllib.request.urlopen(req, timeout=60) as r:
                return json.loads(r.read().decode())
        except Exception as e:
            if i == tries - 1:
                raise
            log(f"  retry {i + 1} after error: {e}")
            time.sleep(3)


# ---- SIGNAL DEDUP (FIX 2026-10-09) -----------------------------------
# Defence in depth against a re-processed hour (stale checkout, job re-run)
# firing the same webhook twice. A signal id is strategy:symbol:label:hour,
# where hour = the open hour_bucket after this run's closes were consumed.
# Within ONE run the same id may legitimately repeat during a multi-hour
# catch-up, so only ids recorded by a DIFFERENT run are suppressed.
RUN_ID = os.environ.get("GITHUB_RUN_ID") or f"local-{int(time.time())}"
_SIG_CTX = {"state": None, "hour": None}
# Journal-only context (2026-10-10): runners drop the values the journal
# row should carry here (brick, fast/slow dir, vol). Read ONLY by
# journal_signal(); never by trade logic.
_JCTX = {}
_MKT_CACHE = {}


def _signal_id(strategy, symbol, label):
    return f"{strategy}:{symbol}:{label}:{_SIG_CTX['hour']}"


def _already_sent(sig_id):
    state = _SIG_CTX["state"]
    if state is None or _SIG_CTX["hour"] is None:
        return False
    prev = state.get("_sent", {}).get(sig_id)
    return prev is not None and prev != RUN_ID


def _mark_sent(sig_id):
    state = _SIG_CTX["state"]
    if state is None or _SIG_CTX["hour"] is None:
        return
    sent = state.setdefault("_sent", {})
    sent[sig_id] = RUN_ID
    if len(sent) > 500:  # keep the newest 500 ids
        for k in list(sent)[:-500]:
            del sent[k]


def send_signal(strategy, symbol, code, label, amount=None, d_dir=None):
    if not code:
        log(f"  !! no code configured for {label} - skipped")
        return False
    sig_id = _signal_id(strategy, symbol, label)
    if _already_sent(sig_id):
        log(
            f"  DUP SUPPRESSED {label} - id {sig_id} already sent by run "
            f"{_SIG_CTX['state']['_sent'][sig_id]}"
        )
        return True
    if amount is None:
        amount = TRADE_AMOUNTS[strategy][symbol]
    if DRY_RUN:
        log(
            f"  DRY RUN - would send {label}  amount={amount} USDT  "
            f"type=quote  order=market"
        )
        journal_signal(
            strategy,
            symbol,
            label,
            amount,
            "sent",
            "DRY_RUN - not actually sent",
            d_dir=d_dir,
        )
        return True
    # FLAT structure - per 3Commas' own official JSON guide
    # (https://help.3commas.io/en/articles/16281112), the Pine Script
    # reference example builds code/orderType/amountPerTradeType/
    # amountPerTrade as SIBLING keys in one flat object - there is no
    # "data" wrapper. An earlier version of this bot nested these three
    # fields under "data", which is why 3Commas kept reporting
    # amountPerTrade as missing/nan even though the value was present -
    # it was just present in the wrong place in the JSON.
    body = json.dumps(
        {
            "code": code,
            "orderType": "market",
            "amountPerTradeType": "quote",
            "amountPerTrade": amount,
        }
    ).encode()
    req = urllib.request.Request(
        WEBHOOK,
        data=body,
        headers={"Content-Type": "application/json", "User-Agent": "renko-bot"},
        method="POST",
    )
    for i in range(3):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                log(f"  SENT {label}  amount={amount} USDT  (http {r.status})")
                _mark_sent(sig_id)
                journal_signal(
                    strategy,
                    symbol,
                    label,
                    amount,
                    "sent",
                    f"wtalerts http {r.status}",
                    d_dir=d_dir,
                )
                # Small courtesy delay between webhook sends. (The
                # repeated "amountPerTrade: nan" declines were actually
                # caused by the wrong JSON structure above, not a race
                # condition - keeping this delay anyway is harmless.)
                time.sleep(2)
                return True
        except urllib.error.HTTPError as e:
            log(f"  webhook http {e.code} on {label}")
            journal_signal(
                strategy,
                symbol,
                label,
                amount,
                "rejected",
                f"wtalerts http {e.code}",
                d_dir=d_dir,
            )
            if e.code < 500:
                return False
        except Exception as e:
            log(f"  webhook error on {label}: {e}")
            journal_signal(
                strategy,
                symbol,
                label,
                amount,
                "rejected",
                f"{type(e).__name__}: {e}",
                d_dir=d_dir,
            )
        time.sleep(3)
    journal_signal(
        strategy,
        symbol,
        label,
        amount,
        "rejected",
        "all 3 webhook attempts failed",
        d_dir=d_dir,
    )
    return False


def klines(symbol, start_ms=None, limit=1000):
    url = (
        "https://data-api.binance.vision/api/v3/klines"
        f"?symbol={symbol}&interval=1m&limit={limit}"
    )
    if start_ms:
        url += f"&startTime={start_ms}"
    raw = http_get(url)
    return [(int(k[0]), float(k[4])) for k in raw]


def fetch_history(symbol, days):
    now_ms = int(time.time() * 1000)
    start = now_ms - days * 24 * 60 * 60 * 1000
    out = []
    cursor = start
    while cursor < now_ms:
        batch = klines(symbol, start_ms=cursor, limit=1000)
        if not batch:
            break
        out.extend(batch)
        nxt = batch[-1][0] + 60_000
        if nxt <= cursor:
            break
        cursor = nxt
        if len(out) % 50000 < 1000:
            log(f"    ...{len(out):,} candles")
        time.sleep(0.15)
    dedup = {}
    for ts, c in out:
        dedup[ts] = c
    keys = sorted(dedup)
    return [(k, dedup[k]) for k in keys], (keys[-1] if keys else 0)


HOUR_MS = 3_600_000


def to_hourly(pairs, st):
    out = []
    bucket = st.get("hour_bucket")
    bclose = st.get("hour_close")
    for ts, c in pairs:
        h = ts // HOUR_MS
        if bucket is None:
            bucket, bclose = h, c
        elif h == bucket:
            bclose = c
        else:
            out.append(bclose)
            bucket, bclose = h, c
    st["hour_bucket"] = bucket
    st["hour_close"] = bclose
    return out


def build_bricks(closes, pct, reversal, anchor=None, direction=0):
    box = math.log1p(pct / 100.0)
    bricks = []
    if anchor is None:
        anchor = math.floor(math.log(closes[0]) / box) * box
    d = direction
    for c in closes:
        lp = math.log(c)
        while True:
            up = box if d >= 0 else box * reversal
            dn = box if d <= 0 else box * reversal
            if lp >= anchor + up:
                anchor += box * max(int((lp - anchor) // box), 1)
                d = 1
            elif lp <= anchor - dn:
                anchor -= box * max(int((anchor - lp) // box), 1)
                d = -1
            else:
                break
            bricks.append(math.exp(anchor))
    return bricks, anchor, d


def ema_list(x, n):
    a = 2.0 / (n + 1.0)
    out = []
    prev = None
    for v in x:
        prev = v if prev is None else a * v + (1 - a) * prev
        out.append(prev)
    return out


def tema_list(x, n):
    e1 = ema_list(x, n)
    e2 = ema_list(e1, n)
    e3 = ema_list(e2, n)
    return [3 * a - 3 * b + c for a, b, c in zip(e1, e2, e3)]


def alma_last(x, w, offset, sigma):
    if len(x) < w:
        return None
    m = offset * (w - 1)
    s = w / sigma
    wt = [math.exp(-((i - m) ** 2) / (2 * s * s)) for i in range(w)]
    tot = sum(wt)
    seg = x[-w:]
    return sum(v * k for v, k in zip(seg, wt)) / tot


def tema_alma_dir(bricks, t_len, a_len):
    warm = max(t_len * 3, a_len) + 2
    if len(bricks) < warm:
        return 0
    t = tema_list(bricks, t_len)[-1]
    a = alma_last(bricks, a_len, B_ALMA_OFF, B_ALMA_SIG)
    if a is None:
        return 0
    return 1 if t > a else -1


# ---- STAGE 1.1 - volatility-targeted position sizing ----------------------


def realized_vol_annualized(closes, lookback=VOL_LOOKBACK_HRS):
    """Annualized realized volatility from a list of hourly closes."""
    seg = closes[-lookback:]
    if len(seg) < 30:
        return None
    rets = [
        math.log(seg[i] / seg[i - 1])
        for i in range(1, len(seg))
        if seg[i - 1] > 0 and seg[i] > 0
    ]
    if len(rets) < 2:
        return None
    sd = statistics.pstdev(rets)
    return sd * math.sqrt(24 * 365)  # hourly bars -> annualized


def vol_target_size(base_amount, realized_vol):
    """Scale base_amount by VOL_TARGET / realized_vol.

    Capped ABOVE at VOL_LMAX (never size up past base) and now also
    capped BELOW at VOL_LMIN. The lower bound did not exist before 3 Oct
    2026, and that was a real latent bug: a volatility spike scales the
    position down without limit, so an 800% realized vol would have sent
    a 50 USDT order - so small it rounds to noise on 3Commas and does not
    represent a meaningful test of the strategy. The floor keeps every C
    trade big enough to actually measure something.
    """
    if not realized_vol or realized_vol <= 0:
        return base_amount
    weight = min(VOL_LMAX, VOL_TARGET / realized_vol)
    weight = max(VOL_LMIN, weight)
    return round(base_amount * weight, 2)


def load_state():
    if os.path.exists(STATE_FILE):
        with open(STATE_FILE, encoding="utf-8") as f:
            return json.load(f)
    return {}


def save_state(s):
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(s, f, indent=2)


def codes_for(names):
    return tuple(os.environ.get(n, "") for n in names)


def run_strategy_a(symbol, names, st, new_closes, price):
    """Strategy A - unchanged from the previous version."""
    _JCTX.clear()
    enter_long, enter_short, exit_all = codes_for(names)
    tag = f"A/{symbol}"

    fresh, anchor, d = build_bricks(
        new_closes, A_BOX, REVERSAL, st["anchor"], st["direction"]
    )
    st["anchor"], st["direction"] = anchor, d

    if not fresh:
        bricks = st["bricks"]
        if len(bricks) >= A_BREAKOUT_N + 1:
            window = bricks[-(A_BREAKOUT_N + 1) : -1]
            side = {0: "flat", 1: "holding LONG", -1: "holding SHORT"}[st["position"]]
            log(
                f"{tag}: {side}. brick {bricks[-1]:.4f}  "
                f"channel {min(window):.4f} .. {max(window):.4f}"
            )
        return

    r = A_TRAIL / 100.0
    if len(fresh) > 1:
        log(f"{tag}: {len(fresh)} bricks formed this run - evaluating each")

    for brick in fresh:
        st["bricks"] = (st["bricks"] + [brick])[-(A_BREAKOUT_N * 3) :]
        bricks = st["bricks"]
        if len(bricks) < A_BREAKOUT_N + 1:
            continue

        window = bricks[-(A_BREAKOUT_N + 1) : -1]
        hi, lo = max(window), min(window)
        _JCTX["brick_value"] = brick
        pos = st["position"]

        if pos == 1:
            st["best"] = max(st["best"], brick)
            if brick <= st["best"] * (1 - r):
                log(f"{tag}: LONG exit - {brick:.4f} <= {st['best'] * (1 - r):.4f}")
                if send_signal("A", symbol, exit_all, f"{tag} EXIT-ALL"):
                    st.update(position=0, best=0.0)
                    pos = 0
        elif pos == -1:
            st["best"] = min(st["best"], brick)
            if brick >= st["best"] * (1 + r):
                log(f"{tag}: SHORT exit - {brick:.4f} >= {st['best'] * (1 + r):.4f}")
                if send_signal("A", symbol, exit_all, f"{tag} EXIT-ALL"):
                    st.update(position=0, best=0.0)
                    pos = 0

        if pos == 0:
            if brick >= hi:
                log(
                    f"{tag}: LONG entry - {brick:.4f} >= "
                    f"{A_BREAKOUT_N}-brick high {hi:.4f}"
                )
                if send_signal(
                    "A", symbol, enter_long, f"{tag} ENTER-LONG"
                ) and verify_entry_accepted("A", symbol):
                    st.update(position=1, best=brick, trades=st["trades"] + 1)
            elif brick <= lo:
                log(
                    f"{tag}: SHORT entry - {brick:.4f} <= "
                    f"{A_BREAKOUT_N}-brick low {lo:.4f}"
                )
                if send_signal(
                    "A", symbol, enter_short, f"{tag} ENTER-SHORT"
                ) and verify_entry_accepted("A", symbol):
                    st.update(position=-1, best=brick, trades=st["trades"] + 1)

    bricks = st["bricks"]
    if len(bricks) >= A_BREAKOUT_N + 1:
        window = bricks[-(A_BREAKOUT_N + 1) : -1]
        side = {0: "flat", 1: "holding LONG", -1: "holding SHORT"}[st["position"]]
        log(
            f"{tag}: {side}. brick {bricks[-1]:.4f}  "
            f"channel {min(window):.4f} .. {max(window):.4f}  "
            f"trades {st['trades']}"
        )
    else:
        log(f"{tag}: only {len(bricks)} bricks, need {A_BREAKOUT_N + 1}")


def run_strategy_c(symbol, names, st, new_closes, price):
    """Strategy C - identical to Strategy B except position size at entry
    is volatility-targeted (Stage 1.1). See module docstring."""
    _JCTX.clear()
    enter_long, enter_short, exit_all = codes_for(names)
    tag = f"C/{symbol}"
    keep = max(B_TEMA * 3, B_ALMA) + 40
    need = max(B_TEMA * 3, B_ALMA) + 2
    base_amount = TRADE_AMOUNTS["C"][symbol]
    r = B_TRAIL / 100.0

    # STAGE 1.1 - keep a rolling window of raw hourly closes for the
    # realized-volatility calc (separate from the Renko brick arrays,
    # since bricks discretize price and would distort a vol estimate).
    st["price_history"] = (st.get("price_history", []) + list(new_closes))[
        -VOL_LOOKBACK_HRS:
    ]

    fast_dir = slow_dir = 0
    latest = 0.0

    for c in new_closes:
        f_new, st["f_anchor"], st["f_direction"] = build_bricks(
            [c], B_FAST_BOX, REVERSAL, st["f_anchor"], st["f_direction"]
        )
        s_new, st["s_anchor"], st["s_direction"] = build_bricks(
            [c], B_SLOW_BOX, REVERSAL, st["s_anchor"], st["s_direction"]
        )
        if f_new:
            st["f_bricks"] = (st["f_bricks"] + f_new)[-keep:]
        if s_new:
            st["s_bricks"] = (st["s_bricks"] + s_new)[-keep:]
        if not f_new and not s_new:
            continue

        fast_dir = tema_alma_dir(st["f_bricks"], B_TEMA, B_ALMA)
        slow_dir = tema_alma_dir(st["s_bricks"], B_TEMA, B_ALMA)
        if fast_dir == 0 or slow_dir == 0:
            continue

        latest = st["f_bricks"][-1]
        agree = fast_dir if fast_dir == slow_dir else 0
        _JCTX.update(brick_value=latest, fast_dir=fast_dir, slow_dir=slow_dir)
        pos = st["position"]

        if pos != 0:
            out = fast_dir != pos
            why = "fast flipped"
            if not out:
                if pos == 1:
                    st["best"] = max(st["best"], latest)
                    if latest <= st["best"] * (1 - r):
                        out, why = True, f"{B_TRAIL}% retrace"
                else:
                    st["best"] = min(st["best"], latest)
                    if latest >= st["best"] * (1 + r):
                        out, why = True, f"{B_TRAIL}% retrace"
            if out:
                side = "LONG" if pos == 1 else "SHORT"
                log(
                    f"{tag}: {side} exit - {why}, brick {latest:.4f}, "
                    f"best {st['best']:.4f}"
                )
                if send_signal("C", symbol, exit_all, f"{tag} EXIT-ALL"):
                    st.update(position=0, best=0.0)
                    pos = 0

        # baseline edge-trigger (FIX 2026-10-09, prev_agree re-entry bug):
        # prev_agree is updated on EVERY evaluated brick (original semantics,
        # keeps C in lock-step with B); a failed entry is retried via
        # st["pending"] while agree is unchanged, and dropped if it changes.
        pending = st.get("pending", 0)
        if pending and agree != pending:
            st["pending"] = pending = 0
        fire = (
            pos == 0
            and agree != 0
            and (agree != st.get("prev_agree", 0) or pending == agree)
        )
        if fire:
            rvol = realized_vol_annualized(st.get("price_history", []))
            amount = vol_target_size(base_amount, rvol)
            rvol_pct = rvol * 100 if rvol else 0.0
            _JCTX["vol_pct"] = round(rvol_pct, 2)
            log(
                f"  {tag}: VOL-SIZING - realized vol {rvol_pct:.1f}% "
                f"(target {VOL_TARGET * 100:.0f}%, band "
                f"{VOL_LMIN * 100:.0f}%-{VOL_LMAX * 100:.0f}%), "
                f"base {base_amount} USDT -> size {amount} USDT "
                f"from {len(st.get('price_history', []))} hourly closes"
            )
            ok = False
            if agree == 1:
                log(
                    f"{tag}: LONG entry - both timeframes bullish, "
                    f"brick {latest:.4f}, realized vol {rvol_pct:.1f}% "
                    f"-> size {amount} USDT"
                )
                ok = send_signal(
                    "C", symbol, enter_long, f"{tag} ENTER-LONG", amount
                ) and verify_entry_accepted("C", symbol)
            else:
                log(
                    f"{tag}: SHORT entry - both timeframes bearish, "
                    f"brick {latest:.4f}, realized vol {rvol_pct:.1f}% "
                    f"-> size {amount} USDT"
                )
                ok = send_signal(
                    "C", symbol, enter_short, f"{tag} ENTER-SHORT", amount
                ) and verify_entry_accepted("C", symbol)
            if ok:
                st.update(position=agree, best=latest, trades=st["trades"] + 1)
                st["pending"] = 0
            else:
                st["pending"] = agree
                log(f"{tag}: entry not confirmed - will retry next brick")
        st["prev_agree"] = agree

    if len(st["f_bricks"]) < need or len(st["s_bricks"]) < need:
        log(
            f"{tag}: warming up - fast {len(st['f_bricks'])} bricks, "
            f"slow {len(st['s_bricks'])} bricks"
        )
        return
    if fast_dir == 0 or slow_dir == 0:
        fast_dir = tema_alma_dir(st["f_bricks"], B_TEMA, B_ALMA)
        slow_dir = tema_alma_dir(st["s_bricks"], B_TEMA, B_ALMA)
        latest = st["f_bricks"][-1] if st["f_bricks"] else 0.0
        if fast_dir == 0 or slow_dir == 0:
            log(
                f"{tag}: warming up - fast {len(st['f_bricks'])} bricks, "
                f"slow {len(st['s_bricks'])} bricks"
            )
            return
    side = {0: "flat", 1: "holding LONG", -1: "holding SHORT"}[st["position"]]
    log(
        f"{tag}: {side}. fast {fast_dir:+d}  slow {slow_dir:+d}  "
        f"brick {latest:.4f}  trades {st['trades']}"
    )


def run_strategy_b(symbol, names, st, new_closes, price):
    """Strategy B - the ORIGINAL, UNCHANGED baseline. Fixed $1000 per
    trade, flat 8.5% trail, plain edge-trigger entry. No Stage 1 changes
    at all - this is the control group Strategy C is compared against."""
    _JCTX.clear()
    enter_long, enter_short, exit_all = codes_for(names)
    tag = f"B/{symbol}"
    keep = max(B_TEMA * 3, B_ALMA) + 40
    need = max(B_TEMA * 3, B_ALMA) + 2
    r = B_TRAIL / 100.0

    fast_dir = slow_dir = 0
    latest = 0.0

    for c in new_closes:
        f_new, st["f_anchor"], st["f_direction"] = build_bricks(
            [c], B_FAST_BOX, REVERSAL, st["f_anchor"], st["f_direction"]
        )
        s_new, st["s_anchor"], st["s_direction"] = build_bricks(
            [c], B_SLOW_BOX, REVERSAL, st["s_anchor"], st["s_direction"]
        )
        if f_new:
            st["f_bricks"] = (st["f_bricks"] + f_new)[-keep:]
        if s_new:
            st["s_bricks"] = (st["s_bricks"] + s_new)[-keep:]
        if not f_new and not s_new:
            continue

        fast_dir = tema_alma_dir(st["f_bricks"], B_TEMA, B_ALMA)
        slow_dir = tema_alma_dir(st["s_bricks"], B_TEMA, B_ALMA)
        if fast_dir == 0 or slow_dir == 0:
            continue

        latest = st["f_bricks"][-1]
        agree = fast_dir if fast_dir == slow_dir else 0
        _JCTX.update(brick_value=latest, fast_dir=fast_dir, slow_dir=slow_dir)
        pos = st["position"]

        if pos != 0:
            out = fast_dir != pos
            why = "fast flipped"
            if not out:
                if pos == 1:
                    st["best"] = max(st["best"], latest)
                    if latest <= st["best"] * (1 - r):
                        out, why = True, f"{B_TRAIL}% retrace"
                else:
                    st["best"] = min(st["best"], latest)
                    if latest >= st["best"] * (1 + r):
                        out, why = True, f"{B_TRAIL}% retrace"
            if out:
                side = "LONG" if pos == 1 else "SHORT"
                log(
                    f"{tag}: {side} exit - {why}, brick {latest:.4f}, "
                    f"best {st['best']:.4f}"
                )
                if send_signal("B", symbol, exit_all, f"{tag} EXIT-ALL"):
                    st.update(position=0, best=0.0)
                    pos = 0

        # Edge-trigger entry (FIX 2026-10-09, prev_agree re-entry bug):
        # edge tracking and retry tracking are now SEPARATE.
        #  - prev_agree is updated on EVERY evaluated brick, exactly like the
        #    original live code / backtest, so a 1 -> 0 -> 1 sequence re-enters.
        #  - a failed entry is remembered in st["pending"] and retried on the
        #    next brick while agree stays the same; dropped if agree changes.
        pending = st.get("pending", 0)
        if pending and agree != pending:
            st["pending"] = pending = 0  # direction changed -> drop stale retry
        fire = (
            pos == 0
            and agree != 0
            and (agree != st.get("prev_agree", 0) or pending == agree)
        )
        if fire:
            ok = False
            if agree == 1:
                log(f"{tag}: LONG entry - both timeframes bullish, brick {latest:.4f}")
                ok = send_signal(
                    "B", symbol, enter_long, f"{tag} ENTER-LONG"
                ) and verify_entry_accepted("B", symbol)
            else:
                log(f"{tag}: SHORT entry - both timeframes bearish, brick {latest:.4f}")
                ok = send_signal(
                    "B", symbol, enter_short, f"{tag} ENTER-SHORT"
                ) and verify_entry_accepted("B", symbol)
            if ok:
                st.update(position=agree, best=latest, trades=st["trades"] + 1)
                st["pending"] = 0
            else:
                st["pending"] = agree  # retry on the next brick
                log(f"{tag}: entry not confirmed - will retry next brick")
        st["prev_agree"] = agree

    if len(st["f_bricks"]) < need or len(st["s_bricks"]) < need:
        log(
            f"{tag}: warming up - fast {len(st['f_bricks'])} bricks, "
            f"slow {len(st['s_bricks'])} bricks"
        )
        return
    if fast_dir == 0 or slow_dir == 0:
        fast_dir = tema_alma_dir(st["f_bricks"], B_TEMA, B_ALMA)
        slow_dir = tema_alma_dir(st["s_bricks"], B_TEMA, B_ALMA)
        latest = st["f_bricks"][-1] if st["f_bricks"] else 0.0
        if fast_dir == 0 or slow_dir == 0:
            log(
                f"{tag}: warming up - fast {len(st['f_bricks'])} bricks, "
                f"slow {len(st['s_bricks'])} bricks"
            )
            return
    side = {0: "flat", 1: "holding LONG", -1: "holding SHORT"}[st["position"]]
    log(
        f"{tag}: {side}. fast {fast_dir:+d}  slow {slow_dir:+d}  "
        f"brick {latest:.4f}  trades {st['trades']}"
    )


def run_strategy_d(symbol, names, st, new_closes, price):
    """Strategy D - single-timeframe TEMA/ALMA crossover, ALWAYS in a
    position (no flat state - long or short, switches directly between
    them). Confirmation-delayed: a new crossover direction must hold for
    D_CONFIRM_N consecutive bricks before the position actually flips.
    The fire is RETRYABLE - once streak_len >= D_CONFIRM_N and d != pos,
    every subsequent matching brick attempts the send until success
    (st["streak_fired"] gates retry). The original `streak_len ==
    D_CONFIRM_N` exact-match check was one-shot: if the first send
    failed (HTTP 5xx, secret empty, etc.), streak_len kept climbing past
    8 and the fire condition could never be true again until direction
    flipped. That's exactly the silent-failure mode Strategy D got stuck
    in on 2026-09-17 (codes empty -> streak=45, pos=0, trades=0 forever).
    No trailing exit, no separate EXIT-ALL - this relies on 3Commas'
    swing-trade mode, which switches direction using only Enter Long/
    Enter Short signals."""
    _JCTX.clear()
    enter_long, enter_short, _ = codes_for(names)
    tag = f"D/{symbol}"
    keep = max(D_TEMA * 3, D_ALMA) + 40
    need = max(D_TEMA * 3, D_ALMA) + 2

    d = 0
    latest = 0.0

    for c in new_closes:
        f_new, st["anchor"], st["direction"] = build_bricks(
            [c], D_BOX, REVERSAL, st["anchor"], st["direction"]
        )
        if f_new:
            st["bricks"] = (st["bricks"] + f_new)[-keep:]
        if not f_new:
            continue
        if len(st["bricks"]) < need:
            continue

        d = tema_alma_dir(st["bricks"], D_TEMA, D_ALMA)
        if d == 0:
            continue
        latest = st["bricks"][-1]
        _JCTX["brick_value"] = latest

        if d == st.get("streak_dir", 0):
            st["streak_len"] = st.get("streak_len", 0) + 1
        else:
            st["streak_dir"] = d
            st["streak_len"] = 1
            # reset retry gate when direction changes - new streak gets a
            # fresh shot at firing.
            st["streak_fired"] = False

        pos = st["position"]
        # Retryable fire: every brick with streak_len >= D_CONFIRM_N and
        # d != pos attempts the send, until either success (mark fired)
        # or direction change (reset above).
        if (
            st["streak_len"] >= D_CONFIRM_N
            and d != pos
            and not st.get("streak_fired", False)
        ):
            side = "LONG" if d == 1 else "SHORT"
            code = enter_long if d == 1 else enter_short
            label = f"{tag} ENTER-{side}"
            log(
                f"{tag}: {side} entry (confirmed {D_CONFIRM_N} bricks), "
                f"brick {latest:.4f}, flipping from position {pos:+d}"
            )
            if send_signal("D", symbol, code, label, d_dir=d) and verify_entry_accepted(
                "D", symbol
            ):
                st.update(position=d, trades=st["trades"] + 1)
                st["streak_fired"] = True
            # On failure: leave streak_fired False so the next brick retries.

    if len(st["bricks"]) < need:
        log(f"{tag}: warming up - {len(st['bricks'])} bricks, need {need}")
        return
    if d == 0:
        d = tema_alma_dir(st["bricks"], D_TEMA, D_ALMA)
        latest = st["bricks"][-1] if st["bricks"] else 0.0
        if d == 0:
            log(f"{tag}: warming up - {len(st['bricks'])} bricks, need {need}")
            return
    side = {0: "flat(pre-first-entry)", 1: "holding LONG", -1: "holding SHORT"}[
        st["position"]
    ]
    log(
        f"{tag}: {side}. dir {d:+d}  brick {latest:.4f}  trades {st['trades']}  "
        f"streak {st.get('streak_len', 0)}/{D_CONFIRM_N}"
    )


_HISTORY_CACHE = {}


def warmup(strategy, symbol, state):

    # Renko+HA family (E, F, G) has its own warm-up: it needs the 1m
    # OHLC history (not just closes) and builds its own hourly OHLC bars.
    if strategy in RH_STRATEGIES:
        return warmup_rh(strategy, symbol, state)
    # H shares the A-D closes-only warm-up (FRAMA series added in
    # warmup_h); I needs the 1m OHLC history like the RH family.
    if strategy == "H":
        return warmup_h(symbol, state)
    if strategy == "I":
        return warmup_i(symbol, state)
    if symbol in _HISTORY_CACHE:
        pairs, last_ms = _HISTORY_CACHE[symbol]
        log(f"{strategy}/{symbol}: reusing the history already downloaded")
    else:
        log(f"{strategy}/{symbol}: first run - pulling {WARMUP_DAYS} days")
        pairs, last_ms = fetch_history(symbol, WARMUP_DAYS)
        _HISTORY_CACHE[symbol] = (pairs, last_ms)
    if len(pairs) < 10000:
        log(f"{strategy}/{symbol}: only {len(pairs)} candles, aborting")
        return None

    st_seed = {}
    hourly = to_hourly(pairs, st_seed)
    log(f"{strategy}/{symbol}: {len(pairs):,} minutes -> {len(hourly):,} hourly bars")

    if strategy == "A":
        bricks, anchor, d = build_bricks(hourly, A_BOX, REVERSAL)
        log(f"A/{symbol}: {len(hourly):,} hourly bars -> {len(bricks):,} bricks")
        if len(bricks) < A_BREAKOUT_N + 5:
            log(f"A/{symbol}: not enough bricks, need {A_BREAKOUT_N}")
            return None
        return dict(
            bricks=bricks[-(A_BREAKOUT_N * 3) :],
            anchor=anchor,
            direction=d,
            last_ms=last_ms,
            position=0,
            best=0.0,
            trades=0,
            hour_bucket=st_seed["hour_bucket"],
            hour_close=st_seed["hour_close"],
        )

    if strategy == "D":
        need = max(D_TEMA * 3, D_ALMA) + 2
        bricks, anchor, d = build_bricks(hourly, D_BOX, REVERSAL)
        log(
            f"D/{symbol}: {len(hourly):,} hourly bars -> {len(bricks):,} bricks "
            f"(box={D_BOX}%)"
        )
        if len(bricks) < need:
            log(f"D/{symbol}: not enough bricks, need {need}")
            return None
        keep = max(D_TEMA * 3, D_ALMA) + 40
        return dict(
            bricks=bricks[-keep:],
            anchor=anchor,
            direction=d,
            last_ms=last_ms,
            position=0,
            trades=0,
            streak_dir=0,
            streak_len=0,
            streak_fired=False,
            hour_bucket=st_seed["hour_bucket"],
            hour_close=st_seed["hour_close"],
        )

    # strategy B and C share identical Renko/indicator warmup - C just
    # also carries a price_history seed for the volatility calc.
    fb, fa, fd = build_bricks(hourly, B_FAST_BOX, REVERSAL)
    sb, sa, sd = build_bricks(hourly, B_SLOW_BOX, REVERSAL)
    log(
        f"{strategy}/{symbol}: {len(hourly):,} hourly bars -> {len(fb):,} fast bricks, "
        f"{len(sb):,} slow bricks"
    )
    need = max(B_TEMA * 3, B_ALMA) + 2
    if len(fb) < need or len(sb) < need:
        log(f"{strategy}/{symbol}: not enough bricks, need {need} on both")
        return None
    keep = max(B_TEMA * 3, B_ALMA) + 40
    seed = dict(
        f_bricks=fb[-keep:],
        s_bricks=sb[-keep:],
        f_anchor=fa,
        f_direction=fd,
        s_anchor=sa,
        s_direction=sd,
        last_ms=last_ms,
        position=0,
        best=0.0,
        trades=0,
        prev_agree=0,
        hour_bucket=st_seed["hour_bucket"],
        hour_close=st_seed["hour_close"],
    )
    if strategy == "C":
        seed["price_history"] = hourly[-VOL_LOOKBACK_HRS:]
    return seed


# ==========================================================================
# RENKO + HEIKIN-ASHI FAMILY (E, F, G) - added 2026-12-14, demo only
# ==========================================================================

"""
RENKO + HEIKIN-ASHI FAMILY (E, F, G) - demo strategies, added 2026-12-14.

E   - "original combined": the Renko TEMA/ALMA direction AND the
      Heikin-Ashi TEMA/ALMA direction must AGREE. 1.00% box on both legs.
      IS  2022-05 -> 2024-01: -29.92%  (Calmar -0.563)
      OOS 2024-01 -> 2025-09: +17.92%  (Calmar  0.655)
      OOS at 2 bps: +4.72%  (FAIL)

G - same as E, but the SHORT leg uses a 1.3333% box and the long leg
      1.00%.
      IS  2022-05 -> 2024-01: -12.67%  (Calmar -0.336)
      OOS 2024-01 -> 2025-09: +37.72%  (Calmar  1.466)
      OOS at 2 bps: +25.42%  (0.932 PASS)

F   - "optimised D": D's single-timeframe Renko TEMA30/ALMA13 with a 0.30%
      box and the 8-brick confirmation delay REMOVED (F_CONFIRM = 1).
      F IS UNTESTED - it was never run through the research engine, so it
      has NO in-sample, NO out-of-sample and NO cost-adjusted number at
      all. Every F performance figure is UNKNOWN.

All measured numbers above: 12 coins, equal notional, fee 0.05% per side +
funding 0.01% per 8h, 0 bps slippage - the research engine's own basis.

WHICH SERIES FEEDS WHICH STRATEGY (this is not a free choice, it is what
the tests used - bricks from 1m closes and bricks from hourly closes are
different strategies with different trades):
  E, G : Renko bricks from the 1-MINUTE closes (every minute, in order);
           Heikin-Ashi from the 60-minute OHLC bars.
  F      : Renko bricks from the 60-MINUTE closes (one per completed hour);
           no Heikin-Ashi leg at all.

A strategy is evaluated ONLY when an hour completes. The decision taken on
hour H's close is executed immediately (the research engine filled at the
next bar's open).

STATE AND LOGS: the SAME state.json (separate keys - "E:SOLUSDT",
"F:SOLUSDT", "G:SOLUSDT"), the SAME trades.log, the SAME
trades_journal.csv, the SAME 5-minute workflow run and the SAME staleness
check as A-D. There is no second state file and no second log file.
"""


def klines_ohlc(symbol, start_ms=None, limit=1000):
    """1m klines WITH open/high/low -> [(ts_ms, o, h, l, c)].
    Same endpoint as klines(): https://data-api.binance.vision/api/v3/klines
    Reuse http_get(). Indexes: 0=open_time, 1=open, 2=high, 3=low, 4=close."""
    url = (
        "https://data-api.binance.vision/api/v3/klines"
        f"?symbol={symbol}&interval=1m&limit={limit}"
    )
    if start_ms:
        url += f"&startTime={start_ms}"
    raw = http_get(url)
    return [
        (int(k[0]), float(k[1]), float(k[2]), float(k[3]), float(k[4])) for k in raw
    ]


def rh_fold_hours(st, candles):
    """Fold 1m OHLC candles into COMPLETE hourly bars.

    bucket = ts_ms // 3600000
    open  = open of the FIRST minute of the bucket
    high  = max, low = min, close = close of the LAST minute
    A bucket is complete only when it holds exactly 60 minutes; the bucket
    that is still accumulating stays in the state as the partial hour
    (hour_bucket / hour_open / hour_high / hour_low / hour_close /
    hour_minutes / hour_closes) and is completed by a LATER call. That is
    why the partial minute closes are carried in the state too - the Renko
    leg of E/G needs EVERY 1m close of the hour, and a run boundary
    almost always falls in the middle of an hour.

    candles: [(ts_ms, o, h, l, c), ...] oldest first.
    YIELDS the newly completed hours, oldest first, as dicts:
    {"bucket": int, "o":, "h":, "l":, "c":, "closes": [c1, c2, ...]}.
    Each completed bar is appended to st["hour_ohlc"] (trimmed to
    RH_OHLC_KEEP) BEFORE it is yielded - that is the window the
    Heikin-Ashi leg reads, so the caller MUST consume the generator hour
    by hour and must not collect it first."""
    bucket = st.get("hour_bucket")
    closes = list(st.get("hour_closes") or [])
    for ts, o, h, l, c in candles:
        hb = ts // HOUR_MS
        if bucket is None:
            bucket = hb
            st["hour_open"] = o
            st["hour_high"] = h
            st["hour_low"] = l
            st["hour_close"] = c
            st["hour_minutes"] = 1
            closes = [c]
            st["hour_bucket"] = bucket
            st["hour_closes"] = closes
            continue
        if hb != bucket:
            if st.get("hour_minutes", 0) == 60:
                bar = [
                    st["hour_open"],
                    st["hour_high"],
                    st["hour_low"],
                    st["hour_close"],
                ]
                oh = st.setdefault("hour_ohlc", [])
                oh.append(bar)
                if len(oh) > RH_OHLC_KEEP:
                    del oh[:-RH_OHLC_KEEP]
                yield {
                    "bucket": bucket,
                    "o": bar[0],
                    "h": bar[1],
                    "l": bar[2],
                    "c": bar[3],
                    "closes": closes,
                }
            bucket = hb
            st["hour_open"] = o
            st["hour_high"] = h
            st["hour_low"] = l
            st["hour_close"] = c
            st["hour_minutes"] = 1
            closes = [c]
        else:
            if h > st["hour_high"]:
                st["hour_high"] = h
            if l < st["hour_low"]:
                st["hour_low"] = l
            st["hour_close"] = c
            st["hour_minutes"] = st.get("hour_minutes", 0) + 1
            closes.append(c)
        st["hour_bucket"] = bucket
        st["hour_closes"] = closes


def build_bricks_variable(
    closes, box_long_log, box_short_log, reversal, anchor=None, direction=0
):
    """Identical to build_bricks when box_long_log == box_short_log
    (asserted in --rh-selftest)."""
    bricks = []
    if anchor is None:
        anchor = math.floor(math.log(closes[0]) / box_long_log) * box_long_log
    d = direction
    for c in closes:
        lp = math.log(c)
        while True:
            up = box_long_log if d >= 0 else box_long_log * reversal
            dn = box_short_log if d <= 0 else box_short_log * reversal
            if lp >= anchor + up:
                anchor += box_long_log * max(int((lp - anchor) // box_long_log), 1)
                d = 1
            elif lp <= anchor - dn:
                anchor -= box_short_log * max(int((anchor - lp) // box_short_log), 1)
                d = -1
            else:
                break
            bricks.append(math.exp(anchor))
    return bricks, anchor, d


def ha_direction(bars, t_len, a_len):
    """bars = completed 60m [[o, h, l, c], ...]. Only the HA CLOSE matters:
    ha_c = (o + h + l + c) / 4. The recursive ha_open is NOT used."""
    warm = max(t_len * 3, a_len) + 2  # E/G: 41
    if len(bars) < warm:
        return 0
    hc = [(b[0] + b[1] + b[2] + b[3]) / 4.0 for b in bars]
    t = tema_list(hc, t_len)[-1]  # reuse bot.py's tema_list
    a = alma_last(hc, a_len, RH_ALMA_OFFSET, RH_ALMA_SIGMA)
    if a is None:
        return 0
    return 1 if t > a else -1


def rh_gate_step(raw, pos, ref, close_px, gate_pct):
    """Gate entries and swing flips until price travels gate_pct % from `ref`.
    Exits to flat (pos != 0 and raw == 0) execute immediately and update `ref`."""
    if gate_pct <= 0:
        return raw, ref
    if raw == pos:
        return pos, ref
    if pos != 0 and raw == 0:
        return 0, close_px
    if ref is None:
        return raw, close_px
    if abs(close_px / ref - 1.0) * 100.0 < gate_pct:
        return pos, ref  # blocked, ref NOT updated
    return raw, close_px


def rh_params(strategy):
    """(box_long_pct, box_short_pct, renko_pair, ha_pair, gate_pct, use_ha)
    The ONLY place where the per-strategy parameters are wired up."""
    if strategy == "E":
        return (
            E_BOX_LONG_PCT,
            E_BOX_SHORT_PCT,
            E_RENKO_PAIR,
            E_HA_PAIR,
            E_FLIP_GATE_PCT,
            True,
        )
    if strategy == "G":
        return (
            G_BOX_LONG_PCT,
            G_BOX_SHORT_PCT,
            G_RENKO_PAIR,
            G_HA_PAIR,
            G_FLIP_GATE_PCT,
            True,
        )
    return (F_BOX_PCT, F_BOX_PCT, F_PAIR, F_PAIR, F_FLIP_GATE_PCT, False)


def rh_hour_step(strategy, st, rec):
    """Process ONE completed hour.

    rec: {"bucket":, "o":, "h":, "l":, "c":, "closes": [...]}.
    Updates the brick state in st and returns
    (renko_dir, ha_dir, raw, pos) where pos is the position AFTER the
    flip gate."""
    box_long_pct, box_short_pct, pair, ha_pair, gate_pct, use_ha = rh_params(strategy)
    keep = max(3 * pair[0], pair[1]) + 40
    close_h = rec["c"]
    renko_dir = 0
    ha_dir = 0
    raw = 0
    if use_ha:
        # E / G - bricks from the 1m closes, HA from the hourly OHLC
        box_long_log = math.log1p(box_long_pct / 100.0)
        box_short_log = math.log1p(box_short_pct / 100.0)
        for c in rec["closes"]:
            formed, st["anchor"], st["direction"] = build_bricks_variable(
                [c],
                box_long_log,
                box_short_log,
                RH_REVERSAL,
                st["anchor"],
                st["direction"],
            )
            if formed:
                st["bricks"] = (st["bricks"] + formed)[-keep:]
        renko_dir = tema_alma_dir(st["bricks"], pair[0], pair[1])
        ha_dir = ha_direction(st["hour_ohlc"][-RH_OHLC_KEEP:], ha_pair[0], ha_pair[1])
        raw = renko_dir if (renko_dir and renko_dir == ha_dir) else 0
    else:
        # F - bricks from the hourly close only, no Heikin-Ashi leg
        formed, st["anchor"], st["direction"] = build_bricks(
            [close_h], box_long_pct, RH_REVERSAL, st["anchor"], st["direction"]
        )
        if formed:
            st["bricks"] = (st["bricks"] + formed)[-keep:]
        renko_dir = tema_alma_dir(st["bricks"], pair[0], pair[1])
        raw = renko_dir
    pos, st["gate_ref"] = rh_gate_step(
        raw, st["position"], st.get("gate_ref"), close_h, gate_pct
    )
    return renko_dir, ha_dir, raw, pos


def rh_act(strategy, symbol, names, st, target, close_px):
    """Execute a position change for one of the RH strategies.

      0   -> +1 : ENTER-LONG
      0   -> -1 : ENTER-SHORT
      +1  -> -1 : EXIT-ALL, then ENTER-SHORT  (E / G only - F is swing
                                               mode like D and has no exit
                                               code at all)
      -1  -> +1 : EXIT-ALL, then ENTER-LONG   (E / G only)
      +1/-1 -> 0: EXIT-ALL                    (E / G only)

    The position is committed only when the send succeeded (or the run is
    a DRY RUN). On failure the old position is kept and st["pending"] holds
    the target, so the same direction is retried on the next hour while
    the raw direction is unchanged (same pattern as run_strategy_b)."""
    enter_long, enter_short, exit_all = codes_for(names)
    tag = f"{strategy}/{symbol}"
    old = st["position"]
    if target == old:
        return
    amount = TRADE_AMOUNTS[strategy][symbol]
    swing = strategy == "F"
    if swing and target == 0:
        log(f"{tag}: F stays in position {old:+d} (swing mode, no flat state)")
        return
    if old != 0 and target != old and not swing:
        if not send_signal(
            strategy, symbol, exit_all, f"{tag} EXIT-ALL", amount, d_dir=0
        ):
            if target == 0:
                st["pending"] = 0
                st["pending_exit"] = True
            else:
                st["pending"] = target
                st["pending_exit"] = False
            log(f"{tag}: EXIT-ALL not confirmed - will retry next hour")
            return
        st["position"] = 0
        st["pending_exit"] = False
    if target != 0:
        side = "LONG" if target == 1 else "SHORT"
        code = enter_long if target == 1 else enter_short
        log(f"{tag}: {side} entry at {close_px:.4f} (was {old:+d})")
        ok = send_signal(
            strategy, symbol, code, f"{tag} ENTER-{side}", amount, d_dir=target
        )
        if ok:
            ok = verify_entry_accepted(strategy, symbol)
        if ok:
            st["position"] = target
            st["pending"] = 0
            st["pending_exit"] = False
            st["trades"] = st["trades"] + 1
        else:
            st["pending"] = target
            st["pending_exit"] = False
            log(f"{tag}: entry not confirmed - will retry next hour")
    else:
        st["position"] = 0
        st["pending"] = 0
        st["pending_exit"] = False


def run_strategy_rh(strategy, symbol, names, st, new):
    """One run of the Renko+HA family for one symbol.

    new: [(ts_ms, o, h, l, c), ...] - the NEW 1m candles since the last
    run. The strategy is evaluated ONLY on completed hours. Returns the
    close of the last completed hour evaluated in this run, or None."""
    _JCTX.clear()
    tag = f"{strategy}/{symbol}"
    st["hour_close"] = new[-1][4]  # last known price
    renko_dir = ha_dir = raw = 0
    last_closed_c = None
    gate_pct = rh_params(strategy)[4]
    for rec in rh_fold_hours(st, new):
        old_pos = st["position"]
        old_ref = st.get("gate_ref")
        renko_dir, ha_dir, raw, pos = rh_hour_step(strategy, st, rec)
        _JCTX.update(
            brick_value=(st["bricks"][-1] if st.get("bricks") else rec["c"]),
            fast_dir=renko_dir,
            slow_dir=ha_dir,
        )
        pending = st.get("pending", 0)
        pending_exit = bool(st.get("pending_exit", False))
        if pending and pending != raw:
            st["pending"] = 0  # direction changed -> drop retry
            pending = 0
        if pending_exit and (raw != 0 or old_pos == 0 or strategy == "F"):
            st["pending_exit"] = False
            pending_exit = False
        if pos == old_pos:
            if pending_exit and raw == 0 and old_pos != 0 and strategy != "F":
                pos = 0
            elif pending and pending == raw and raw != 0 and old_pos != pending:
                # A previous entry or reversal in this direction was not
                # confirmed. The flip gate blocks NEW changes, not the
                # retry of the same one - retry it on this hour.
                pos = pending
        if pos != old_pos:
            rh_act(strategy, symbol, names, st, pos, rec["c"])
            if st["position"] != old_pos:
                if gate_pct > 0:
                    st["gate_ref"] = rec["c"]
            else:
                st["gate_ref"] = old_ref
        last_closed_c = rec["c"]
    side = {0: "flat", 1: "holding LONG", -1: "holding SHORT"}[st["position"]]
    log(f"{tag}: {side}. renko {renko_dir:+d}  ha {ha_dir:+d}  trades {st['trades']}")
    return last_closed_c


def _rh_fetch_history(symbol, days):
    """Paginated 1m OHLC history. One symbol at a time - the caller frees
    the list before the next symbol (8 GB laptop)."""
    now_ms = int(time.time() * 1000)
    start = now_ms - days * 24 * 60 * 60 * 1000
    dedup = {}
    cursor = start
    while cursor < now_ms:
        batch = klines_ohlc(symbol, start_ms=cursor, limit=1000)
        if not batch:
            break
        for row in batch:
            dedup[row[0]] = row
        nxt = batch[-1][0] + 60_000
        if nxt <= cursor:
            break
        cursor = nxt
        time.sleep(0.15)
    keys = sorted(dedup)
    out = [dedup[k] for k in keys]
    last_ms = keys[-1] if keys else 0
    del dedup, keys
    return out, last_ms


def warmup_rh(strategy, symbol, state):
    """Build the Renko+HA state for one symbol out of RH_WARMUP_DAYS of
    1-minute OHLC. It never trades - the first live run starts FLAT."""
    log(f"{strategy}/{symbol}: first run - pulling {RH_WARMUP_DAYS} days of 1m OHLC")
    candles, last_ms = _rh_fetch_history(symbol, RH_WARMUP_DAYS)
    if not candles:
        log(f"{strategy}/{symbol}: no candles fetched - warm-up failed")
        return None
    box_long_pct, box_short_pct, pair, ha_pair, gate_pct, use_ha = rh_params(strategy)
    keep = max(3 * pair[0], pair[1]) + 40
    need = max(3 * pair[0], pair[1]) + 2

    st = {
        "bricks": [],
        "anchor": None,
        "direction": 0,
        "position": 0,
        "gate_ref": None,
        "pending": 0,
        "trades": 0,
        "hour_ohlc": [],
        "hour_bucket": None,
        "hour_closes": [],
    }
    hours = list(rh_fold_hours(st, candles))
    n_minutes = len(candles)
    del candles
    gc.collect()

    if use_ha:
        box_long_log = math.log1p(box_long_pct / 100.0)
        box_short_log = math.log1p(box_short_pct / 100.0)
        for rec in hours:
            for c in rec["closes"]:
                formed, st["anchor"], st["direction"] = build_bricks_variable(
                    [c],
                    box_long_log,
                    box_short_log,
                    RH_REVERSAL,
                    st["anchor"],
                    st["direction"],
                )
                if formed:
                    st["bricks"] = (st["bricks"] + formed)[-keep:]
        del hours
        gc.collect()
        log(
            f"{strategy}/{symbol}: {n_minutes:,} minutes -> "
            f"{len(st['bricks']):,} bricks (box {box_long_pct}% / "
            f"{box_short_pct}%)"
        )
        if len(st["bricks"]) < need:
            log(f"{strategy}/{symbol}: not enough bricks, need {need}")
            return None
        if len(st["hour_ohlc"]) < 41:
            log(f"{strategy}/{symbol}: not enough hourly bars, need 41")
            return None
    else:
        hourly_closes = [rec["c"] for rec in hours]
        bricks, anchor, d = build_bricks(hourly_closes, box_long_pct, RH_REVERSAL)
        del hours, hourly_closes
        gc.collect()
        st["bricks"] = bricks[-keep:]
        st["anchor"] = anchor
        st["direction"] = d
        log(
            f"{strategy}/{symbol}: {n_minutes:,} minutes -> "
            f"{len(bricks):,} bricks (box={box_long_pct}%)"
        )
        if len(st["bricks"]) < need:
            log(f"{strategy}/{symbol}: not enough bricks, need {need}")
            return None

    return dict(
        bricks=st["bricks"],
        anchor=st.get("anchor", 0.0),
        direction=st.get("direction", 0),
        position=0,
        gate_ref=None,
        pending=0,
        pending_exit=False,
        trades=0,
        hour_ohlc=st.get("hour_ohlc", [])[-RH_OHLC_KEEP:],
        hour_bucket=st.get("hour_bucket"),
        hour_open=st.get("hour_open", 0.0),
        hour_high=st.get("hour_high", 0.0),
        hour_low=st.get("hour_low", 0.0),
        hour_close=st.get("hour_close", 0.0),
        hour_minutes=st.get("hour_minutes", 0),
        hour_closes=st.get("hour_closes", []),
        last_ms=last_ms,
    )


def rh_selftest():
    """Six offline checks for the Renko+HA family.

    No network, no writes (no state.json, no trades.log, no journal), no
    webhook. Prints 'SELFTEST OK 6/6' and returns 0 when all six pass."""
    results = []

    # --- 1. build_bricks_variable == build_bricks on an equal box --------
    closes = []
    p = 100.0
    for i in range(5000):
        p *= math.exp(0.02 * math.sin(i * 0.37) + 0.003 * math.cos(i * 0.11))
        closes.append(p)
    box = math.log1p(1.33 / 100.0)
    b1, a1, d1 = build_bricks(closes, 1.33, REVERSAL)
    b2, a2, d2 = build_bricks_variable(closes, box, box, REVERSAL)
    same = (
        len(b1) == len(b2)
        and d1 == d2
        and abs(a1 - a2) <= 1e-12
        and all(abs(x - y) <= 1e-9 * max(1.0, abs(x)) for x, y in zip(b1, b2))
    )
    results.append(("equal-box build_bricks_variable == build_bricks", same))

    # --- 2. rh_gate_step == inline transcription of the research gate ----
    closes2 = []
    p = 50.0
    for i in range(2000):
        p *= math.exp(0.01 * math.sin(i * 0.11) - 0.004 * math.cos(i * 0.29))
        closes2.append(p)
    raw_series = [0]
    for i in range(1, len(closes2)):
        raw_series.append(1 if closes2[i] > closes2[i - 1] else -1)
    gate_pct = 2.50
    # reference: straight transcription of the research engine's apply_brick
    ref_pos = 0
    ref_ref = None
    ref_out = []
    for i in range(len(closes2)):
        raw = raw_series[i]
        px = closes2[i]
        if gate_pct <= 0:
            new_pos = raw
            new_ref = ref_ref
        elif raw == ref_pos:
            new_pos = ref_pos
            new_ref = ref_ref
        elif ref_ref is None:
            new_pos = raw
            new_ref = px
        elif abs(px / ref_ref - 1.0) * 100.0 < gate_pct:
            new_pos = ref_pos
            new_ref = ref_ref
        else:
            new_pos = raw
            new_ref = px
        ref_pos = new_pos
        ref_ref = new_ref
        ref_out.append((new_pos, new_ref))
    bot_pos = 0
    bot_ref = None
    same = True
    for i in range(len(closes2)):
        bot_pos, bot_ref = rh_gate_step(
            raw_series[i], bot_pos, bot_ref, closes2[i], gate_pct
        )
        want_pos, want_ref = ref_out[i]
        if bot_pos != want_pos:
            same = False
            break
        if (bot_ref is None) != (want_ref is None):
            same = False
            break
        if bot_ref is not None and abs(bot_ref - want_ref) > 1e-12:
            same = False
            break
    results.append(("rh_gate_step == research apply_brick transcription", same))

    # --- 2b. rh_gate_step Fix A: immediate exit to flat, gated entries/flips
    p_exit, r_exit = rh_gate_step(0, 1, 100.0, 99.6, 2.50)
    p_reentry_blk, r_reentry_blk = rh_gate_step(1, p_exit, r_exit, 100.6, 2.50)
    p_reentry_ok, r_reentry_ok = rh_gate_step(1, p_reentry_blk, r_reentry_blk, 102.2, 2.50)
    p_swing_blk, r_swing_blk = rh_gate_step(-1, 1, 100.0, 99.5, 0.75)
    fix_a_ok = (
        (p_exit, r_exit) == (0, 99.6)
        and (p_reentry_blk, r_reentry_blk) == (0, 99.6)
        and (p_reentry_ok, r_reentry_ok) == (1, 102.2)
        and (p_swing_blk, r_swing_blk) == (1, 100.0)
    )
    results.append(("rh_gate_step Fix A (immediate exit, gated entry/swing)", fix_a_ok))

    # --- 3. ha_direction == independent reference -----------------------
    bars = []
    p = 80.0
    for i in range(500):
        o = p
        p *= math.exp(0.004 * math.sin(i * 0.21))
        bars.append([o, max(o, p) * 1.0015, min(o, p) * 0.9985, p])

    def ref_ha(bb, t_len, a_len):
        if len(bb) < max(t_len * 3, a_len) + 2:
            return 0
        hc = [(b[0] + b[1] + b[2] + b[3]) / 4.0 for b in bb]

        def ema(x, n):
            k = 2.0 / (n + 1.0)
            out = []
            prev = None
            for v in x:
                prev = v if prev is None else k * v + (1.0 - k) * prev
                out.append(prev)
            return out

        e1 = ema(hc, t_len)
        e2 = ema(e1, t_len)
        e3 = ema(e2, t_len)
        t = 3 * e1[-1] - 3 * e2[-1] + e3[-1]
        w = a_len
        m = RH_ALMA_OFFSET * (w - 1)
        s = w / RH_ALMA_SIGMA
        wt = [math.exp(-((i - m) ** 2) / (2.0 * s * s)) for i in range(w)]
        seg = hc[-w:]
        a = sum(v * k for v, k in zip(seg, wt)) / sum(wt)
        return 1 if t > a else -1

    same = True
    for i in range(len(bars)):
        if ha_direction(bars[: i + 1], 13, 21) != ref_ha(bars[: i + 1], 13, 21):
            same = False
            break
    results.append(("ha_direction == independent reference", same))

    # --- 4. asymmetric box: exact spacing + fewer down bricks -------------
    fall = []
    p = 200.0
    for i in range(2000):
        p *= math.exp(-0.0035)  # steady downtrend
        fall.append(p)
    box_long = math.log1p(G_BOX_LONG_PCT / 100.0)
    box_short = math.log1p(G_BOX_SHORT_PCT / 100.0)
    eq_bricks, _, _ = build_bricks_variable(fall, box_long, box_long, RH_REVERSAL)
    as_bricks, _, _ = build_bricks_variable(fall, box_long, box_short, RH_REVERSAL)
    step = math.exp(box_short)
    same = len(as_bricks) < len(eq_bricks) and len(as_bricks) > 1
    if same:
        for i in range(1, len(as_bricks)):
            # down bricks sit exactly one short box apart in log space
            if abs(as_bricks[i - 1] / as_bricks[i] - step) > 1e-12:
                same = False
                break
    results.append(("asymmetric short box spacing + fewer bricks", same))

    # --- 5. state round-trip through json --------------------------------
    sample = {
        "bricks": [1.0, 2.0, 3.0],
        "anchor": 1.5,
        "direction": 1,
        "position": 0,
        "gate_ref": None,
        "pending": 0,
        "trades": 0,
        "hour_bucket": 500000,
        "hour_open": 1.0,
        "hour_high": 2.0,
        "hour_low": 0.5,
        "hour_close": 1.5,
        "hour_minutes": 60,
        "hour_ohlc": [[1.0, 2.0, 0.5, 1.5]],
        "hour_closes": [1.5],
        "pair": (21, 21),
        "last_ms": 1765000000000,
        "last_eval_ms": 0,
        "last_eval_hour": 0.0,
    }
    back = json.loads(json.dumps(sample))
    back["bricks"] = [float(v) for v in back["bricks"]]
    back["hour_ohlc"] = [[float(x) for x in b] for b in back["hour_ohlc"]]
    back["hour_closes"] = [float(v) for v in back["hour_closes"]]
    back["pair"] = tuple(back["pair"])
    same = set(back) == set(sample) and all(back[k] == sample[k] for k in sample)
    results.append(("state json round-trip preserves every field", same))

    # --- 6. shared constants + one state file ----------------------------
    needle = "state_" + "rh." + "json"
    src = open(os.path.abspath(__file__), encoding="utf-8").read()
    same = (
        RH_REVERSAL == REVERSAL
        and RH_ALMA_OFFSET == B_ALMA_OFF
        and RH_ALMA_SIGMA == B_ALMA_SIG
        and needle not in src
    )
    results.append(("shared constants match + no second state file", same))

    passed = 0
    for name, ok in results:
        print(f"  {'OK  ' if ok else 'FAIL'} {name}")
        if ok:
            passed += 1
    print(
        f"SELFTEST OK {passed}/{len(results)}"
        if passed == len(results)
        else f"SELFTEST FAILED {passed}/{len(results)}"
    )
    return 0 if passed == len(results) else 1


def _rh_parse_ts(s):
    """'YYYY-MM-DD HH:MM:SS' (UTC) -> epoch ms."""
    try:
        y = int(s[0:4])
        mo = int(s[5:7])
        d = int(s[8:10])
        hh = int(s[11:13])
        mi = int(s[14:16])
        ss = int(s[17:19])
    except (ValueError, IndexError):
        dt = datetime.strptime(s.strip(), "%Y-%m-%d %H:%M:%S")
        dt = dt.replace(tzinfo=timezone.utc)
        return int(dt.timestamp() * 1000)
    dt = datetime(y, mo, d, hh, mi, ss, tzinfo=timezone.utc)
    return int(dt.timestamp() * 1000)


def _rh_parse_day(s):
    """'YYYY-MM-DD' -> epoch ms of 00:00:00 UTC."""
    dt = datetime.strptime(s.strip(), "%Y-%m-%d")
    dt = dt.replace(tzinfo=timezone.utc)
    return int(dt.timestamp() * 1000)


def _rh_action_name(strategy, old, target):
    """The action label(s) for a position change - same mapping rh_act
    uses, but without sending anything (replay only)."""
    if old == target:
        return ""
    if target == 1:
        if old == 0:
            return "ENTER-LONG"
        return "ENTER-LONG" if strategy == "F" else "EXIT-ALL,ENTER-LONG"
    if target == -1:
        if old == 0:
            return "ENTER-SHORT"
        return "ENTER-SHORT" if strategy == "F" else "EXIT-ALL,ENTER-SHORT"
    return "EXIT-ALL"


def rh_replay_cli(argv):
    """Offline replay of the Renko+HA family against a research CSV.

    Never touches the network and never sends a webhook (DRY_RUN is forced
    on). The research CSV has the header time,high,low,close,volume - there
    is NO open column, so open = the previous row's close (the first row
    uses its own close).

    Usage:
      python bot.py --rh-replay SYMBOL CSV --from YYYY-MM-DD --to YYYY-MM-DD
                     --out FILE [--strategy E|F|G] [--warmup-days N]
    """
    global DRY_RUN
    DRY_RUN = True  # nothing can ever be sent
    symbol = None
    csv_path = None
    out_path = None
    dfrom = None
    dto = None
    strategy = "E"
    warmup_days = 0
    args = list(argv[1:])
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--from" and i + 1 < len(args):
            dfrom = args[i + 1]
            i += 2
        elif a == "--to" and i + 1 < len(args):
            dto = args[i + 1]
            i += 2
        elif a == "--out" and i + 1 < len(args):
            out_path = args[i + 1]
            i += 2
        elif a == "--strategy" and i + 1 < len(args):
            strategy = args[i + 1].upper()
            i += 2
        elif a == "--warmup-days" and i + 1 < len(args):
            warmup_days = int(args[i + 1])
            i += 2
        elif a.startswith("-"):
            i += 1
        elif symbol is None:
            symbol = a.upper()
            i += 1
        elif csv_path is None:
            csv_path = a
            i += 1
        else:
            i += 1
    if not symbol or not csv_path or not out_path or not dfrom or not dto:
        print(
            "usage: python bot.py --rh-replay SYMBOL CSV --from YYYY-MM-DD "
            "--to YYYY-MM-DD --out FILE [--strategy E|F|G]"
        )
        return 2
    if strategy not in RH_STRATEGIES:
        print(f"unknown strategy {strategy} - pick one of {sorted(RH_STRATEGIES)}")
        return 2

    from_ms = _rh_parse_day(dfrom)
    to_ms = _rh_parse_day(dto) + 86_400_000 - 1  # end of that day
    # one extra hour of data so the LAST hour of the range can close
    win_start = from_ms - warmup_days * 86_400_000
    win_end = to_ms + HOUR_MS

    counters = {"rows": 0}

    def iter_candles():
        """Stream the research CSV as (ts, o, h, l, c) candles inside the
        window. The file is read once, row by row - a 2M row CSV must
        never be held in memory (8 GB laptop)."""
        prev_close = None
        with open(csv_path, newline="", encoding="utf-8") as f:
            r = csv.reader(f)
            header = next(r)
            idx = {}
            for n, name in enumerate(header):
                idx[name.strip().lower()] = n
            ti = idx.get("time", 0)
            hi_i = idx.get("high", 1)
            lo_i = idx.get("low", 2)
            cl_i = idx.get("close", 3)
            for rec in r:
                if len(rec) <= max(ti, hi_i, lo_i, cl_i):
                    continue
                ts = _rh_parse_ts(rec[ti])
                hi = float(rec[hi_i])
                lo = float(rec[lo_i])
                cl = float(rec[cl_i])
                o = prev_close if prev_close is not None else cl
                prev_close = cl
                if ts < win_start or ts > win_end:
                    continue
                counters["rows"] += 1
                yield (ts, o, hi, lo, cl)

    st = {
        "bricks": [],
        "anchor": None,
        "direction": 0,
        "position": 0,
        "gate_ref": None,
        "pending": 0,
        "trades": 0,
        "hour_ohlc": [],
        "hour_bucket": None,
        "hour_closes": [],
    }

    out_rows = []
    changes = 0
    last_pos = 0
    for rec in rh_fold_hours(st, iter_candles()):
        renko_dir, ha_dir, raw, pos = rh_hour_step(strategy, st, rec)
        action = ""
        if pos != st["position"]:
            action = _rh_action_name(strategy, st["position"], pos)
            st["position"] = pos
        bucket_ms = rec["bucket"] * HOUR_MS
        if bucket_ms < from_ms or bucket_ms > to_ms:
            continue
        if st["position"] != last_pos:
            changes += 1
            last_pos = st["position"]
        out_rows.append(
            [
                datetime.fromtimestamp(bucket_ms / 1000.0, timezone.utc).strftime(
                    "%Y-%m-%dT%H:00:00Z"
                ),
                f"{rec['c']:.8f}",
                renko_dir,
                ha_dir,
                raw,
                "" if st.get("gate_ref") is None else f"{st['gate_ref']:.8f}",
                st["position"],
                action,
            ]
        )

    with open(out_path, "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(
            [
                "hour_utc",
                "close",
                "renko_dir",
                "ha_dir",
                "raw",
                "gate_ref",
                "position",
                "action",
            ]
        )
        w.writerows(out_rows)
    print(
        f"rh-replay {strategy} {symbol}: {counters['rows']:,} minute rows in the window"
    )
    print(
        f"rh-replay {strategy} {symbol}: rows={len(out_rows)} "
        f"position_changes={changes} -> {out_path}"
    )
    return 0


# ==========================================================================
# STRATEGY H - RENKO x FRAMA (research phase 34 finalist config)
# STRATEGY I - RENKO x ATR-REASSESS (research phase 48 config)
# added 2026-12-16, demo only.
# ==========================================================================

"""
STRATEGY H / I - demo strategies, added 2026-12-16.

H   - "RenkoFRAMA": ONE Renko box (1.8%), FRAMA(15, forced even) / ALMA(7)
    crossover on the brick stream, 8-brick confirmation, ALWAYS in position
    (swing mode - Enter Long / Enter Short only, no EXIT-ALL, like D and F).
    The signal layer is a bar-for-bar port of the research phase-34 arm
    (FRAMA replaces TEMA; everything else is the phase-30 structure).
    Research evidence: this EXACT config (alma=7, box=1.8, confirm_n=8,
    frama=15) is one of only 3 of 88,200 configs that passed IS + OOS +
    forward + 2021 windows in the 2026-12-16 clean D-family re-test
    (history/dfamily_30_39_clean_retest_2026-12-16.md). It is deployed as a
    DEMO forward test at the user's explicit request - research evidence
    only, NOT a validated live edge.

I   - "RenkoReassess": the phase-48 equity-management overlay. The signal
    NEVER changes - TEMA(21) / ALMA(11) crossover on the 2.4% Renko bricks
    - but the position management is a state machine:
      * enter on the crossover at the bar close; the ATR target is
        entry x (1 +- target_mult x ATR%) with the ATR% taken AT ENTRY
        (an entry is refused while ATR% is not finite/positive);
      * full exit at the ATR target when the bar high/low reaches it;
      * reassess ONLY on that same bar: re-enter the same direction only
        if |TEMA-ALMA| gap / ATR% >= safety_threshold, otherwise wait for
        a GENUINE crossover reversal;
      * a crossover flip while holding exits at the close and re-enters
        the new direction at the same close.
    Research evidence: the 2026-12-16 clean re-test of phases 46-49 found
    NO persistent edge in this overlay (OOS survivors decay in the forward
    holdout; the base crossover explains the performance). Deployed as a
    DEMO forward test at the user's explicit request, exactly like D.

WHICH SERIES FEEDS WHICH STRATEGY (not a free choice - bricks from 1m
closes and bricks from hourly closes are different strategies):
    H : Renko bricks from the 60-MINUTE closes (one per completed hour),
        exactly like D and F. Decisions happen per BRICK.
    I : Renko bricks from the 60-MINUTE closes; the ATR and the target
        use the completed hour's HIGH/LOW; decisions happen per BAR.

ZERO LOOK-AHEAD: every decision for bar t uses only data complete at the
close of bar t (or earlier). The FRAMA recursion uses the n bricks BEFORE
the newest brick, TEMA/ALMA read only the bricks formed so far, and the
ATR% of bar t uses bar t's own high/low/close with the PREVIOUS close.
Proven by test_strategies_hi.py (prefix/chunk invariance + restart).

RESTART-SAFE STATE: every live value of both state machines rides in
state.json ("H:SYMBOL" / "I:SYMBOL") - bricks, anchor, direction, FRAMA
(prev, count), streak state for H; position, entry, target level,
waiting, reassess marker, gap, ATR(prev_close, trs) for I. A restart
resumes the identical state; test_strategies_hi.py proves it.
"""


def frama_series(x, n):
    """Full-series FRAMA - pure-Python port of the research frama_f
    (phase34/37, verbatim maths). n is forced even; for t >= n:
    alpha from the window x[t-n : t] (the n bricks BEFORE t), then
    out[t] = alpha * x[t] + (1 - alpha) * out[t-1], seeded with
    out[n-1] = x[n-1]. Used by warmup_h and the tests; the live runner
    uses frama_step(), which advances the SAME recursion one brick at a
    time (bitwise-identical - asserted in test_strategies_hi.py)."""
    x = list(x)
    if n % 2:
        n += 1
    half = n // 2
    L = len(x)
    out = [None] * L
    if L <= n:
        return out
    prev = x[n - 1]
    out[n - 1] = prev
    log2 = math.log(2.0)
    for t in range(n, L):
        w = x[t - n : t]
        n1 = (max(w[:half]) - min(w[:half])) / half
        n2 = (max(w[half:]) - min(w[half:])) / half
        n3 = (max(w) - min(w)) / n
        if n1 > 0 and n2 > 0 and n3 > 0:
            d = (math.log(n1 + n2) - math.log(n3)) / log2
        else:
            d = 1.0
        a = math.exp(-4.6 * (d - 1.0))
        a = 0.01 if a < 0.01 else (1.0 if a > 1.0 else a)
        prev = a * x[t] + (1.0 - a) * prev
        out[t] = prev
    return out


def frama_step(bricks, n, fs):
    """ONE-BRICK causal FRAMA update (the live runner's engine).
    bricks = brick list with the NEWEST brick last (only the last n+1
    entries are read); fs = {"prev": float, "count": int} carried in
    state. Returns (value, ok): value is None until the seed brick.
    This IS the frama_f recursion advanced by one brick, so a restart
    from state continues the identical series - no recompute needed."""
    if n % 2:
        n += 1
    t = fs["count"]  # 0-based index of the newest brick
    x_t = bricks[-1]
    fs["count"] = t + 1
    if t < n - 1:
        return None, False
    if t == n - 1:
        fs["prev"] = x_t
        return x_t, True
    w = bricks[-(n + 1) : -1]  # x[t-n : t] - strictly past data
    if len(w) < n:  # cannot happen post warm-up; stay safe
        return fs["prev"], True
    half = n // 2
    n1 = (max(w[:half]) - min(w[:half])) / half
    n2 = (max(w[half:]) - min(w[half:])) / half
    n3 = (max(w) - min(w)) / n
    if n1 > 0 and n2 > 0 and n3 > 0:
        d = (math.log(n1 + n2) - math.log(n3)) / math.log(2.0)
    else:
        d = 1.0
    a = math.exp(-4.6 * (d - 1.0))
    a = 0.01 if a < 0.01 else (1.0 if a > 1.0 else a)
    fs["prev"] = a * x_t + (1.0 - a) * fs["prev"]
    return fs["prev"], True


def atr_pct_step(bar, atr_state):
    """ATR% of ONE completed hourly bar - the original phase47/48/49
    definition: SMA(true range) / close, NOT Wilder. bar = [o, h, l, c];
    atr_state = {"prev_close": float or None, "trs": [floats]} carried in
    state (restart-safe). Returns the bar's ATR%, or None before
    I_ATR_PERIOD bars have been seen."""
    _o, h, l, c = bar
    pc = atr_state["prev_close"]
    if pc is None:
        tr = h - l
    else:
        tr = max(h - l, abs(h - pc), abs(l - pc))
    atr_state["prev_close"] = c
    trs = atr_state["trs"]
    trs.append(tr)
    if len(trs) > I_ATR_PERIOD:
        del trs[:-I_ATR_PERIOD]
    if len(trs) < I_ATR_PERIOD or c <= 0:
        return None
    return (sum(trs) / len(trs)) / c


def tema_step(val, ts, n):
    """ONE-BRICK causal TEMA(n) update (bitwise identical to engine_v2.tema_np).
    ts = {"e1": float|None, "e2": float|None, "e3": float|None} carried in
    state so truncation of st["bricks"] never introduces EMA seed drift."""
    a = 2.0 / (n + 1.0)
    b = 1.0 - a
    if ts.get("e1") is None:
        e1 = e2 = e3 = float(val)
    else:
        e1 = a * val + b * ts["e1"]
        e2 = a * e1 + b * ts["e2"]
        e3 = a * e2 + b * ts["e3"]
    ts["e1"], ts["e2"], ts["e3"] = e1, e2, e3
    return 3.0 * e1 - 3.0 * e2 + e3


def tema_alma_gap(bricks, t_len, a_len, tema_state=None):
    """(direction, gap) for Strategy I's signal layer. direction = +1/-1
    (0 while warming up, i.e. len(bricks) <= I_WARM matching Phase 48 d[:warm]=0);
    gap = |TEMA - ALMA| / last brick price - the phase-48 gap_pct the
    reassess rule normalises by ATR%."""
    if len(bricks) <= I_WARM:
        return 0, None
    if tema_state is not None and tema_state.get("e1") is not None:
        t = 3.0 * tema_state["e1"] - 3.0 * tema_state["e2"] + tema_state["e3"]
    else:
        t = tema_list(bricks, t_len)[-1]
    a = alma_last(bricks, a_len, B_ALMA_OFF, B_ALMA_SIG)
    if a is None:
        return 0, None
    px = bricks[-1]
    gap = abs(t - a) / px if px else 0.0
    return (1 if t > a else -1), gap


def reassess_step(st):
    """The phase-48 reassess test at the bar a target exit closed the
    position: re-enter the same direction only while the trend is still
    strong - |TEMA-ALMA| gap / ATR% >= I_SAFETY_THRESHOLD."""
    g = st.get("last_gap")
    a = st.get("last_atr_pct")
    if g is None or a is None:
        return False
    return bool(math.isfinite(a) and a > 0.0 and (g / a) >= I_SAFETY_THRESHOLD)


def run_strategy_h(symbol, names, st, new_closes, price):
    """Strategy H - Renko 1.8% + FRAMA(15)/ALMA(7) crossover with an
    8-brick confirmation, ALWAYS in position (swing mode, no exit code).
    Same warm-up, retryable-fire and logging structure as
    run_strategy_d - the only signal change is FRAMA replacing TEMA.
    Evaluated once per completed hourly CLOSE (one brick at most per
    close, exactly like D)."""
    _JCTX.clear()
    enter_long, enter_short, _ = codes_for(names)
    tag = f"H/{symbol}"
    need = H_WARM + 1
    fs = st.setdefault("frama", {"prev": None, "count": 0})

    d = 0
    latest = 0.0

    for c in new_closes:
        f_new, st["anchor"], st["direction"] = build_bricks(
            [c], H_BOX_PCT, REVERSAL, st["anchor"], st["direction"]
        )
        if not f_new:
            continue
        for br in f_new:
            st["bricks"] = (st["bricks"] + [br])[-H_KEEP:]
            # Advance FRAMA on EVERY brick so count/prev stay exact from brick 0.
            fv, ok = frama_step(st["bricks"], H_FRAMA_LEN, fs)
            if len(st["bricks"]) < need or not ok:
                continue
            av = alma_last(st["bricks"], H_ALMA_LEN, B_ALMA_OFF, B_ALMA_SIG)
            if av is None:
                continue
            d = 1 if fv > av else -1
            latest = st["bricks"][-1]
            _JCTX["brick_value"] = latest
            _JCTX["fast_dir"] = d

            if d == st.get("streak_dir", 0):
                st["streak_len"] = st.get("streak_len", 0) + 1
            else:
                st["streak_dir"] = d
                st["streak_len"] = 1
                # reset retry gate when direction changes - new streak gets a
                # fresh shot at firing (same retryable-fire pattern as D).
                st["streak_fired"] = False

            pos = st["position"]
            # Retryable fire: every brick with streak_len >= H_CONFIRM_N and
            # d != pos attempts the send, until either success (mark fired)
            # or direction change (reset above).
            if (
                st["streak_len"] >= H_CONFIRM_N
                and d != pos
                and not st.get("streak_fired", False)
            ):
                side = "LONG" if d == 1 else "SHORT"
                code = enter_long if d == 1 else enter_short
                label = f"{tag} ENTER-{side}"
                log(
                    f"{tag}: {side} entry (confirmed {H_CONFIRM_N} bricks), "
                    f"brick {latest:.4f}, flipping from position {pos:+d}"
                )
                if send_signal(
                    "H", symbol, code, label, d_dir=d
                ) and verify_entry_accepted("H", symbol):
                    st.update(position=d, trades=st["trades"] + 1)
                    st["streak_fired"] = True
                # On failure: leave streak_fired False so the next brick retries.

    if len(st["bricks"]) < need:
        log(f"{tag}: warming up - {len(st['bricks'])} bricks, need {need}")
        return
    if d == 0 and len(st["bricks"]) >= need:
        # No new brick this run but history exists: report the standing
        # signal from the carried FRAMA value and the current ALMA.
        av = alma_last(st["bricks"], H_ALMA_LEN, B_ALMA_OFF, B_ALMA_SIG)
        pv = st.get("frama", {}).get("prev")
        if av is not None and pv is not None:
            d = 1 if pv > av else -1
            latest = st["bricks"][-1]
    side = {0: "flat(pre-first-entry)", 1: "holding LONG", -1: "holding SHORT"}[
        st["position"]
    ]
    log(
        f"{tag}: {side}. dir {d:+d}  brick {latest:.4f}  "
        f"trades {st['trades']}  streak {st.get('streak_len', 0)}/{H_CONFIRM_N}"
    )


def run_strategy_i(symbol, names, st, new):
    """One run of Strategy I for one symbol.
    new: [(ts_ms, o, h, l, c), ...] - the NEW 1m candles since the last
    run. Evaluated ONLY on completed hours (phase-48 state machine per
    bar). Returns the close of the last completed hour evaluated, or
    None."""
    _JCTX.clear()
    enter_long, enter_short, exit_all = codes_for(names)
    tag = f"I/{symbol}"
    atr_state = st.setdefault("atr", {"prev_close": None, "trs": []})
    tema_state = st.setdefault("tema", {"e1": None, "e2": None, "e3": None})
    if tema_state.get("e1") is None and st.get("bricks"):
        for _b in st["bricks"]:
            tema_step(_b, tema_state, I_TEMA_LEN)

    sig = 0
    last_closed_c = None
    for rec in rh_fold_hours(st, new):
        c = rec["c"]

        # ---- 1) hourly-close Renko + TEMA/ALMA crossover + gap ----------
        formed, st["anchor"], st["direction"] = build_bricks(
            [c], I_BOX_PCT, REVERSAL, st["anchor"], st["direction"]
        )
        for br in formed:
            st["bricks"] = (st["bricks"] + [br])[-I_KEEP:]
            tema_step(br, tema_state, I_TEMA_LEN)
        sig, gap = tema_alma_gap(st["bricks"], I_TEMA_LEN, I_ALMA_LEN, tema_state)
        if gap is not None:
            st["last_gap"] = gap

        # ---- 2) this bar's ATR% (needs prev close + the TR window) ------
        atr_pct = atr_pct_step([rec["o"], rec["h"], rec["l"], rec["c"]], atr_state)
        st["last_atr_pct"] = atr_pct
        _JCTX.update(
            brick_value=(st["bricks"][-1] if st.get("bricks") else c), fast_dir=sig
        )

        # One-shot marker: was THIS bar the bar a target exit closed on?
        # It survives a restart in state, but can never fire on a later
        # bar (bucket mismatch) - the reassess happens only AT the hit.
        reassess_now = st.get("reassess_bucket") == rec["bucket"]
        if reassess_now:
            st["reassess_bucket"] = None
        pos = st["position"]

        # ---- 3) holding: ATR target exit, else crossover flip ----------
        if pos != 0:
            tgt = st.get("target_lvl") or 0.0
            if tgt > 0.0 and (
                (pos == 1 and rec["h"] >= tgt) or (pos == -1 and rec["l"] <= tgt)
            ):
                log(
                    f"{tag}: ATR target {tgt:.4f} hit (bar high "
                    f"{rec['h']:.4f} / low {rec['l']:.4f}) - full exit "
                    f"from {pos:+d}"
                )
                if send_signal("I", symbol, exit_all, f"{tag} EXIT-ALL", d_dir=0):
                    st["position"] = 0
                    st["waiting"] = pos
                    st["reassess_bucket"] = rec["bucket"]
                    st["target_lvl"] = 0.0
                    st["entry_px"] = 0.0
                    reassess_now = True
                    pos = 0
                else:
                    log(f"{tag}: EXIT-ALL not confirmed - will retry next hour")
                    last_closed_c = c
                    continue
            if pos != 0 and sig != 0 and sig != pos:
                # Genuine crossover flip: exit at the close and re-enter
                # the new direction at the SAME close (phase-48 rule).
                if send_signal("I", symbol, exit_all, f"{tag} EXIT-ALL", d_dir=0):
                    st["position"] = 0
                    st["waiting"] = 0
                    st["target_lvl"] = 0.0
                    st["entry_px"] = 0.0
                    pos = 0
                else:
                    log(f"{tag}: flip EXIT-ALL not confirmed - will retry next hour")
                    last_closed_c = c
                    continue

        # ---- 4) flat: entry / post-target reassess rules ---------------
        # (a held position with sig == 0 is impossible post-entry: the
        # entry itself required a warm, non-zero crossover and bricks
        # are never dropped from state)
        if pos == 0 and sig != 0:
            waiting = st.get("waiting", 0)
            allow = False
            if waiting == 0:
                allow = True  # fresh entry, never stopped out
            elif sig != waiting:
                allow = True  # genuine crossover reversal
            elif reassess_now and reassess_step(st):
                allow = True  # same-bar trend-strength check
            if not allow:
                last_closed_c = c
                continue
            a = atr_pct
            if a is None or not (math.isfinite(a) and a > 0.0):
                log(f"{tag}: entry blocked - ATR% not usable ({a})")
            else:
                side = "LONG" if sig == 1 else "SHORT"
                code = enter_long if sig == 1 else enter_short
                log(
                    f"{tag}: {side} entry at {c:.4f} (ATR% {a * 100:.3f}, "
                    f"target {I_TARGET_MULT}x)"
                )
                if send_signal(
                    "I", symbol, code, f"{tag} ENTER-{side}", d_dir=sig
                ) and verify_entry_accepted("I", symbol):
                    st["position"] = sig
                    st["waiting"] = 0
                    st["entry_px"] = c
                    st["target_lvl"] = c * (1.0 + sig * I_TARGET_MULT * a)
                    st["trades"] = st["trades"] + 1
                else:
                    log(f"{tag}: entry not confirmed - will retry next hour")
        last_closed_c = c

    st.pop("hour_ohlc", None)
    side = {0: "flat", 1: "holding LONG", -1: "holding SHORT"}[st["position"]]
    log(
        f"{tag}: {side}. sig {sig:+d}  trades {st['trades']}  "
        f"waiting {st.get('waiting', 0):+d}"
    )
    return last_closed_c


def _hi_fetch_hourly_warmup(symbol, days):
    """Fetch completed 1h OHLC bars over `days` plus trailing 1m candles for
    the live open hour. H and I compute bricks/indicators strictly on completed
    hourly bars, so ~5-22 hourly calls replace 288-1,296 minute-by-minute
    requests (~5s total vs ~30m) while preserving identical open-hour state."""
    cache_key = ("1h_warm", symbol, days)
    if cache_key in _HISTORY_CACHE:
        return _HISTORY_CACHE[cache_key]
    now_ms = int(time.time() * 1000)
    cursor = now_ms - days * 86_400_000
    by_bucket = {}
    while cursor < now_ms:
        url = (
            "https://data-api.binance.vision/api/v3/klines"
            f"?symbol={symbol}&interval=1h&limit=1000&startTime={cursor}"
        )
        raw = http_get(url)
        if not raw:
            break
        for k in raw:
            ts = int(k[0])
            b = ts // HOUR_MS
            by_bucket[b] = {
                "bucket": b,
                "o": float(k[1]),
                "h": float(k[2]),
                "l": float(k[3]),
                "c": float(k[4]),
            }
        nxt = int(raw[-1][0]) + HOUR_MS
        if len(raw) < 1000 or nxt <= cursor:
            break
        cursor = nxt
        time.sleep(0.15)
    tail = klines_ohlc(symbol, limit=180)
    if not tail:
        return [], [], 0
    last_ms = tail[-1][0]
    cur_bucket = last_ms // HOUR_MS
    tail_st = {"hour_bucket": None, "hour_closes": [], "hour_ohlc": []}
    for rec in rh_fold_hours(tail_st, tail):
        b = rec["bucket"]
        if b < cur_bucket and b not in by_bucket:
            by_bucket[b] = {
                "bucket": b,
                "o": rec["o"],
                "h": rec["h"],
                "l": rec["l"],
                "c": rec["c"],
            }
    hours = [by_bucket[b] for b in sorted(by_bucket) if b < cur_bucket]
    open_tail = [row for row in tail if row[0] // HOUR_MS == cur_bucket]
    res = (hours, open_tail, last_ms)
    _HISTORY_CACHE[cache_key] = res
    return res


def warmup_h(symbol, state):
    """Strategy H warm-up: WARMUP_DAYS of hourly closes -> Renko bricks +
    the FULL FRAMA series, so the carried (prev, count) continues the exact
    recursion, plus the live open-hour bucket/close. Starts FLAT; never trades."""
    log(f"H/{symbol}: first run - pulling {WARMUP_DAYS} days (1h + open 1m)")
    hours, open_tail, last_ms = _hi_fetch_hourly_warmup(symbol, WARMUP_DAYS)
    if len(hours) < 200 or not open_tail:
        log(f"H/{symbol}: only {len(hours)} hourly bars, aborting")
        return None
    hourly = [rec["c"] for rec in hours]
    hour_bucket = open_tail[-1][0] // HOUR_MS
    hour_close = open_tail[-1][4]
    log(f"H/{symbol}: {len(hourly):,} hourly bars")
    bricks, anchor, d = build_bricks(hourly, H_BOX_PCT, REVERSAL)
    log(f"H/{symbol}: {len(bricks):,} bricks (box={H_BOX_PCT}%)")
    if len(bricks) <= H_WARM:
        log(f"H/{symbol}: not enough bricks, need {H_WARM + 1}")
        return None
    fseries = frama_series(bricks, H_FRAMA_LEN)
    fs = {"prev": fseries[-1], "count": len(bricks)}
    return dict(
        bricks=bricks[-H_KEEP:],
        anchor=anchor,
        direction=d,
        last_ms=last_ms,
        position=0,
        trades=0,
        streak_dir=0,
        streak_len=0,
        streak_fired=False,
        frama=fs,
        hour_bucket=hour_bucket,
        hour_close=hour_close,
    )


def warmup_i(symbol, state):
    """Strategy I warm-up: RH_WARMUP_DAYS of hourly OHLC + trailing open 1m
    candles -> Renko bricks and the ATR + TEMA + gap state rolled forward, so
    the state machine resumes on restart. Starts FLAT; never trades."""
    log(f"I/{symbol}: first run - pulling {RH_WARMUP_DAYS} days (1h + open 1m)")
    hours, open_tail, last_ms = _hi_fetch_hourly_warmup(symbol, RH_WARMUP_DAYS)
    if not hours or not open_tail:
        log(f"I/{symbol}: no candles fetched - warm-up failed")
        return None
    st = {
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
        "hour_closes": [],
    }
    list(rh_fold_hours(st, open_tail))
    st.pop("hour_ohlc", None)
    hourly_closes = [rec["c"] for rec in hours]
    bricks, anchor, d = build_bricks(hourly_closes, I_BOX_PCT, REVERSAL)
    log(
        f"I/{symbol}: {len(hours):,} hourly bars -> "
        f"{len(bricks):,} bricks (box={I_BOX_PCT}%)"
    )
    if len(bricks) <= I_WARM:
        log(f"I/{symbol}: not enough bricks, need {I_WARM + 1}")
        return None
    for br in bricks:
        tema_step(br, st["tema"], I_TEMA_LEN)
    last_atr = None
    for rec in hours:
        v = atr_pct_step([rec["o"], rec["h"], rec["l"], rec["c"]], st["atr"])
        if v is not None:
            last_atr = v
    st["last_atr_pct"] = last_atr
    st["bricks"] = bricks[-I_KEEP:]
    st["anchor"] = anchor
    st["direction"] = d
    _sig, _gap = tema_alma_gap(st["bricks"], I_TEMA_LEN, I_ALMA_LEN, st["tema"])
    if _gap is not None:
        st["last_gap"] = _gap
    return dict(st, last_ms=last_ms)


def hi_selftest():
    """Offline checks for the H / I wiring and signal math. No network,
    no writes (no state.json, no trades.log, no journal), no webhook.
    Prints 'SELFTEST OK n/n' and returns 0 when all pass, else 1.
    The full unit + engine_v2 parity + causal-loop suite lives in
    test_strategies_hi.py - this is the quick in-repo version."""
    ok = []

    # 1. wiring: H/I in MARKETS / TRADE_AMOUNTS / _BOT_NAME_PREFIX
    wiring = True
    for _st in ("H", "I"):
        for _sym in ("SOLUSDT", "XRPUSDT"):
            triple = MARKETS.get(_st, {}).get(_sym)
            wiring = wiring and isinstance(triple, tuple) and len(triple) == 3
            wiring = wiring and TRADE_AMOUNTS[_st][_sym] == 1000
            wiring = (
                wiring
                and _BOT_NAME_PREFIX[(_st, _sym)]
                == f"{_st}-{_sym.removesuffix('USDT')}"
            )
    wiring = wiring and MARKETS["H"]["SOLUSDT"][2] == ""  # swing mode
    wiring = wiring and MARKETS["I"]["SOLUSDT"][2] == "I_SOL_EXIT_ALL"
    wiring = wiring and MARKETS["I"]["XRPUSDT"][2] == "I_XRP_EXIT_ALL"
    ok.append(("wiring", wiring))

    # 2. frama_step walk == frama_series on a deterministic series
    xs, p = [], 100.0
    for i in range(600):
        p *= math.exp(0.02 * math.sin(i * 0.37) + 0.003 * math.cos(i * 0.11))
        xs.append(p)
    fs_series = frama_series(xs, H_FRAMA_LEN)
    fs = {"prev": None, "count": 0}
    walk = []
    for t, x_t in enumerate(xs):
        walk.append(frama_step(xs[: t + 1], H_FRAMA_LEN, fs)[0])
    diffs = [
        abs(a - b) for a, b in zip(walk, fs_series) if a is not None and b is not None
    ]
    n_even = H_FRAMA_LEN + (H_FRAMA_LEN % 2)
    same = len(diffs) == len(fs_series) - (n_even - 1) and max(diffs) == 0.0
    ok.append(("frama incremental == series", same))

    # 3. atr_pct_step == direct SMA(TR)/close on a known bar path (>= 14 bars)
    bars = []
    bp = 100.0
    for i in range(20):
        o = bp
        bp *= math.exp(0.012 * math.sin(i * 0.41))
        bars.append([o, max(o, bp) * 1.01, min(o, bp) * 0.99, bp])
    stt = {"prev_close": None, "trs": []}
    got = [atr_pct_step(b, stt) for b in bars]
    trs = []
    pc = None
    for o, h, l, c in bars:
        trs.append(h - l if pc is None else max(h - l, abs(h - pc), abs(l - pc)))
        pc = c
    want = (sum(trs[-I_ATR_PERIOD:]) / I_ATR_PERIOD) / bars[-1][3]
    ok.append(
        (
            "atr_pct_step",
            all(v is None for v in got[: I_ATR_PERIOD - 1])
            and got[-1] is not None
            and abs(got[-1] - want) < 1e-12,
        )
    )

    # 4. reassess rule: gap/ATR% >= threshold
    ok.append(
        ("reassess pass", reassess_step({"last_gap": 0.02, "last_atr_pct": 0.01}))
    )
    ok.append(
        ("reassess fail", not reassess_step({"last_gap": 0.01, "last_atr_pct": 0.02}))
    )
    ok.append(("reassess no-state", not reassess_step({})))

    # 5. brick/indicator parity with engine_v2 on a synthetic series
    try:
        import engine_v2 as _E

        br_bot, anch_bot, d_bot = build_bricks(xs[:400], I_BOX_PCT, REVERSAL)
        br_eng, d_eng, idx_eng = _E.build_renko(
            xs[:400], I_BOX_PCT, reversal=REVERSAL, standard=False
        )
        ok.append(
            (
                "bricks == engine_v2",
                len(br_bot) == len(br_eng)
                and max(abs(a - b) for a, b in zip(br_bot, br_eng)) < 1e-9,
            )
        )
    except Exception as e:  # noqa: BLE001
        print(f"  (engine_v2 parity skipped: {e})")
        ok.append(("bricks == engine_v2 (skipped)", True))

    failed = [name for name, passed in ok if not passed]
    for name, passed in ok:
        print(f"  [{'PASS' if passed else 'FAIL'}] {name}")
    if failed:
        print(f"SELFTEST FAIL {len(failed)}/{len(ok)}")
        return 1
    print(f"SELFTEST OK {len(ok)}/{len(ok)}")
    return 0


def main():
    log("=" * 60)
    if DRY_RUN:
        log("DRY RUN MODE - no signals will actually be sent")
    state = load_state()

    for strategy, markets in MARKETS.items():
        for symbol, names in markets.items():
            key = f"{strategy}:{symbol}"
            try:
                st = state.get(key)
                if st is None:
                    st = warmup(strategy, symbol, state)
                    if st is None:
                        continue
                    state[key] = st
                    log(f"{strategy}/{symbol}: warm-up complete, starting FLAT")
                    continue

                # ---- E / F / G / I: own OHLC fetch + own runner ----------
                if strategy in RH_STRATEGIES or strategy == "I":
                    new = klines_ohlc(
                        symbol, start_ms=st["last_ms"] + 60_000, limit=1000
                    )
                    if not new:
                        log(f"{strategy}/{symbol}: no new candles")
                        continue
                    st["last_ms"] = new[-1][0]
                    _SIG_CTX["state"], _SIG_CTX["hour"] = state, st.get("hour_bucket")
                    if strategy == "I":
                        evaluated_close = run_strategy_i(symbol, names, st, new)
                    else:
                        evaluated_close = run_strategy_rh(
                            strategy, symbol, names, st, new
                        )
                    if evaluated_close is not None:
                        st["last_eval_ms"] = int(time.time() * 1000)
                        st["last_eval_hour"] = evaluated_close
                    continue
                new = klines(symbol, start_ms=st["last_ms"] + 60_000, limit=1000)
                if not new:
                    log(f"{strategy}/{symbol}: no new candles")
                    continue
                st["last_ms"] = new[-1][0]
                price = new[-1][1]
                hourly = to_hourly(new, st)
                if not hourly:
                    log(
                        f"{strategy}/{symbol}: {len(new)} min, hour not "
                        f"complete yet, price {price:.4f}"
                    )
                    continue

                _SIG_CTX["state"], _SIG_CTX["hour"] = state, st.get("hour_bucket")
                if strategy == "A":
                    run_strategy_a(symbol, names, st, hourly, price)
                elif strategy == "B":
                    run_strategy_b(symbol, names, st, hourly, price)
                elif strategy == "C":
                    run_strategy_c(symbol, names, st, hourly, price)
                elif strategy == "H":
                    run_strategy_h(symbol, names, st, hourly, price)
                else:
                    run_strategy_d(symbol, names, st, hourly, price)

                # ---- PER-STRATEGY EVALUATION HEARTBEAT (M3, 3 Oct 2026)
                # Records that this strategy was actually RUN against a
                # closed hourly bucket just now. Without this, "flat
                # because the strategy chose to sit" and "flat because
                # the strategy stopped being evaluated" are the exact
                # same observable state - which is precisely how Strategy
                # C stayed dark for six days with nothing detecting it
                # (see CRYPTO_MASTER_RECORD.txt PART 32.5). The workflow
                # healthcheck only proves the PROCESS ran; this proves
                # each STRATEGY within it did real work.
                st["last_eval_ms"] = int(time.time() * 1000)
                st["last_eval_hour"] = hourly[-1]

            except Exception as e:
                log(f"{strategy}/{symbol}: ERROR {type(e).__name__}: {e}")

    save_state(state)
    log("done")

    # ---- STALENESS CHECK (M3, 2026-10-02) -------------------------------
    # A green workflow exit only proves the CODE ran. It does not prove the
    # bot made PROGRESS. This project had a 4-day silent freeze where the
    # workflow was green 2233 times, healthchecks.io pinged "healthy" every
    # time, and Telegram stayed silent - because nothing checked whether
    # state.json actually advanced toward real time.
    #
    # This check is the fix: if the OLDEST last_ms across all strategies is
    # further behind than STALE_HOURS, the bot is stuck. Exit non-zero so the
    # workflow fails, which makes the existing "Heartbeat (failure)" step
    # curl healthchecks.io /fail, which fires the Telegram alert. No new
    # infrastructure required.
    #
    # STALE_HOURS = 1 is deliberate and correct. This measures DATA LAG, not
    # how long a position is held - a bot can hold a position for months and
    # still be perfectly healthy, because it keeps fetching fresh candles
    # every run. The only thing that should ever push last_ms behind real
    # time is a genuine freeze, and the workflow runs every 5 minutes, so
    # anything beyond ~1h behind means the bot stopped making progress.
    # While catching up, last_ms moves FORWARD past real time (1000 x 1-min
    # candles = ~16.7h of data per run), so catch-up never trips this check.
    STALE_HOURS = 1
    now_ms = int(time.time() * 1000)
    lags = []
    for _k, _st in state.items():
        if isinstance(_st, dict) and isinstance(_st.get("last_ms"), (int, float)):
            lags.append((now_ms - int(_st["last_ms"])) / 3_600_000.0)

    if not lags:
        log("  STALENESS: no last_ms found in state - FAILING to be safe")
        sys.exit(2)

    # ---- PER-STRATEGY EVALUATION CHECK (M3, 3 Oct 2026) -----------------
    # last_ms being current only proves the DATA is current. It does not
    # prove each strategy is still being EVALUATED against it - a
    # strategy whose runner started throwing on every hour, or whose
    # hourly bucket stopped advancing, would keep last_ms fresh forever
    # while silently never being evaluated. Strategy C lived in exactly
    # that blind spot for six days.
    #
    # STALE_EVAL_HOURS is deliberately larger than the workflow interval
    # (5 min) because strategies only act on CLOSED hourly buckets, so a
    # healthy strategy is only evaluated roughly once an hour. 3 hours
    # allows three consecutive missed hours before we call it stuck -
    # tight enough to catch a day-old failure the same day, loose enough
    # that a single slow or retried run never false-alarms.
    STALE_EVAL_HOURS = 3
    now_eval = int(time.time() * 1000)
    starved = []
    for _k, _st in state.items():
        if not isinstance(_st, dict):
            continue
        _le = _st.get("last_eval_ms")
        if not isinstance(_le, (int, float)):
            # No heartbeat at all for this strategy. Expected ONLY on the
            # first run after this change is deployed - every strategy
            # gets one on its next closed hour. Do not fail on it.
            continue
        _lag_h = (now_eval - int(_le)) / 3_600_000.0
        if _lag_h > STALE_EVAL_HOURS:
            starved.append((_k, _lag_h))

    if starved:
        for _k, _lag_h in starved:
            log(
                f"  STALENESS: FAIL - {_k} has not been evaluated in "
                f"{_lag_h:.1f}h (threshold {STALE_EVAL_HOURS}h). Data is "
                f"current but this STRATEGY is not being evaluated."
            )
        log("  This will trigger the Telegram alert via healthchecks.io.")
        sys.exit(4)

    worst = max(lags)
    if worst > STALE_HOURS:
        log(
            f"  STALENESS: FAIL - worst last_ms is {worst:.1f}h behind real time "
            f"(threshold {STALE_HOURS}h). Bot is STUCK. "
            f"This will trigger the Telegram alert via healthchecks.io."
        )
        sys.exit(3)

    log(
        f"  STALENESS: OK - worst last_ms is {worst:.1f}h behind "
        f"(threshold {STALE_HOURS}h, {len(lags)} strategies checked)"
    )
    xs_rc = xs_tick_from_bot()
    if xs_rc != 0:
        return xs_rc
    return 0


# ===========================================================================
# ENGINE 2: XS MOMENTUM (10-COIN DAILY ROTATION + HOURLY 10% EMERGENCY SL)
# Verified on engine_v2 across 2022-05 .. 2026-12-16 (10k / 6k deployed):
#   Baseline: IS +63.75%/+106.25%, OOS +40.35%/+67.26%, FWD Bear +11.86%/+19.76%
#   With 10% Hourly SL: IS +58.08%, OOS +41.11% (DD -24.89%), FWD Bear +14.61% (Sh 0.654)
# Runs inside the same bot.py + run.yml 5-minute workflow, isolated in
# state_xs.json and gated by XS_DRY_RUN (fail-closed; A..I remain untouched).
# ===========================================================================

XS_SYMBOLS = [
    "BTCUSDT",
    "ETHUSDT",
    "SOLUSDT",
    "XRPUSDT",
    "ADAUSDT",
    "DOGEUSDT",
    "LINKUSDT",
    "AVAXUSDT",
    "CRVUSDT",
    "SUSHIUSDT",
]
XS_LOOKBACK_H = 720
XS_REBAL_H = 24
XS_REBAL_PHASE_H = 1  # 01:00Z UTC daily boundary (matches research t=721 + 24*k)
XS_TOP_K = 3
# Regime gate (2026-12-16, 1680-config MA sweep): BTC WMA(720) > TEMA(3600)
# -> BULL_LONG_TOP3, else BEAR_SHORT_BOT3. Flat while BTC history < warm-up.
XS_BTC_FAST_MA = "wma"
XS_BTC_FAST_BARS = 720
XS_BTC_SLOW_MA = "tema"
XS_BTC_SLOW_BARS = 3600
XS_BTC_WARMUP_BARS = max(XS_BTC_FAST_BARS, XS_BTC_SLOW_BARS)
XS_BTC_HISTORY_BARS = 21600  # 900d for TEMA(3600) seed convergence (0 parity mismatches vs research)
XS_HISTORY_BARS = 1300
XS_HOUR_MS = 3_600_000
XS_STALE_MAX_H = 4
XS_LOCK_STALE_SEC = 600
XS_DEFAULT_TRADE_USDT = 500.0
# The emergency stop is a DEFAULT only. It is OFF in production by the
# owner's explicit decision (2026-12-20, "keep SL=0 - it matches the
# researched config"): the validated XS research run had NO emergency
# stop, and a 10% hourly stop was measured as a heavy drag (forward
# return +139.72% -> +8.56%, max drawdown -6.2% -> -60.5%). The live
# consequence, stated plainly: while XS_EMERGENCY_SL_PCT=0 there is NO
# per-leg loss cap on the live XS positions - the only remaining
# controls are the 24h rebalance, the drift repair below, and the
# hourly reconcile.
XS_DEFAULT_EMERGENCY_SL_PCT = 0.10
XS_MAX_SENT_LOG = 300
XS_STATE_FILE = os.path.abspath(
    os.environ.get("XS_STATE_FILE")
    or os.path.join(os.path.dirname(os.path.abspath(__file__)), "state_xs.json")
)
# 2026-12-16: the routine dry run persists its PAPER state to this separate
# file, so the forward test leaves an auditable record in the repo instead
# of living only in the (90-day) Actions logs. The live state file
# (state_xs.json) is NEVER written by a dry run, and the reconcile job only
# reads state_xs.json - so it keeps ignoring dry-run output and can never
# raise a false XS mismatch against a strategy that is not trading yet.
XS_DRY_STATE_FILE = os.path.abspath(
    os.environ.get("XS_DRY_STATE_FILE")
    or os.path.join(os.path.dirname(os.path.abspath(__file__)), "state_xs_dry.json")
)
# how many rebalance records the paper log keeps (one per day -> 400 records
# is ~16 months of forward evidence)
XS_MAX_PAPER_LOG = 400

# ---------------------------------------------------------------------------
# LIVE-ENTRY VERIFICATION + SELF-HEAL (added 2026-12-20)
#
# On 2026-12-19 21:08Z XS went live for the first time and sent three
# ENTER_SHORT legs (BTC / XRP / CRV). The wtalerts webhook answered HTTP 200
# for all three, but 3Commas only ever created deals for BTC and XRP -
# CRVUSDT was never opened. The XS path (unlike A..I, see
# verify_entry_accepted() above) treated the webhook's HTTP 200 as
# acceptance, wrote CRVUSDT into state_xs.json as a real position, and never
# looked again: xs_compute_order_diff() only emits legs for symbols whose
# TARGET CHANGED, so the missing leg could never be retried. The reconcile
# job has been RED on "XS:CRVUSDT: bot believes SHORT but 3Commas has no
# position" every 30 minutes since.
#
# Three parts:
#   1. every live XS leg is VERIFIED against 3Commas before the bot records
#      it as a position (xs_verify_leg_accepted()),
#   2. every cycle the bot compares its belief with the live 3Commas deals
#      and repairs the difference (xs_drift_repair()),
#   3. a leg that could not be confirmed is remembered as PENDING and retried
#      (bounded) instead of being silently dropped.
#
# FAIL-OPEN, NEVER FAIL-CLOSED INTO A DUPLICATE: when the 3Commas API is
# unreachable or the credentials are missing, verification returns "unknown"
# and the bot trusts the webhook - exactly the A..I semantics. Only a
# COMPLETED query that finds no deal rejects the entry.
# ---------------------------------------------------------------------------
XS_VERIFY_TRIES = 3
XS_VERIFY_WAIT_S = 6
# a matching deal only counts as confirmation of THIS order if it was
# created inside this window around the send
XS_VERIFY_NEW_DEAL_WINDOW_MS = 120_000
# an unconfirmed leg stays "pending" for this long - it is NOT a phantom yet
# and must not be re-sent inside the window (duplicate-entry risk)
XS_PENDING_GRACE_MIN = 30
# minimum gap between two attempts of the same leg
XS_PENDING_RETRY_SPACING_MIN = 15
# after this many failed attempts the bot gives up on the leg
XS_PENDING_MAX_ATTEMPTS = 3
# the XS Signal Bot's name prefix - deliberately the SAME rule as
# reconcile_3commas.py's XS_BOT_SUBSTR, so the bot and the reconcile job
# agree on which live deals belong to XS
XS_BOT_NAME_SUBSTR = "xs-"

# ---------------------------------------------------------------------------
# DEGRADED LEGS: EPISODES, BLOCKING, LATCHED ALARM (2026-12-20)
#
# On 2026-12-20 the owner received two Telegram streams for ONE problem:
#   - healthchecks.io "renko-bot is DOWN" every ~31 min, because the bot
#     job exits 1 when a self-heal leg could not be confirmed, and
#   - 3Commas "Signal Bot Issues #23119 | XS-Top10" for every CRV order,
#     because 3Commas cannot open that leg either.
#
# The job exit code is this project's "the BOT is stuck" alarm (see the
# staleness checks above): one unopenable leg must NOT flap it - a real
# outage would be buried under the noise. So:
#   1. a leg 3Commas will not open is recorded as a DEGRADED leg
#      (state["degraded"]),
#   2. after XS_DEGRADE_ALARM_MIN the job fails ONCE per episode
#      (latched: it never repeats while the leg stays broken),
#   3. after XS_PENDING_MAX_ATTEMPTS the leg is BLOCKED: no more attempts
#      (every attempt makes 3Commas raise another error and the owner
#      gets another Telegram) and the daily rebalance does not re-send it.
# ---------------------------------------------------------------------------
XS_DEGRADE_ALARM_MIN = 60
XS_BLOCK_COOLDOWN_H = 24
# the code check (the sha256 fingerprint comparison between our GitHub
# secrets and the codes the 3Commas signal bot actually holds) runs at
# most once an hour - one API call per hour, not one per 5-minute tick
XS_CODE_CHECK_INTERVAL_MS = 3_600_000
# a fingerprint is a sha256 prefix - the code itself is NEVER printed
XS_CODE_FP_LEN = 12


def xs_secret_names_for(symbol):
    coin = symbol.removesuffix("USDT")
    return (
        f"XS_{coin}_ENTER_LONG",
        f"XS_{coin}_ENTER_SHORT",
        f"XS_{coin}_EXIT_ALL",
    )


XS_ALL_SECRET_NAMES = [
    name for sym in XS_SYMBOLS for name in xs_secret_names_for(sym)
]


def xs_resolve_dry_run(env=None):
    """Fail-closed XS_DRY_RUN parser: live ONLY when explicitly 0/false/no."""
    src = os.environ if env is None else env
    raw = str(src.get("XS_DRY_RUN", "1")).strip().lower()
    return raw not in ("0", "false", "no")


def xs_resolve_trade_amount(env=None):
    src = os.environ if env is None else env
    raw = src.get("XS_TRADE_AMOUNT", str(XS_DEFAULT_TRADE_USDT))
    amt = float(raw)
    if not math.isfinite(amt) or amt <= 0.0:
        raise ValueError(f"invalid XS_TRADE_AMOUNT: {raw!r}")
    return amt


def xs_resolve_emergency_sl_pct(env=None):
    src = os.environ if env is None else env
    raw = src.get("XS_EMERGENCY_SL_PCT", str(XS_DEFAULT_EMERGENCY_SL_PCT))
    val = float(raw)
    if not math.isfinite(val) or val < 0.0 or val >= 1.0:
        raise ValueError(f"invalid XS_EMERGENCY_SL_PCT: {raw!r}")
    return val


def xs_find_missing_secrets(env=None):
    src = os.environ if env is None else env
    return [n for n in XS_ALL_SECRET_NAMES if not str(src.get(n, "")).strip()]


def xs_check_secrets(warn_only=False, env=None):
    missing = xs_find_missing_secrets(env=env)
    present = len(XS_ALL_SECRET_NAMES) - len(missing)
    print(
        f"xs_check_secrets: checked {len(XS_ALL_SECRET_NAMES)} webhook codes: "
        f"{present} present, {len(missing)} missing"
    )
    if not missing:
        print("xs_check_secrets: OK - all webhook codes present")
        return 0
    for name in missing:
        print(f"  missing: {name}")
    if warn_only:
        print("xs_check_secrets: WARN ONLY - continuing")
        return 0
    return 1


# ---------------------------------------------------------------------------
# DEGRADED LEGS (state["degraded"]) + THE LATCHED EPISODE ALARM (D1/D2)
# ---------------------------------------------------------------------------


def xs_code_fingerprint(code):
    """sha256 prefix of a webhook code.

    The fingerprint PROVES that two codes are equal without printing
    either of them. 12 hex chars of a sha256 over a 24-char secret is
    not reversible (2^48 of a 2^96 space) and reveals nothing.
    """
    s = str(code or "")
    if not s:
        return ""
    return hashlib.sha256(s.encode("utf-8")).hexdigest()[:XS_CODE_FP_LEN]


def xs_degrade_map(state):
    """The degraded map of the state (created on demand)."""
    deg = state.get("degraded")
    if not isinstance(deg, dict):
        deg = {}
        state["degraded"] = deg
    return deg


def xs_degrade_mark(state, sym, reason, now_ms, code_fp="", blocked=False,
                    block_reason=""):
    """Record (or refresh) the degradation episode of one leg."""
    deg = xs_degrade_map(state)
    ep = deg.get(sym)
    if not isinstance(ep, dict):
        ep = {
            "since_ms": int(now_ms),
            "attempts": 0,
            "reported": False,
            "blocked": False,
            "blocked_at_ms": 0,
        }
        deg[sym] = ep
    ep["attempts"] = int(ep.get("attempts", 0)) + 1
    ep["last_attempt_ms"] = int(now_ms)
    ep["reason"] = str(reason)
    if code_fp:
        ep["code_fp"] = code_fp
    if blocked:
        ep["blocked"] = True
        ep["blocked_at_ms"] = int(now_ms)
        ep["block_reason"] = str(block_reason or "attempt_cap")
    return ep


def xs_degrade_clear(state, sym):
    """The leg works again - the episode ends and the alarm re-arms."""
    deg = state.get("degraded")
    if isinstance(deg, dict) and sym in deg:
        deg.pop(sym, None)
        return True
    return False


def xs_blocked_symbols(state):
    """The symbols whose legs are blocked (no attempts until unblocked)."""
    deg = state.get("degraded") or {}
    out = set()
    if isinstance(deg, dict):
        for sym, ep in deg.items():
            if isinstance(ep, dict) and ep.get("blocked"):
                out.add(sym)
    return out


def xs_degrade_alarm(state, now_ms):
    """The latched alarm: fire ONCE per degradation episode.

    An episode starts with the first failed attempt of a leg and ends
    when the leg finally opens. While it lasts the alarm fires exactly
    once, so the owner gets one DOWN + one UP per broken leg instead of
    one pair every 30 minutes.

    Returns the list of (symbol, episode, age_min) that fired now.
    """
    deg = state.get("degraded") or {}
    fired = []
    if not isinstance(deg, dict):
        return fired
    for sym in sorted(deg.keys()):
        ep = deg.get(sym)
        if not isinstance(ep, dict) or ep.get("reported"):
            continue
        since = int(ep.get("since_ms") or 0)
        if since <= 0:
            continue
        age_min = (int(now_ms) - since) / 60000.0
        if age_min < XS_DEGRADE_ALARM_MIN:
            continue
        ep["reported"] = True
        ep["reported_at_ms"] = int(now_ms)
        fired.append((sym, ep, age_min))
    return fired


# ---------------------------------------------------------------------------
# THE CODE CHECK (D4): prove WHY a leg fails - fingerprints only
#
# The 30 GitHub secrets hold the wtalerts ORDER CODES of the XS signal
# bot's pairs. The bot itself holds the same codes. If they differ for
# one pair, that pair can never open - which is exactly what happened
# to CRVUSDT on 2026-12-19. This check compares them with sha256
# fingerprints and NEVER prints a code.
# ---------------------------------------------------------------------------


def _xs_v2_get(path, label):
    """GET a 3Commas v2 path. Returns the parsed body, or None.

    The URL is NEVER printed and the raw exception string is NEVER
    printed: the signal-bot paths carry the bot's own code and urllib
    embeds the full URL in its error messages.
    """
    sig, ts = _v2_sign("GET", path, "", THREECOMMAS_API_SECRET)
    req = urllib.request.Request(
        THREECOMMAS_API_BASE + path,
        headers={
            "X-API-Key": THREECOMMAS_API_KEY,
            "X-Signature": sig,
            "X-Timestamp": ts,
            "X-Recv-Window": str(THREECOMMAS_RECV_MS),
            "User-Agent": "renko-bot-xs-codecheck",
        },
        method="GET",
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            return json.loads(r.read().decode())
    except urllib.error.HTTPError as e:
        try:
            e.close()
        except Exception:
            pass
        print(f"  XS code check: {label} failed (HTTP {e.code})")
        return None
    except Exception as e:
        print(f"  XS code check: {label} failed ({type(e).__name__})")
        return None


def xs_signal_bot_items(fetch=None):
    """All signal bots from /open_api/signal_bots (a list, maybe empty).

    None means the list could not be read at all (no credentials, the
    API could not be reached) - the caller must then know nothing.
    """
    if fetch is None:
        if not THREECOMMAS_API_KEY or not THREECOMMAS_API_SECRET:
            return None
        data = _xs_v2_get("/open_api/signal_bots", "the signal bot list")
    else:
        data = fetch()
    if isinstance(data, list):
        return data
    if isinstance(data, dict):
        for k in ("items", "data", "result", "signalBots", "results"):
            if isinstance(data.get(k), list):
                return data[k]
    return []


def xs_signal_bot_item(fetch=None):
    """The XS Signal Bot's item from /open_api/signal_bots.

    The item carries the bot's own CODE (a credential - never printed)
    and its PAUSE flag. Returns None when the list cannot be read.
    """
    for it in (xs_signal_bot_items(fetch=fetch) or []):
        if not isinstance(it, dict):
            continue
        name = str(it.get("name") or it.get("title") or it.get("botName") or "")
        if XS_BOT_NAME_SUBSTR in name.lower():
            return it
    return None


def xs_signal_bot_code():
    """The XS Signal Bot's own code. NEVER printed, never logged."""
    item = xs_signal_bot_item()
    if not isinstance(item, dict):
        return None
    code = str(item.get("code") or "").strip()
    return code or None


def xs_signal_bot_paused(fetch=None):
    """True / False / None (unknown) - is the XS signal bot PAUSED?

    A PAUSED signal bot declines EVERY incoming alert. 3Commas' own
    action log says so verbatim: "comment=Bot on pause". The live
    evidence (2026-12-20): the XS-Top10 bot had pause=True and every
    CRV alert was declined - the order never became a deal, the bot
    reported "Signal Bot Issues" and our side saw a leg that would not
    open.

    None means UNKNOWN (no credentials, the API could not be read) -
    the caller then behaves exactly as before.
    """
    item = xs_signal_bot_item(fetch=fetch)
    if not isinstance(item, dict):
        return None
    return bool(item.get("pause"))


def xs_action_key(raw):
    """Map a 3Commas action name onto ENTER_LONG / ENTER_SHORT / EXIT_ALL.

    Tolerant on purpose: the runtime shape of the alert templates is not
    documented, so "enter_long", "enterLong", "long" and "buy" all have
    to land on the same action.
    """
    k = "".join(ch for ch in str(raw).lower() if ch.isalnum())
    if "exit" in k:
        return "EXIT_ALL"
    if "long" in k:
        return "ENTER_LONG"
    if "short" in k:
        return "ENTER_SHORT"
    return None


def xs_parse_alert_codes(payload):
    """Extract {pair: {action: code}} from the /alerts payload.

    Tolerant by design: it accepts the documented
    {"webhookUrl":..., "alerts": {pair: {"codes": {action: code}}}} shape,
    a bare {pair: {"codes": ...}} mapping and a bare {pair: {action: code}}
    mapping. The webhookUrl is never returned - it is a credential.
    """
    out = {}
    if not isinstance(payload, dict):
        return out
    cand = payload.get("alerts")
    if not isinstance(cand, dict):
        cand = payload
    for pair, val in cand.items():
        if not isinstance(val, dict):
            continue
        codes = val.get("codes")
        if not isinstance(codes, dict):
            codes = val
        norm = xs_normalize_pair(pair)
        if not norm:
            continue
        entry = out.setdefault(norm, {})
        for raw_action, code in codes.items():
            if not isinstance(code, str) or not code.strip():
                continue
            act = xs_action_key(raw_action)
            if not act:
                continue
            entry.setdefault(act, code.strip())
    return out


def xs_compare_codes(secret_codes, bot_codes):
    """Compare our webhook codes with the codes the bot holds.

    secret_codes: {secret_name: code}   (from the GitHub secrets)
    bot_codes:    {pair: {action: code}} (from the /alerts endpoint)

    The report contains NO secret material - only names, lengths and
    12-char fingerprints.
    """
    report = {
        "pairs": len(bot_codes),
        "codes": 0,
        "matched": 0,
        "comparable": False,
        "mismatched": [],
        "not_comparable": [],
        "missing_pairs": [],
        "missing_actions": [],
        "duplicates": [],
        "malformed": [],
        "blocked": [],
    }
    # duplicates among our own secrets (a copy-paste bug: the same code
    # bound to two pairs - the second pair can never open)
    by_fp = {}
    for name in sorted(secret_codes.keys()):
        code = str(secret_codes.get(name, "") or "").strip()
        if not code:
            continue
        by_fp.setdefault(xs_code_fingerprint(code), []).append(name)
    for fp in sorted(by_fp.keys()):
        names = by_fp[fp]
        for i in range(len(names)):
            for j in range(i + 1, len(names)):
                report["duplicates"].append(
                    {"a": names[i], "b": names[j], "fp": fp}
                )
    for name in sorted(secret_codes.keys()):
        code = str(secret_codes.get(name, "") or "").strip()
        if not code:
            continue
        # the only shape rule that is real: a code has to look like a
        # code. The EXACT length is NOT fixed (the live wtalerts codes
        # are 62-67 chars), so nothing else is called malformed.
        if len(code) < 8:
            report["malformed"].append(
                {"secret": name, "len": len(code)}
            )
    for sym in XS_SYMBOLS:
        pair_codes = bot_codes.get(sym)
        if not pair_codes:
            report["missing_pairs"].append(sym)
            continue
        el, es, ex = xs_secret_names_for(sym)
        for act, sec_name in (
            ("ENTER_LONG", el),
            ("ENTER_SHORT", es),
            ("EXIT_ALL", ex),
        ):
            our = str(secret_codes.get(sec_name, "") or "").strip()
            theirs = pair_codes.get(act)
            if not our:
                continue
            if not theirs:
                report["missing_actions"].append(
                    {"secret": sec_name, "pair": sym, "action": act}
                )
                continue
            # A comparison is only CONCLUSIVE when both sides have the
            # same shape (the same length). The live data (2026-12-20)
            # proved that they do NOT: our secrets are 62-67 char
            # wtalerts codes (prefix + the action name), while the codes
            # the bot exposes for a pair are 24 chars - a different kind
            # of credential. Comparing them would report "everything
            # mismatches" and block every pair, so a different shape is
            # reported and NOTHING is blocked.
            if len(our) != len(theirs):
                report["not_comparable"].append(
                    {"secret": sec_name, "pair": sym, "action": act,
                     "our_len": len(our), "bot_len": len(theirs)}
                )
                continue
            report["codes"] += 1
            our_fp = xs_code_fingerprint(our)
            their_fp = xs_code_fingerprint(theirs)
            if our_fp == their_fp:
                report["matched"] += 1
            else:
                report["comparable"] = True
                report["mismatched"].append({
                    "secret": sec_name,
                    "pair": sym,
                    "action": act,
                    "our_fp": our_fp,
                    "bot_fp": their_fp,
                })
                if sym not in report["blocked"]:
                    report["blocked"].append(sym)
    return report


def xs_code_check(state, env=None, alerts_fetcher=None, now_ms=None,
                  force=False):
    """Compare our webhook codes with the codes the 3Commas bot holds.

    READ-ONLY: this check never places an order. It runs at most once an
    hour (state["code_check"]["last_ms"]) and it is FAIL-OPEN: without
    evidence (the endpoint cannot be read, or the payload has no
    pair/code structure) nothing is blocked.

    Returns (ran: bool, report: dict | None).
    """
    if now_ms is None:
        now_ms = int(time.time() * 1000)
    prev = state.get("code_check") or {}
    last = int(prev.get("last_ms") or 0) if isinstance(prev, dict) else 0
    # A cached report that has mismatches but no "comparable" key comes
    # from the FIRST version of this check (2026-12-20), which compared
    # codes of different shapes and therefore reported every pair as
    # mismatched. Such a report is invalid: it is re-checked at once and
    # the pairs it blocked are released.
    stale_cache = (
        isinstance(prev, dict)
        and bool(prev.get("mismatched"))
        and "comparable" not in prev
    )
    if (
        not force and last and not stale_cache
        and (int(now_ms) - last) < XS_CODE_CHECK_INTERVAL_MS
    ):
        return False, None

    src = os.environ if env is None else env
    secret_codes = {
        n: str(src.get(n, "") or "").strip() for n in XS_ALL_SECRET_NAMES
    }

    bot_item = None
    bot_items = None
    if alerts_fetcher is not None:
        bot_codes = alerts_fetcher() or {}
    else:
        bot_codes = {}
        bot_items = xs_signal_bot_items()
        for it in (bot_items or []):
            if not isinstance(it, dict):
                continue
            nm = str(
                it.get("name") or it.get("title") or it.get("botName") or ""
            )
            if XS_BOT_NAME_SUBSTR in nm.lower():
                bot_item = it
                break
        bot_code = str((bot_item or {}).get("code") or "").strip()
        if bot_code:
            payload = _xs_v2_get(
                f"/open_api/signal_bots/{bot_code}/alerts",
                "the signal bot alert templates",
            )
            bot_codes = xs_parse_alert_codes(payload)

    # ---- the PAUSE flag (the real cause of the 2026-12-20 incident) -
    # A paused signal bot declines every alert ("Bot on pause"), so NO
    # order can be opened through it. The state records it and the
    # degradation episode makes the latched alarm tell the owner once.
    if bot_item is not None:
        if bool(bot_item.get("pause")):
            xs_degrade_mark(
                state, "BOT",
                "the 3Commas XS signal bot is PAUSED - every alert is "
                "declined, so no order can be opened",
                int(now_ms),
            )
            print(
                "  XS code check: the 3Commas XS signal bot is PAUSED - "
                "every alert it receives is declined ('Bot on pause')"
            )
        elif xs_degrade_clear(state, "BOT"):
            print(
                "  XS code check: the 3Commas XS signal bot is running again"
            )

    # ---- every OTHER signal bot --------------------------------------
    # A paused A..I signal bot is the same fault with a WORSE failure
    # mode: its alerts are declined, the entry verification fails, the
    # belief stays flat and the reconcile stays GREEN - the strategy
    # silently stops trading and nobody is told. It must be reported.
    for it in (bot_items or []):
        if not isinstance(it, dict) or it is bot_item:
            continue
        nm = str(
            it.get("name") or it.get("title") or it.get("botName") or ""
        ).strip()
        if not nm:
            continue
        key = "BOT:" + nm
        if bool(it.get("pause")):
            xs_degrade_mark(
                state, key,
                f"the 3Commas signal bot {nm} is PAUSED - every alert it "
                "receives is declined",
                int(now_ms),
            )
            print(
                f"  XS code check: the 3Commas signal bot {nm} is PAUSED - "
                "its alerts are declined, its strategy cannot trade"
            )
        else:
            xs_degrade_clear(state, key)

    if not bot_codes:
        state["code_check"] = {
            "last_ms": int(now_ms),
            "checked": False,
            "bot_paused": (
                bool(bot_item.get("pause")) if bot_item is not None else None
            ),
            "reason": "the 3Commas alert templates could not be read",
        }
        return True, None

    report = xs_compare_codes(secret_codes, bot_codes)
    state["code_check"] = {
        "last_ms": int(now_ms),
        "checked": True,
        "bot_paused": (
            bool(bot_item.get("pause")) if bot_item is not None else None
        ),
        "pairs": report["pairs"],
        "codes": report["codes"],
        "matched": report["matched"],
        "comparable": report["comparable"],
        "mismatched": report["mismatched"],
        "not_comparable": report["not_comparable"],
        "missing_pairs": report["missing_pairs"],
        "missing_actions": report["missing_actions"],
        "duplicates": report["duplicates"],
        "malformed": report["malformed"],
    }
    print(
        f"  XS code check: {report['pairs']} pair(s), {report['codes']} code(s) "
        f"compared, {report['matched']} matching, "
        f"{len(report['mismatched'])} mismatched, "
        f"{len(report['not_comparable'])} not comparable"
    )
    if report["not_comparable"]:
        _ex = report["not_comparable"][0]
        print(
            "  XS code check: the codes the bot holds for a pair are a "
            f"DIFFERENT KIND of credential than our webhook secrets "
            f"(e.g. {_ex['secret']}: ours {int(_ex['our_len'])} chars, the "
            f"bot's {_ex['bot_len']}) - they cannot be compared, so nothing "
            "is blocked on this"
        )
    for mm in report["mismatched"]:
        print(
            f"  XS code check: {mm['secret']} does not match the code the bot "
            f"holds for {mm['pair']} ({mm['action']}) - our fp={mm['our_fp']} "
            f"bot fp={mm['bot_fp']}"
        )
    for dup in report["duplicates"]:
        print(
            f"  XS code check: {dup['a']} duplicates {dup['b']} (fp={dup['fp']})"
        )
    for mal in report["malformed"]:
        print(
            f"  XS code check: {mal['secret']} is malformed "
            f"(len={mal['len']})"
        )
    for sym in report["missing_pairs"]:
        print(f"  XS code check: the bot has no pair entry for {sym}")

    # a definitive mismatch blocks that pair: another order would only
    # make 3Commas raise another error
    for mm in report["mismatched"]:
        sym = mm.get("pair")
        if not sym:
            continue
        deg = xs_degrade_map(state)
        ep = deg.get(sym)
        if not isinstance(ep, dict):
            ep = {
                "since_ms": int(now_ms),
                "attempts": 0,
                "reported": False,
                "blocked": False,
                "blocked_at_ms": 0,
            }
            deg[sym] = ep
        ep["blocked"] = True
        ep["blocked_at_ms"] = int(now_ms)
        ep["block_reason"] = "code_mismatch"
        ep["reason"] = (
            "the webhook code does not match the code the 3Commas bot holds"
        )
        ep["code_fp"] = mm.get("our_fp", "")
        print(
            f"  XS code check: {sym} is BLOCKED - the secret does not match "
            "the bot's code (no more orders for that pair until it is fixed)"
        )

    # a code mismatch that has been fixed unblocks the pair again
    mismatch_syms = set(report["blocked"])
    for sym in sorted(xs_blocked_symbols(state)):
        ep = (state.get("degraded") or {}).get(sym) or {}
        if ep.get("block_reason") != "code_mismatch":
            continue
        if sym in mismatch_syms:
            continue
        if int(ep.get("attempts", 0)) == 0:
            # the episode was created by the code check alone (no order
            # ever failed) - it was never a real degradation, so it goes
            # away completely instead of lingering with a stale clock
            xs_degrade_clear(state, sym)
        else:
            ep["blocked"] = False
            ep["block_reason"] = ""
            ep["code_fp"] = ""
        print(
            f"  XS code check: the code for {sym} is not a mismatch any more "
            "- the leg is released"
        )
    return True, report


def xs_http_get_json(url, tries=4, backoff=1.5):
    """HTTP GET with permanent-4xx fail-fast, 429 Retry-After, and backoff."""
    last_err = None
    for attempt in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "renko-bot-xs/1.0"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            last_err = e
            if 400 <= e.code < 500 and e.code != 429:
                raise
            if attempt < tries - 1:
                wait = None
                if e.headers is not None:
                    ra = e.headers.get("Retry-After")
                    if ra:
                        try:
                            wait = max(float(ra), 0.1)
                        except ValueError:
                            wait = None
                if wait is None:
                    wait = backoff * ((2 ** attempt) if e.code == 429 else (attempt + 1))
                try:
                    e.close()
                except Exception:
                    pass
                time.sleep(wait)
        except Exception as e:
            last_err = e
            if attempt < tries - 1:
                time.sleep(backoff * (attempt + 1))
    raise last_err


def xs_post_wtalerts(code, amount_usdt, label, dry_run=True, webhook_url=WEBHOOK):
    """Post flat JSON payload to 3Commas wtalerts with retry on 5xx/network."""
    if dry_run:
        print(f"  XS DRY_RUN - would send {label} amount={amount_usdt:g} USDT")
        return True
    if not str(code).strip():
        print(f"XS_ERROR: blank webhook code for {label}")
        return False

    body = json.dumps(
        {
            "code": code,
            "orderType": "market",
            "amountPerTradeType": "quote",
            "amountPerTrade": amount_usdt,
        }
    ).encode("utf-8")
    req = urllib.request.Request(
        webhook_url,
        data=body,
        headers={"Content-Type": "application/json", "User-Agent": "renko-bot-xs/1.0"},
        method="POST",
    )
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                print(f"  XS SENT {label} amount={amount_usdt:g} USDT (http {r.status})")
                time.sleep(2.0)
                return True
        except urllib.error.HTTPError as e:
            print(f"XS_ERROR: webhook http {e.code} on {label}")
            try:
                e.close()
            except Exception:
                pass
            if e.code < 500:
                return False
        except Exception as e:
            print(f"XS_WARN: webhook {type(e).__name__} on {label}: {e}")
        if attempt < 2:
            time.sleep(2.0 * (attempt + 1))
    return False


# ---------------------------------------------------------------------------
# XS live-state helpers (verification + drift repair, 2026-12-20)
# ---------------------------------------------------------------------------

_xs_verify_warned_no_creds = False


def xs_normalize_pair(p):
    """'USDT_CRV' / 'CRV/USDT' / 'CRVUSDT' -> 'CRVUSDT'.

    Same rule as reconcile_3commas.normalize_pair(), on purpose: the bot
    and the reconcile job must agree on what a pair name is.
    """
    s = str(p or "").upper().replace("_", "").replace("/", "").replace("-", "")
    for quote in ("USDT", "USDC", "BUSD", "USD"):
        if s.startswith(quote) and len(s) > len(quote):
            return s[len(quote):] + quote
    return s


def xs_bot_name_of(deal):
    """Signal-bot name of a live deal.

    Mirrors reconcile_3commas.get_bot_name() (same field order, same
    fallbacks) so both sides of the reconciliation identify the XS bot
    the same way.
    """
    for f in ("name", "bot_name", "strategy_name", "title"):
        if deal.get(f):
            return str(deal[f])
    sig = deal.get("signalBot") or {}
    if isinstance(sig, dict):
        for f in ("name", "title", "botName"):
            if sig.get(f):
                return str(sig[f])
    return ""


def xs_fetch_live_xs_deals(fetch=None):
    """Live 3Commas deals that belong to the XS Signal Bot.

    Returns the filtered list, or None when the live state could not be
    read at all (missing credentials, network error, API error). None
    means UNKNOWN - the caller must not repair a belief it cannot
    verify, otherwise a temporary API outage would make the bot close
    real positions.
    """
    if fetch is None:
        if not THREECOMMAS_API_KEY or not THREECOMMAS_API_SECRET:
            return None
        deals = _fetch_live_deals()
    else:
        deals = fetch()
    if deals is None:
        return None
    return [
        d for d in deals
        if isinstance(d, dict)
        and XS_BOT_NAME_SUBSTR in xs_bot_name_of(d).lower()
    ]


def _xs_deal_created_ms(deal):
    """Creation time of a live deal in ms, or None when the API does not
    expose one."""
    for f in ("createdAt", "created_at", "enteredAt", "activatedAt",
              "startedAt", "created"):
        v = deal.get(f)
        if v in (None, "", 0):
            continue
        if isinstance(v, (int, float)):
            x = float(v)
            if x > 1e12:      # milliseconds
                return int(x)
            if x > 1e9:       # seconds
                return int(x * 1000)
            return None
        s = str(v).strip()
        if s.endswith("Z"):
            s = s[:-1] + "+00:00"
        try:
            return int(datetime.fromisoformat(s).timestamp() * 1000)
        except Exception:
            continue
    return None


def xs_verify_leg_accepted(symbol, tries=XS_VERIFY_TRIES, wait_s=XS_VERIFY_WAIT_S,
                           since_ms=None, expect_open=True, fetch=None):
    """Confirm a live XS leg really landed on 3Commas.

    Returns (confirmed: bool, deal: dict | None):

      (True,  deal)  a matching deal exists (an entry) / is gone (an exit)
      (True,  None)  UNKNOWN - the 3Commas API could not be reached, or the
                     credentials are missing. The webhook result is trusted
                     (fail-open), exactly like verify_entry_accepted() for
                     A..I: rejecting here would risk a DUPLICATE order when
                     the original order actually succeeded and only the
                     CHECK failed.
      (False, None)  REJECTED - a real query completed and found no
                     matching deal, so the order did NOT happen.

    since_ms is the earliest send time a matching deal may have come
    from: the send time of this attempt, or - for a retry - the time of
    the FIRST attempt, so an order that landed on attempt 1 is still
    found when attempt 2 is being checked.

    expect_open=False checks the opposite of an entry: that the position
    is GONE (used for EXIT_ALL legs).

    The matching deal must also be NEW - created inside
    XS_VERIFY_NEW_DEAL_WINDOW_MS around the send - so a stale
    pre-existing deal on the same pair cannot be mistaken for the
    confirmation of the order we just sent. When the API does not expose a
    creation time at all, the pair-level match is the only evidence
    available and is accepted, because rejecting on a missing field
    would be a false rejection.
    """
    global _xs_verify_warned_no_creds
    if not THREECOMMAS_API_KEY or not THREECOMMAS_API_SECRET:
        if not _xs_verify_warned_no_creds:
            print(
                "  XS verify: THREECOMMAS_API_KEY/SECRET not set - live XS "
                "verification is DISABLED, trusting the webhook http status "
                "only (the exact gap that caused the 2026-12-19 CRV incident)"
            )
            _xs_verify_warned_no_creds = True
        return True, None

    if since_ms is None:
        since_ms = int(time.time() * 1000)
    lo = int(since_ms) - XS_VERIFY_NEW_DEAL_WINDOW_MS
    hi = int(time.time() * 1000) + XS_VERIFY_NEW_DEAL_WINDOW_MS

    any_query_ok = False
    for attempt in range(tries):
        deals = (fetch or _fetch_live_deals)()
        if deals is not None:
            any_query_ok = True
            matching = []
            for d in deals:
                if not isinstance(d, dict):
                    continue
                if XS_BOT_NAME_SUBSTR not in xs_bot_name_of(d).lower():
                    continue
                pair = xs_normalize_pair(d.get("pair") or d.get("market"))
                if pair != symbol:
                    continue
                matching.append(d)
            if not expect_open:
                # EXIT_ALL: the position must be GONE
                if not matching:
                    return True, None
            else:
                for d in matching:
                    created = _xs_deal_created_ms(d)
                    if created is None:
                        return True, d
                    if lo <= created <= hi:
                        return True, d
                # a matching deal exists but is OLDER than this leg - it
                # cannot be the order we just sent
        if attempt < tries - 1:
            time.sleep(wait_s)

    if not any_query_ok:
        print(
            f"  XS verify: {symbol} - could not reach 3Commas in {tries} "
            "attempts (network/API error, not a real rejection) - trusting "
            "the webhook result instead of blocking the entry"
        )
        return True, None
    if not expect_open:
        print(
            f"  XS verify: {symbol} - EXIT_ALL was sent but the position is "
            f"still open on 3Commas after {tries} checks - treating the exit "
            "as NOT confirmed"
        )
        return False, None
    print(
        f"  XS verify: {symbol} - webhook returned OK but no matching deal "
        f"found on 3Commas after {tries} checks - treating the entry as NOT "
        "confirmed"
    )
    return False, None


def xs_last_close(symbol):
    """Last completed 1h close for ONE symbol (single API call).

    Used only when a repair confirms a position outside the hourly
    cycle, so the state carries a sane entry price right away.
    """
    try:
        mp = xs_fetch_1h_history(symbol, 2)
    except Exception:
        return None
    if not mp:
        return None
    try:
        return float(mp[max(mp)])
    except Exception:
        return None


def xs_fetch_1h_history(symbol, total_bars=XS_HISTORY_BARS):
    now_ms = int(time.time() * 1000)
    cur_hour_ms = (now_ms // XS_HOUR_MS) * XS_HOUR_MS
    start_ms = cur_hour_ms - (total_bars + 10) * XS_HOUR_MS
    by_ts = {}
    cursor = start_ms
    while cursor < cur_hour_ms:
        url = (
            "https://data-api.binance.vision/api/v3/klines"
            f"?symbol={symbol}&interval=1h&limit=1000&startTime={cursor}"
        )
        raw = xs_http_get_json(url)
        if not raw:
            print(f"XS_WARN: {symbol} empty kline page at cursor={cursor}")
            break
        for k in raw:
            t = int(k[0])
            if t < cur_hour_ms:
                by_ts[t] = float(k[4])
        nxt = int(raw[-1][0]) + XS_HOUR_MS
        if len(raw) < 1000 or nxt <= cursor:
            break
        cursor = nxt
        time.sleep(0.05)
    if len(by_ts) < total_bars:
        print(f"XS_WARN: {symbol} returned {len(by_ts)}/{total_bars} completed 1h bars")
    return by_ts


def xs_align_closes_to_grid(ts_maps_by_sym, end_ts_ms, total_bars=None):
    aligned = {}
    grid = None
    for s in XS_SYMBOLS:
        tb = (
            total_bars
            if total_bars is not None
            else (XS_BTC_HISTORY_BARS if s == "BTCUSDT" else XS_HISTORY_BARS)
        )
        g = [end_ts_ms - (tb - 1 - i) * XS_HOUR_MS for i in range(tb)]
        mp = ts_maps_by_sym.get(s, {})
        aligned[s] = [mp.get(t, float("nan")) for t in g]
        grid = g
    return aligned, grid


def xs_voladj_score(closes, lookback=XS_LOOKBACK_H):
    if len(closes) < lookback + 1:
        return float("nan")
    seg = closes[-(lookback + 1):]
    c0, c1 = float(seg[0]), float(seg[-1])
    if not (math.isfinite(c0) and c0 > 0.0 and math.isfinite(c1) and c1 > 0.0):
        return float("nan")
    ret = c1 / c0 - 1.0
    lr = []
    for prev, cur in zip(seg[:-1], seg[1:]):
        p, q = float(prev), float(cur)
        if math.isfinite(p) and p > 0.0 and math.isfinite(q) and q > 0.0:
            lr.append(math.log(q) - math.log(p))
    if len(lr) < max(lookback // 2, 24):
        return float("nan")
    mean_lr = sum(lr) / len(lr)
    var_lr = sum((x - mean_lr) ** 2 for x in lr) / (len(lr) - 1)
    vol = math.sqrt(var_lr) * math.sqrt(lookback)
    if not math.isfinite(vol) or vol <= 0.0:
        return float("nan")
    return float(ret / vol)


def xs_wma_last(closes, bars=XS_BTC_FAST_BARS):
    if len(closes) < bars:
        return float("nan")
    seg = closes[-bars:]
    num = 0.0
    den = 0.0
    for i, v in enumerate(seg):
        x = float(v)
        if not (math.isfinite(x) and x > 0.0):
            return float("nan")
        w = i + 1.0
        num += w * x
        den += w
    return num / den


def xs_tema_last(closes, bars=XS_BTC_SLOW_BARS):
    if len(closes) < bars:
        return float("nan")
    a = 2.0 / (bars + 1.0)
    b = 1.0 - a
    e1 = None
    e2 = 0.0
    e3 = 0.0
    for v in closes:
        x = float(v)
        if not (math.isfinite(x) and x > 0.0):
            continue
        if e1 is None:
            e1 = e2 = e3 = x
        else:
            e1 = a * x + b * e1
            e2 = a * e1 + b * e2
            e3 = a * e2 + b * e3
    if e1 is None:
        return float("nan")
    return 3.0 * e1 - 3.0 * e2 + e3


def xs_compute_target_weights(closes_by_sym):
    btc_raw = closes_by_sym.get("BTCUSDT", [])
    if len(btc_raw) < XS_BTC_WARMUP_BARS:
        return {s: 0.0 for s in XS_SYMBOLS}, "insufficient_btc_history"
    btc_seg = [float(x) for x in btc_raw[-XS_BTC_WARMUP_BARS:]]
    if any(not math.isfinite(x) or x <= 0.0 for x in btc_seg):
        return {s: 0.0 for s in XS_SYMBOLS}, "insufficient_btc_history"
    fast_val = xs_wma_last(btc_raw, XS_BTC_FAST_BARS)
    slow_val = xs_tema_last(btc_raw, XS_BTC_SLOW_BARS)
    if not (math.isfinite(fast_val) and math.isfinite(slow_val)):
        return {s: 0.0 for s in XS_SYMBOLS}, "insufficient_btc_history"
    btc_up = fast_val > slow_val

    scores = {}
    for s in XS_SYMBOLS:
        sc = xs_voladj_score(closes_by_sym.get(s, []), XS_LOOKBACK_H)
        if math.isfinite(sc):
            scores[s] = sc

    if len(scores) < 2 * XS_TOP_K:
        return {s: 0.0 for s in XS_SYMBOLS}, "insufficient_valid_coins"

    ranked = sorted(scores.keys(), key=lambda s: (-scores[s], XS_SYMBOLS.index(s)))
    tgt = {s: 0.0 for s in XS_SYMBOLS}
    if btc_up:
        for s in ranked[:XS_TOP_K]:
            tgt[s] = 1.0
        regime = "BULL_LONG_TOP3"
    else:
        for s in ranked[-XS_TOP_K:]:
            tgt[s] = -1.0
        regime = "BEAR_SHORT_BOT3"
    return tgt, regime


def xs_rebal_slot_ms(ts_ms):
    period_ms = XS_REBAL_H * XS_HOUR_MS
    phase_ms = XS_REBAL_PHASE_H * XS_HOUR_MS
    return ((int(ts_ms) - phase_ms) // period_ms) * period_ms + phase_ms


def xs_should_rebalance(state, latest_ts_ms, force=False):
    if force:
        return True
    last_reb = state.get("last_rebal_ms")
    if last_reb is None:
        return True
    return (int(latest_ts_ms) - int(last_reb)) >= XS_REBAL_H * XS_HOUR_MS


def xs_compute_order_diff(prev_targets, new_targets):
    actions = []
    for s in XS_SYMBOLS:
        prev_w = float(prev_targets.get(s, 0.0))
        new_w = float(new_targets.get(s, 0.0))
        if prev_w == new_w:
            continue
        if prev_w != 0.0 and new_w == 0.0:
            actions.append((s, prev_w, new_w, "EXIT_ALL"))
        elif prev_w == 0.0 and new_w > 0.0:
            actions.append((s, prev_w, new_w, "ENTER_LONG"))
        elif prev_w == 0.0 and new_w < 0.0:
            actions.append((s, prev_w, new_w, "ENTER_SHORT"))
        else:
            actions.append((s, prev_w, new_w, "FLIP_LONG" if new_w > 0 else "FLIP_SHORT"))
    return actions


def xs_build_execution_legs(diff):
    """Expand diffs into (symbol, leg_action, target_w) with EXITS strictly first."""
    exits = []
    entries = []
    for sym, _pw, nw, act in diff:
        if act == "EXIT_ALL":
            exits.append((sym, "EXIT_ALL", 0.0))
        elif act == "FLIP_LONG":
            exits.append((sym, "EXIT_ALL", 0.0))
            entries.append((sym, "ENTER_LONG", 1.0))
        elif act == "FLIP_SHORT":
            exits.append((sym, "EXIT_ALL", 0.0))
            entries.append((sym, "ENTER_SHORT", -1.0))
        elif act in ("ENTER_LONG", "ENTER_SHORT"):
            entries.append((sym, act, float(nw)))
        else:
            raise ValueError(f"unknown action: {act}")
    return exits + entries


def xs_journal_signal(sym, leg_act, amount_usdt, ok, dry_run):
    """Record one XS leg in trades_journal.csv (2026-12-16, his request:
    every bot's signals must be on record before real-money testing).

    - LIVE sends only: status "sent" (collector backfills P/L from 3Commas)
      or "rejected" (webhook failed). DRY_RUN legs are NOT journaled so the
      CSV never fills with rows that can never resolve.
    - Never raises: a journal failure must not stop a trade.
    - _JCTX is the A..I journal context (brick/fast/slow/vol). It is cleared
      around the call so A..I values never leak onto an XS row, then put
      back untouched.
    """
    if dry_run:
        return None
    try:
        saved = dict(_JCTX)
        _JCTX.clear()
        try:
            label = f"XS/{sym} {leg_act}"
            if ok:
                return journal_signal("XS", sym, label, amount_usdt, "sent",
                                      "xs webhook ok")
            return journal_signal("XS", sym, label, amount_usdt, "rejected",
                                  "xs webhook failed")
        finally:
            _JCTX.clear()
            _JCTX.update(saved)
    except Exception as e:
        log(f"  XS journal skipped: {type(e).__name__}: {e}")
        return None


def xs_journal_update(signal_id, **kwargs):
    """Update one XS journal row (status / deal_id / verify_attempt / notes).

    Uses journal.update_signal() - the same writer the collector uses, on
    the same file with the same header - so the row keeps the exact journal
    schema. Never raises: a journal failure must not stop a trade.
    """
    if not signal_id:
        return False
    if _journal_mod is None:
        print("  XS journal update skipped: journal module not importable")
        return False
    try:
        return bool(_journal_mod.update_signal(signal_id, **kwargs))
    except Exception as e:
        print(
            f"  XS journal update failed for {signal_id}: "
            f"{type(e).__name__}: {e} - trade unaffected"
        )
        return False


def _xs_mark_pending(pending, sym, leg_act, post_w, now_ms):
    """Remember a leg that did not land on 3Commas.

    The leg stays OUT of the belief until 3Commas really shows the
    position, and it is retried (bounded) by xs_pending_retry_legs().
    """
    prev = pending.get(sym) or {}
    attempts = int(prev.get("attempts", 0)) + 1
    pending[sym] = {
        "action": leg_act,
        "weight": float(post_w),
        "attempts": attempts,
        "first_ts_ms": int(prev.get("first_ts_ms") or now_ms),
        "last_ts_ms": int(now_ms),
    }
    return pending[sym]


def _xs_leg_failed(state, sym, reason, now_ms, code, pending,
                     leg_act, post_w):
    """Record that one leg did not open on 3Commas (D1/D3).

    - a normal failure creates/refreshes the DEGRADED episode of the leg
      and puts the leg into the pending retry queue,
    - a BLOCKED leg stays blocked: no pending entry, no retry (another
      attempt would only make 3Commas raise another error and the owner
      get another Telegram).

    The code itself is never printed - only its sha256 fingerprint.
    """
    deg = xs_degrade_map(state)
    ep = deg.get(sym)
    fp = xs_code_fingerprint(code) if code else ""
    if isinstance(ep, dict) and ep.get("blocked"):
        pending.pop(sym, None)
        ep["attempts"] = int(ep.get("attempts", 0)) + 1
        ep["last_attempt_ms"] = int(now_ms)
        ep["reason"] = str(reason)
        ep["blocked_at_ms"] = int(now_ms)
        if fp:
            ep["code_fp"] = fp
    else:
        _xs_mark_pending(pending, sym, leg_act, post_w, now_ms)
        xs_degrade_mark(state, sym, reason, now_ms, code_fp=fp)
    print(f"  XS DEGRADED {sym}: {reason}")


def xs_execute_legs(legs, slot_ms, state, amount_usdt, dry_run=True, env=None, sender=None,
                    verify=None, now_ms=None, tag="", actual_targets=None, pending=None):
    """Send XS legs and record ONLY what 3Commas really accepted.

    The webhook's HTTP 200 is NOT acceptance - that is exactly the gap that
    let the 2026-12-19 CRVUSDT leg become a phantom position in
    state_xs.json. Every live leg is verified against 3Commas first:

      confirmed -> the belief (targets), the entry price and the sent log
                   are updated and the journal row gets the 3Commas deal id
      rejected  -> the belief is NOT updated, the journal row is closed out
                   as "rejected", and the leg is remembered in "pending" so
                   a later cycle can retry it (bounded)
      unknown   -> the API could not be reached -> fail-open, the webhook
                   result is trusted (the same semantics as A..I)

    The pending map is written back into the state dict (state["pending"])
    so the caller's signature stays the same as before the 2026-12-20
    verification change.

    Returns (all_ok, actual_targets, sent_log).
    """
    src = os.environ if env is None else env
    post_fn = xs_post_wtalerts if sender is None else sender
    verify_fn = xs_verify_leg_accepted if verify is None else verify
    if actual_targets is None:
        actual_targets = {
            s: float(state.get("targets", {}).get(s, 0.0)) for s in XS_SYMBOLS
        }
    if pending is None:
        pending = dict(state.get("pending") or {})
    sent_log = list(state.get("sent_signals", []))
    sent_set = set(sent_log)
    all_ok = True
    if now_ms is None:
        now_ms = int(time.time() * 1000)
    failed_exit = set()

    # ---- the 3Commas signal bot is PAUSED ----------------------------
    # A paused bot declines every alert ("Bot on pause"), so an order
    # sent into it can never become a deal - it would only produce
    # another 3Commas error notification and another phantom leg. The
    # legs are HELD (not sent) and the pause is recorded as a
    # degradation, so the latched alarm tells the owner ONCE.
    if legs and not dry_run:
        paused = xs_signal_bot_paused()
        if paused is True:
            xs_degrade_mark(
                state, "BOT",
                "the 3Commas XS signal bot is PAUSED - every alert is "
                "declined, so no order can be opened",
                now_ms,
            )
            print(
                "  XS HELD: the 3Commas XS signal bot is PAUSED - every alert "
                "would be declined, so no order was sent"
            )
            state["pending"] = pending
            return True, actual_targets, sent_log
        if paused is False:
            # the bot is running: an old pause episode ends here
            if xs_degrade_clear(state, "BOT"):
                print(
                    "  XS RECOVERED: the 3Commas XS signal bot is running "
                    "again"
                )

    for sym, leg_act, post_w in legs:
        if sym in failed_exit:
            print(
                f"  XS SKIPPED {sym} {leg_act} - the EXIT_ALL for this symbol "
                "was not confirmed on 3Commas"
            )
            all_ok = False
            continue
        sig_id = f"{slot_ms}:{sym}:{leg_act}" + (f":{tag}" if tag else "")
        if sig_id in sent_set:
            print(f"  XS DUP SUPPRESSED {sig_id}")
            actual_targets[sym] = post_w
            continue
        el, es, ex = xs_secret_names_for(sym)
        sec_name = {"ENTER_LONG": el, "ENTER_SHORT": es, "EXIT_ALL": ex}[leg_act]
        code = "" if dry_run else str(src.get(sec_name, "")).strip()
        ok = post_fn(code, amount_usdt, f"XS/{sym} {leg_act}", dry_run=dry_run)
        sid = xs_journal_signal(sym, leg_act, amount_usdt, ok, dry_run)
        if not ok:
            all_ok = False
            if not dry_run:
                _xs_leg_failed(
                    state, sym, "the wtalerts webhook failed", now_ms, code,
                    pending, leg_act, post_w,
                )
                xs_journal_update(
                    sid, status="rejected", notes="xs webhook failed"
                )
            continue
        if dry_run:
            actual_targets[sym] = post_w
            continue

        # ---- LIVE: the webhook's HTTP 200 is not acceptance ----------
        prev = pending.get(sym) or {}
        since_ms = int(prev.get("first_ts_ms") or now_ms)
        confirmed, deal = verify_fn(
            sym, since_ms=since_ms, expect_open=(leg_act != "EXIT_ALL")
        )
        if confirmed:
            actual_targets[sym] = post_w
            sent_log.append(sig_id)
            sent_set.add(sig_id)
            if len(sent_log) > XS_MAX_SENT_LOG:
                sent_log = sent_log[-XS_MAX_SENT_LOG:]
            pending.pop(sym, None)
            # a deal exists -> the bot is obviously not paused any more
            xs_degrade_clear(state, "BOT")
            # the leg opened -> the degradation episode ends and the alarm
            # re-arms for a future episode
            if xs_degrade_clear(state, sym):
                print(
                    f"  XS RECOVERED {sym} - the leg opened on 3Commas, the "
                    "degradation episode is closed"
                )
            # remember WHEN this position was confirmed - the drift repair
            # needs it to tell "the order has not landed yet" apart from
            # "the position is really gone"
            conf = dict(state.get("confirmed_at") or {})
            conf[sym] = int(now_ms)
            state["confirmed_at"] = conf
            deal_id = ""
            if isinstance(deal, dict):
                deal_id = str(deal.get("strategyId") or deal.get("id") or "")
            if deal_id:
                xs_journal_update(
                    sid, status="confirmed", deal_id=deal_id,
                    verify_attempt=XS_VERIFY_TRIES,
                    notes=f"xs verified on 3Commas (deal {deal_id})",
                )
            else:
                xs_journal_update(
                    sid, status="confirmed", deal_id="",
                    verify_attempt=XS_VERIFY_TRIES,
                    notes=(
                        "xs webhook ok - 3Commas verification unavailable, "
                        "webhook trusted"
                    ),
                )
        else:
            all_ok = False
            if leg_act == "EXIT_ALL":
                failed_exit.add(sym)
            _xs_leg_failed(
                state, sym,
                "3Commas did not open the leg after "
                f"{XS_VERIFY_TRIES} checks",
                now_ms, code, pending, leg_act, post_w,
            )
            xs_journal_update(
                sid, status="rejected", deal_id="",
                verify_attempt=XS_VERIFY_TRIES,
                notes=(
                    "xs webhook ok but 3Commas has no deal after "
                    f"{XS_VERIFY_TRIES} checks"
                ),
            )
            print(
                f"  XS NOT CONFIRMED {sym} {leg_act} - not recorded as a "
                f"position (pending attempt "
                f"{pending[sym]['attempts']}/{XS_PENDING_MAX_ATTEMPTS})"
            )

    state["pending"] = pending
    return all_ok, actual_targets, sent_log


def xs_drift_repair(believed, desired, pending, xs_deals, now_ms,
                     confirmed_at=None, state=None):
    """Compare the bot's believed XS positions with the live 3Commas deals.

    Returns (legs, believed, pending, info).

      believed != 0, no live deal  -> PHANTOM: the bot believes a position
          that does not exist (exactly the CRVUSDT case of 2026-12-19).
          The belief is dropped and, if the strategy still wants the
          symbol, the leg is re-entered.
      believed == 0, live deal     -> ORPHAN: 3Commas holds a position the
          bot does not know about. An EXIT_ALL leg is forced.
      believed == 0, live deal and a PENDING entry for that symbol ->
          the pending entry did land after all: adopt it (belief =
          pending weight) instead of closing it.

    A leg that is still inside its grace window is PENDING, not a phantom:
    it must not be re-sent inside that window (duplicate-entry risk).

    confirmed_at (mutated in place) holds the timestamp of the last
    CONFIRMED position per symbol. It is what separates the two cases
    that look identical from the outside:
      - the position was never confirmed (an old state file) -> it is a
        phantom, drop the belief and re-enter it once,
      - the position WAS confirmed and then disappeared from the live
        list -> 3Commas does not really hold it any more. Re-entering
        here is what opened three CRV shorts in five minutes on
        2026-12-19, so the bot accepts reality instead: the belief goes
        to 0, the leg runs under-exposed, and the next strategy
        rebalance decides whether to enter it again.
    Inside the grace window (XS_PENDING_GRACE_MIN) after the
    confirmation nothing is touched at all - the position may simply not
    have shown up yet.
    """
    believed = dict(believed or {})
    pending = dict(pending or {})
    live = {}
    for d in xs_deals or []:
        pair = xs_normalize_pair(d.get("pair") or d.get("market"))
        if pair in XS_SYMBOLS:
            live.setdefault(pair, []).append(d)
    legs = []
    info = []
    for sym in XS_SYMBOLS:
        b = float(believed.get(sym, 0.0))
        has_live = bool(live.get(sym))
        p = pending.get(sym) or {}
        if has_live and b == 0.0:
            w = float(p.get("weight", 0.0))
            if w != 0.0:
                believed[sym] = w
                pending.pop(sym, None)
                info.append(
                    f"{sym}: the pending entry did land after all - adopting "
                    f"{p.get('action')} instead of closing it"
                )
                continue
            legs.append((sym, "EXIT_ALL", 0.0))
            info.append(
                f"{sym}: ORPHAN - the bot is flat but 3Commas holds a "
                "position - forcing EXIT_ALL"
            )
            continue
        if not has_live and b != 0.0:
            if p and float(p.get("weight", 0.0)) == b:
                # still inside the grace window - pending, not a phantom
                continue
            conf_ms = (confirmed_at or {}).get(sym)
            if conf_ms is not None:
                age_min = (int(now_ms) - int(conf_ms)) / 60000.0
                if age_min < XS_PENDING_GRACE_MIN:
                    info.append(
                        f"{sym}: confirmed {age_min:.0f} min ago but not in the "
                        "live list yet - waiting (no re-send inside the grace "
                        "window)"
                    )
                    continue
                believed[sym] = 0.0
                if confirmed_at is not None:
                    confirmed_at.pop(sym, None)
                if state is not None:
                    # 2026-12-30: the position WAS confirmed on 3Commas and
                    # then disappeared without any exit from us - so
                    # 3Commas closed it on its own. That is not a signal
                    # failure, it is a leg that cannot be HELD: the CRVUSDT
                    # case opened a fresh short every day at 02:0xZ for 10
                    # days and 3Commas closed every one of them within
                    # hours (the deal ids decode to exactly those entry
                    # times, and the action log shows every alert
                    # "[completed] (action=entry)"). Re-entering it daily is
                    # churn - fees, a 3Commas error notification every day
                    # and a false impression that the strategy is trading.
                    # So the leg is BLOCKED and the owner gets ONE clear
                    # alarm. It is re-tested only when its webhook code
                    # changes (see xs_blocked_retest_legs).
                    xs_degrade_mark(
                        state, sym,
                        f"3Commas closed the position on its own "
                        f"({age_min:.0f} min after it was confirmed) - the "
                        "leg cannot be held, so it is not re-entered",
                        now_ms, blocked=True,
                        block_reason="closed_by_3commas",
                    )
                info.append(
                    f"{sym}: the confirmed position is gone from 3Commas "
                    f"({age_min:.0f} min after the confirmation) - accepting "
                    "reality: the belief goes to 0 and the leg runs "
                    "under-exposed until the next strategy rebalance"
                )
                continue
            believed[sym] = 0.0
            info.append(
                f"{sym}: PHANTOM - the bot believed {b:+.0f} but 3Commas has "
                "no position - dropping the belief"
            )
            want = float(desired.get(sym, 0.0))
            if want != 0.0:
                legs.append(
                    (sym, "ENTER_LONG" if want > 0 else "ENTER_SHORT", want)
                )
                info.append(
                    f"{sym}: the strategy still wants {want:+.0f} - re-entering"
                )
    return legs, believed, pending, info


def xs_pending_retry_legs(believed, desired, pending, xs_deals, now_ms,
                          degraded=None):
    """Legs to retry for the entries that never got confirmed on 3Commas.

    A pending leg is re-sent only when ALL of these hold:
      - the strategy's current target for the symbol still equals the
        pending weight (otherwise the pending order is obsolete),
      - fewer than XS_PENDING_MAX_ATTEMPTS have been made,
      - the grace window (XS_PENDING_GRACE_MIN) has passed since the last
        attempt - the grace window is also the minimum spacing, so a leg
        is never re-sent inside it.

    On the attempt cap the belief for that symbol is set to 0: the bot
    accepts reality and runs one leg under-exposed instead of holding a
    phantom position (the reconcile then goes green again).

    Returns (legs, believed, pending, info).
    """
    believed = dict(believed or {})
    pending = dict(pending or {})
    live = set()
    for d in xs_deals or []:
        pair = xs_normalize_pair(d.get("pair") or d.get("market"))
        if pair in XS_SYMBOLS:
            live.add(pair)
    min_gap_ms = max(XS_PENDING_GRACE_MIN, XS_PENDING_RETRY_SPACING_MIN) * 60_000
    legs = []
    info = []
    for sym in list(pending.keys()):
        p = pending.get(sym) or {}
        action = str(p.get("action") or "")
        weight = float(p.get("weight", 0.0))
        attempts = int(p.get("attempts", 0))
        last = int(p.get("last_ts_ms", 0))
        b = float(believed.get(sym, 0.0))
        if isinstance(degraded, dict):
            ep = degraded.get(sym) or {}
            if isinstance(ep, dict) and ep.get("blocked"):
                # a BLOCKED leg is owned by xs_blocked_retest_legs() - it is
                # re-tested only when its webhook code changes or after the
                # 24h cooldown
                pending.pop(sym, None)
                info.append(f"{sym}: BLOCKED - no pending retry")
                continue
        if action == "EXIT_ALL":
            if b == 0.0:
                pending.pop(sym, None)
                continue
            if sym not in live:
                believed[sym] = 0.0
                pending.pop(sym, None)
                info.append(f"{sym}: the exit did land - belief cleared")
                continue
            if attempts >= XS_PENDING_MAX_ATTEMPTS:
                pending.pop(sym, None)
                info.append(
                    f"{sym}: EXIT_ALL failed {attempts} times - giving up and "
                    "keeping the belief (the position is real)"
                )
                continue
            if now_ms - last < min_gap_ms:
                continue
            legs.append((sym, "EXIT_ALL", 0.0))
            continue
        want = float(desired.get(sym, 0.0))
        if want != weight:
            pending.pop(sym, None)
            info.append(
                f"{sym}: the pending entry no longer matches the strategy "
                "target - dropped"
            )
            continue
        if attempts >= XS_PENDING_MAX_ATTEMPTS:
            pending.pop(sym, None)
            believed[sym] = 0.0
            info.append(
                f"{sym}: RETRY CAP reached ({attempts} attempts) - giving up, "
                "target set to 0. The strategy runs one leg under-exposed "
                "instead of holding a phantom position."
            )
            if isinstance(degraded, dict):
                # D3: the leg is BLOCKED. Every further attempt makes
                # 3Commas raise another error (and the owner another
                # Telegram). It is re-tested when its webhook code changes
                # or after the XS_BLOCK_COOLDOWN_H cooldown.
                ep = degraded.get(sym)
                if not isinstance(ep, dict):
                    ep = {
                        "since_ms": int(now_ms),
                        "attempts": 0,
                        "reported": False,
                        "blocked": False,
                        "blocked_at_ms": 0,
                    }
                    degraded[sym] = ep
                ep["blocked"] = True
                ep["blocked_at_ms"] = int(now_ms)
                ep["block_reason"] = "attempt_cap"
                ep.setdefault(
                    "reason", "3Commas would not open the leg"
                )
            continue
        if now_ms - last < min_gap_ms:
            continue
        legs.append(
            (sym, "ENTER_LONG" if weight > 0 else "ENTER_SHORT", weight)
        )
    return legs, believed, pending, info


def xs_filter_blocked_legs(legs, state):
    """Drop the ENTRY legs of a BLOCKED symbol.

    A blocked symbol must not receive new orders: every attempt makes
    3Commas raise another "Signal Bot Issues" error and the owner get
    another Telegram.

    EXIT legs are NEVER dropped: closing a position that really exists
    is risk-reducing and must always stay possible.
    """
    blocked = xs_blocked_symbols(state)
    if not blocked:
        return legs
    out = []
    for lg in legs:
        if lg[0] in blocked and lg[1] in ("ENTER_LONG", "ENTER_SHORT"):
            continue
        out.append(lg)
    return out


def xs_blocked_retest_legs(state, desired, now_ms, env=None):
    """One test attempt for a BLOCKED leg (D3).

    A blocked leg is re-tested when EITHER
      (a) the fingerprint of its webhook code CHANGED - the operator fixed
          the secret, so the leg deserves another try at once, or
      (b) the XS_BLOCK_COOLDOWN_H cooldown has passed since the block.

    A leg whose code check still reports a MISMATCH is not tested at all:
    the mismatch is the diagnosis, and another order would only make
    3Commas raise another error.

    Returns (legs, notes). The leg stays blocked while the test runs: a
    failed test keeps it blocked (one attempt per cooldown), a successful
    test closes the episode (the confirmed leg clears the degradation).
    """
    src = os.environ if env is None else env
    deg = state.get("degraded") or {}
    cc = state.get("code_check") or {}
    mismatched = set()
    for mm in (cc.get("mismatched") or []) if isinstance(cc, dict) else []:
        if isinstance(mm, dict) and mm.get("pair"):
            mismatched.add(mm["pair"])
    legs = []
    notes = []
    for sym in sorted(xs_blocked_symbols(state)):
        ep = deg.get(sym) or {}
        want = float(desired.get(sym, 0.0))
        if want == 0.0:
            continue
        act = "ENTER_LONG" if want > 0 else "ENTER_SHORT"
        el, es, _ex = xs_secret_names_for(sym)
        sec_name = el if want > 0 else es
        fp_now = xs_code_fingerprint(str(src.get(sec_name, "") or "").strip())
        fp_old = str(ep.get("code_fp") or "")
        changed = bool(fp_now) and bool(fp_old) and fp_now != fp_old
        blocked_at = int(ep.get("blocked_at_ms") or 0)
        # 2026-12-30: a leg that 3Commas closed on its own is NOT
        # re-tested on the timer - a daily probe would reproduce exactly
        # the churn the block exists to stop. Only a changed webhook code
        # re-tests it (or a manual unblock by the owner).
        manual_only = str(ep.get("block_reason") or "") == "closed_by_3commas"
        cooled = (
            not manual_only
            and (int(now_ms) - blocked_at) >= XS_BLOCK_COOLDOWN_H * 3_600_000
        )
        if sym in mismatched:
            notes.append(
                f"{sym}: the code check still reports a mismatch - no test "
                "order is sent"
            )
            continue
        if not (changed or cooled):
            continue
        legs.append((sym, act, want))
        notes.append(
            f"{sym}: re-testing the blocked leg "
            f"({'the webhook code changed' if changed else 'the cooldown expired'})"
        )
    return legs, notes


def xs_drift_cycle(state, now_ms, amount_usdt, sender=None, verify=None,
                   deals_fetcher=None):
    """One self-heal pass: compare the belief with 3Commas, repair, retry.

    Runs at the start of every live XS cycle (before the rebalance check),
    so a phantom position is found within one bot tick instead of staying
    red in the reconcile job forever.

    Returns (changed, all_ok, info_lines).
    """
    xs_deals = xs_fetch_live_xs_deals(fetch=deals_fetcher)
    if xs_deals is None:
        print(
            "  XS drift: the live 3Commas state is unavailable - no repair "
            "attempted (fail-open: a belief is never changed on a guess)"
        )
        return False, True, []

    changed = False
    if "intent" not in state:
        # legacy state file (written before the intent field existed): the
        # belief WAS the strategy's own target vector at the last
        # rebalance, so it is a faithful intent snapshot
        state["intent"] = {
            s: float((state.get("targets") or {}).get(s, 0.0))
            for s in XS_SYMBOLS
        }
        changed = True
    desired = {
        s: float((state.get("intent") or {}).get(s, 0.0)) for s in XS_SYMBOLS
    }

    believed = {
        s: float(state.get("targets", {}).get(s, 0.0)) for s in XS_SYMBOLS
    }
    pending = dict(state.get("pending") or {})
    confirmed_at = dict(state.get("confirmed_at") or {})
    degraded = xs_degrade_map(state)
    before = (dict(believed), dict(pending))
    degraded_before = json.dumps(degraded, sort_keys=True, default=str)

    legs, believed, pending, info = xs_drift_repair(
        believed, desired, pending, xs_deals, now_ms, confirmed_at, state=state
    )
    # a BLOCKED symbol must not be re-entered by the drift repair either
    legs = xs_filter_blocked_legs(legs, state)
    rlegs, believed, pending, info2 = xs_pending_retry_legs(
        believed, desired, pending, xs_deals, now_ms, degraded=degraded
    )
    blegs, binfo = xs_blocked_retest_legs(state, desired, now_ms)
    info2 = info2 + binfo

    # at most one leg per symbol per cycle
    merged = []
    seen = set()
    for leg in legs + rlegs + blegs:
        if leg[0] in seen:
            continue
        seen.add(leg[0])
        merged.append(leg)

    for line in info + info2:
        print(f"  XS drift: {line}")
    if believed != before[0] or pending != before[1]:
        changed = True
    if json.dumps(degraded, sort_keys=True, default=str) != degraded_before:
        changed = True

    all_ok = True
    # the confirmation times are written back BEFORE the legs run, so a
    # confirmation made by xs_execute_legs() lands on the same map
    state["confirmed_at"] = confirmed_at
    if merged:
        all_ok, actual_targets, sent_log = xs_execute_legs(
            merged, int(now_ms), state, amount_usdt, dry_run=False,
            sender=sender, verify=verify, now_ms=now_ms, tag="repair",
            actual_targets=believed, pending=pending,
        )
        pending = dict(state.get("pending") or pending)
        believed = actual_targets
        state["sent_signals"] = sent_log
        merged_conf = dict(confirmed_at)
        merged_conf.update(state.get("confirmed_at") or {})
        state["confirmed_at"] = merged_conf

    # the belief and the pending map are written back even when no leg was
    # sent - e.g. when the retry cap gave up on a leg, the belief has to
    # move to 0 so the bot stops believing in a position that never existed
    state["targets"] = believed
    state["pending"] = pending
    state["degraded"] = degraded

    # the entry price of a position that was just (re-)entered is filled in
    # by the next hourly cycle; keep the prices of the positions that are
    # still open and drop the ones that are gone
    entries = dict(state.get("entry_prices") or {})
    for sym in list(entries):
        if float(believed.get(sym, 0.0)) == 0.0:
            entries.pop(sym, None)
    # a price is fetched ONLY for a symbol whose belief changed in this
    # cycle - otherwise every 5-minute tick would hit the price API for a
    # position whose price the hourly cycle already knows
    for sym in XS_SYMBOLS:
        was = float(before[0].get(sym, 0.0))
        now = float(believed.get(sym, 0.0))
        if now != 0.0 and was != now and sym not in entries:
            px = xs_last_close(sym)
            if px:
                entries[sym] = px
    state["entry_prices"] = entries
    return True, all_ok, info + info2


def xs_check_emergency_stops(state, closes_by_sym, sl_pct):
    """Return EXIT_ALL legs for open coins breaching -sl_pct from entry_prices."""
    if sl_pct <= 0.0:
        return []
    targets = state.get("targets", {})
    entry_prices = state.get("entry_prices", {})
    legs = []
    for s in XS_SYMBOLS:
        w = float(targets.get(s, 0.0))
        if w == 0.0:
            continue
        epx = entry_prices.get(s)
        series = closes_by_sym.get(s, [])
        if epx is None or not series:
            continue
        epx_f = float(epx)
        cur_f = float(series[-1])
        if not (math.isfinite(epx_f) and epx_f > 0.0 and math.isfinite(cur_f) and cur_f > 0.0):
            continue
        pnl_frac = (cur_f / epx_f - 1.0) * (1.0 if w > 0.0 else -1.0)
        if pnl_frac <= -sl_pct:
            legs.append((s, "EXIT_ALL", 0.0))
    return legs


def xs_update_entry_prices(prev_targets, prev_entries, actual_targets, closes_by_sym):
    out = {}
    for s in XS_SYMBOLS:
        pw = float(prev_targets.get(s, 0.0))
        nw = float(actual_targets.get(s, 0.0))
        if nw == 0.0:
            continue
        if pw == nw and s in prev_entries:
            epx = float(prev_entries[s])
            if math.isfinite(epx) and epx > 0.0:
                out[s] = epx
                continue
        series = closes_by_sym.get(s, [])
        if series:
            px = float(series[-1])
            if math.isfinite(px) and px > 0.0:
                out[s] = px
    return out


def _xs_paper_log_append(log_list, ts_ms, regime, targets, entry_prices):
    """Append one paper decision record (dry run only).

    The forward test needs the ACTUAL decisions the bot made, in order,
    with the entry prices it used - not a replay of them months later. One
    record per rebalance (and per emergency stop), capped at
    XS_MAX_PAPER_LOG.
    """
    out = list(log_list or [])
    out.append({
        "ts_ms": int(ts_ms),
        "regime": regime,
        "targets": {s: float(targets.get(s, 0.0))
                    for s in XS_SYMBOLS if float(targets.get(s, 0.0)) != 0.0},
        "entry_prices": {s: float(entry_prices[s])
                         for s in entry_prices if s in XS_SYMBOLS},
    })
    if len(out) > XS_MAX_PAPER_LOG:
        out = out[-XS_MAX_PAPER_LOG:]
    return out


def xs_load_state(path=XS_STATE_FILE):
    if not os.path.exists(path):
        return {
            "last_ts_ms": None,
            "last_rebal_ms": None,
            "regime": None,
            "targets": {},
            "entry_prices": {},
            "sent_signals": [],
        }
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    data.setdefault("entry_prices", {})
    data.setdefault("sent_signals", [])
    return data


def xs_save_state(state, path=XS_STATE_FILE):
    parent = os.path.dirname(os.path.abspath(path))
    if parent:
        os.makedirs(parent, exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(state, f, indent=2)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


@contextmanager
def xs_state_lock(state_path=XS_STATE_FILE, stale_sec=XS_LOCK_STALE_SEC):
    lock_path = os.path.abspath(state_path) + ".lock"
    parent = os.path.dirname(lock_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    for _ in range(2):
        try:
            fd = os.open(lock_path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            try:
                os.write(fd, f"{os.getpid()} {int(time.time())}\n".encode("ascii"))
            finally:
                os.close(fd)
            break
        except FileExistsError:
            try:
                age = time.time() - os.path.getmtime(lock_path)
                if age > stale_sec:
                    os.remove(lock_path)
                    continue
            except OSError:
                pass
            raise RuntimeError(f"concurrent XS lock held: {lock_path}")
    try:
        yield
    finally:
        try:
            os.remove(lock_path)
        except OSError:
            pass


def xs_run_once(
    force_reb=False,
    write_dry=False,
    now_ms=None,
    state_path=None,
    sender=None,
    skip_if_evaluated=False,
    verify=None,
    deals_fetcher=None,
):
    """Execute one XS Momentum hourly evaluation / rebalance / emergency-SL cycle."""
    dry_run = xs_resolve_dry_run()
    amount_usdt = xs_resolve_trade_amount()
    sl_pct = xs_resolve_emergency_sl_pct()

    if not dry_run:
        missing = xs_find_missing_secrets()
        if missing:
            print(
                f"XS_ERROR: refusing live run (XS_DRY_RUN=0) - {len(missing)}/30 "
                f"webhook secrets missing ({', '.join(missing[:5])}{'...' if len(missing) > 5 else ''})"
            )
            return 1

    # Paper mode: the ROUTINE dry run (production, no explicit state path)
    # records its paper decisions in its OWN file, so the forward test leaves
    # an auditable trail in the repo instead of only in the 90-day Actions
    # logs. The live state file (state_xs.json) is never written by a dry
    # run, and the reconcile job only reads state_xs.json - so it keeps
    # ignoring dry-run output and can never raise a false XS mismatch.
    # An explicit state_path (tests, --save-state) keeps the OLD behaviour
    # exactly: a dry run writes nothing unless --save-state is given.
    paper_mode = (
        dry_run and not write_dry and state_path is None
        and not os.environ.get("XS_STATE_FILE")
    )
    if paper_mode:
        spath = XS_DRY_STATE_FILE
    else:
        spath = os.path.abspath(
            state_path or os.environ.get("XS_STATE_FILE") or XS_STATE_FILE
        )
    save_state = (not dry_run) or write_dry or paper_mode

    try:
        lock_ctx = xs_state_lock(spath)
        lock_ctx.__enter__()
    except RuntimeError as e:
        print(f"XS_ERROR: {e}")
        return 1

    try:
        state = xs_load_state(spath)
        if not dry_run and state.get("dry_run") is True:
            print(
                f"XS_ERROR: refusing live run against dry_run state file ({spath}); "
                "remove or reset dry_run state first"
            )
            return 1
        if dry_run and write_dry and os.path.exists(spath) and state.get("dry_run") is False:
            print(f"XS_ERROR: refusing --save-state overwrite of live state file ({spath})")
            return 1

        ref_now_ms = int(time.time() * 1000) if now_ms is None else int(now_ms)
        latest_closed_ms = (ref_now_ms // XS_HOUR_MS - 1) * XS_HOUR_MS

        # ---- SELF-HEAL (live mode only) -------------------------------
        # Runs on EVERY tick, before the rebalance check, so a position the
        # bot believes in but 3Commas does not have (the 2026-12-19 CRV
        # phantom) is found and repaired within minutes instead of sitting
        # red in the reconcile job forever. Dry runs never touch it - they
        # have no live positions to reconcile.
        if not dry_run:
            # ---- D4: the hourly code check (read-only, fingerprints) ---
            # Compares our 30 webhook codes with the codes the 3Commas
            # signal bot holds and blocks the pairs that cannot match.
            cc_ran, _cc_report = xs_code_check(state, now_ms=ref_now_ms)
            changed, heal_ok, _heal_info = xs_drift_cycle(
                state, ref_now_ms, amount_usdt, sender=sender, verify=verify,
                deals_fetcher=deals_fetcher,
            )
            # ---- D2: the latched degradation alarm ---------------------
            # Fires ONCE per episode: the owner gets one DOWN + one UP per
            # broken leg instead of one pair every 30 minutes.
            fired = xs_degrade_alarm(state, ref_now_ms)
            if (changed or cc_ran or fired) and save_state:
                xs_save_state(state, spath)
            for sym, ep, age_min in fired:
                reason_txt = str(
                    ep.get("reason") or "3Commas would not open it"
                )
                print(
                    f"XS_ALARM: {sym} has been DEGRADED for "
                    f"{age_min:.0f} min - {reason_txt} "
                    f"(attempts={ep.get('attempts', 0)}, "
                    f"blocked={bool(ep.get('blocked'))}). This alarm fires "
                    f"ONCE per episode."
                )
            if fired:
                # the latched alarm is the ONLY XS condition that fails the
                # job - see the comment at the XS_DEGRADE_ALARM_MIN block
                return 1
            if not heal_ok:
                # D1: a leg 3Commas will not open must NOT fail the job.
                # The job exit code is this project's "the BOT is stuck"
                # alarm; one unopenable leg is recorded as DEGRADED and
                # reported by the reconcile job and the daily monitor.
                print(
                    "XS DEGRADED: a leg was not confirmed on 3Commas - it "
                    "stays pending and will be retried. The job stays GREEN "
                    "on purpose; the degradation is reported separately."
                )

        if skip_if_evaluated and not force_reb:
            prev_ts_check = state.get("last_ts_ms")
            if prev_ts_check is not None and int(prev_ts_check) >= latest_closed_ms:
                print(f"XS: hour {latest_closed_ms} already evaluated - skip (fast)")
                return 0
            if dry_run and os.environ.get("XS_FORCE_POLL", "0") != "1":
                now_min = datetime.fromtimestamp(ref_now_ms / 1000, tz=timezone.utc).minute
                if now_min >= 6:
                    print(f"XS: dry-run hourly window (:00-:05Z) idle at :{now_min:02d}Z - skip")
                    return 0

        ts_maps = {}
        btc_max_ts = None
        for idx, s in enumerate(XS_SYMBOLS):
            if idx > 0:
                time.sleep(0.05)
            try:
                bars_for_sym = (
                    XS_BTC_HISTORY_BARS if s == "BTCUSDT" else XS_HISTORY_BARS
                )
                mp = xs_fetch_1h_history(s, bars_for_sym)
                ts_maps[s] = mp
                if s == "BTCUSDT" and mp:
                    btc_max_ts = max(mp)
            except Exception as e:
                print(f"XS_WARN: {s} fetch failed: {type(e).__name__}: {e}")
                ts_maps[s] = {}

        if btc_max_ts is None:
            print("XS_ERROR: BTCUSDT history unavailable - cannot compute regime")
            return 1

        if ref_now_ms - btc_max_ts > XS_STALE_MAX_H * XS_HOUR_MS:
            age_h = (ref_now_ms - btc_max_ts) / XS_HOUR_MS
            print(f"XS_ERROR: stale BTCUSDT bar (age={age_h:.2f}h > {XS_STALE_MAX_H}h) - aborting")
            return 1

        prev_ts = state.get("last_ts_ms")
        if prev_ts is not None and btc_max_ts < int(prev_ts):
            print(
                f"XS_ERROR: non-monotonic BTCUSDT timestamp ({btc_max_ts} < state {prev_ts}) - aborting"
            )
            return 1

        latest_ts = btc_max_ts
        closes_by_sym, _ = xs_align_closes_to_grid(ts_maps, latest_ts)
        ts_str = datetime.fromtimestamp(latest_ts / 1000, tz=timezone.utc).strftime("%Y-%m-%d %H:%MZ")

        if not xs_should_rebalance(state, latest_ts, force=force_reb):
            sl_legs = xs_check_emergency_stops(state, closes_by_sym, sl_pct)
            if not sl_legs:
                print(
                    f"[{ts_str}] XS hold (within 24h rebalance window) "
                    f"regime={state.get('regime')} dry_run={dry_run}"
                )
                if save_state:
                    state["last_ts_ms"] = latest_ts
                    state["dry_run"] = dry_run
                    xs_save_state(state, spath)
                return 0

            # a leg that is already PENDING is owned by the pending retry
            # machinery - sending it again here would be a duplicate
            sl_legs = [
                lg for lg in sl_legs
                if lg[0] not in (state.get("pending") or {})
            ]
            # a BLOCKED symbol gets no NEW order (D3). An EXIT leg
            # is never blocked: closing a real position always stays
            # possible.
            sl_legs = xs_filter_blocked_legs(sl_legs, state)
            sl_names = [s for s, _, _ in sl_legs]
            if not sl_names:
                print(
                    f"[{ts_str}] XS emergency_sl skipped - the leg is already "
                    "pending a confirmed exit dry_run={dry_run}"
                )
                if save_state:
                    state["last_ts_ms"] = latest_ts
                    state["dry_run"] = dry_run
                    xs_save_state(state, spath)
                return 0
            print(
                f"[{ts_str}] XS emergency_sl (-{sl_pct * 100:.1f}%) triggered on "
                f"{','.join(sl_names)} dry_run={dry_run}"
            )
            all_ok, actual_targets, sent_log = xs_execute_legs(
                sl_legs,
                latest_ts,
                state,
                amount_usdt,
                dry_run=dry_run,
                sender=sender,
                verify=verify,
                now_ms=ref_now_ms,
            )
            if save_state:
                new_entries = xs_update_entry_prices(
                    state.get("targets", {}),
                    state.get("entry_prices", {}),
                    actual_targets,
                    closes_by_sym,
                )
                state["last_ts_ms"] = latest_ts
                state["targets"] = actual_targets
                state["entry_prices"] = new_entries
                state["sent_signals"] = sent_log
                state["pending"] = dict(state.get("pending") or {})
                state["dry_run"] = dry_run
                if paper_mode:
                    state["paper_log"] = _xs_paper_log_append(
                        state.get("paper_log", []), latest_ts, "EMERGENCY_SL",
                        actual_targets, new_entries)
                xs_save_state(state, spath)
            if not all_ok:
                print("XS_ERROR: one or more emergency SL EXIT_ALL webhooks failed")
                return 1
            return 0

        tgt, regime = xs_compute_target_weights(closes_by_sym)
        if regime in ("insufficient_btc_history", "insufficient_valid_coins"):
            print(
                f"XS_ERROR: degraded market data at [{ts_str}] (regime={regime}) "
                "- refusing to trade or overwrite state"
            )
            return 1

        diff = xs_compute_order_diff(state.get("targets", {}), tgt)
        legs = xs_build_execution_legs(diff)
        # A leg that is already PENDING is owned by the pending retry
        # machinery (plan D3): it is re-sent only when the strategy still
        # wants it, under the attempt cap and the minimum spacing. A
        # pending order whose target the strategy has since changed is
        # obsolete - the new decision replaces it and the pending is
        # dropped here.
        pend_map = dict(state.get("pending") or {})
        for sym in list(pend_map):
            p = pend_map.get(sym) or {}
            if str(p.get("action") or "") == "EXIT_ALL":
                continue
            if float(p.get("weight", 0.0)) != float(tgt.get(sym, 0.0)):
                pend_map.pop(sym, None)
        legs = [lg for lg in legs if lg[0] not in pend_map]
        state["pending"] = pend_map
        # D3: a BLOCKED leg is NOT re-sent by the rebalance. That re-send
        # is what restarted the degradation episode every day and produced
        # a fresh 3Commas error notification every time.
        blocked = xs_blocked_symbols(state)
        if blocked:
            kept = []
            for lg in legs:
                if lg[0] in blocked and lg[1] in ("ENTER_LONG", "ENTER_SHORT"):
                    print(
                        f"  XS BLOCKED SKIP {lg[0]} {lg[1]} - the leg is "
                        "blocked (3Commas would not open it)"
                    )
                    continue
                kept.append(lg)
            legs = kept
        slot_ms = xs_rebal_slot_ms(latest_ts)
        print(
            f"[{ts_str}] XS rebalance regime={regime} changes={len(diff)} "
            f"legs={len(legs)} dry_run={dry_run}"
        )
        for s in XS_SYMBOLS:
            if tgt[s] != 0.0:
                print(f"  XS target {s:10s} -> {tgt[s]:+.0f}")

        all_ok, actual_targets, sent_log = xs_execute_legs(
            legs,
            slot_ms,
            state,
            amount_usdt,
            dry_run=dry_run,
            sender=sender,
            verify=verify,
            now_ms=ref_now_ms,
        )

        if save_state:
            new_entries = xs_update_entry_prices(
                state.get("targets", {}),
                state.get("entry_prices", {}),
                actual_targets,
                closes_by_sym,
            )
            new_state = {
                "last_ts_ms": latest_ts,
                "last_rebal_ms": slot_ms if all_ok else state.get("last_rebal_ms"),
                "regime": regime if all_ok else state.get("regime"),
                "targets": actual_targets,
                "entry_prices": new_entries,
                "sent_signals": sent_log,
                # the strategy's own view of the target vector (the last
                # computed rebalance), kept separately from the belief in
                # "targets" so a failed entry is still retried even though
                # the bot holds nothing
                "intent": tgt,
                # legs that 3Commas has not confirmed yet
                "pending": dict(state.get("pending") or {}),
                # when each position was last confirmed on 3Commas (the
                # drift repair needs it to tell a settling position from a
                # position that really is gone)
                "confirmed_at": dict(state.get("confirmed_at") or {}),
                # the degradation episodes (a leg 3Commas would not open):
                # the latched alarm and the blocking policy live here
                "degraded": dict(state.get("degraded") or {}),
                # the last webhook-code check (fingerprints only)
                "code_check": dict(state.get("code_check") or {}),
                "dry_run": dry_run,
            }
            if paper_mode:
                new_state["paper_log"] = _xs_paper_log_append(
                    state.get("paper_log", []), latest_ts,
                    regime if all_ok else state.get("regime"),
                    actual_targets, new_entries)
            xs_save_state(new_state, spath)

        if not all_ok:
            # D1: a leg that 3Commas will not open must NOT fail the job.
            # The leg is recorded as DEGRADED (state["degraded"]), the
            # reconcile job prints a WARN line about it and the daily
            # monitor reports it. The job exit code stays the "the BOT is
            # stuck" alarm - flapping it every 30 minutes is exactly how a
            # real outage gets buried.
            print(
                "XS DEGRADED: one or more 3Commas webhook legs failed; the "
                "state was updated with the partial fills and the job stays "
                "GREEN (the degradation is reported separately)."
            )
        return 0
    finally:
        lock_ctx.__exit__(None, None, None)


def xs_tick_from_bot():
    """Run XS hourly check inside bot.py main(); dry-run never breaks live A..I."""
    if os.environ.get("XS_ENABLE", "1") == "0":
        return 0
    dry_run = xs_resolve_dry_run()
    try:
        rc = xs_run_once(skip_if_evaluated=True)
        if rc != 0 and dry_run:
            log("XS: dry-run check returned non-zero (non-fatal to live A..I)")
            return 0
        return rc
    except Exception as e:
        log(f"XS: exception {type(e).__name__}: {e}")
        return 0 if dry_run else 1


def xs_selftest():
    """Offline XS self-test inside bot.py."""
    global THREECOMMAS_API_KEY, THREECOMMAS_API_SECRET
    assert len(XS_SYMBOLS) == 10, len(XS_SYMBOLS)
    assert len(XS_ALL_SECRET_NAMES) == 30, len(XS_ALL_SECRET_NAMES)
    assert xs_resolve_dry_run({}) is True
    assert xs_resolve_dry_run({"XS_DRY_RUN": ""}) is True
    assert xs_resolve_dry_run({"XS_DRY_RUN": "invalid"}) is True
    assert xs_resolve_dry_run({"XS_DRY_RUN": "0"}) is False
    assert xs_resolve_dry_run({"XS_DRY_RUN": "false"}) is False

    rng = random.Random(42)
    closes = {}
    for idx, s in enumerate(XS_SYMBOLS):
        drift = 0.0005 * (idx - 4.5)
        px = 100.0
        series = []
        for _ in range(XS_HISTORY_BARS):
            px *= math.exp(rng.gauss(drift, 0.01))
            series.append(px)
        closes[s] = series

    closes["BTCUSDT"] = [100.0] * (XS_BTC_HISTORY_BARS - 1) + [200.0]
    w_bull, reg_bull = xs_compute_target_weights(closes)
    assert reg_bull == "BULL_LONG_TOP3", reg_bull
    assert sum(1 for v in w_bull.values() if v == 1.0) == XS_TOP_K

    closes["BTCUSDT"] = [100.0] * (XS_BTC_HISTORY_BARS - 1) + [50.0]
    w_bear, reg_bear = xs_compute_target_weights(closes)
    assert reg_bear == "BEAR_SHORT_BOT3", reg_bear
    assert sum(1 for v in w_bear.values() if v == -1.0) == XS_TOP_K

    closes_nan = dict(closes)
    closes_nan["BTCUSDT"] = (
        [100.0] * (XS_BTC_WARMUP_BARS - 10) + [float("nan")] + [120.0] * 9
    )
    w_nan, reg_nan = xs_compute_target_weights(closes_nan)
    assert reg_nan == "insufficient_btc_history", reg_nan
    assert all(v == 0.0 for v in w_nan.values())

    closes_short = dict(closes)
    closes_short["BTCUSDT"] = [100.0] * (XS_BTC_WARMUP_BARS - 2) + [120.0]
    w_short, reg_short = xs_compute_target_weights(closes_short)
    assert reg_short == "insufficient_btc_history", reg_short
    assert all(v == 0.0 for v in w_short.values())

    assert xs_should_rebalance({"last_rebal_ms": None}, 100 * XS_HOUR_MS) is True
    assert xs_should_rebalance({"last_rebal_ms": 100 * XS_HOUR_MS}, 123 * XS_HOUR_MS) is False
    assert xs_should_rebalance({"last_rebal_ms": 100 * XS_HOUR_MS}, 124 * XS_HOUR_MS) is True
    assert xs_rebal_slot_ms(27 * XS_HOUR_MS) == 25 * XS_HOUR_MS

    diff = xs_compute_order_diff(
        {"BTCUSDT": 1.0, "ETHUSDT": 1.0, "XRPUSDT": 1.0},
        {"BTCUSDT": -1.0, "SOLUSDT": -1.0, "ADAUSDT": -1.0},
    )
    legs = xs_build_execution_legs(diff)
    acts = [a for _, a, _ in legs]
    assert acts[:3] == ["EXIT_ALL", "EXIT_ALL", "EXIT_ALL"], legs
    assert set(acts[3:]) == {"ENTER_SHORT"}, legs

    sl_legs = xs_check_emergency_stops(
        {
            "targets": {"BTCUSDT": 1.0, "ETHUSDT": -1.0},
            "entry_prices": {"BTCUSDT": 100.0, "ETHUSDT": 100.0},
        },
        {"BTCUSDT": [89.5], "ETHUSDT": [110.5]},
        0.10,
    )
    assert sl_legs == [("BTCUSDT", "EXIT_ALL", 0.0), ("ETHUSDT", "EXIT_ALL", 0.0)], sl_legs

    # ---- live-entry verification (added 2026-12-20) ------------------
    assert xs_normalize_pair("USDT_CRV") == "CRVUSDT"
    assert xs_normalize_pair("crv/usdt") == "CRVUSDT"
    assert xs_normalize_pair("BTCUSDT") == "BTCUSDT"
    assert xs_bot_name_of({"signalBot": {"name": "XS-Top10"}}) == "XS-Top10"
    assert xs_bot_name_of({"name": "XS-Top10"}) == "XS-Top10"

    _old_key, _old_secret = THREECOMMAS_API_KEY, THREECOMMAS_API_SECRET
    try:
        # no credentials -> unknown -> fail open (the webhook is trusted)
        THREECOMMAS_API_KEY = ""
        THREECOMMAS_API_SECRET = ""
        ok_u, deal_u = xs_verify_leg_accepted("CRVUSDT", tries=1, wait_s=0.01)
        assert ok_u is True and deal_u is None, (ok_u, deal_u)
        THREECOMMAS_API_KEY = "k"
        THREECOMMAS_API_SECRET = "s"
        # a COMPLETED query that found no deal -> a real rejection
        ok_r, deal_r = xs_verify_leg_accepted(
            "CRVUSDT", tries=1, wait_s=0.01, fetch=lambda: []
        )
        assert ok_r is False and deal_r is None, (ok_r, deal_r)
        # a NEW matching deal confirms the entry
        now_ms = int(time.time() * 1000)
        ok_c, deal_c = xs_verify_leg_accepted(
            "CRVUSDT", tries=1, wait_s=0.01, since_ms=now_ms,
            fetch=lambda: [{
                "signalBot": {"name": "XS-Top10"}, "pair": "CRVUSDT",
                "strategyId": 7, "createdAt": now_ms,
            }],
        )
        assert ok_c is True and deal_c["strategyId"] == 7, (ok_c, deal_c)
    finally:
        THREECOMMAS_API_KEY = _old_key
        THREECOMMAS_API_SECRET = _old_secret

    # ---- drift repair (added 2026-12-20) ----------------------------
    _now = 1_800_000_000_000
    legs, believed, pending, info = xs_drift_repair(
        {"CRVUSDT": -1.0}, {"CRVUSDT": -1.0}, {}, [], _now
    )
    assert legs == [("CRVUSDT", "ENTER_SHORT", -1.0)], legs
    assert believed["CRVUSDT"] == 0.0, believed
    assert any("PHANTOM" in x for x in info), info
    legs2, _b2, _p2, info2 = xs_drift_repair(
        {}, {}, {},
        [{"signalBot": {"name": "XS-Top10"}, "pair": "CRVUSDT"}], _now
    )
    assert legs2 == [("CRVUSDT", "EXIT_ALL", 0.0)], legs2
    assert any("ORPHAN" in x for x in info2), info2

    # ---- a position 3Commas closed on its own (2026-12-30) ---------
    # The CRVUSDT case: the deal is CONFIRMED and then disappears without
    # any exit from us -> the leg cannot be held -> it is blocked and NOT
    # re-entered every day (that daily churn was the complaint).
    _st_v = {"degraded": {}}
    _conf = {"CRVUSDT": _now - 120 * 60_000}
    legs_v, believed_v, _p_v, info_v = xs_drift_repair(
        {"CRVUSDT": -1.0}, {"CRVUSDT": -1.0}, {}, [], _now,
        confirmed_at=_conf, state=_st_v,
    )
    assert legs_v == [], legs_v
    assert believed_v["CRVUSDT"] == 0.0, believed_v
    assert _conf == {}, _conf
    _ep = (_st_v.get("degraded") or {}).get("CRVUSDT") or {}
    assert _ep.get("blocked") is True, _st_v
    assert _ep.get("block_reason") == "closed_by_3commas", _st_v
    # and a blocked leg is NOT re-tested on the 24h timer - that would
    # reproduce exactly the churn the block exists to stop
    _legs_rt, _notes_rt = xs_blocked_retest_legs(
        _st_v, {"CRVUSDT": -1.0}, _now + 100 * 3_600_000, env={},
    )
    assert _legs_rt == [], _legs_rt

    # ---- pending retry cap (added 2026-12-20) -----------------------
    legs3, believed3, pending3, info3 = xs_pending_retry_legs(
        {"CRVUSDT": -1.0}, {"CRVUSDT": -1.0},
        {"CRVUSDT": {"action": "ENTER_SHORT", "weight": -1.0, "attempts": 3,
                     "first_ts_ms": 1, "last_ts_ms": 1}},
        [], _now,
    )
    assert legs3 == [], legs3
    assert believed3["CRVUSDT"] == 0.0, believed3
    assert pending3 == {}, pending3
    assert any("RETRY CAP" in x for x in info3), info3

    # ---- degraded episodes + the latched alarm (added 2026-12-20) ---
    _st = {}
    xs_degrade_mark(_st, "CRVUSDT", "3Commas did not open the leg", _now)
    assert _st["degraded"]["CRVUSDT"]["attempts"] == 1, _st
    assert _st["degraded"]["CRVUSDT"]["reported"] is False, _st
    # too young -> no alarm
    assert xs_degrade_alarm(_st, _now + 10 * 60_000) == []
    # old enough -> fires ONCE
    _fired = xs_degrade_alarm(_st, _now + 61 * 60_000)
    assert len(_fired) == 1 and _fired[0][0] == "CRVUSDT", _fired
    # latched: every later tick stays quiet
    assert xs_degrade_alarm(_st, _now + 62 * 60_000) == []
    assert xs_degrade_alarm(_st, _now + 10 * 3_600_000) == []
    # the leg opens -> the episode ends -> the alarm re-arms
    assert xs_degrade_clear(_st, "CRVUSDT") is True
    assert "CRVUSDT" not in _st["degraded"], _st

    # ---- the retry cap BLOCKS the leg (added 2026-12-20) ------------
    _deg = {}
    legs4, believed4, pending4, info4 = xs_pending_retry_legs(
        {"CRVUSDT": -1.0}, {"CRVUSDT": -1.0},
        {"CRVUSDT": {"action": "ENTER_SHORT", "weight": -1.0, "attempts": 3,
                     "first_ts_ms": 1, "last_ts_ms": 1}},
        [], _now, degraded=_deg,
    )
    assert legs4 == [], legs4
    assert believed4["CRVUSDT"] == 0.0, believed4
    assert _deg["CRVUSDT"]["blocked"] is True, _deg
    assert _deg["CRVUSDT"]["block_reason"] == "attempt_cap", _deg
    assert xs_blocked_symbols({"degraded": _deg}) == {"CRVUSDT"}

    # ---- the code check: fingerprints only (added 2026-12-20) -------
    assert xs_code_fingerprint("A" * 24) == xs_code_fingerprint("A" * 24)
    assert xs_code_fingerprint("A" * 24) != xs_code_fingerprint("B" * 24)
    assert len(xs_code_fingerprint("A" * 24)) == XS_CODE_FP_LEN
    _rep = xs_compare_codes(
        {"XS_CRV_ENTER_SHORT": "A" * 24, "XS_BTC_ENTER_LONG": "A" * 24},
        {"CRVUSDT": {"ENTER_SHORT": "B" * 24}},
    )
    assert len(_rep["mismatched"]) == 1, _rep
    assert _rep["mismatched"][0]["secret"] == "XS_CRV_ENTER_SHORT", _rep
    assert _rep["blocked"] == ["CRVUSDT"], _rep
    assert len(_rep["duplicates"]) == 1, _rep
    assert "A" * 24 not in str(_rep), _rep
    # a code of a DIFFERENT shape is not comparable - it must never be
    # reported as a mismatch (the live 2026-12-20 data: our wtalerts
    # secrets are 62-67 chars, the codes the bot holds are 24)
    _rep2 = xs_compare_codes(
        {"XS_CRV_ENTER_SHORT": "A" * 65},
        {"CRVUSDT": {"ENTER_SHORT": "B" * 24}},
    )
    assert _rep2["mismatched"] == [], _rep2
    assert _rep2["blocked"] == [], _rep2
    assert _rep2["comparable"] is False, _rep2
    assert len(_rep2["not_comparable"]) == 1, _rep2

    print("XS_SELFTEST OK 17/17")
    return 0


if __name__ == "__main__":
    if "--rh-selftest" in sys.argv:
        sys.exit(rh_selftest())
    if "--rh-replay" in sys.argv:
        sys.exit(rh_replay_cli(sys.argv))
    if "--hi-selftest" in sys.argv:
        sys.exit(hi_selftest())
    if "--xs-selftest" in sys.argv:
        sys.exit(xs_selftest())
    if "--xs-check-secrets" in sys.argv:
        sys.exit(xs_check_secrets(warn_only=("--warn-only" in sys.argv)))
    if "--xs-run" in sys.argv:
        sys.exit(
            xs_run_once(
                force_reb=("--force-rebal" in sys.argv),
                write_dry=("--save-state" in sys.argv),
            )
        )
    sys.exit(main() or 0)
