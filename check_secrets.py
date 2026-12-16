"""
check_secrets.py
================

Webhook-code presence check for the live trading bot.

Looks up every webhook code the bot expects (defined in bot.MARKETS)
in os.environ, reports any that are missing or empty.

Why this exists: the bot logs "no code configured for X - skipped" at
fire time, but that warning can be drowned out in a busy log and the
resulting failure mode (silent no-op) is the worst possible for a
trading bot. This check runs BEFORE main() and exits non-zero if any
code is missing, so the failure surfaces immediately.

Usage:
    # CI pre-step (loud)
    python check_secrets.py || exit 1

    # Standalone diagnostic (always prints + writes to trades.log)
    python check_secrets.py

Local runs (read this before you panic at a "missing codes" FAIL):
    bot.MARKETS builds E/F/G from the RH_SYMBOLS env var, and falls back to
    the 12-coin DEFAULT_SYMBOLS universe when it is unset. So the number of
    expected codes depends on the environment:
        RH_SYMBOLS=SOLUSDT,XRPUSDT  -> 50 codes (what CI uses, and what the
                                        deployed A-I bots actually have)
        RH_SYMBOLS unset             -> 130 codes (12-coin universe)
    A local run without RH_SYMBOLS therefore reports "130 webhook codes are
    missing" even when every deployed code is present - that is an artefact
    of the local env, NOT a live outage. Always mirror the CI env:
        $env:RH_SYMBOLS = "SOLUSDT,XRPUSDT"
    Second trap: this script APPENDS to trades.log, which is a TRACKED file
    that the bot commits every run. A local diagnostic run therefore leaves
    its output in the repo log. Prefer reading the CI run log; if you do run
    it locally, expect the extra lines to show up in the next state commit.

Exit codes:
    0 - all webhook codes present
    1 - at least one code missing (CI should fail)
    2 - could not import bot.MARKETS (bot.py not on PYTHONPATH)

Opt-out for codes that are deliberately not deployed yet:
    CHECK_SECRETS_WARN_STRATEGIES=H,I
    Comma-separated strategy letters whose missing codes are reported in
    full but do NOT change the exit code. Unset (the default) keeps the
    original all-or-nothing contract. reconcile.yml uses it while the H/I
    demo Signal Bots do not exist yet, because a hard exit-1 there would
    abort the whole reconcile job (diag + reconciliation of A-G) instead of
    just naming the codes that are genuinely not live.
"""

import os
import sys
from datetime import datetime, timezone, timedelta

IST = timezone(timedelta(hours=5, minutes=30))
LOG_FILE = "trades.log"


def log(msg):
    """Mirror the bot's log format so messages blend in trades.log."""
    line = f"{datetime.now(IST).strftime('%Y-%m-%d %H:%M:%S')} IST  check_secrets: {msg}"
    print(line, flush=True)
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception:
        pass


def get_required_codes():
    """Pull (strategy, symbol, code_name) tuples from bot.MARKETS."""
    try:
        import bot
    except ImportError:
        return None
    out = []
    for strategy, markets in bot.MARKETS.items():
        for symbol, names in markets.items():
            for code_name in names:
                if code_name:
                    out.append((strategy, symbol, code_name))
    return out


def get_warn_only_strategies():
    """Strategies whose missing codes are reported but must NOT fail.

    Read from CHECK_SECRETS_WARN_STRATEGIES (comma separated, e.g. "H,I").
    Default empty = the original strict contract (any missing code exits 1).
    See the module docstring for why reconcile.yml sets it.
    """
    raw = os.environ.get("CHECK_SECRETS_WARN_STRATEGIES", "")
    return {s.strip().upper() for s in raw.split(",") if s.strip()}


def main():
    codes = get_required_codes()
    if codes is None:
        log("ERROR - could not import bot.MARKETS. Is bot.py in the same directory?")
        return 2

    warn_only = get_warn_only_strategies()
    missing = []
    present = []
    for strategy, symbol, code_name in codes:
        val = os.environ.get(code_name, "")
        if val:
            present.append((strategy, symbol, code_name))
        else:
            missing.append((strategy, symbol, code_name))

    log(f"checked {len(codes)} webhook codes: {len(present)} present, "
        f"{len(missing)} missing")

    if not missing:
        log(f"OK - all {len(codes)} webhook codes present in env")
        return 0

    fatal = [m for m in missing if m[0] not in warn_only]
    warned = [m for m in missing if m[0] in warn_only]

    if warned:
        by_strategy = {}
        for strategy, symbol, code_name in warned:
            by_strategy.setdefault(strategy, []).append((symbol, code_name))
        log(f"WARN - {len(warned)} code(s) missing for strategies listed in "
            f"CHECK_SECRETS_WARN_STRATEGIES "
            f"({','.join(sorted(warn_only))}) - reported only, does NOT "
            f"fail this check:")
        for strategy in sorted(by_strategy):
            log(f"  strategy {strategy}:")
            for symbol, code_name in by_strategy[strategy]:
                log(f"    - {code_name}  (used by {strategy}/{symbol})")

    if not fatal:
        log(f"OK - no required webhook code is missing "
            f"({len(warned)} downgraded to warning)")
        return 0

    log(f"FAIL - {len(fatal)} webhook codes are missing or empty:")
    by_strategy = {}
    for strategy, symbol, code_name in fatal:
        by_strategy.setdefault(strategy, []).append((symbol, code_name))

    for strategy in sorted(by_strategy):
        items = by_strategy[strategy]
        log(f"  strategy {strategy}:")
        for symbol, code_name in items:
            log(f"    - {code_name}  (used by {strategy}/{symbol})")

    log("Bot will silently skip signals for these codes (no-op). "
        "Add them to GitHub Secrets (or Windows env vars) before deploying.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
