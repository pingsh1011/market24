"""
미국 주식 주말 괴리율 대시보드
- 기준가: yfinance 최근 거래일 종가 (휴장일 자동 반영)
- 실시간가: Hyperliquid xyz dex midPx
- 원화: 본장 기준 네이버 USD/KRW 매매기준율 · HL 빗썸 USDT/KRW
"""

from __future__ import annotations

import csv
import hmac
import json
import logging
import os
import re
import time
import socket
from contextlib import contextmanager
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import date, datetime, time as dt_time, timedelta, timezone
from pathlib import Path
from threading import Lock, Thread
from typing import Any, Callable
from zoneinfo import ZoneInfo

import pandas as pd
import requests
import yfinance as yf
from flask import Flask, Response, jsonify, redirect, render_template_string, request

GAP_PREVIEW_COOKIE = "m24_gap_pv"
APP_BUILD = "ui-read-v1"

app = Flask(__name__)
logging.basicConfig(level=logging.INFO)
logger = logging.getLogger(__name__)
logging.getLogger("yfinance").setLevel(logging.CRITICAL)

BASE_DIR = Path(__file__).resolve().parent
CONFIG_PATH = BASE_DIR / "config.json"


def is_vercel_runtime() -> bool:
    return bool(os.getenv("VERCEL"))


DATA_DIR = Path("/tmp/market24/data") if is_vercel_runtime() else BASE_DIR / "data"
HISTORY_PATH = DATA_DIR / "gap_history.csv"

HYPERLIQUID_INFO_URL = "https://api.hyperliquid.xyz/info"
HYPERLIQUID_JOIN_URL = "https://app.hyperliquid.xyz/join/RICHCHILD"
BITHUMB_USDT_URL = "https://api.bithumb.com/public/ticker/USDT_KRW"
NAVER_FX_URL = (
    "https://api.stock.naver.com/marketindex/exchange/FX_USDKRW/prices"
    "?page=1&pageSize=1"
)

US_EASTERN = ZoneInfo("America/New_York")
KOREA = ZoneInfo("Asia/Seoul")

# 금요일 애프터마켓 마감 20:00 ET / 월요일 데이(주간)장 개장 09:30 ET
AFTER_HOURS_CLOSE = dt_time(20, 0)
REGULAR_SESSION_OPEN = dt_time(9, 30)
REGULAR_SESSION_CLOSE = dt_time(16, 0)
# 금요일 US 애프터마켓 마감 ≈ KST 토요일 09:00
KST_GAP_SAT_START = dt_time(9, 0)

# Hyperliquid xyz dex에서 제외할 비주식(원자재·외환·지수·코인 등)
HL_NON_STOCK_SYMBOLS = frozenset({
    "ALUMINIUM", "BRENTOIL", "CL", "COPPER", "CORN", "GOLD", "NATGAS",
    "PALLADIUM", "PLATINUM", "SILVER", "TTF", "URANIUM", "WHEAT",
    "DXY", "EUR", "GBP", "JPY", "KRW",
    "SP500", "XYZ100", "JP225", "KR200", "NIFTY", "IBOV", "VIX", "VOL",
    "H100", "PURRDAT", "MINIMAX", "ZHIPU", "BOT", "QNT", "CBRS", "BIRD",
    "DRAM", "LITE", "SPCX", "SKHX",
})

# 한글 종목명 (미등록 티커는 심볼 그대로 표시)
TICKER_KR_NAMES: dict[str, str] = {
    "AAPL": "애플", "AMD": "AMD", "AMAT": "어플라이드 머티리얼즈", "AMZN": "아마존",
    "ARM": "ARM", "ASML": "ASML", "AVGO": "브로드컴", "BABA": "알리바바", "BB": "블랙베리",
    "BE": "블룸에너지", "BX": "블랙스톤", "COIN": "코인베이스", "COST": "코스트코",
    "CRCL": "CRCL", "CRWV": "CRWV", "DELL": "델", "DKNG": "드래프트킹스",
    "EBAY": "이베이", "EWJ": "일본 ETF", "EWT": "대만 ETF", "EWY": "한국 ETF",
    "EWZ": "브라질 ETF", "GME": "게임스톱", "GOOGL": "구글", "HIMS": "Hims",
    "HOOD": "로빈후드", "HYUNDAI": "현대차", "IBM": "IBM", "INTC": "인텔",
    "KIOXIA": "KIOXIA", "LLY": "일라이릴리", "META": "메타", "MRVL": "마벨",
    "MSFT": "마이크로소프트", "MSTR": "마이크로스트래티지", "MU": "마이크론",
    "NBIS": "NBIS", "NFLX": "넷플릭스", "NOK": "노키아", "NOW": "서비스나우",
    "NVDA": "엔비디아", "ORCL": "오라클", "PLTR": "팔란티어", "QCOM": "퀄컴",
    "RIVN": "리비안", "RKLB": "로켓랩", "SMH": "반도체 ETF", "SMSN": "삼성전자",
    "SNDK": "샌디스크", "SOFTBANK": "소프트뱅크", "STRC": "STRC", "TSLA": "테슬라",
    "TSM": "TSMC", "URNM": "우라늄 ETF", "USAR": "USAR", "WDC": "웨스턴디지털",
    "XLE": "에너지 ETF", "ZM": "줌",
}

HYPERLIQUID_TICKER_MAP: dict[str, list[str]] = {
    "GOOGL": ["GOOGL", "GOOG", "kGOOGL"],
    "META": ["META", "kMETA", "FB"],
}

# ETF·Yahoo 미지원 HL 심볼 — 실적 조회 스킵
EARNINGS_SKIP_TICKERS = frozenset({
    "EWJ", "EWT", "EWY", "EWZ", "SMH", "URNM", "XLE",
    "HYUNDAI", "KIOXIA", "SMSN", "RW", "USAR",
})

YAHOO_EARNINGS_TICKER_MAP: dict[str, str] = {
    "SOFTBANK": "SFTBY",
}

TICKER_SECTORS: dict[str, str] = {
    "AAPL": "빅테크", "MSFT": "빅테크", "GOOGL": "빅테크", "META": "빅테크",
    "AMZN": "빅테크", "NFLX": "빅테크",
    "NVDA": "반도체", "AMD": "반도체", "AVGO": "반도체", "INTC": "반도체",
    "MU": "반도체", "MRVL": "반도체", "QCOM": "반도체", "TSM": "반도체",
    "ASML": "반도체", "AMAT": "반도체", "SNDK": "반도체", "WDC": "반도체",
    "ARM": "반도체", "KIOXIA": "반도체", "SMH": "반도체 ETF",
    "PLTR": "AI/소프트", "ORCL": "AI/소프트", "NOW": "AI/소프트", "IBM": "AI/소프트",
    "COIN": "핀테크", "HOOD": "핀테크", "MSTR": "크립토",
    "TSLA": "EV/산업", "RIVN": "EV/산업", "RKLB": "우주/방산",
    "LLY": "바이오", "HIMS": "바이오",
    "EWJ": "지역 ETF", "EWT": "지역 ETF", "EWY": "지역 ETF", "EWZ": "지역 ETF",
    "XLE": "에너지 ETF", "URNM": "원자재 ETF",
    "BABA": "중국 ADR", "HYUNDAI": "한국 ADR", "SMSN": "한국 ADR", "SOFTBANK": "일본 ADR",
    "GME": "밈/소매", "DKNG": "소비", "COST": "소비", "EBAY": "소비", "ZM": "소비",
    "DELL": "IT HW", "BE": "에너지", "BX": "금융", "CRCL": "크립토",
}

HISTORY_COLUMNS = [
    "logged_at_et",
    "reference_date",
    "ticker",
    "reference_close_usd",
    "hl_price_usd",
    "gap_pct",
    "usdt_krw",
    "broker_fx",
    "monday_hint",
]


class TTLCache:
    def __init__(self, ttl_seconds: int = 45) -> None:
        self.ttl = ttl_seconds
        self._store: dict[str, tuple[float, Any]] = {}
        self._lock = Lock()

    def get_or_set(self, key: str, factory: Callable[[], Any]) -> Any:
        with self._lock:
            now = time.monotonic()
            cached = self._store.get(key)
            if cached and now - cached[0] < self.ttl:
                return cached[1]
        value = factory()
        with self._lock:
            self._store[key] = (time.monotonic(), value)
            return value


    def get_if_fresh(self, key: str) -> Any | None:
        with self._lock:
            now = time.monotonic()
            cached = self._store.get(key)
            if cached and now - cached[0] < self.ttl:
                return cached[1]
            return None


_config: dict[str, Any] = {}
_cache = TTLCache(int(os.getenv("CACHE_TTL_SECONDS", "45")))
_earnings_bulk_cache = TTLCache(6 * 3600)
_ref_close_cache = TTLCache(int(os.getenv("REF_CACHE_TTL_SECONDS", "3600")))
_gap_accuracy_cache = TTLCache(int(os.getenv("GAP_ACCURACY_CACHE_TTL", "3600")))
_history_logged: set[str] = set()
_history_lock = Lock()
_telegram_sent: set[str] = set()
_telegram_lock = Lock()
_earnings_cache: dict[str, tuple[float, list[datetime]]] = {}
_earnings_snapshot: dict[str, dict[str, Any]] = {}
_earnings_lock = Lock()
EARNINGS_CACHE_TTL = 6 * 3600


def load_config() -> dict[str, Any]:
    global _config
    cfg: dict[str, Any] = {
        "cache_ttl_seconds": int(os.getenv("CACHE_TTL_SECONDS", "45")),
        "history_log_interval_minutes": int(os.getenv("HISTORY_LOG_INTERVAL_MINUTES", "60")),
        "watchlist_mode": "hyperliquid_all",
        "watchlist": [],
        "include_tickers": [],
        "exclude_tickers": [],
        "alert_tickers": [],
        "alert_gap_up_pct": 3.0,
        "alert_gap_down_pct": -3.0,
        "macro_events": [],
    }
    if CONFIG_PATH.exists():
        try:
            with CONFIG_PATH.open(encoding="utf-8") as f:
                file_cfg = json.load(f)
            cfg.update(file_cfg)
        except (json.JSONDecodeError, OSError) as exc:
            logger.warning("config.json 로드 실패, 기본값 사용: %s", exc)
    _config = cfg
    _cache.ttl = cfg["cache_ttl_seconds"]
    return cfg


def get_watchlist() -> list[dict[str, str]]:
    if not _config:
        load_config()

    mode = _config.get("watchlist_mode", "hyperliquid_all")
    if mode == "manual":
        manual = _config.get("watchlist") or []
        return [{"ticker": i["ticker"].upper(), "name": i.get("name", i["ticker"])} for i in manual]

    hl = fetch_hyperliquid_data()
    symbols = set(hl.get("stock_symbols", []))
    symbols.update(t.upper() for t in _config.get("include_tickers", []))
    symbols.difference_update(t.upper() for t in _config.get("exclude_tickers", []))

    return [
        {"ticker": sym, "name": TICKER_KR_NAMES.get(sym, sym)}
        for sym in sorted(symbols)
    ]


def to_et(now: datetime | None = None) -> datetime:
    now = now or datetime.now(US_EASTERN)
    if now.tzinfo is None:
        return now.replace(tzinfo=US_EASTERN)
    return now.astimezone(US_EASTERN)


def is_us_day_session(now_et: datetime) -> bool:
    """미국 주간(데이)장 시간: 월~금 ET 09:30~16:00."""
    wd = now_et.weekday()
    if wd > 4:
        return False
    t = now_et.time()
    return REGULAR_SESSION_OPEN <= t < REGULAR_SESSION_CLOSE


_nasdaq_calendar: Any = None
_nasdaq_calendar_failed = False


def _get_nasdaq_calendar() -> Any | None:
    global _nasdaq_calendar, _nasdaq_calendar_failed
    if _nasdaq_calendar_failed:
        return None
    if _nasdaq_calendar is not None:
        return _nasdaq_calendar
    try:
        import pandas_market_calendars as mcal

        _nasdaq_calendar = mcal.get_calendar("NASDAQ")
        return _nasdaq_calendar
    except Exception as exc:
        logger.warning("NASDAQ calendar unavailable: %s", exc)
        _nasdaq_calendar_failed = True
        return None


def is_nasdaq_trading_day(day: date) -> bool:
    """NASDAQ 정규 거래일 여부 (주말·공휴일 False)."""
    if day.weekday() >= 5:
        return False
    cache_key = f"nasdaq_trade:{day.isoformat()}"
    cached = _cache.get_if_fresh(cache_key)
    if cached is not None:
        return bool(cached)
    cal = _get_nasdaq_calendar()
    if cal is None:
        return True
    try:
        sched = cal.schedule(start_date=pd.Timestamp(day), end_date=pd.Timestamp(day))
        trading = not sched.empty
    except Exception as exc:
        logger.warning("NASDAQ schedule lookup failed for %s: %s", day, exc)
        return True
    with _cache._lock:
        _cache._store[cache_key] = (time.monotonic(), trading)
    return trading


def is_nasdaq_holiday(day: date) -> bool:
    """평일이지만 NASDAQ 휴장인 날."""
    return day.weekday() < 5 and not is_nasdaq_trading_day(day)


def get_reference_trading_day(now: datetime | None = None) -> date:
    """
    괴리율 기준일: 현재 시각 기준 직전으로 완전히 끝난 거래일(애프터마켓 20:00 ET 포함).
    주말·휴장일·월요일 장전 모두 직전 거래일(금요일 휴장 시 목요일 등)을 반환.
    """
    now_et = to_et(now)
    d = now_et.date()
    for _ in range(20):
        if is_nasdaq_trading_day(d):
            session_end = datetime.combine(d, AFTER_HOURS_CLOSE, tzinfo=US_EASTERN)
            if now_et >= session_end:
                return d
        d -= timedelta(days=1)
    return (now_et.date() - timedelta(days=1))


def load_env_file() -> None:
    path = BASE_DIR / ".env"
    if not path.exists():
        return
    try:
        for raw in path.read_text(encoding="utf-8").splitlines():
            line = raw.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            key, _, val = line.partition("=")
            key, val = key.strip(), val.strip().strip('"').strip("'")
            if key:
                os.environ[key] = val
    except OSError as exc:
        logger.warning(".env 로드 실패: %s", exc)


def gap_preview_secret() -> str:
    return os.getenv("GAP_PREVIEW_SECRET", "").strip()


def preview_tokens_match(token: str, secret: str) -> bool:
    token = (token or "").strip()
    secret = (secret or "").strip()
    if not token or not secret or len(token) != len(secret):
        return False
    return hmac.compare_digest(token, secret)


def is_gap_preview_request() -> bool:
    secret = gap_preview_secret()
    if not secret:
        return False
    token = request.args.get("gap_preview") or request.cookies.get(GAP_PREVIEW_COOKIE) or ""
    return preview_tokens_match(token, secret)


def resolve_gap_mode(now: datetime | None = None) -> tuple[bool, bool]:
    """(괴리율 UI 활성, 본인 미리보기 여부)"""
    if is_gap_preview_request():
        return True, True
    return is_gap_display_window(now), False


def is_gap_display_window(now: datetime | None = None) -> bool:
    """
    괴리율·본장 마감가 표시 조건:

    1) NASDAQ 휴장일(공휴일) → ET/KST 무관 종일 표시
    2) 주말 장외: 금 ET 20:00 ~ 월 ET 09:30 (KST 토 09:00~ 일요일 종일)
    """
    now_et = to_et(now)
    now_kst = now_et.astimezone(KOREA)

    if is_nasdaq_holiday(now_et.date()):
        return True

    # 평일 주간거래(ET) 중에는 절대 표시 안 함
    if is_us_day_session(now_et):
        return False

    wd_et = now_et.weekday()
    t_et = now_et.time()

    # ET: 화~목 전 구간 OFF
    if wd_et in (1, 2, 3):
        return False
    # ET: 금요일 애프터마켓 마감 전 OFF
    if wd_et == 4 and t_et < AFTER_HOURS_CLOSE:
        return False
    # ET: 월요일 데이장 시작 이후 OFF
    if wd_et == 0 and t_et >= REGULAR_SESSION_OPEN:
        return False

    # ET: 허용 구간 — 금 20:00~, 토·일, 월 09:30 전
    et_allowed = (
        (wd_et == 4 and t_et >= AFTER_HOURS_CLOSE)
        or wd_et in (5, 6)
        or (wd_et == 0 and t_et < REGULAR_SESSION_OPEN)
    )
    if not et_allowed:
        return False

    # KST: 월~금 = 평일 → 무조건 OFF
    wd_kst = now_kst.weekday()
    if wd_kst < 5:
        return False
    # KST: 토요일 — 금 US 애프터마켓 마감(KST 토 09:00) 이후만
    if wd_kst == 5 and now_kst.time() < KST_GAP_SAT_START:
        return False
    # KST: 토 09:00~, 일요일 종일
    return True


def get_gap_window_label() -> str:
    return (
        "금요일 US 애프터마켓 마감(ET 20:00 / KST 토 09:00) ~ "
        "일요일 24:00 KST (월요일 US 데이장 ET 09:30 시작 전), "
        "또는 NASDAQ 휴장일(공휴일) 종일"
    )


# 하위 호환 alias
is_weekend_gap_window = is_gap_display_window


def get_market_status_label(gap_active: bool, preview: bool = False) -> str:
    if preview:
        return "상태: 괴리율 미리보기 (본인 테스트)"
    if gap_active:
        if is_nasdaq_holiday(to_et().date()):
            return "상태: 괴리율 모드 (미국 휴장일)"
        return "상태: 괴리율 모드 (주말·장외)"
    return "상태: 평일 — Hyperliquid 실시간"


def _normalize_asset_symbol(raw_name: str) -> str:
    name = raw_name.strip().upper()
    if ":" in name:
        name = name.split(":", 1)[1]
    for suffix in ("-USDC", "-USD", "-USDT", "-PERP"):
        if name.endswith(suffix):
            name = name[: -len(suffix)]
    if name.startswith("K") and len(name) > 2 and name[1:].isalpha():
        name = name[1:]
    return name


def _is_stock_symbol(symbol: str) -> bool:
    if not symbol or symbol in HL_NON_STOCK_SYMBOLS:
        return False
    return symbol.replace(".", "").isalnum()


def _fetch_hyperliquid_raw() -> dict[str, Any]:
    payload = {"type": "metaAndAssetCtxs", "dex": "xyz"}
    resp = requests.post(HYPERLIQUID_INFO_URL, json=payload, timeout=15)
    resp.raise_for_status()
    meta, ctxs = resp.json()

    by_symbol: dict[str, dict[str, Any]] = {}
    all_symbols: list[str] = []
    stock_symbols: list[str] = []

    for asset, ctx in zip(meta.get("universe", []), ctxs):
        raw_name = asset.get("name", "")
        symbol = _normalize_asset_symbol(raw_name)
        if symbol:
            all_symbols.append(symbol)
            if _is_stock_symbol(symbol):
                stock_symbols.append(symbol)

        mid_raw = ctx.get("midPx")
        if mid_raw is None:
            continue
        try:
            mid_px = float(mid_raw)
        except (TypeError, ValueError):
            continue
        if mid_px <= 0:
            continue

        def _f(key: str) -> float | None:
            raw = ctx.get(key)
            if raw is None:
                return None
            try:
                return float(raw)
            except (TypeError, ValueError):
                return None

        entry = {
            "mid_px": mid_px,
            "raw_name": raw_name,
            "symbol": symbol,
            "day_ntl_vlm": _f("dayNtlVlm") or 0.0,
            "open_interest": _f("openInterest") or 0.0,
            "prev_day_px": _f("prevDayPx"),
        }
        by_symbol.setdefault(symbol, entry)
        by_symbol.setdefault(raw_name.upper(), entry)

    return {
        "prices": by_symbol,
        "all_symbols": sorted(set(all_symbols)),
        "stock_symbols": sorted(set(stock_symbols)),
    }


def fetch_hyperliquid_data() -> dict[str, Any]:
    return _cache.get_or_set("hyperliquid", _fetch_hyperliquid_raw)


def fetch_hyperliquid_prices() -> dict[str, dict[str, Any]]:
    return fetch_hyperliquid_data()["prices"]


def _fetch_bithumb_usdt_raw() -> float:
    resp = requests.get(BITHUMB_USDT_URL, timeout=10)
    resp.raise_for_status()
    body = resp.json()
    if body.get("status") != "0000":
        raise RuntimeError(f"빗썸 API 오류: {body.get('message', body)}")
    return float(body["data"]["closing_price"])


def fetch_bithumb_usdt_krw() -> float:
    return _cache.get_or_set("bithumb_usdt", _fetch_bithumb_usdt_raw)


def _parse_naver_krw_price(value: str) -> float:
    return float(str(value).replace(",", "").strip())


def _fetch_naver_fx_raw() -> dict[str, Any]:
    resp = requests.get(
        NAVER_FX_URL,
        timeout=10,
        headers={"User-Agent": "Mozilla/5.0 (compatible; Market24/1.0)"},
    )
    resp.raise_for_status()
    rows = resp.json()
    if not rows:
        raise RuntimeError("네이버 환율 데이터 없음")
    row = rows[0]
    base_fx = _parse_naver_krw_price(row["closePrice"])
    return {
        "broker_fx": base_fx,
        "spot_fx": base_fx,
        "fx_date": row.get("localTradedAt"),
        "source": "네이버 USD/KRW 매매기준율",
    }


def _fetch_broker_fx_raw() -> dict[str, Any]:
    return _fetch_naver_fx_raw()


def fetch_broker_fx_info() -> dict[str, Any]:
    return _cache.get_or_set("broker_fx", _fetch_broker_fx_raw)


def match_hyperliquid_price(
    ticker: str, hl_prices: dict[str, dict[str, Any]]
) -> tuple[float | None, str | None]:
    ticker_u = ticker.upper()
    aliases = HYPERLIQUID_TICKER_MAP.get(ticker_u, [ticker_u])

    for alias in aliases:
        norm = _normalize_asset_symbol(alias)
        if norm in hl_prices:
            hit = hl_prices[norm]
            return hit["mid_px"], hit["raw_name"]

    for key in (ticker_u, f"XYZ:{ticker_u}"):
        if key in hl_prices:
            hit = hl_prices[key]
            return hit["mid_px"], hit["raw_name"]

    if len(ticker_u) >= 2:
        candidates: list[tuple[int, str, dict[str, Any]]] = []
        seen: set[str] = set()
        for entry in hl_prices.values():
            raw = entry["raw_name"]
            if raw in seen:
                continue
            seen.add(raw)
            sym = entry["symbol"]
            if ticker_u == sym:
                return entry["mid_px"], raw
            if ticker_u in sym and len(sym) <= len(ticker_u) + 4:
                candidates.append((len(sym), raw, entry))
        if candidates:
            candidates.sort(key=lambda x: x[0])
            _, raw, entry = candidates[0]
            return entry["mid_px"], raw

    return None, None


def match_hyperliquid_entry(
    ticker: str, hl_prices: dict[str, dict[str, Any]]
) -> dict[str, Any] | None:
    px, raw = match_hyperliquid_price(ticker, hl_prices)
    if px is None or raw is None:
        return None
    for entry in hl_prices.values():
        if entry.get("raw_name") == raw and entry.get("mid_px") == px:
            return entry
    return {"mid_px": px, "raw_name": raw, "day_ntl_vlm": 0.0, "open_interest": 0.0}


def get_ticker_sector(ticker: str) -> str:
    return TICKER_SECTORS.get(ticker.upper(), "기타")


def compute_liquidity_tiers(
    hl_prices: dict[str, dict[str, Any]], tickers: list[str]
) -> dict[str, dict[str, Any]]:
    volumes: list[tuple[str, float]] = []
    seen: set[str] = set()
    for ticker in tickers:
        entry = match_hyperliquid_entry(ticker, hl_prices)
        if not entry:
            continue
        raw = entry.get("raw_name", ticker)
        if raw in seen:
            continue
        seen.add(raw)
        volumes.append((ticker, float(entry.get("day_ntl_vlm") or 0.0)))

    if not volumes:
        return {}

    sorted_vols = sorted(v for _, v in volumes)
    n = len(sorted_vols)

    def tier(v: float) -> tuple[str, str, str]:
        if n == 1:
            rank = 1.0
        else:
            below = sum(1 for x in sorted_vols if x < v)
            rank = below / (n - 1)
        if rank >= 0.67:
            return "high", "유동성 양호", "liq-high"
        if rank >= 0.33:
            return "medium", "유동성 보통", "liq-medium"
        return "low", "저유동성 · 괴리 참고용", "liq-low"

    out: dict[str, dict[str, Any]] = {}
    for ticker, vol in volumes:
        t, label, css = tier(vol)
        out[ticker] = {
            "liquidity_tier": t,
            "liquidity_label": label,
            "liquidity_class": css,
            "day_ntl_vlm": vol,
        }
    return out


def load_gap_history_rows() -> list[dict[str, str]]:
    if not HISTORY_PATH.exists():
        return []
    with HISTORY_PATH.open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def get_weekend_usdt_baseline(reference_date: str | None) -> float | None:
    if not reference_date:
        return None
    rows = [
        r for r in load_gap_history_rows()
        if r.get("reference_date") == reference_date and r.get("usdt_krw")
    ]
    if not rows:
        return None
    rows.sort(key=lambda r: r.get("logged_at_et", ""))
    try:
        return float(rows[0]["usdt_krw"])
    except (KeyError, TypeError, ValueError):
        return None


def get_weekend_broker_baseline(reference_date: str | None) -> float | None:
    if not reference_date:
        return None
    rows = [
        r for r in load_gap_history_rows()
        if r.get("reference_date") == reference_date and r.get("broker_fx")
    ]
    if not rows:
        return None
    rows.sort(key=lambda r: r.get("logged_at_et", ""))
    try:
        return float(rows[0]["broker_fx"])
    except (KeyError, TypeError, ValueError):
        return None


def get_gap_timelapse(ticker: str, reference_date: str | None) -> list[dict[str, Any]]:
    if not reference_date:
        return []
    rows = [
        r for r in load_gap_history_rows()
        if r.get("ticker") == ticker.upper() and r.get("reference_date") == reference_date
    ]
    points: list[dict[str, Any]] = []
    for row in rows:
        try:
            points.append(
                {
                    "logged_at_et": row["logged_at_et"],
                    "gap_pct": float(row["gap_pct"]),
                    "hl_price_usd": float(row["hl_price_usd"]),
                    "usdt_krw": float(row["usdt_krw"]),
                }
            )
        except (KeyError, TypeError, ValueError):
            continue
    points.sort(key=lambda p: p["logged_at_et"])
    return points


def compute_krw_gap_fields(
    reference_close: float | None,
    hl_price: float | None,
    usdt_krw: float | None,
    broker_fx: float | None,
    usdt_baseline: float | None,
    broker_baseline: float | None,
    usd_gap_pct: float | None,
) -> dict[str, Any]:
    """실질괴리(KRW): 본장(네이버 환율) vs HL(빗썸 USDT) 원화 기준."""
    if (
        not all([reference_close, hl_price, usdt_krw, broker_fx, broker_baseline])
        or broker_baseline <= 0
    ):
        return {}
    ref_krw_broker_base = reference_close * broker_baseline
    hl_krw_usdt = hl_price * usdt_krw
    hl_krw_broker_baseline = hl_price * broker_baseline
    krw_gap_pct = (hl_krw_usdt - ref_krw_broker_base) / ref_krw_broker_base * 100.0
    price_krw_gap_pct = (
        (hl_krw_broker_baseline - ref_krw_broker_base) / ref_krw_broker_base * 100.0
    )
    fx_krw_gap_pct = krw_gap_pct - price_krw_gap_pct
    usdt_vs_broker_pct = (usdt_krw - broker_fx) / broker_fx * 100.0
    usdt_change_pct = (
        (usdt_krw - usdt_baseline) / usdt_baseline * 100.0
        if usdt_baseline and usdt_baseline > 0
        else None
    )
    broker_change_pct = (broker_fx - broker_baseline) / broker_baseline * 100.0
    return {
        "krw_gap_pct": round(krw_gap_pct, 3),
        "krw_gap_class": diagnose_gap(krw_gap_pct)[1],
        "usdt_baseline": usdt_baseline,
        "broker_baseline": broker_baseline,
        "usdt_change_pct": round(usdt_change_pct, 3) if usdt_change_pct is not None else None,
        "broker_change_pct": round(broker_change_pct, 3),
        "usdt_vs_broker_pct": round(usdt_vs_broker_pct, 3),
        "krw_price_component_pct": round(price_krw_gap_pct, 3),
        "krw_fx_component_pct": round(fx_krw_gap_pct, 3),
        "reference_close_krw_weekend": _format_krw(ref_krw_broker_base),
        "hl_price_krw_effective": _format_krw(hl_krw_usdt),
        "reference_close_krw_broker": _format_krw(reference_close * broker_fx),
    }


def compute_sector_heatmap(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    buckets: dict[str, list[float]] = {}
    for row in rows:
        gap = row.get("gap_pct")
        if gap is None:
            continue
        sector = row.get("sector") or get_ticker_sector(row["ticker"])
        buckets.setdefault(sector, []).append(float(gap))

    heatmap: list[dict[str, Any]] = []
    for sector, gaps in buckets.items():
        avg = sum(gaps) / len(gaps)
        heatmap.append(
            {
                "sector": sector,
                "avg_gap_pct": round(avg, 2),
                "count": len(gaps),
                "max_gap_pct": round(max(gaps), 2),
                "min_gap_pct": round(min(gaps), 2),
                "heat_class": diagnose_gap(avg)[1],
            }
        )
    heatmap.sort(key=lambda x: abs(x["avg_gap_pct"]), reverse=True)
    return heatmap


def get_ticker_history_stats(ticker: str) -> dict[str, Any]:
    ticker = ticker.upper()
    rows = [r for r in load_gap_history_rows() if r.get("ticker") == ticker]
    if not rows:
        return {"ticker": ticker, "samples": 0}

    gaps: list[float] = []
    weekends: set[str] = set()
    hint_buckets: dict[str, list[float]] = {}

    for row in rows:
        try:
            gap = float(row["gap_pct"])
        except (KeyError, TypeError, ValueError):
            continue
        gaps.append(gap)
        if row.get("reference_date"):
            weekends.add(row["reference_date"])
        hint = row.get("monday_hint") or "기타"
        hint_buckets.setdefault(hint, []).append(gap)

    avg_gap = sum(gaps) / len(gaps)
    variance = sum((g - avg_gap) ** 2 for g in gaps) / len(gaps)
    bullish_hints = sum(1 for h in hint_buckets if "갭업" in h)
    bearish_hints = sum(1 for h in hint_buckets if "갭다운" in h)

    return {
        "ticker": ticker,
        "samples": len(gaps),
        "weekend_sessions": len(weekends),
        "avg_gap_pct": round(avg_gap, 3),
        "min_gap_pct": round(min(gaps), 3),
        "max_gap_pct": round(max(gaps), 3),
        "gap_std": round(variance ** 0.5, 3),
        "bullish_hint_weeks": bullish_hints,
        "bearish_hint_weeks": bearish_hints,
        "recent_avg_gap_pct": round(sum(gaps[-24:]) / min(len(gaps), 24), 3),
        "note": "월요일 적중률은 주말 데이터가 쌓이면 자동 산출 예정",
    }


def parse_reference_date_label(label: str) -> date | None:
    match = re.search(r"(\d{4}-\d{2}-\d{2})", label or "")
    if not match:
        return None
    try:
        return datetime.strptime(match.group(1), "%Y-%m-%d").date()
    except ValueError:
        return None


def monday_after_reference(ref_date: date) -> date:
    if ref_date.weekday() == 4:
        return ref_date + timedelta(days=3)
    days_ahead = (7 - ref_date.weekday()) % 7
    if days_ahead == 0:
        days_ahead = 7
    return ref_date + timedelta(days=days_ahead)


def _fetch_yahoo_open_on_date(ticker: str, target: date, timeout: float = 10.0) -> float | None:
    bar = _fetch_yahoo_daily_bar(ticker, target, timeout=timeout)
    return bar.get("open")


def _fetch_yahoo_daily_bar(ticker: str, target: date, timeout: float = 10.0) -> dict[str, float | None]:
    start = datetime.combine(target - timedelta(days=2), dt_time.min, tzinfo=timezone.utc)
    end = datetime.combine(target + timedelta(days=2), dt_time.min, tzinfo=timezone.utc)
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{ticker}"
    params = {
        "interval": "1d",
        "period1": int(start.timestamp()),
        "period2": int(end.timestamp()),
    }
    headers = {"User-Agent": "Mozilla/5.0 (compatible; market24/1.0)"}
    empty: dict[str, float | None] = {"open": None, "close": None}
    try:
        resp = requests.get(url, params=params, headers=headers, timeout=timeout)
        resp.raise_for_status()
        results = resp.json().get("chart", {}).get("result") or []
        if not results:
            return empty
        block = results[0]
        timestamps = block.get("timestamp") or []
        quotes = (block.get("indicators", {}).get("quote") or [{}])[0]
        opens = quotes.get("open") or []
        closes = quotes.get("close") or []
        target_str = target.isoformat()
        for ts, op, cl in zip(timestamps, opens, closes):
            if op is None and cl is None:
                continue
            day = datetime.fromtimestamp(int(ts), tz=timezone.utc).strftime("%Y-%m-%d")
            if day == target_str:
                return {
                    "open": float(op) if op is not None else None,
                    "close": float(cl) if cl is not None else None,
                }
        return empty
    except Exception as exc:
        logger.warning("Yahoo daily bar fetch failed %s %s: %s", ticker, target, exc)
        return empty


def _hint_direction(hint: str) -> str | None:
    if not hint:
        return None
    if "갭업" in hint:
        return "up"
    if "갭다운" in hint:
        return "down"
    if "제한적" in hint:
        return "flat"
    return None


def compute_trust_fields(row: dict[str, Any]) -> dict[str, Any]:
    gap = row.get("gap_pct")
    if gap is None:
        return {}
    gap_abs = abs(float(gap))
    liq = row.get("liquidity_tier", "medium")
    score = 100
    if liq == "low":
        score -= 35
    elif liq == "medium":
        score -= 10
    if gap_abs >= 5:
        score -= 25
    elif gap_abs >= 3:
        score -= 15
    elif gap_abs >= 2:
        score -= 5
    score = max(0, min(100, score))
    if score >= 70:
        label, css = "신뢰도 높음", "trust-high"
    elif score >= 45:
        label, css = "참고 가능", "trust-medium"
    else:
        label, css = "괴리 참고용", "trust-low"
    return {"trust_score": score, "trust_label": label, "trust_class": css}


def build_trust_rankings(rows: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    ranked = [r for r in rows if r.get("trust_score") is not None]
    if not ranked:
        return {"trusted": [], "caution": []}

    def slim(r: dict[str, Any]) -> dict[str, Any]:
        return {
            "ticker": r["ticker"],
            "name": r.get("name", r["ticker"]),
            "gap_pct": r.get("gap_pct"),
            "trust_score": r.get("trust_score"),
            "trust_label": r.get("trust_label"),
            "liquidity_label": r.get("liquidity_label"),
        }

    trusted = sorted(ranked, key=lambda r: r["trust_score"], reverse=True)[:5]
    caution = sorted(ranked, key=lambda r: r["trust_score"])[:5]
    return {"trusted": [slim(r) for r in trusted], "caution": [slim(r) for r in caution]}


def _last_weekend_snapshots() -> dict[tuple[str, str], dict[str, str]]:
    grouped: dict[tuple[str, str], list[dict[str, str]]] = {}
    for row in load_gap_history_rows():
        ref = row.get("reference_date") or ""
        ticker = row.get("ticker") or ""
        if not ref or not ticker:
            continue
        grouped.setdefault((ref, ticker.upper()), []).append(row)
    out: dict[tuple[str, str], dict[str, str]] = {}
    for key, items in grouped.items():
        items.sort(key=lambda r: r.get("logged_at_et", ""))
        out[key] = items[-1]
    return out


def _fetch_gap_accuracy_raw() -> dict[str, Any]:
    snapshots = _last_weekend_snapshots()
    if not snapshots:
        return {"evaluated": 0, "weekends": 0, "note": "히스토리 데이터가 아직 없습니다."}

    now_et = to_et()
    monday_open_cache: dict[tuple[str, str], float | None] = {}

    direction_hits = direction_total = 0
    hint_hits = hint_total = 0
    errors: list[float] = []
    ticker_stats: dict[str, dict[str, int]] = {}
    weekend_refs: set[str] = set()

    for (ref_label, ticker), snap in snapshots.items():
        ref_date = parse_reference_date_label(ref_label)
        if not ref_date:
            continue
        monday = monday_after_reference(ref_date)
        monday_open_et = datetime.combine(monday, REGULAR_SESSION_OPEN, tzinfo=US_EASTERN)
        if now_et < monday_open_et:
            continue

        try:
            ref_close = float(snap["reference_close_usd"])
            pred_gap = float(snap["gap_pct"])
        except (KeyError, TypeError, ValueError):
            continue
        if ref_close <= 0:
            continue

        cache_key = (ticker, monday.isoformat())
        if cache_key not in monday_open_cache:
            monday_open_cache[cache_key] = _fetch_yahoo_open_on_date(ticker, monday)
        mon_open = monday_open_cache[cache_key]
        if mon_open is None:
            continue

        actual_gap = (mon_open - ref_close) / ref_close * 100.0
        weekend_refs.add(ref_label)
        errors.append(abs(pred_gap - actual_gap))

        pred_dir = 1 if pred_gap > 0.5 else (-1 if pred_gap < -0.5 else 0)
        act_dir = 1 if actual_gap > 0.5 else (-1 if actual_gap < -0.5 else 0)
        if pred_dir != 0 and act_dir != 0:
            direction_total += 1
            if pred_dir == act_dir:
                direction_hits += 1

        hint_dir = _hint_direction(snap.get("monday_hint", ""))
        if hint_dir == "up" and actual_gap > 0.5:
            hint_total += 1
            hint_hits += 1
        elif hint_dir == "down" and actual_gap < -0.5:
            hint_total += 1
            hint_hits += 1
        elif hint_dir == "flat" and abs(actual_gap) <= 0.5:
            hint_total += 1
            hint_hits += 1
        elif hint_dir in ("up", "down", "flat"):
            hint_total += 1

        ts = ticker_stats.setdefault(ticker, {"hits": 0, "total": 0})
        if pred_dir != 0 and act_dir != 0:
            ts["total"] += 1
            if pred_dir == act_dir:
                ts["hits"] += 1

    top_tickers = sorted(
        [
            {
                "ticker": t,
                "accuracy_pct": round(s["hits"] / s["total"] * 100, 1) if s["total"] else None,
                "samples": s["total"],
            }
            for t, s in ticker_stats.items()
            if s["total"] > 0
        ],
        key=lambda x: (x["accuracy_pct"] or 0, x["samples"]),
        reverse=True,
    )[:8]

    return {
        "evaluated": direction_total,
        "weekends": len(weekend_refs),
        "direction_accuracy_pct": round(direction_hits / direction_total * 100, 1)
        if direction_total
        else None,
        "hint_accuracy_pct": round(hint_hits / hint_total * 100, 1) if hint_total else None,
        "avg_error_pct": round(sum(errors) / len(errors), 2) if errors else None,
        "direction_hits": direction_hits,
        "hint_hits": hint_hits,
        "hint_total": hint_total,
        "top_tickers": top_tickers,
        "note": "완료된 주말(월요일 개장 후)만 집계 · HL 주말 괴리 vs 월요일 시가",
    }


def get_gap_accuracy_report() -> dict[str, Any]:
    return _gap_accuracy_cache.get_or_set("gap_accuracy", _fetch_gap_accuracy_raw)


def earnings_yahoo_symbol(ticker: str) -> str | None:
    ticker = ticker.upper()
    if ticker in EARNINGS_SKIP_TICKERS:
        return None
    if "ETF" in (TICKER_SECTORS.get(ticker) or ""):
        return None
    return YAHOO_EARNINGS_TICKER_MAP.get(ticker, ticker)


def earnings_eligible_tickers(tickers: list[str]) -> list[str]:
    return [t for t in tickers if earnings_yahoo_symbol(t)]


@contextmanager
def _quiet_yfinance_logs():
    yf_logger = logging.getLogger("yfinance")
    prev = yf_logger.level
    yf_logger.setLevel(logging.CRITICAL)
    try:
        yield
    finally:
        yf_logger.setLevel(prev)


def _fetch_earnings_calendar_datetimes(yahoo_symbol: str) -> list[datetime]:
    try:
        with _quiet_yfinance_logs():
            cal = yf.Ticker(yahoo_symbol).calendar
        if not cal:
            return []
        raw = cal.get("Earnings Date")
        if raw is None:
            return []
        items = raw if isinstance(raw, list) else [raw]
        out: list[datetime] = []
        for item in items:
            if isinstance(item, datetime):
                dt = item
            elif isinstance(item, date):
                dt = datetime.combine(item, dt_time(16, 0))
            else:
                continue
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=US_EASTERN)
            else:
                dt = dt.astimezone(US_EASTERN)
            out.append(dt)
        return out
    except Exception as exc:
        logger.debug("Earnings calendar failed %s: %s", yahoo_symbol, exc)
        return []


def _fetch_ticker_earnings_datetimes(yahoo_symbol: str) -> list[datetime]:
    merged: dict[date, datetime] = {}
    for dt in _fetch_earnings_calendar_datetimes(yahoo_symbol):
        merged[dt.date()] = dt
    try:
        with _quiet_yfinance_logs():
            df = yf.Ticker(yahoo_symbol).get_earnings_dates(limit=8)
        if df is not None and not df.empty:
            for ts in df.index:
                if hasattr(ts, "to_pydatetime"):
                    dt = ts.to_pydatetime()
                else:
                    dt = ts
                if dt.tzinfo is None:
                    dt = dt.replace(tzinfo=US_EASTERN)
                else:
                    dt = dt.astimezone(US_EASTERN)
                merged.setdefault(dt.date(), dt)
    except Exception as exc:
        logger.debug("Earnings history failed %s: %s", yahoo_symbol, exc)
    return sorted(merged.values(), key=lambda d: d.date(), reverse=True)


def get_ticker_earnings_datetimes(ticker: str) -> list[datetime]:
    yahoo_sym = earnings_yahoo_symbol(ticker)
    if not yahoo_sym:
        return []
    now = time.monotonic()
    with _earnings_lock:
        cached = _earnings_cache.get(ticker)
        if cached and now - cached[0] < EARNINGS_CACHE_TTL:
            return cached[1]
    dates = _fetch_ticker_earnings_datetimes(yahoo_sym)
    with _earnings_lock:
        _earnings_cache[ticker] = (time.monotonic(), dates)
    return dates


def classify_weekend_earnings(
    earn_dts: list[datetime],
    ref_date: date,
    as_of: date | None = None,
) -> dict[str, Any] | None:
    if not earn_dts:
        return None
    as_of = as_of or to_et().date()
    monday = monday_after_reference(ref_date)
    sat = ref_date + timedelta(days=1)
    sun = ref_date + timedelta(days=2)
    best: dict[str, Any] | None = None
    best_rank = 99

    for dt in earn_dts:
        ed = dt.date()
        t = dt.time()
        tag: dict[str, Any] | None = None
        rank = 99
        upcoming = ed >= as_of
        suffix = " (예정)" if upcoming and ed != as_of else ""

        if ed == ref_date:
            if t >= REGULAR_SESSION_CLOSE or t <= dt_time(8, 0):
                tag = {
                    "tag": "실적 장후" + suffix,
                    "tag_class": "earn-amc",
                    "earnings_at": dt.strftime("%Y-%m-%d %H:%M ET"),
                    "note": "금요일 장후 실적 — 주말 HL 괴리 해석 주의",
                }
                rank = 1
            else:
                tag = {
                    "tag": "실적 금요일" + suffix,
                    "tag_class": "earn-amc",
                    "earnings_at": dt.strftime("%Y-%m-%d %H:%M ET"),
                    "note": "금요일 실적 발표",
                }
                rank = 2
        elif ed == sat or ed == sun:
            tag = {
                "tag": ("실적 예정" if upcoming else "실적 주말"),
                "tag_class": "earn-weekend",
                "earnings_at": dt.strftime("%Y-%m-%d %H:%M ET"),
                "note": "주말 실적 — HL·본장 괴리 변동성 확대",
            }
            rank = 1
        elif ed == monday:
            if t <= REGULAR_SESSION_OPEN:
                tag = {
                    "tag": ("실적 BMO" if not upcoming else "실적 BMO (예정)"),
                    "tag_class": "earn-bmo",
                    "earnings_at": dt.strftime("%Y-%m-%d %H:%M ET"),
                    "note": "월요일 장전 실적 — 시가 갭 주의",
                }
                rank = 1
            else:
                tag = {
                    "tag": "실적 월요일" + suffix,
                    "tag_class": "earn-bmo",
                    "earnings_at": dt.strftime("%Y-%m-%d %H:%M ET"),
                    "note": "월요일 실적 발표",
                }
                rank = 3
        elif ref_date - timedelta(days=5) <= ed < ref_date:
            tag = {
                "tag": "실적 직전",
                "tag_class": "earn-near",
                "earnings_at": dt.strftime("%Y-%m-%d %H:%M ET"),
                "note": "최근 실적 — 괴리 해석에 반영",
            }
            rank = 4
        if tag and rank < best_rank:
            best = tag
            best_rank = rank

    if best:
        return best

    future = sorted((dt for dt in earn_dts if dt.date() >= as_of), key=lambda d: d.date())
    if future:
        nearest = future[0]
        nd = nearest.date()
        days_until = (nd - as_of).days
        if days_until <= 21:
            return {
                "tag": "실적 임박",
                "tag_class": "earn-near",
                "earnings_at": nearest.strftime("%Y-%m-%d ET"),
                "note": f"다음 실적 D-{days_until} ({nd.strftime('%m/%d')}) — 괴리 해석 참고",
            }
    return None


def classify_upcoming_earnings(
    earn_dts: list[datetime],
    as_of: date | None = None,
    horizon_days: int = 21,
) -> dict[str, Any] | None:
    if not earn_dts:
        return None
    as_of = as_of or to_et().date()
    future = sorted((dt for dt in earn_dts if dt.date() >= as_of), key=lambda d: d.date())
    if not future:
        return None
    nearest = future[0]
    nd = nearest.date()
    days_until = (nd - as_of).days
    if days_until > horizon_days:
        return None
    return {
        "tag": "실적 임박",
        "tag_class": "earn-near",
        "earnings_at": nearest.strftime("%Y-%m-%d ET"),
        "note": f"다음 실적 D-{days_until} ({nd.strftime('%m/%d')})",
    }


def classify_ticker_earnings(
    earn_dts: list[datetime],
    ref_date: date | None = None,
    as_of: date | None = None,
) -> dict[str, Any] | None:
    if ref_date:
        tag = classify_weekend_earnings(earn_dts, ref_date, as_of)
        if tag:
            return tag
    return classify_upcoming_earnings(earn_dts, as_of)


def build_earnings_tags_map(
    tickers: list[str],
    reference_date: str | None = None,
) -> dict[str, dict[str, Any]]:
    ref = parse_reference_date_label(reference_date) if reference_date else None
    tags: dict[str, dict[str, Any]] = {}
    eligible = earnings_eligible_tickers(tickers)
    if not eligible:
        return tags
    with ThreadPoolExecutor(max_workers=6) as pool:
        futures = {pool.submit(get_ticker_earnings_datetimes, t): t for t in eligible}
        for fut in as_completed(futures):
            ticker = futures[fut]
            try:
                tag = classify_ticker_earnings(fut.result(), ref)
                if tag:
                    tags[ticker] = tag
            except Exception as exc:
                logger.debug("Earnings tag skip %s: %s", ticker, exc)
    return tags


def get_earnings_tags_bulk(
    tickers: list[str],
    reference_date: str | None = None,
) -> dict[str, dict[str, Any]]:
    global _earnings_snapshot
    cache_key = reference_date or f"live:{to_et().date().isoformat()}"
    key = f"earnings:v4:{cache_key}"
    tags = _earnings_bulk_cache.get_or_set(
        key,
        lambda: build_earnings_tags_map(tickers, reference_date),
    )
    if tags:
        _earnings_snapshot = tags
    return tags


def apply_earnings_tags_to_rows(
    rows: list[dict[str, Any]],
    earnings_tags: dict[str, dict[str, Any]],
) -> None:
    for row in rows:
        tag = earnings_tags.get(row["ticker"])
        if tag:
            row["earnings_tag"] = tag.get("tag")
            row["earnings_tag_class"] = tag.get("tag_class")
            row["earnings_note"] = tag.get("note")
        else:
            row.pop("earnings_tag", None)
            row.pop("earnings_tag_class", None)
            row.pop("earnings_note", None)


def attach_earnings_to_payload(payload: dict[str, Any]) -> None:
    """실적 태그는 캐시/비동기 API만 사용 (요청마다 yfinance 조회하지 않음)."""
    rows = payload.get("rows") or []
    tags = dict(_earnings_snapshot) if _earnings_snapshot else {}
    if tags:
        payload["earnings_tags"] = tags
        apply_earnings_tags_to_rows(rows, tags)
    payload["earnings_pending"] = not bool(tags)


def is_port_available(port: int) -> bool:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        try:
            sock.bind(("0.0.0.0", port))
            return True
        except OSError:
            return False


def pick_listen_port(preferred: int) -> int:
    for port in (preferred, 5001, 5002, 8080):
        if is_port_available(port):
            if port != preferred:
                logger.warning("포트 %s 사용 중 → %s 로 시작합니다", preferred, port)
            return port
    return preferred


def warm_earnings_cache() -> None:
    try:
        load_config()
        tickers = [item["ticker"] for item in get_watchlist()]
        if not tickers:
            return
        get_earnings_tags_bulk(tickers, None)
        logger.info(
            "실적 태그 캐시 준비 (%d/%d 종목)",
            len(earnings_eligible_tickers(tickers)),
            len(tickers),
        )
    except Exception as exc:
        logger.warning("실적 캐시 워밍 실패: %s", exc)


def get_macro_events_upcoming(days: int = 14) -> list[dict[str, Any]]:
    load_config()
    events = _config.get("macro_events") or []
    today = to_et().date()
    end = today + timedelta(days=days)
    out: list[dict[str, Any]] = []
    for ev in events:
        if not isinstance(ev, dict):
            continue
        raw_date = ev.get("date")
        if not raw_date:
            continue
        try:
            ev_date = datetime.strptime(str(raw_date), "%Y-%m-%d").date()
        except ValueError:
            continue
        if today <= ev_date <= end:
            out.append(
                {
                    "date": ev_date.isoformat(),
                    "label": ev.get("label") or "매크로",
                    "tag_class": ev.get("tag_class") or "macro-event",
                }
            )
    out.sort(key=lambda x: x["date"])
    return out


def get_macro_events_for_weekend(reference_date: str | None) -> list[dict[str, Any]]:
    load_config()
    events = _config.get("macro_events") or []
    ref = parse_reference_date_label(reference_date or "")
    if not ref:
        return []
    monday = monday_after_reference(ref)
    window_start = ref - timedelta(days=1)
    out: list[dict[str, Any]] = []
    for ev in events:
        if not isinstance(ev, dict):
            continue
        raw_date = ev.get("date")
        if not raw_date:
            continue
        try:
            ev_date = datetime.strptime(str(raw_date), "%Y-%m-%d").date()
        except ValueError:
            continue
        if window_start <= ev_date <= monday:
            out.append(
                {
                    "date": ev_date.isoformat(),
                    "label": ev.get("label") or "매크로",
                    "tag_class": ev.get("tag_class") or "macro-event",
                }
            )
    return out


def _backtest_signal(strategy: str, gap_pct: float, threshold: float, hint: str) -> str | None:
    thr = abs(threshold)
    if strategy == "long_oversold":
        return "long" if gap_pct <= -thr else None
    if strategy == "short_overbought":
        return "short" if gap_pct >= thr else None
    if strategy == "follow_hint":
        direction = _hint_direction(hint)
        if direction == "up":
            return "long"
        if direction == "down":
            return "short"
    return None


def run_gap_backtest(
    strategy: str = "long_oversold",
    threshold: float = 2.0,
    exit_mode: str = "monday_close",
    ticker: str | None = None,
) -> dict[str, Any]:
    strategy = strategy if strategy in ("long_oversold", "short_overbought", "follow_hint") else "long_oversold"
    exit_mode = exit_mode if exit_mode in ("monday_close", "gap_capture") else "monday_close"
    ticker_filter = ticker.upper().strip() if ticker else None

    snapshots = _last_weekend_snapshots()
    if not snapshots:
        return {
            "strategy": strategy,
            "threshold_pct": threshold,
            "exit_mode": exit_mode,
            "trades": [],
            "summary": {"total_trades": 0},
            "note": "백테스트에 필요한 주말 히스토리가 아직 없습니다.",
        }

    now_et = to_et()
    bar_cache: dict[tuple[str, str], dict[str, float | None]] = {}
    trades: list[dict[str, Any]] = []

    for (ref_label, sym), snap in sorted(snapshots.items()):
        if ticker_filter and sym != ticker_filter:
            continue
        ref_date = parse_reference_date_label(ref_label)
        if not ref_date:
            continue
        monday = monday_after_reference(ref_date)
        monday_open_et = datetime.combine(monday, REGULAR_SESSION_OPEN, tzinfo=US_EASTERN)
        if now_et < monday_open_et:
            continue

        try:
            gap_pct = float(snap["gap_pct"])
            ref_close = float(snap["reference_close_usd"])
        except (KeyError, TypeError, ValueError):
            continue
        if ref_close <= 0:
            continue

        side = _backtest_signal(strategy, gap_pct, threshold, snap.get("monday_hint", ""))
        if not side:
            continue

        cache_key = (sym, monday.isoformat())
        if cache_key not in bar_cache:
            bar_cache[cache_key] = _fetch_yahoo_daily_bar(sym, monday)
        bar = bar_cache[cache_key]
        mon_open = bar.get("open")
        mon_close = bar.get("close")
        if mon_open is None or mon_open <= 0:
            continue

        if exit_mode == "gap_capture":
            ret_pct = (mon_open - ref_close) / ref_close * 100.0
            if side == "short":
                ret_pct = -ret_pct
        else:
            if mon_close is None:
                continue
            ret_pct = (mon_close - mon_open) / mon_open * 100.0
            if side == "short":
                ret_pct = -ret_pct

        actual_gap = (mon_open - ref_close) / ref_close * 100.0
        trades.append(
            {
                "reference_date": ref_label,
                "ticker": sym,
                "side": side,
                "weekend_gap_pct": round(gap_pct, 2),
                "monday_open_gap_pct": round(actual_gap, 2),
                "return_pct": round(ret_pct, 2),
                "monday_hint": snap.get("monday_hint"),
            }
        )

    if not trades:
        labels = {
            "long_oversold": f"주말 HL 괴리 ≤ −{abs(threshold)}% → 월요일 롱",
            "short_overbought": f"주말 HL 괴리 ≥ +{abs(threshold)}% → 월요일 숏",
            "follow_hint": "월요일 힌트 방향 추종",
        }
        return {
            "strategy": strategy,
            "threshold_pct": threshold,
            "exit_mode": exit_mode,
            "trades": [],
            "summary": {"total_trades": 0},
            "note": f"완료된 주말 중 신호 없음 · {labels.get(strategy, strategy)}",
        }

    returns = [t["return_pct"] for t in trades]
    wins = sum(1 for r in returns if r > 0)
    equity = 1.0
    peak = 1.0
    max_dd = 0.0
    for r in returns:
        equity *= 1 + r / 100.0
        peak = max(peak, equity)
        dd = (peak - equity) / peak * 100.0
        max_dd = max(max_dd, dd)

    return {
        "strategy": strategy,
        "threshold_pct": threshold,
        "exit_mode": exit_mode,
        "trades": sorted(trades, key=lambda t: t["reference_date"], reverse=True),
        "summary": {
            "total_trades": len(trades),
            "win_rate_pct": round(wins / len(trades) * 100, 1),
            "avg_return_pct": round(sum(returns) / len(returns), 2),
            "total_return_pct": round((equity - 1) * 100, 2),
            "max_drawdown_pct": round(max_dd, 2),
            "best_trade_pct": round(max(returns), 2),
            "worst_trade_pct": round(min(returns), 2),
        },
        "note": "완료된 주말만 집계 · HL 주말 마지막 스냅샷 기준 · Yahoo 월요일 OHLC",
    }


def get_gap_backtest_report(
    strategy: str = "long_oversold",
    threshold: float = 2.0,
    exit_mode: str = "monday_close",
    ticker: str | None = None,
) -> dict[str, Any]:
    key = f"backtest:{strategy}:{threshold}:{exit_mode}:{ticker or 'ALL'}"
    return _cache.get_or_set(
        key,
        lambda: run_gap_backtest(strategy, threshold, exit_mode, ticker),
    )


def public_api_key() -> str:
    return os.getenv("PUBLIC_API_KEY", "").strip()


def api_key_valid() -> bool:
    expected = public_api_key()
    if not expected:
        return True
    provided = (request.headers.get("X-API-Key") or request.args.get("api_key") or "").strip()
    return preview_tokens_match(provided, expected)


def telegram_configured() -> bool:
    return bool(
        os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
        and os.getenv("TELEGRAM_CHAT_ID", "").strip()
    )


def send_telegram(text: str) -> bool:
    token = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
    chat_id = os.getenv("TELEGRAM_CHAT_ID", "").strip()
    if not token or not chat_id:
        return False
    try:
        resp = requests.post(
            f"https://api.telegram.org/bot{token}/sendMessage",
            json={"chat_id": chat_id, "text": text, "parse_mode": "HTML"},
            timeout=10,
        )
        return resp.ok
    except Exception as exc:
        logger.warning("Telegram send failed: %s", exc)
        return False


def _alert_ticker_filter() -> set[str]:
    load_config()
    tickers = {str(t).upper() for t in (_config.get("alert_tickers") or [])}
    env_val = os.getenv("ALERT_TICKERS", "").strip()
    if env_val:
        tickers.update(t.strip().upper() for t in env_val.split(",") if t.strip())
    return tickers


def maybe_send_telegram_alerts(rows: list[dict[str, Any]], gap_active: bool) -> None:
    if not gap_active or not telegram_configured():
        return
    load_config()
    up_thr = float(_config.get("alert_gap_up_pct", 3.0))
    down_thr = float(_config.get("alert_gap_down_pct", -3.0))
    watch = _alert_ticker_filter()
    if not watch:
        return

    bucket = to_et().strftime("%Y-%m-%d %H")
    for row in rows:
        ticker = row.get("ticker", "")
        if ticker not in watch:
            continue
        gap = row.get("gap_pct")
        if gap is None or (gap < up_thr and gap > down_thr):
            continue
        dedup = f"tg:{ticker}:{bucket}"
        with _telegram_lock:
            if dedup in _telegram_sent:
                continue
            _telegram_sent.add(dedup)
        hl = row.get("hl_price")
        hl_txt = f"${hl:.2f}" if hl is not None else "—"
        hint = row.get("monday_hint") or ""
        send_telegram(f"🚨 <b>{ticker}</b> 괴리 {gap:+.2f}%\nHL {hl_txt} · {hint}")


def public_row(row: dict[str, Any]) -> dict[str, Any]:
    return {
        "ticker": row.get("ticker"),
        "name": row.get("name"),
        "sector": row.get("sector"),
        "gap_pct": row.get("gap_pct"),
        "krw_gap_pct": row.get("krw_gap_pct"),
        "hl_price": row.get("hl_price"),
        "hl_price_krw": row.get("hl_price_krw"),
        "reference_close": row.get("reference_close"),
        "trust_score": row.get("trust_score"),
        "trust_label": row.get("trust_label"),
        "diagnosis": row.get("diagnosis"),
        "monday_hint": row.get("monday_hint"),
        "hl_url": row.get("hl_url"),
    }


PWA_MANIFEST = {
    "name": "Market24 괴리율",
    "short_name": "Market24",
    "description": "Hyperliquid vs 본장 주말 괴리율 대시보드",
    "start_url": "/",
    "display": "standalone",
    "background_color": "#0d1117",
    "theme_color": "#0d1117",
    "lang": "ko",
    "icons": [
        {
            "src": "/icon.svg",
            "sizes": "any",
            "type": "image/svg+xml",
            "purpose": "any maskable",
        }
    ],
}

SERVICE_WORKER_JS = """
const CACHE = 'market24-v1';
self.addEventListener('install', (e) => {
  self.skipWaiting();
});
self.addEventListener('activate', (e) => {
  e.waitUntil(self.clients.claim());
});
self.addEventListener('fetch', (e) => {
  if (e.request.method !== 'GET') return;
  const url = new URL(e.request.url);
  if (url.pathname.startsWith('/api/')) return;
  e.respondWith(
    fetch(e.request).catch(() => caches.match(e.request))
  );
});
"""

ICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 192 192">
  <rect width="192" height="192" rx="24" fill="#0d1117"/>
  <rect x="16" y="16" width="160" height="160" rx="16" fill="none" stroke="#7ee787" stroke-width="4"/>
  <text x="96" y="118" text-anchor="middle" font-family="system-ui,sans-serif" font-size="52" font-weight="700" fill="#7ee787">M24</text>
</svg>"""

EMBED_TEMPLATE = """<!DOCTYPE html>
<html lang="ko"><head>
<meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Market24 TOP 괴리</title>
<style>
  body{font-family:system-ui,sans-serif;background:#0d1117;color:#e6edf3;margin:0;padding:12px;font-size:13px}
  h1{font-size:14px;margin:0 0 8px;color:#7ee787}
  table{width:100%;border-collapse:collapse}
  th,td{padding:6px 8px;border-bottom:1px solid #30363d;text-align:right}
  th:first-child,td:first-child{text-align:left}
  .pos{color:#f85149}.neg{color:#3fb950}
  .meta{color:#8b949e;font-size:11px;margin-bottom:8px}
</style></head><body>
<h1>주말 괴리 TOP</h1>
<div class="meta" id="meta">로딩…</div>
<table><thead><tr><th>종목</th><th>괴리</th><th>HL</th></tr></thead><tbody id="body"></tbody></table>
<script>
async function load(){
  const headers = {};
  const key = new URLSearchParams(location.search).get('api_key');
  if (key) headers['X-API-Key'] = key;
  const r = await fetch('/api/v1/gaps/top?limit=8', {headers});
  const d = await r.json();
  document.getElementById('meta').textContent = (d.updated_at_kst || '') + (d.gap_active ? ' · 괴리 모드' : ' · HL 실시간');
  const tb = document.getElementById('body');
  if (!d.rows || !d.rows.length) { tb.innerHTML = '<tr><td colspan="3">데이터 없음</td></tr>'; return; }
  tb.innerHTML = d.rows.map(row => {
    const g = row.gap_pct, cls = g == null ? '' : (g >= 0 ? 'pos' : 'neg');
    const gs = g == null ? '—' : ((g>=0?'+':'') + g.toFixed(2) + '%');
    const p = row.hl_price != null ? '$' + row.hl_price.toFixed(2) : '—';
    return `<tr><td>${row.ticker}</td><td class="${cls}">${gs}</td><td>${p}</td></tr>`;
  }).join('');
}
load(); setInterval(load, 60000);
</script></body></html>"""


def get_kst_timeline_info(now: datetime | None = None) -> dict[str, Any]:
    now_et = to_et(now)
    now_kst = now_et.astimezone(KOREA)

    wd = now_et.weekday()
    days_since_fri = (wd - 4) % 7
    window_start_et = datetime.combine(
        (now_et - pd.Timedelta(days=days_since_fri)).date(),
        AFTER_HOURS_CLOSE,
        tzinfo=US_EASTERN,
    )
    if now_et < window_start_et:
        window_start_et -= pd.Timedelta(days=7)

    days_until_mon = (7 - window_start_et.weekday()) % 7
    if days_until_mon == 0:
        days_until_mon = 7
    window_end_et = datetime.combine(
        (window_start_et + pd.Timedelta(days=days_until_mon)).date(),
        REGULAR_SESSION_OPEN,
        tzinfo=US_EASTERN,
    )

    start_kst = window_start_et.astimezone(KOREA)
    end_kst = window_end_et.astimezone(KOREA)
    total = (window_end_et - window_start_et).total_seconds()
    elapsed = max(0.0, min(total, (now_et - window_start_et).total_seconds()))
    progress = round(elapsed / total * 100, 1) if total > 0 else 0.0

    def fmt_kst(dt: datetime) -> str:
        return dt.strftime("%m/%d %H:%M KST")

    markers = [
        {"label": "금 애프터마켓 마감", "kst": fmt_kst(start_kst), "pct": 0},
        {"label": "토요일", "kst": fmt_kst(start_kst + pd.Timedelta(hours=12)), "pct": 25},
        {"label": "일요일", "kst": fmt_kst(start_kst + pd.Timedelta(days=1, hours=15)), "pct": 60},
        {"label": "월 데이장 개장", "kst": fmt_kst(end_kst), "pct": 100},
    ]

    phase = "주말 장외"
    if is_nasdaq_holiday(now_et.date()):
        phase = "미국 휴장일"
    elif now_kst.weekday() == 5:
        phase = "토요일 (KST)"
    elif now_kst.weekday() == 6:
        phase = "일요일 (KST)"
    elif now_kst.weekday() == 0 and now_et.time() < REGULAR_SESSION_OPEN:
        phase = "월요일 장전 (KST)"

    in_window = is_gap_display_window(now_et)
    if in_window:
        status_message = f"괴리율 표시 구간 · {phase}"
    else:
        next_start_et = window_start_et
        if now_et >= window_end_et:
            next_start_et = window_start_et + pd.Timedelta(days=7)
        elif now_et >= window_start_et:
            next_start_et = window_start_et + pd.Timedelta(days=7)
        next_end_et = next_start_et + (window_end_et - window_start_et)
        hours_until = max(0.0, (next_start_et - now_et).total_seconds() / 3600.0)
        start_kst = next_start_et.astimezone(KOREA)
        end_kst = next_end_et.astimezone(KOREA)
        if hours_until < 48:
            status_message = f"다음 구간 {fmt_kst(start_kst)} 시작 · {hours_until:.0f}시간 후"
        else:
            status_message = f"다음 구간 {fmt_kst(start_kst)} ~ {fmt_kst(end_kst)}"
        progress = 0.0
        markers = [
            {"label": "다음 금 애프터마켓", "kst": fmt_kst(start_kst), "pct": 0},
            {"label": "토요일", "kst": fmt_kst(start_kst + pd.Timedelta(hours=12)), "pct": 25},
            {"label": "일요일", "kst": fmt_kst(start_kst + pd.Timedelta(days=1, hours=15)), "pct": 60},
            {"label": "월 데이장 개장", "kst": fmt_kst(end_kst), "pct": 100},
        ]

    return {
        "start_kst": fmt_kst(start_kst),
        "end_kst": fmt_kst(end_kst),
        "now_kst": fmt_kst(now_kst),
        "progress_pct": progress,
        "phase": phase,
        "markers": markers,
        "active": in_window,
        "status_message": status_message,
    }


def _afterhours_close_from_intraday(series: pd.Series) -> float | None:
    if series is None or series.empty:
        return None
    s = series.dropna().sort_index()
    if s.empty:
        return None
    idx = s.index
    if idx.tz is None:
        idx = idx.tz_localize(US_EASTERN)
    else:
        idx = idx.tz_convert(US_EASTERN)
    s = pd.Series(s.values, index=idx)
    ah = s[(s.index.time >= REGULAR_SESSION_CLOSE) & (s.index.time <= AFTER_HOURS_CLOSE)]
    if not ah.empty:
        return float(ah.iloc[-1])
    reg = s[(s.index.time >= REGULAR_SESSION_OPEN) & (s.index.time < REGULAR_SESSION_CLOSE)]
    if not reg.empty:
        return float(reg.iloc[-1])
    return float(s.iloc[-1])


def _reference_cache_key(tickers: list[str], now: datetime | None = None) -> str:
    ref_day = get_reference_trading_day(now)
    return f"yfinance:ref:{ref_day.isoformat()}:" + ",".join(sorted(tickers))


def _parse_reference_download(
    df: pd.DataFrame, tickers: list[str]
) -> dict[str, float | None]:
    out: dict[str, float | None] = {t: None for t in tickers}
    if df is None or df.empty:
        return out
    if isinstance(df.columns, pd.MultiIndex):
        for ticker in tickers:
            if ticker not in df.columns.get_level_values(0):
                continue
            px = _afterhours_close_from_intraday(df[ticker]["Close"])
            if px is not None:
                out[ticker] = px
    elif len(tickers) == 1:
        px = _afterhours_close_from_intraday(df["Close"])
        if px is not None:
            out[tickers[0]] = px
    return out


def _fetch_reference_chunk_intraday(
    tickers: list[str], ref_day: date, end: date
) -> dict[str, float | None]:
    if not tickers:
        return {}
    try:
        df = yf.download(
            tickers,
            start=ref_day.isoformat(),
            end=end.isoformat(),
            interval="1h",
            prepost=True,
            group_by="ticker",
            auto_adjust=True,
            progress=False,
            threads=True,
        )
        return _parse_reference_download(df, tickers)
    except Exception as exc:
        logger.warning("intraday reference chunk failed: %s", exc)
        return {t: None for t in tickers}


def _fetch_reference_closes_raw(
    tickers: list[str], ref_day: date
) -> tuple[dict[str, float | None], str]:
    """직전 거래일 애프터마켓(ET 16:00~20:00) 마감가. 실패 시 정규장 종가."""
    if not tickers:
        return {}, "—"

    end = ref_day + timedelta(days=1)
    closes: dict[str, float | None] = {t: None for t in tickers}
    chunk_size = max(5, int(os.getenv("REF_FETCH_CHUNK", "20")))
    chunks = [tickers[i : i + chunk_size] for i in range(0, len(tickers), chunk_size)]
    workers = min(4, max(1, len(chunks)))

    with ThreadPoolExecutor(max_workers=workers) as pool:
        for partial in pool.map(lambda c: _fetch_reference_chunk_intraday(c, ref_day, end), chunks):
            for ticker, px in partial.items():
                if px is not None:
                    closes[ticker] = px

    missing = [t for t in tickers if closes.get(t) is None]
    if missing:
        try:
            daily = yf.download(
                missing,
                start=ref_day.isoformat(),
                end=end.isoformat(),
                group_by="ticker",
                auto_adjust=True,
                progress=False,
                threads=True,
            )
            if isinstance(daily.columns, pd.MultiIndex):
                for ticker in missing:
                    if ticker not in daily.columns.get_level_values(0):
                        continue
                    series = daily[ticker]["Close"].dropna()
                    if not series.empty:
                        closes[ticker] = float(series.iloc[-1])
            elif len(missing) == 1 and not daily.empty:
                series = daily["Close"].dropna()
                if not series.empty:
                    closes[missing[0]] = float(series.iloc[-1])
        except Exception as exc:
            logger.warning("daily reference fallback failed: %s", exc)

    weekday_kr = ("월", "화", "수", "목", "금", "토", "일")[ref_day.weekday()]
    label = f"{ref_day.strftime('%Y-%m-%d')} ({weekday_kr}) · 애프터마켓 마감"
    return closes, label


def peek_reference_closes(
    tickers: list[str], now: datetime | None = None
) -> tuple[dict[str, float | None], str] | None:
    key = _reference_cache_key(tickers, now)
    return _ref_close_cache.get_if_fresh(key)


def get_reference_closes(
    tickers: list[str], now: datetime | None = None
) -> tuple[dict[str, float | None], str]:
    key = _reference_cache_key(tickers, now)
    ref_day = get_reference_trading_day(now)
    return _ref_close_cache.get_or_set(key, lambda: _fetch_reference_closes_raw(tickers, ref_day))


def build_shell_payload() -> dict[str, Any]:
    """첫 HTML 응답용 — 무거운 API 호출 없이 즉시 반환."""
    gap_active, gap_preview = resolve_gap_mode()
    now_et = to_et()
    now_kst = datetime.now(KOREA)
    return {
        "loading": True,
        "updated_at": datetime.now().isoformat(),
        "updated_at_et": now_et.strftime("%Y-%m-%d %H:%M ET"),
        "updated_at_kst": now_kst.strftime("%Y-%m-%d %H:%M KST"),
        "reference_date": None,
        "gap_active": gap_active,
        "gap_preview": gap_preview,
        "gap_window": get_gap_window_label(),
        "market_status": get_market_status_label(gap_active, gap_preview),
        "usdt_krw": None,
        "broker_fx": None,
        "error": None,
        "ticker_count": 0,
        "rows": [],
        "sector_heatmap": [],
        "weekend_summary": None,
        "trust_rankings": {"trusted": [], "caution": []},
        "gap_accuracy": None,
        "kst_timeline": get_kst_timeline_info(now_et),
        "earnings_tags": dict(_earnings_snapshot) if _earnings_snapshot else {},
        "macro_events": get_macro_events_upcoming(14),
        "reference_pending": gap_active,
        "earnings_pending": not bool(_earnings_snapshot),
        "features": {
            "telegram_configured": telegram_configured(),
            "public_api_key_required": bool(public_api_key()),
            "pwa": True,
            "backtest": True,
        },
    }


def diagnose_gap(gap_pct: float | None) -> tuple[str, str, str]:
    if gap_pct is None:
        return "", "neutral", "normal"
    if gap_pct >= 2.0:
        return "거품(주의)", "positive", "bubble"
    if gap_pct <= -2.0:
        return "과매도(기회)", "negative", "oversold"
    return "정상", "neutral", "normal"


def monday_gap_hint(gap_pct: float | None) -> str:
    if gap_pct is None:
        return ""
    if gap_pct >= 3.0:
        return "월요일 갭업 가능성 높음"
    if gap_pct >= 2.0:
        return "월요일 갭업 주의"
    if gap_pct >= 0.5:
        return "소폭 갭업 관찰"
    if gap_pct <= -3.0:
        return "월요일 갭다운 가능성 높음"
    if gap_pct <= -2.0:
        return "월요일 갭다운 주의"
    if gap_pct <= -0.5:
        return "소폭 갭다운 관심"
    return "월요일 큰 갭 제한적"


def _format_krw(value: float | None) -> int | None:
    if value is None:
        return None
    return int(round(value))


def sort_rows(rows: list[dict[str, Any]], gap_active: bool) -> list[dict[str, Any]]:
    if gap_active:
        return sorted(
            rows,
            key=lambda r: (r["gap_pct"] is None, -(r["gap_pct"] or 0)),
        )
    return sorted(rows, key=lambda r: r["ticker"])


def _fetch_yahoo_chart_closes(
    ticker: str,
    range_: str = "1mo",
    timeout: float = 10.0,
) -> tuple[list[str], list[float]]:
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{ticker}"
    params = {"interval": "1d", "range": range_}
    headers = {"User-Agent": "Mozilla/5.0 (compatible; market24/1.0)"}
    try:
        resp = requests.get(url, params=params, headers=headers, timeout=timeout)
        resp.raise_for_status()
        payload = resp.json()
        results = payload.get("chart", {}).get("result") or []
        if not results:
            return [], []
        block = results[0]
        timestamps = block.get("timestamp") or []
        quotes = (block.get("indicators", {}).get("quote") or [{}])[0]
        closes = quotes.get("close") or []
        labels: list[str] = []
        out: list[float] = []
        for ts, close in zip(timestamps, closes):
            if close is None:
                continue
            labels.append(datetime.fromtimestamp(int(ts), tz=timezone.utc).strftime("%Y-%m-%d"))
            out.append(float(close))
        return labels, out
    except Exception as exc:
        logger.warning("Yahoo chart API failed %s: %s", ticker, exc)
        return [], []


def _fetch_chart_data_raw(
    ticker: str,
    hl_price: float | None = None,
    reference_close: float | None = None,
) -> dict[str, Any]:
    ticker = ticker.upper()
    name = TICKER_KR_NAMES.get(ticker, ticker)

    hl_asset: str | None = None
    if hl_price is None:
        hl_price, hl_asset = match_hyperliquid_price(ticker, fetch_hyperliquid_prices())
    else:
        _, hl_asset = match_hyperliquid_price(ticker, fetch_hyperliquid_prices())

    labels, closes = _fetch_yahoo_chart_closes(ticker)

    gap_active = is_gap_display_window()
    if reference_close is None and gap_active and labels:
        for i in range(len(labels) - 1, -1, -1):
            if datetime.strptime(labels[i], "%Y-%m-%d").weekday() == 4:
                reference_close = closes[i]
                break
        if reference_close is None:
            reference_close = closes[-1]

    partial = not labels and hl_price is not None

    return {
        "ticker": ticker,
        "name": name,
        "labels": labels,
        "closes": closes,
        "hl_price": hl_price,
        "hl_asset": hl_asset,
        "reference_close": reference_close,
        "gap_active": gap_active,
        "partial": partial,
    }


def build_chart_payload(
    ticker: str,
    hl_price: float | None = None,
    reference_close: float | None = None,
) -> dict[str, Any]:
    ticker = ticker.upper()
    key = f"chart:{ticker}"
    payload = dict(_cache.get_or_set(key, lambda: _fetch_chart_data_raw(ticker, None, None)))
    if hl_price is not None:
        payload["hl_price"] = hl_price
    if reference_close is not None:
        payload["reference_close"] = reference_close
    return payload


def log_gap_history(
    rows: list[dict[str, Any]],
    reference_date: str,
    usdt_krw: float | None,
    broker_fx: float | None = None,
) -> None:
    if is_vercel_runtime():
        return
    if not is_gap_display_window() or usdt_krw is None:
        return

    interval = _config.get("history_log_interval_minutes", 60)
    now_et = to_et()
    if interval >= 60:
        bucket = now_et.strftime("%Y-%m-%d %H")
    else:
        bucket = now_et.strftime(f"%Y-%m-%d %H:{(now_et.minute // interval) * interval:02d}")

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    write_header = not HISTORY_PATH.exists()

    with _history_lock:
        new_rows: list[dict[str, Any]] = []
        for row in rows:
            if row.get("gap_pct") is None:
                continue
            dedup_key = f"{reference_date}:{row['ticker']}:{bucket}"
            if dedup_key in _history_logged:
                continue
            _history_logged.add(dedup_key)
            new_rows.append(
                {
                    "logged_at_et": now_et.strftime("%Y-%m-%d %H:%M:%S"),
                    "reference_date": reference_date,
                    "ticker": row["ticker"],
                    "reference_close_usd": row.get("reference_close"),
                    "hl_price_usd": row.get("hl_price"),
                    "gap_pct": row.get("gap_pct"),
                    "usdt_krw": usdt_krw,
                    "broker_fx": broker_fx,
                    "monday_hint": row.get("monday_hint", ""),
                }
            )

        if not new_rows:
            return

        with HISTORY_PATH.open("a", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=HISTORY_COLUMNS)
            if write_header:
                writer.writeheader()
            writer.writerows(new_rows)


def hyperliquid_trade_url(hl_asset: str | None, ticker: str) -> str:
    return HYPERLIQUID_JOIN_URL


def build_weekend_summary(
    rows: list[dict[str, Any]],
    heatmap: list[dict[str, Any]],
) -> dict[str, Any] | None:
    with_gap = [r for r in rows if r.get("gap_pct") is not None]
    if not with_gap:
        return None

    avg_market = sum(float(r["gap_pct"]) for r in with_gap) / len(with_gap)
    bubbles = sum(1 for r in with_gap if float(r["gap_pct"]) >= 2.0)
    oversold = sum(1 for r in with_gap if float(r["gap_pct"]) <= -2.0)
    top_up = sorted(with_gap, key=lambda r: float(r["gap_pct"]), reverse=True)[:3]
    top_down = sorted(with_gap, key=lambda r: float(r["gap_pct"]))[:3]

    parts = [
        f"전체 평균 괴리 {avg_market:+.2f}%",
        f"거품(≥+2%) {bubbles}종",
        f"과매도(≤−2%) {oversold}종",
    ]
    up_line = "상승 TOP — " + " · ".join(
        f"{r['ticker']} {float(r['gap_pct']):+.2f}%" for r in top_up
    )
    down_line = "하락 TOP — " + " · ".join(
        f"{r['ticker']} {float(r['gap_pct']):+.2f}%" for r in top_down
    )

    sector_note = ""
    if heatmap:
        hot = max(heatmap, key=lambda h: h["avg_gap_pct"])
        cold = min(heatmap, key=lambda h: h["avg_gap_pct"])
        sector_note = f"섹터 — {hot['sector']} {hot['avg_gap_pct']:+.2f}% / {cold['sector']} {cold['avg_gap_pct']:+.2f}%"

    return {
        "headline": " · ".join(parts),
        "up_line": up_line,
        "down_line": down_line,
        "sector_line": sector_note,
        "avg_gap_pct": round(avg_market, 2),
        "bubble_count": bubbles,
        "oversold_count": oversold,
    }


def build_dashboard_payload(*, include_reference: bool = True) -> dict[str, Any]:
    load_config()
    watchlist = get_watchlist()
    tickers = [item["ticker"] for item in watchlist]
    errors: list[str] = []
    gap_active, gap_preview = resolve_gap_mode()

    reference_closes: dict[str, float | None] = {}
    reference_date: str | None = None
    reference_pending = False
    hl_prices: dict[str, dict[str, Any]] = {}
    usdt_krw: float | None = None
    fx_info: dict[str, Any] = {}

    cached_ref = peek_reference_closes(tickers) if gap_active else None
    if cached_ref:
        reference_closes, reference_date = cached_ref
    elif gap_active and not include_reference:
        reference_pending = True

    with ThreadPoolExecutor(max_workers=4) as pool:
        futures: dict[str, Any] = {
            "hl": pool.submit(fetch_hyperliquid_prices),
            "usdt": pool.submit(fetch_bithumb_usdt_krw),
            "fx": pool.submit(fetch_broker_fx_info),
        }
        if gap_active and include_reference and not cached_ref:
            futures["ref"] = pool.submit(get_reference_closes, tickers)

        for name, fut in futures.items():
            try:
                result = fut.result(timeout=120)
                if name == "ref":
                    reference_closes, reference_date = result
                elif name == "hl":
                    hl_prices = result
                elif name == "usdt":
                    usdt_krw = result
                elif name == "fx":
                    fx_info = result
            except Exception as exc:
                logger.exception("%s 조회 실패", name)
                if name == "ref":
                    reference_closes = {t: None for t in tickers}
                    errors.append(f"Yahoo Finance: {exc}")
                elif name == "hl":
                    hl_prices = {}
                    errors.append(f"Hyperliquid: {exc}")
                elif name == "usdt":
                    errors.append(f"빗썸 USDT: {exc}")
                elif name == "fx":
                    errors.append(f"네이버 환율: {exc}")

    broker_fx: float | None = fx_info.get("broker_fx") if fx_info else None
    broker_fx_source: str | None = fx_info.get("source") if fx_info else None
    broker_fx_date: str | None = fx_info.get("fx_date") if fx_info else None
    spot_fx: float | None = fx_info.get("spot_fx") if fx_info else None

    liquidity_map = compute_liquidity_tiers(hl_prices, tickers) if hl_prices else {}
    usdt_baseline = get_weekend_usdt_baseline(reference_date) if gap_active and reference_date else None
    if usdt_baseline is None and usdt_krw is not None:
        usdt_baseline = usdt_krw
    broker_baseline = (
        get_weekend_broker_baseline(reference_date) if gap_active and reference_date else None
    )
    if broker_baseline is None and broker_fx is not None:
        broker_baseline = broker_fx

    rows: list[dict[str, Any]] = []
    for item in watchlist:
        ticker = item["ticker"]
        hl_price, hl_asset = match_hyperliquid_price(ticker, hl_prices)

        hl_krw = _format_krw(hl_price * usdt_krw) if hl_price and usdt_krw else None

        row: dict[str, Any] = {
            "ticker": ticker,
            "name": item["name"],
            "sector": get_ticker_sector(ticker),
            "hl_price": hl_price,
            "hl_price_krw": hl_krw,
            "hl_asset": hl_asset,
            "hl_url": hyperliquid_trade_url(hl_asset, ticker),
        }

        liq = liquidity_map.get(ticker)
        if liq:
            row.update(liq)

        if gap_active and not reference_pending:
            reference_close = reference_closes.get(ticker)
            gap_pct: float | None = None
            if reference_close and hl_price and reference_close > 0:
                gap_pct = (hl_price - reference_close) / reference_close * 100.0
            diagnosis, gap_class, badge_class = diagnose_gap(gap_pct)
            ref_krw = (
                _format_krw(reference_close * broker_fx)
                if reference_close and broker_fx
                else None
            )
            row.update(
                {
                    "reference_close": reference_close,
                    "reference_close_krw": ref_krw,
                    "gap_pct": gap_pct,
                    "diagnosis": diagnosis,
                    "gap_class": gap_class,
                    "badge_class": badge_class,
                    "monday_hint": monday_gap_hint(gap_pct),
                }
            )
            row.update(
                compute_krw_gap_fields(
                    reference_close,
                    hl_price,
                    usdt_krw,
                    broker_fx,
                    usdt_baseline,
                    broker_baseline,
                    gap_pct,
                )
            )
            row.update(compute_trust_fields(row))

        rows.append(row)

    rows = sort_rows(rows, gap_active and not reference_pending)
    if gap_active and reference_date and not gap_preview and not reference_pending:
        log_gap_history(rows, reference_date, usdt_krw, broker_fx)

    earnings_tags = dict(_earnings_snapshot) if _earnings_snapshot else {}
    macro_events = get_macro_events_upcoming(14)
    apply_earnings_tags_to_rows(rows, earnings_tags)

    sector_heatmap = compute_sector_heatmap(rows) if gap_active and not reference_pending else []
    weekend_summary = (
        build_weekend_summary(rows, sector_heatmap) if gap_active and not reference_pending else None
    )
    trust_rankings = (
        build_trust_rankings(rows) if gap_active and not reference_pending else {"trusted": [], "caution": []}
    )
    gap_accuracy = None

    if gap_active and not gap_preview and not reference_pending:
        maybe_send_telegram_alerts(rows, gap_active)

    now_et = to_et()
    now_kst = datetime.now(KOREA)
    meta_times = {
        "updated_at_kst": now_kst.strftime("%Y-%m-%d %H:%M KST"),
        "updated_at_et": now_et.strftime("%Y-%m-%d %H:%M ET"),
    }

    return {
        "loading": False,
        "updated_at": datetime.now().isoformat(),
        "updated_at_et": meta_times["updated_at_et"],
        "updated_at_kst": meta_times["updated_at_kst"],
        "reference_date": reference_date if gap_active else None,
        "reference_pending": reference_pending,
        "gap_active": gap_active,
        "gap_preview": gap_preview,
        "gap_window": get_gap_window_label(),
        "market_status": get_market_status_label(gap_active, gap_preview),
        "usdt_krw": usdt_krw,
        "usdt_baseline": usdt_baseline,
        "usdt_change_pct": round((usdt_krw - usdt_baseline) / usdt_baseline * 100, 3)
        if usdt_krw and usdt_baseline and usdt_baseline > 0
        else None,
        "usdt_source": "Bithumb USDT/KRW",
        "broker_fx": broker_fx,
        "broker_baseline": broker_baseline,
        "broker_change_pct": round((broker_fx - broker_baseline) / broker_baseline * 100, 3)
        if broker_fx and broker_baseline and broker_baseline > 0
        else None,
        "broker_fx_source": broker_fx_source,
        "broker_fx_date": broker_fx_date,
        "spot_fx": spot_fx,
        "usdt_vs_broker_pct": round((usdt_krw - broker_fx) / broker_fx * 100, 3)
        if usdt_krw and broker_fx and broker_fx > 0
        else None,
        "error": " | ".join(errors) if errors else None,
        "ticker_count": len(rows),
        "rows": rows,
        "sector_heatmap": sector_heatmap,
        "weekend_summary": weekend_summary,
        "trust_rankings": trust_rankings,
        "gap_accuracy": gap_accuracy,
        "kst_timeline": get_kst_timeline_info(now_et),
        "earnings_tags": earnings_tags,
        "macro_events": macro_events,
        "earnings_pending": not bool(_earnings_snapshot),
        "features": {
            "telegram_configured": telegram_configured(),
            "public_api_key_required": bool(public_api_key()),
            "pwa": True,
            "backtest": True,
        },
    }


HTML_TEMPLATE = """<!DOCTYPE html>
<html lang="ko">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <meta name="theme-color" content="#0d1117">
  <meta name="apple-mobile-web-app-capable" content="yes">
  <meta name="apple-mobile-web-app-title" content="Market24">
  <link rel="manifest" href="/manifest.webmanifest">
  <link rel="icon" href="/icon.svg" type="image/svg+xml">
  <title>미국 주식 주말 괴리율 대시보드</title>
  <script>window.va=window.va||function(){(window.vaq=window.vaq||[]).push(arguments);};</script>
  <script defer src="/_vercel/insights/script.js"></script>
  <script src="https://cdn.jsdelivr.net/npm/chart.js@4.4.3/dist/chart.umd.min.js"></script>
  <style>
    :root {
      --bg: #0d1117; --surface: #161b22; --border: #30363d;
      --text: #e6edf3; --text-sub: rgba(230, 237, 243, 0.85);
      --muted: #8b949e; --accent: #58a6ff;
      --red: #f85149; --green: #3fb950; --gray: #6e7681;
    }
    body.gap-mode {
      --accent: #7ee787;
      --border: #3d4f3d;
    }
    body.gap-mode header h1 { color: #7ee787; }
    body.gap-mode .meta span.status-gap {
      background: rgba(126, 231, 135, 0.12);
      border-color: rgba(126, 231, 135, 0.45);
      color: #7ee787;
    }
    body.gap-mode .table-wrap {
      border-color: rgba(126, 231, 135, 0.35);
      box-shadow: 0 0 24px rgba(126, 231, 135, 0.06);
    }
    body.gap-mode .panel-box { border-color: rgba(126, 231, 135, 0.25); }
    body.gap-mode tbody tr.row-selected,
    body.gap-mode .stock-card.row-selected {
      background: rgba(126, 231, 135, 0.1) !important;
      box-shadow: inset 3px 0 0 #7ee787;
    }
    * { box-sizing: border-box; margin: 0; padding: 0; }
    body { font-family: "Segoe UI", -apple-system, sans-serif; background: var(--bg); color: var(--text); min-height: 100vh; padding: 1.5rem 1rem; line-height: 1.45; }
    .container { max-width: 1200px; margin: 0 auto; }
    header { margin-bottom: 1.25rem; }
    h1 { font-size: 1.5rem; font-weight: 600; margin-bottom: 0.35rem; }
    .subtitle-row { display: flex; align-items: flex-start; gap: 0.65rem; flex-wrap: wrap; }
    .subtitle { color: var(--muted); font-size: 0.9375rem; line-height: 1.5; flex: 1; min-width: 200px; }
    .help-toggle {
      padding: 0.35rem 0.65rem; border-radius: 6px; border: 1px solid var(--border);
      background: var(--surface); color: var(--muted); cursor: pointer; font-size: 0.8125rem;
      white-space: nowrap;
    }
    .help-toggle:hover, .help-toggle.active { color: var(--accent); border-color: var(--accent); }
    .help-panel {
      background: var(--surface); border: 1px solid var(--border); border-radius: 8px;
      padding: 0.85rem 1rem; margin-top: 0.65rem; font-size: 0.875rem; line-height: 1.55; color: var(--text-sub);
    }
    .help-panel.hidden { display: none; }
    .help-panel strong { color: var(--text); }
    .meta { display: flex; flex-wrap: wrap; gap: 0.5rem; margin-top: 0.75rem; font-size: 0.8125rem; color: var(--muted); }
    .meta span { background: var(--surface); border: 1px solid var(--border); padding: 0.35rem 0.7rem; border-radius: 6px; }
    .legend, .info-banner, .error-banner { margin-bottom: 0.75rem; font-size: 0.875rem; line-height: 1.5; }
    .legend { display: flex; flex-wrap: wrap; gap: 0.75rem 1rem; }
    .legend-item { display: flex; align-items: center; gap: 0.4rem; }
    .dot { width: 10px; height: 10px; border-radius: 50%; flex-shrink: 0; }
    .dot.red { background: var(--red); } .dot.green { background: var(--green); } .dot.gray { background: var(--gray); }
    .info-banner { background: rgba(88,166,255,0.08); border: 1px solid rgba(88,166,255,0.35); color: var(--accent); padding: 0.65rem 0.9rem; border-radius: 8px; }
    .error-banner { background: rgba(248,81,73,0.1); border: 1px solid rgba(248,81,73,0.4); color: var(--red); padding: 0.65rem 0.9rem; border-radius: 8px; }
    .status-active { color: var(--green); } .status-inactive { color: var(--muted); }
    .summary-accordion {
      background: rgba(126, 231, 135, 0.06); border: 1px solid rgba(126, 231, 135, 0.25);
      border-radius: 8px; margin-bottom: 0.75rem; overflow: hidden;
    }
    .summary-accordion-head {
      display: flex; align-items: center; justify-content: space-between; gap: 0.75rem;
      padding: 0.65rem 0.9rem; cursor: pointer; font-size: 0.875rem; color: #c9f0c9;
    }
    .summary-accordion-head:hover { background: rgba(126, 231, 135, 0.08); }
    .summary-accordion-head .headline { font-weight: 600; color: #7ee787; }
    .summary-accordion-body {
      padding: 0 0.9rem 0.85rem; font-size: 0.875rem; line-height: 1.6; color: var(--text-sub);
    }
    .summary-accordion-body.hidden { display: none; }
    .summary-accordion-toggle { color: var(--muted); font-size: 0.8125rem; white-space: nowrap; }
    .toolbar {
      display: flex; align-items: center; gap: 0.5rem; margin-bottom: 0.75rem; flex-wrap: wrap;
    }
    .search-input {
      flex: 1; min-width: 180px; max-width: 420px;
      padding: 0.55rem 0.85rem; border-radius: 8px;
      border: 1px solid var(--border); background: var(--surface);
      color: var(--text); font-size: 0.9375rem; outline: none;
    }
    .search-input:focus { border-color: var(--accent); box-shadow: 0 0 0 2px rgba(88,166,255,0.15); }
    .search-input::placeholder { color: var(--muted); }
    .filter-count { color: var(--muted); font-size: 0.8125rem; white-space: nowrap; }
    .empty-row td, .cards-empty { text-align: center; padding: 2rem; color: var(--muted); }
    tbody tr.row-selectable, .stock-card { cursor: pointer; }
    tbody tr.row-selected { background: rgba(88,166,255,0.12) !important; box-shadow: inset 3px 0 0 var(--accent); }
    tr.chart-insert-row { scroll-margin-top: 52px; }
    tr.chart-insert-row td { padding: 0; background: #131920; border-bottom: 2px solid var(--accent); box-shadow: inset 3px 0 0 var(--accent); }
    .chart-insert-card { margin: 0.5rem 0 0.75rem; border: 2px solid var(--accent); border-radius: 10px; overflow: hidden; background: #131920; }
    .inline-chart-panel { padding: 1rem 1.25rem 1.25rem; }
    .hidden { display: none !important; }
    .chart-header { display: flex; align-items: center; justify-content: space-between; margin-bottom: 0.75rem; gap: 1rem; }
    .chart-header h3 { font-size: 1rem; font-weight: 600; }
    .chart-header .chart-sub { color: var(--muted); font-size: 0.8125rem; margin-top: 0.15rem; }
    .chart-close {
      padding: 0.3rem 0.65rem; border-radius: 6px; border: 1px solid var(--border);
      background: transparent; color: var(--muted); cursor: pointer; font-size: 0.8125rem;
    }
    .chart-close:hover { color: var(--text); border-color: var(--muted); }
    .chart-wrap { position: relative; height: 280px; }
    .chart-loading { color: var(--muted); font-size: 0.875rem; padding: 1.5rem; text-align: center; }
    .chart-stats { display: flex; flex-wrap: wrap; gap: 0.65rem; margin-top: 0.75rem; font-size: 0.8125rem; color: var(--muted); }
    .chart-stats span { background: var(--bg); border: 1px solid var(--border); padding: 0.25rem 0.55rem; border-radius: 6px; }
    .chart-error { color: var(--red); font-size: 0.875rem; padding: 1rem; }
    .cards-wrap { display: none; flex-direction: column; gap: 0.65rem; margin-bottom: 0.75rem; }
    .stock-card {
      background: var(--surface); border: 1px solid var(--border); border-radius: 10px;
      padding: 0.85rem 1rem; transition: background 0.12s ease;
    }
    .stock-card:hover { background: rgba(88,166,255,0.04); }
    .card-head { margin-bottom: 0.65rem; }
    .card-hero { margin-bottom: 0.65rem; }
    .card-hero-label { font-size: 0.8125rem; color: var(--muted); margin-bottom: 0.15rem; }
    .card-hero-val { font-size: 1.35rem; font-weight: 700; font-variant-numeric: tabular-nums; }
    .card-grid { display: grid; grid-template-columns: repeat(3, 1fr); gap: 0.5rem; font-size: 0.8125rem; }
    .card-lbl { display: block; color: var(--muted); font-size: 0.75rem; margin-bottom: 0.1rem; }
    .card-val { font-weight: 600; font-variant-numeric: tabular-nums; }
    .card-foot { display: flex; flex-wrap: wrap; gap: 0.35rem 0.65rem; align-items: center; margin-top: 0.65rem; padding-top: 0.55rem; border-top: 1px solid var(--border); }
    .table-wrap { overflow-x: auto; overflow-y: auto; max-height: 75vh; border: 1px solid var(--border); border-radius: 10px; background: var(--surface); }
    table { width: 100%; border-collapse: collapse; font-size: 0.9375rem; }
    thead th {
      text-align: left; padding: 0.75rem 0.85rem; background: #1c2128; color: var(--muted);
      font-weight: 600; font-size: 0.8125rem; border-bottom: 1px solid var(--border);
      white-space: nowrap; cursor: default; user-select: none; position: sticky; top: 0; z-index: 2;
    }
    thead th.sortable { cursor: pointer; } thead th.sortable:hover { color: var(--text); }
    thead th.col-ticker, tbody td.col-ticker {
      position: sticky; left: 0; z-index: 1; background: var(--surface);
      min-width: 140px; max-width: 200px; box-shadow: 2px 0 6px rgba(0,0,0,0.15);
    }
    thead th.col-ticker { z-index: 3; background: #1c2128; }
    tbody tr:nth-child(even) { background: rgba(255,255,255,0.02); }
    tbody tr:nth-child(even) td.col-ticker { background: #181d24; }
    tbody tr:hover { background: rgba(88,166,255,0.06); }
    tbody tr:hover td.col-ticker { background: #1a2330; }
    tbody tr { border-bottom: 1px solid var(--border); }
    td { padding: 0.75rem 0.85rem; vertical-align: middle; line-height: 1.45; }
    .ticker-cell { display: flex; flex-wrap: wrap; align-items: center; gap: 0.25rem 0.45rem; }
    .ticker-line { display: flex; flex-wrap: wrap; align-items: center; gap: 0.25rem 0.4rem; width: 100%; }
    .ticker { font-weight: 600; color: var(--accent); font-size: 0.9375rem; }
    .ticker-name { color: var(--text-sub); font-size: 0.8125rem; font-weight: 400; }
    .ticker-name::before { content: "·"; margin-right: 0.35rem; color: var(--muted); }
    .chip-row { display: flex; flex-wrap: wrap; gap: 0.25rem; margin-top: 0.25rem; width: 100%; }
    .mini-chip {
      display: inline-block; font-size: 0.8125rem; padding: 0.1rem 0.4rem; border-radius: 4px;
      background: rgba(110,118,129,0.12); color: var(--muted); border: 1px solid var(--border);
    }
    .row-actions { display: inline-flex; gap: 0.2rem; margin-left: auto; opacity: 0.55; transition: opacity 0.12s; }
    tbody tr:hover .row-actions, .stock-card:hover .row-actions { opacity: 1; }
    .sub { color: var(--text-sub); font-size: 0.8125rem; margin-top: 0.15rem; }
    .num { font-variant-numeric: tabular-nums; text-align: right; color: var(--text); }
    .gap { font-size: 1.05em; font-weight: 600; font-variant-numeric: tabular-nums; }
    .gap.positive { color: var(--red); }
    .gap.negative { color: var(--green); }
    .gap.neutral { color: var(--muted); font-weight: 500; }
    .badge { display: inline-block; padding: 0.2rem 0.55rem; border-radius: 999px; font-size: 0.8125rem; font-weight: 600; white-space: nowrap; }
    .badge.bubble { background: rgba(248,81,73,0.15); color: var(--red); border: 1px solid rgba(248,81,73,0.35); }
    .badge.oversold { background: rgba(63,185,80,0.15); color: var(--green); border: 1px solid rgba(63,185,80,0.35); }
    .badge.normal { background: rgba(110,118,129,0.15); color: var(--gray); border: 1px solid rgba(110,118,129,0.35); }
    .hint { color: var(--muted); font-size: 0.8125rem; }
    .na { color: var(--muted); font-style: italic; }
    .na.pending { opacity: 0.65; }
    footer { margin-top: 1.25rem; color: var(--muted); font-size: 0.8125rem; text-align: center; line-height: 1.6; }
    .footer-meta { margin-top: 0.25rem; font-size: 0.75rem; }
    .pulse { animation: pulse 1s ease; }
    @keyframes pulse { 0% { opacity: 0.5; } 100% { opacity: 1; } }
    .tool-btn {
      padding: 0.45rem 0.65rem; border-radius: 8px; border: 1px solid var(--border);
      background: var(--surface); color: var(--muted); cursor: pointer; font-size: 0.8125rem;
    }
    .tool-btn .btn-label { margin-left: 0.2rem; }
    .tool-btn:hover { color: var(--text); border-color: var(--accent); }
    .tool-btn.active { color: var(--accent); border-color: var(--accent); background: rgba(88,166,255,0.1); }
    .kst-timeline-wrap, .sector-heatmap-wrap { margin-bottom: 1rem; }
    .panel-box {
      background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 1rem 1.15rem;
    }
    .panel-title { font-size: 0.8125rem; font-weight: 600; margin-bottom: 0.65rem; color: var(--muted); letter-spacing: 0.02em; }
    .kst-bar { height: 10px; background: #0d1117; border-radius: 999px; overflow: hidden; margin: 0.5rem 0; border: 1px solid var(--border); }
    .kst-bar-fill { height: 100%; background: linear-gradient(90deg, var(--accent), #3fb950); border-radius: 999px; transition: width 0.4s ease; }
    .kst-meta { display: flex; flex-wrap: wrap; gap: 0.5rem 1rem; font-size: 0.8125rem; color: var(--muted); }
    .kst-markers { display: flex; justify-content: space-between; font-size: 0.8125rem; color: var(--muted); margin-top: 0.35rem; }
    .heatmap-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(140px, 1fr)); gap: 0.55rem; }
    .heat-cell {
      border-radius: 8px; padding: 0.55rem 0.65rem; border: 1px solid var(--border);
      font-size: 0.8125rem; cursor: pointer; transition: transform 0.12s ease, box-shadow 0.12s ease;
    }
    .heat-cell:hover { transform: translateY(-1px); box-shadow: 0 4px 12px rgba(0,0,0,0.25); }
    .heat-cell.active { outline: 2px solid var(--accent); outline-offset: 2px; }
    .sector-filter-chip {
      display: inline-flex; align-items: center; gap: 0.35rem;
      padding: 0.35rem 0.65rem; border-radius: 999px; font-size: 0.8125rem;
      background: rgba(88,166,255,0.12); border: 1px solid var(--accent); color: var(--accent);
    }
    body.gap-mode .sector-filter-chip {
      background: rgba(126, 231, 135, 0.12);
      border-color: #7ee787; color: #7ee787;
    }
    .sector-filter-chip button {
      background: none; border: none; color: inherit; cursor: pointer; font-size: 0.9rem; line-height: 1;
    }
    .preview-banner {
      background: rgba(210, 153, 34, 0.12);
      border: 1px solid rgba(210, 153, 34, 0.45);
      color: #e3b341;
      padding: 0.65rem 0.9rem;
      border-radius: 8px;
      margin-bottom: 0.75rem;
      font-size: 0.875rem;
      line-height: 1.5;
    }
    .preview-banner a { color: #58a6ff; }
    .hl-link {
      display: inline-block; font-size: 0.8125rem; color: var(--muted);
      text-decoration: none; padding: 0.1rem 0.35rem;
      border: 1px solid var(--border); border-radius: 4px;
    }
    .hl-link:hover { color: var(--accent); border-color: var(--accent); }
    .heat-cell .heat-name { font-weight: 600; margin-bottom: 0.2rem; }
    .heat-cell.positive { background: rgba(248,81,73,0.12); border-color: rgba(248,81,73,0.35); }
    .heat-cell.negative { background: rgba(63,185,80,0.12); border-color: rgba(63,185,80,0.35); }
    .heat-cell.neutral { background: rgba(110,118,129,0.1); }
    .pin-btn {
      background: none; border: none; cursor: pointer; color: var(--muted); font-size: 1rem;
      padding: 0; line-height: 1; vertical-align: middle;
    }
    .pin-btn.pinned { color: #f0c14b; }
    .pin-btn:hover { color: #f0c14b; }
    .liq-badge { display: inline-block; font-size: 0.8125rem; padding: 0.1rem 0.4rem; border-radius: 4px; }
    .liq-high { background: rgba(63,185,80,0.12); color: var(--green); }
    .liq-medium { background: rgba(110,118,129,0.15); color: var(--gray); }
    .liq-low { background: rgba(248,81,73,0.12); color: var(--red); }
    .trust-badge { display: inline-block; font-size: 0.8125rem; padding: 0.15rem 0.45rem; border-radius: 4px; font-weight: 600; }
    .trust-high { background: rgba(63,185,80,0.12); color: var(--green); }
    .trust-medium { background: rgba(110,118,129,0.15); color: var(--gray); }
    .trust-low { background: rgba(248,81,73,0.12); color: var(--red); }
    .cmp-btn {
      background: none; border: 1px solid var(--border); border-radius: 4px;
      color: var(--muted); cursor: pointer; font-size: 0.8125rem; padding: 0.1rem 0.35rem;
    }
    .cmp-btn.active { color: var(--accent); border-color: var(--accent); background: rgba(88,166,255,0.1); }
    body.gap-mode .cmp-btn.active { color: #7ee787; border-color: #7ee787; background: rgba(126,231,135,0.1); }
    .accuracy-grid, .trust-rank-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(160px, 1fr)); gap: 0.55rem; }
    .stat-cell { border-radius: 8px; padding: 0.55rem 0.65rem; border: 1px solid var(--border); font-size: 0.8125rem; }
    .stat-cell .stat-val { font-size: 1.1rem; font-weight: 600; margin-top: 0.15rem; }
    .compare-panel { margin-bottom: 0.75rem; overflow-x: auto; }
    .compare-table { width: 100%; border-collapse: collapse; font-size: 0.875rem; }
    .compare-table th, .compare-table td { border: 1px solid var(--border); padding: 0.45rem 0.65rem; text-align: right; }
    .compare-table th:first-child, .compare-table td:first-child { text-align: left; }
    .timelapse-wrap { position: relative; height: 160px; margin-top: 0.75rem; }
    .history-stats { display: flex; flex-wrap: wrap; gap: 0.5rem; margin-top: 0.75rem; font-size: 0.8125rem; }
    .history-stats span { background: var(--bg); border: 1px solid var(--border); padding: 0.25rem 0.5rem; border-radius: 6px; color: var(--muted); }
    .chart-section-title { font-size: 0.8125rem; color: var(--muted); margin-top: 1rem; margin-bottom: 0.35rem; font-weight: 600; }
    .alert-panel {
      background: var(--surface); border: 1px solid var(--border); border-radius: 10px;
      padding: 0.85rem 1rem; margin-bottom: 0.75rem; font-size: 0.875rem;
    }
    .alert-panel.hidden { display: none; }
    .alert-row { display: flex; flex-wrap: wrap; gap: 0.65rem 1rem; align-items: center; margin-top: 0.5rem; }
    .alert-row label { display: flex; align-items: center; gap: 0.35rem; color: var(--muted); }
    .alert-row input[type="number"] {
      width: 4.5rem; padding: 0.3rem 0.45rem; border-radius: 6px;
      border: 1px solid var(--border); background: var(--bg); color: var(--text);
    }
    .alert-status { font-size: 0.8125rem; color: var(--muted); margin-top: 0.45rem; }
    .earn-badge {
      display: inline-block; font-size: 0.8125rem; padding: 0.1rem 0.4rem; border-radius: 4px;
      font-weight: 600;
    }
    .earn-amc { background: rgba(210, 153, 34, 0.15); color: #e3b341; border: 1px solid rgba(210, 153, 34, 0.35); }
    .earn-weekend { background: rgba(248, 81, 73, 0.12); color: var(--red); border: 1px solid rgba(248, 81, 73, 0.35); }
    .earn-bmo { background: rgba(88, 166, 255, 0.12); color: var(--accent); border: 1px solid rgba(88, 166, 255, 0.35); }
    .earn-near { background: rgba(110, 118, 129, 0.15); color: var(--gray); border: 1px solid rgba(110, 118, 129, 0.35); }
    .backtest-panel { margin-bottom: 0.75rem; }
    .backtest-controls { display: flex; flex-wrap: wrap; gap: 0.65rem 1rem; align-items: center; margin-bottom: 0.65rem; font-size: 0.875rem; }
    .backtest-controls select, .backtest-controls input {
      padding: 0.35rem 0.5rem; border-radius: 6px; border: 1px solid var(--border);
      background: var(--bg); color: var(--text); font-size: 0.875rem;
    }
    .backtest-table { width: 100%; border-collapse: collapse; font-size: 0.8125rem; margin-top: 0.65rem; }
    .backtest-table th, .backtest-table td { border: 1px solid var(--border); padding: 0.4rem 0.55rem; text-align: right; }
    .backtest-table th:first-child, .backtest-table td:first-child { text-align: left; }
    @media (max-width: 768px) {
      body { padding: 1rem 0.65rem; }
      h1 { font-size: 1.25rem; }
      .table-wrap { display: none; }
      .cards-wrap { display: flex; }
      .tool-btn .btn-label { display: none; }
      .meta { font-size: 0.75rem; }
      .meta span { padding: 0.3rem 0.5rem; }
    }
    @media (min-width: 769px) {
      .cards-wrap { display: none !important; }
      .table-wrap { display: block; }
    }
  </style>
</head>
<body>
  <div class="container">
    <header>
      <h1>미국 주식 주말 괴리율 대시보드</h1>
      <div class="subtitle-row">
        <p class="subtitle" id="subtitle"></p>
        <button type="button" class="help-toggle" id="btn-help" title="용어·표시 설명">? 도움말</button>
      </div>
      <div class="help-panel hidden" id="help-panel"></div>
      <div class="meta" id="meta"></div>
    </header>
    <div id="banner"></div>
    <div id="kst-timeline-wrap" class="kst-timeline-wrap hidden"></div>
    <div id="sector-heatmap-wrap" class="sector-heatmap-wrap hidden"></div>
    <div id="accuracy-wrap" class="accuracy-wrap hidden"></div>
    <div id="trust-rank-wrap" class="trust-rank-wrap hidden"></div>
    <div id="compare-wrap" class="compare-wrap hidden"></div>
    <div id="alert-panel" class="alert-panel hidden">
      <div class="panel-title">브라우저 알림</div>
      <div class="alert-row">
        <label><input type="checkbox" id="alert-enabled" /> 알림 켜기</label>
        <label><input type="checkbox" id="alert-pinned-only" checked /> 관심종목만</label>
        <label>상승 ≥ <input type="number" id="alert-up" step="0.5" value="3" />%</label>
        <label>하락 ≤ <input type="number" id="alert-down" step="0.5" value="-3" />%</label>
      </div>
      <div class="alert-status" id="alert-status">괴리 모드에서 임계값 돌파 시 알림 (로컬 저장)</div>
    </div>
    <div id="backtest-wrap" class="backtest-wrap hidden"></div>
    <div class="toolbar">
      <input type="search" id="search" class="search-input" placeholder="티커·종목명 검색 (예: TSLA, 테슬라)" autocomplete="off" />
      <button type="button" id="btn-pinned" class="tool-btn" title="관심종목만">☆<span class="btn-label">관심</span></button>
      <button type="button" id="btn-panels" class="tool-btn" title="분석 패널 (적중률·신뢰도)">📊<span class="btn-label">분석</span></button>
      <button type="button" id="btn-kst" class="tool-btn" title="KST 타임라인">🕐<span class="btn-label">KST</span></button>
      <button type="button" id="btn-alert" class="tool-btn" title="브라우저 알림 설정">🔔<span class="btn-label">알림</span></button>
      <button type="button" id="btn-backtest" class="tool-btn" title="괴리 전략 백테스트">📈<span class="btn-label">백테스트</span></button>
      <span id="filter-count" class="filter-count"></span>
      <span id="sector-chip" class="sector-filter-chip hidden"></span>
    </div>
    <div id="cards-wrap" class="cards-wrap"></div>
    <div class="table-wrap">
      <table>
        <thead id="thead"></thead>
        <tbody id="tbody"></tbody>
      </table>
    </div>
    <footer>
      <div>데이터: Yahoo Finance · Hyperliquid · 빗썸 USDT · Flask</div>
      <div class="footer-meta" id="footer-meta"></div>
    </footer>
  </div>
  <script>
    const PINS_KEY = "market24_pins";
    const ALERTS_KEY = "market24_alerts";
    let state = {
      data: null, sortKey: "gap_pct", sortAsc: false, search: "",
      selectedTicker: null, viewMode: "all", timeMode: "dual", sectorFilter: null,
      compare: [],
      pins: JSON.parse(localStorage.getItem(PINS_KEY) || "[]"),
      backtestOpen: false,
      backtestLoading: false,
      backtestData: null,
      backtestParams: { strategy: "long_oversold", threshold: 2, exit_mode: "monday_close" },
      earningsLoading: false,
      gapLoading: false,
      accuracyLoading: false,
      helpOpen: false,
      panelsOpen: false,
      summaryOpen: false,
    };
    let priceChart = null;
    let timelapseChart = null;
    let gapPollTimer = null;

    function savePins() { localStorage.setItem(PINS_KEY, JSON.stringify(state.pins)); }

    function loadAlertConfig() {
      try {
        return JSON.parse(localStorage.getItem(ALERTS_KEY) || "{}");
      } catch {
        return {};
      }
    }

    function saveAlertConfig(cfg) {
      localStorage.setItem(ALERTS_KEY, JSON.stringify(cfg));
    }

    function alertDefaults() {
      return { enabled: false, gapUp: 3, gapDown: -3, pinnedOnly: true, notified: {} };
    }

    function getAlertConfig() {
      return { ...alertDefaults(), ...loadAlertConfig() };
    }

    function syncAlertPanel() {
      const cfg = getAlertConfig();
      document.getElementById("alert-enabled").checked = !!cfg.enabled;
      document.getElementById("alert-pinned-only").checked = cfg.pinnedOnly !== false;
      document.getElementById("alert-up").value = cfg.gapUp;
      document.getElementById("alert-down").value = cfg.gapDown;
      const perm = typeof Notification !== "undefined" ? Notification.permission : "unsupported";
      const tg = state.data?.features?.telegram_configured ? " · Telegram 서버 알림 ON" : "";
      document.getElementById("alert-status").textContent =
        perm === "granted"
          ? `브라우저 알림 허용됨${tg}`
          : perm === "denied"
            ? "브라우저 알림이 차단됨 — 사이트 설정에서 허용하세요"
            : `알림 켜기 시 권한 요청${tg}`;
    }

    async function persistAlertFromPanel() {
      const cfg = getAlertConfig();
      cfg.enabled = document.getElementById("alert-enabled").checked;
      cfg.pinnedOnly = document.getElementById("alert-pinned-only").checked;
      cfg.gapUp = parseFloat(document.getElementById("alert-up").value) || 3;
      cfg.gapDown = parseFloat(document.getElementById("alert-down").value) || -3;
      if (cfg.enabled && typeof Notification !== "undefined" && Notification.permission === "default") {
        const perm = await Notification.requestPermission();
        if (perm !== "granted") cfg.enabled = false;
      }
      saveAlertConfig(cfg);
      syncAlertPanel();
      document.getElementById("btn-alert").classList.toggle("active", cfg.enabled);
    }

    function checkBrowserAlerts(data) {
      const cfg = getAlertConfig();
      if (!cfg.enabled || !data.gap_active) return;
      if (typeof Notification === "undefined" || Notification.permission !== "granted") return;
      const bucket = (data.updated_at_kst || "").slice(0, 13);
      let changed = false;
      for (const row of data.rows || []) {
        if (cfg.pinnedOnly && !isPinned(row.ticker)) continue;
        const g = row.gap_pct;
        if (g == null || (g < cfg.gapUp && g > cfg.gapDown)) continue;
        const key = `${row.ticker}:${bucket}`;
        if (!cfg.notified) cfg.notified = {};
        if (cfg.notified[key]) continue;
        cfg.notified[key] = true;
        changed = true;
        const hl = row.hl_price != null ? `$${row.hl_price.toFixed(2)}` : "—";
        new Notification(`Market24 ${row.ticker}`, {
          body: `괴리 ${g >= 0 ? "+" : ""}${g.toFixed(2)}% · HL ${hl}`,
          tag: key,
        });
      }
      if (changed) {
        const keys = Object.keys(cfg.notified || {});
        if (keys.length > 200) {
          cfg.notified = Object.fromEntries(keys.slice(-200).map(k => [k, true]));
        }
        saveAlertConfig(cfg);
      }
    }

    function isPinned(ticker) { return state.pins.includes(ticker); }
    function togglePin(ticker, e) {
      if (e) e.stopPropagation();
      if (isPinned(ticker)) state.pins = state.pins.filter(t => t !== ticker);
      else state.pins = [...state.pins, ticker];
      savePins();
      if (state.data) renderBody(state.data, { loadChart: !!state.selectedTicker });
    }

    function toggleCompare(ticker, e) {
      if (e) e.stopPropagation();
      if (state.compare.includes(ticker)) {
        state.compare = state.compare.filter(t => t !== ticker);
      } else if (state.compare.length >= 3) {
        return;
      } else {
        state.compare = [...state.compare, ticker];
      }
      renderComparePanel();
      if (state.data) renderBody(state.data, { loadChart: !!state.selectedTicker });
    }

    function fmtUsd(v) { return v == null ? null : "$" + v.toFixed(2); }
    function fmtKrw(v) { return v == null ? null : "₩" + v.toLocaleString("ko-KR"); }
    function fmtGap(v) {
      if (v == null) return null;
      const arrow = v > 0.05 ? "▲ " : v < -0.05 ? "▼ " : "";
      return arrow + (v >= 0 ? "+" : "") + v.toFixed(2) + "%";
    }
    function esc(s) { const d = document.createElement("div"); d.textContent = s ?? ""; return d.innerHTML; }

    function matchesSearch(row, query) {
      const q = query.trim().toLowerCase();
      if (!q) return true;
      return row.ticker.toLowerCase().includes(q) || (row.name || "").toLowerCase().includes(q);
    }

    function filterRows(rows) {
      let out = rows;
      if (state.viewMode === "pinned") out = out.filter(r => isPinned(r.ticker));
      if (state.sectorFilter) out = out.filter(r => (r.sector || "기타") === state.sectorFilter);
      if (state.search.trim()) out = out.filter(r => matchesSearch(r, state.search));
      return out;
    }

    function renderSectorChip() {
      const el = document.getElementById("sector-chip");
      if (!state.sectorFilter) {
        el.classList.add("hidden");
        el.innerHTML = "";
        return;
      }
      el.classList.remove("hidden");
      el.innerHTML = `섹터: ${esc(state.sectorFilter)} <button type="button" id="clear-sector" title="섹터 필터 해제">✕</button>`;
      document.getElementById("clear-sector").onclick = () => {
        state.sectorFilter = null;
        if (state.data) {
          renderExtras(state.data);
          renderBody(state.data, { loadChart: !!state.selectedTicker });
        }
      };
    }

    function updateFilterCount(total, shown) {
      const el = document.getElementById("filter-count");
      const pinLabel = state.viewMode === "pinned" ? " · 관심" : "";
      const sectorLabel = state.sectorFilter ? ` · ${state.sectorFilter}` : "";
      if (!state.search.trim()) {
        el.textContent = `전체 ${total}종목${pinLabel}${sectorLabel}${shown < total ? ` · ${shown}개 표시` : ""}`;
      } else {
        el.textContent = `${total}종목 중 ${shown}개${pinLabel}${sectorLabel}`;
      }
      renderSectorChip();
    }

    function renderKstTimeline(d) {
      const wrap = document.getElementById("kst-timeline-wrap");
      const tl = d.kst_timeline;
      if (!tl || state.timeMode !== "kst") {
        wrap.classList.add("hidden");
        wrap.innerHTML = "";
        return;
      }
      wrap.classList.remove("hidden");
      const barWidth = tl.active ? Math.min(100, tl.progress_pct) : 0;
      const barLabel = tl.active ? `${tl.progress_pct}%` : (tl.status_message || "대기 중");
      wrap.innerHTML = `<div class="panel-box">
        <div class="panel-title">KST 주말 타임라인 · ${esc(tl.status_message || tl.phase)}</div>
        <div class="kst-meta">
          <span>현재 ${esc(tl.now_kst)}</span>
          <span>구간 ${esc(tl.start_kst)} → ${esc(tl.end_kst)}</span>
          ${d.usdt_change_pct != null && d.gap_active ? `<span>USDT ${d.usdt_change_pct >= 0 ? "+" : ""}${d.usdt_change_pct.toFixed(2)}% (주말 대비)</span>` : ""}
        </div>
        <div class="kst-bar"><div class="kst-bar-fill" style="width:${barWidth}%"></div></div>
        <div style="font-size:0.76rem;color:var(--muted);margin-bottom:0.35rem">${esc(barLabel)}</div>
        <div class="kst-markers">
          ${tl.markers.map(m => `<span>${esc(m.label)}<br>${esc(m.kst)}</span>`).join("")}
        </div>
      </div>`;
    }

    function renderSectorHeatmap(d) {
      const wrap = document.getElementById("sector-heatmap-wrap");
      if (!d.gap_active || !d.sector_heatmap?.length) {
        wrap.classList.add("hidden");
        wrap.innerHTML = "";
        return;
      }
      wrap.classList.remove("hidden");
      const cells = d.sector_heatmap.map(h => `
        <div class="heat-cell ${esc(h.heat_class)}${state.sectorFilter === h.sector ? " active" : ""}" data-sector="${esc(h.sector)}" title="클릭하여 ${esc(h.sector)} 필터">
          <div class="heat-name">${esc(h.sector)}</div>
          <div>${fmtGap(h.avg_gap_pct)}</div>
          <div style="color:var(--muted);font-size:0.7rem">${h.count}종목 · ${fmtGap(h.min_gap_pct)}~${fmtGap(h.max_gap_pct)}</div>
        </div>`).join("");
      wrap.innerHTML = `<div class="panel-box">
        <div class="panel-title">섹터별 괴리 히트맵 · 셀 클릭으로 필터</div>
        <div class="heatmap-grid">${cells}</div>
      </div>`;
    }

    function onSectorHeatmapClick(e) {
      const cell = e.target.closest("[data-sector]");
      if (!cell || !state.data) return;
      const sec = cell.dataset.sector;
      state.sectorFilter = state.sectorFilter === sec ? null : sec;
      renderExtras(state.data);
      renderBody(state.data, { loadChart: !!state.selectedTicker });
    }

    function renderAccuracyPanel(d) {
      const wrap = document.getElementById("accuracy-wrap");
      const acc = d.gap_accuracy;
      if (!state.panelsOpen || !d.gap_active || !acc) {
        wrap.classList.add("hidden");
        wrap.innerHTML = "";
        return;
      }
      wrap.classList.remove("hidden");
      const dir = acc.direction_accuracy_pct != null ? acc.direction_accuracy_pct + "%" : "—";
      const hint = acc.hint_accuracy_pct != null ? acc.hint_accuracy_pct + "%" : "—";
      const err = acc.avg_error_pct != null ? "±" + acc.avg_error_pct + "%" : "—";
      const top = (acc.top_tickers || []).slice(0, 5).map(t =>
        `<div class="stat-cell"><div>${esc(t.ticker)}</div><div class="stat-val">${t.accuracy_pct != null ? t.accuracy_pct + "%" : "—"}</div><div style="color:var(--muted);font-size:0.7rem">${t.samples}회</div></div>`
      ).join("");
      wrap.innerHTML = `<div class="panel-box">
        <div class="panel-title">월요일 갭 적중률 · HL 주말 괴리 vs 월요일 시가</div>
        <div class="accuracy-grid">
          <div class="stat-cell"><div>방향 적중</div><div class="stat-val">${esc(String(dir))}</div><div style="color:var(--muted);font-size:0.7rem">${acc.direction_hits ?? 0}/${acc.evaluated ?? 0}건</div></div>
          <div class="stat-cell"><div>힌트 적중</div><div class="stat-val">${esc(String(hint))}</div><div style="color:var(--muted);font-size:0.7rem">${acc.hint_hits ?? 0}/${acc.hint_total ?? 0}건</div></div>
          <div class="stat-cell"><div>평균 오차</div><div class="stat-val">${esc(String(err))}</div><div style="color:var(--muted);font-size:0.7rem">${acc.weekends ?? 0}주말</div></div>
        </div>
        ${top ? `<div style="margin-top:0.65rem;font-size:0.76rem;color:var(--muted)">${esc(acc.note || "")}</div><div class="accuracy-grid" style="margin-top:0.5rem">${top}</div>` : `<div style="margin-top:0.65rem;font-size:0.76rem;color:var(--muted)">${esc(acc.note || "데이터 축적 중")}</div>`}
      </div>`;
    }

    function renderTrustRankings(d) {
      const wrap = document.getElementById("trust-rank-wrap");
      const tr = d.trust_rankings;
      if (!state.panelsOpen || !d.gap_active || !tr?.trusted?.length) {
        wrap.classList.add("hidden");
        wrap.innerHTML = "";
        return;
      }
      wrap.classList.remove("hidden");
      const cell = (r) => `<div class="stat-cell"><div>${esc(r.ticker)}</div><div class="stat-val">${fmtGap(r.gap_pct)}</div><div style="color:var(--muted);font-size:0.7rem">${esc(r.trust_label)} · ${r.trust_score}점</div></div>`;
      wrap.innerHTML = `<div class="panel-box">
        <div class="panel-title">신뢰도 랭킹 · 유동성 + 괴리 크기</div>
        <div style="font-size:0.76rem;color:var(--muted);margin-bottom:0.5rem">✓ 참고 가능 TOP / ⚠ 괴리 참고용</div>
        <div class="trust-rank-grid">${tr.trusted.map(r => cell(r)).join("")}${tr.caution.map(r => cell(r)).join("")}</div>
      </div>`;
    }

    function renderBacktestPanel() {
      const wrap = document.getElementById("backtest-wrap");
      if (!state.backtestOpen) {
        wrap.classList.add("hidden");
        wrap.innerHTML = "";
        return;
      }
      wrap.classList.remove("hidden");
      const p = state.backtestParams;
      const bt = state.backtestData;
      const s = bt?.summary || {};
      let body = "";
      if (state.backtestLoading) {
        body = `<div style="color:var(--muted);font-size:0.84rem">백테스트 계산 중… (Yahoo 월요일 OHLC 조회)</div>`;
      } else if (bt) {
        const rows = (bt.trades || []).slice(0, 12).map(t => {
          const cls = t.return_pct >= 0 ? "positive" : "negative";
          return `<tr><td>${esc(t.ticker)}</td><td>${esc(t.reference_date?.slice(0, 10) || "")}</td><td>${esc(t.side)}</td><td>${fmtGap(t.weekend_gap_pct)}</td><td class="gap ${cls}">${t.return_pct >= 0 ? "+" : ""}${t.return_pct.toFixed(2)}%</td></tr>`;
        }).join("");
        body = `<div class="accuracy-grid">
          <div class="stat-cell"><div>거래</div><div class="stat-val">${s.total_trades ?? 0}</div></div>
          <div class="stat-cell"><div>승률</div><div class="stat-val">${s.win_rate_pct != null ? s.win_rate_pct + "%" : "—"}</div></div>
          <div class="stat-cell"><div>평균 수익</div><div class="stat-val">${s.avg_return_pct != null ? (s.avg_return_pct >= 0 ? "+" : "") + s.avg_return_pct + "%" : "—"}</div></div>
          <div class="stat-cell"><div>누적(복리)</div><div class="stat-val">${s.total_return_pct != null ? (s.total_return_pct >= 0 ? "+" : "") + s.total_return_pct + "%" : "—"}</div></div>
          <div class="stat-cell"><div>최대 DD</div><div class="stat-val">${s.max_drawdown_pct != null ? "−" + s.max_drawdown_pct + "%" : "—"}</div></div>
        </div>
        ${rows ? `<table class="backtest-table"><thead><tr><th>종목</th><th>주말</th><th>포지션</th><th>HL괴리</th><th>수익</th></tr></thead><tbody>${rows}</tbody></table>` : ""}
        <div style="margin-top:0.5rem;font-size:0.76rem;color:var(--muted)">${esc(bt.note || "")}</div>`;
      }
      wrap.innerHTML = `<div class="panel-box backtest-panel">
        <div class="panel-title">괴리 전략 백테스트 · HL 주말 스냅샷 → 월요일 매매</div>
        <div class="backtest-controls">
          <label>전략
            <select id="bt-strategy">
              <option value="long_oversold">과매도 롱 (괴리 ≤ −N%)</option>
              <option value="short_overbought">거품 숏 (괴리 ≥ +N%)</option>
              <option value="follow_hint">힌트 방향 추종</option>
            </select>
          </label>
          <label>임계 N% <input type="number" id="bt-threshold" step="0.5" min="0.5" max="10" value="${p.threshold}" style="width:4rem" /></label>
          <label>청산
            <select id="bt-exit">
              <option value="monday_close">월요일 종가</option>
              <option value="gap_capture">월요일 시가 갭만</option>
            </select>
          </label>
          <button type="button" class="tool-btn" id="bt-run">실행</button>
        </div>
        ${body}
      </div>`;
      document.getElementById("bt-strategy").value = p.strategy;
      document.getElementById("bt-exit").value = p.exit_mode;
      document.getElementById("bt-run").onclick = () => loadBacktest(true);
      document.getElementById("bt-strategy").onchange = () => { state.backtestParams.strategy = document.getElementById("bt-strategy").value; loadBacktest(true); };
      document.getElementById("bt-exit").onchange = () => { state.backtestParams.exit_mode = document.getElementById("bt-exit").value; loadBacktest(true); };
      document.getElementById("bt-threshold").onchange = () => { state.backtestParams.threshold = parseFloat(document.getElementById("bt-threshold").value) || 2; loadBacktest(true); };
    }

    async function loadBacktest(force) {
      if (!state.backtestOpen) return;
      const p = state.backtestParams;
      state.backtestLoading = true;
      renderBacktestPanel();
      try {
        const q = new URLSearchParams({
          strategy: p.strategy,
          threshold: String(p.threshold),
          exit_mode: p.exit_mode,
        });
        const res = await fetch("/api/backtest?" + q);
        state.backtestData = await res.json();
      } catch (e) {
        state.backtestData = { note: "백테스트 실패: " + e.message, summary: { total_trades: 0 } };
      }
      state.backtestLoading = false;
      renderBacktestPanel();
    }

    function renderComparePanel() {
      const wrap = document.getElementById("compare-wrap");
      if (!state.compare.length || !state.data) {
        wrap.classList.add("hidden");
        wrap.innerHTML = "";
        return;
      }
      const rows = state.compare.map(t => state.data.rows.find(r => r.ticker === t)).filter(Boolean);
      if (!rows.length) {
        wrap.classList.add("hidden");
        wrap.innerHTML = "";
        return;
      }
      wrap.classList.remove("hidden");
      const gapOn = state.data.gap_active;
      const metrics = gapOn
        ? [
            ["티커", r => r.ticker],
            ["괴리(USD)", r => r.gap_pct != null ? fmtGap(r.gap_pct) : "—"],
            ["실질(KRW)", r => r.krw_gap_pct != null ? fmtGap(r.krw_gap_pct) : "—"],
            ["HL", r => fmtUsd(r.hl_price) || "—"],
            ["본장", r => fmtUsd(r.reference_close) || "—"],
            ["신뢰", r => r.trust_label || "—"],
            ["유동성", r => r.liquidity_label || "—"],
            ["힌트", r => r.monday_hint || "—"],
          ]
        : [
            ["티커", r => r.ticker],
            ["HL USD", r => fmtUsd(r.hl_price) || "—"],
            ["KRW", r => fmtKrw(r.hl_price_krw) || "—"],
            ["유동성", r => r.liquidity_label || "—"],
          ];
      let html = `<div class="panel-box compare-panel"><div class="panel-title">종목 비교 (${rows.length}/3) <button type="button" class="tool-btn" id="clear-compare" style="margin-left:0.5rem">비우기</button></div><table class="compare-table"><tbody>`;
      for (const [label, fn] of metrics) {
        html += `<tr><th>${esc(label)}</th>${rows.map(r => `<td>${esc(String(fn(r)))}</td>`).join("")}</tr>`;
      }
      html += `</tbody></table></div>`;
      wrap.innerHTML = html;
      document.getElementById("clear-compare").onclick = () => {
        state.compare = [];
        renderComparePanel();
        if (state.data) renderBody(state.data, { loadChart: !!state.selectedTicker });
      };
    }

    function renderExtras(d) {
      renderKstTimeline(d);
      renderSectorHeatmap(d);
      renderAccuracyPanel(d);
      renderTrustRankings(d);
      renderComparePanel();
      renderBacktestPanel();
      document.getElementById("btn-pinned").classList.toggle("active", state.viewMode === "pinned");
      document.getElementById("btn-panels").classList.toggle("active", state.panelsOpen);
      document.getElementById("btn-kst").classList.toggle("active", state.timeMode === "kst");
      document.getElementById("btn-backtest")?.classList.toggle("active", state.backtestOpen);
    }

    function renderHelpPanel(d) {
      const panel = document.getElementById("help-panel");
      const btn = document.getElementById("btn-help");
      btn.classList.toggle("active", state.helpOpen);
      panel.classList.toggle("hidden", !state.helpOpen);
      if (!state.helpOpen) return;
      if (d?.gap_active) {
        panel.innerHTML = `<strong>괴리 모드</strong> — ${esc(d.gap_window || "주말·휴장일")}에만 표시됩니다.<br>
          <strong>본장 마감</strong> — 직전 거래일 애프터마켓(16~20시 ET) 종가 · 환율(네이버) 원화<br>
          <strong>실시간가</strong> — Hyperliquid xyz · 빗썸 USDT 원화<br>
          <strong>USD 괴리</strong> — HL vs 본장 마감 (%) · <strong>+2%↑</strong> 거품, <strong>−2%↓</strong> 과매도<br>
          <strong>KRW 괴리</strong> — 본장(환율) vs HL(USDT) 환율 차이를 반영한 실질 괴리<br>
          <strong>신뢰도</strong> — 유동성·괴리 크기 기반 참고 점수 (낮을수록 주의)`;
      } else {
        panel.innerHTML = `<strong>거래일 모드</strong> — Hyperliquid 실시간가 + 환율·빗썸 USDT만 표시합니다.<br>
          본장 마감·괴리율·시장 진단은 <strong>${esc(d?.gap_window || "주말·미국 휴장일")}</strong>에 제공됩니다.`;
      }
    }

    function renderFooterMeta(d) {
      const el = document.getElementById("footer-meta");
      if (!d) { el.textContent = ""; return; }
      const parts = [];
      parts.push(`종목 ${d.ticker_count ?? d.rows?.length ?? 0}개`);
      parts.push("60초마다 자동 갱신");
      if (d.gap_active && d.reference_date) parts.push(`기준일 ${d.reference_date}`);
      el.textContent = parts.join(" · ");
    }

    function renderMeta(d) {
      const items = [];
      items.push(`<span class="${d.gap_active ? "status-active status-gap" : "status-inactive"}">${esc(d.market_status)}</span>`);
      if (d.broker_fx) {
        const brokerChg = d.broker_change_pct != null
          ? ` (${d.broker_change_pct >= 0 ? "+" : ""}${d.broker_change_pct.toFixed(2)}%)`
          : "";
        items.push(`<span>환율 ₩${Math.round(d.broker_fx).toLocaleString("ko-KR")}${brokerChg}</span>`);
      }
      if (d.usdt_krw) {
        const usdtPrem = d.usdt_vs_broker_pct != null
          ? ` (환율 대비 ${d.usdt_vs_broker_pct >= 0 ? "+" : ""}${d.usdt_vs_broker_pct.toFixed(2)}%)`
          : "";
        items.push(`<span>USDT ₩${Math.round(d.usdt_krw).toLocaleString("ko-KR")}${usdtPrem}</span>`);
      }
      if (state.timeMode === "kst") {
        items.push(`<span id="refresh-time">갱신 ${esc(d.updated_at_kst)}</span>`);
      } else {
        items.push(`<span id="refresh-time">갱신 ${esc(d.updated_at_kst)}</span>`);
      }
      document.getElementById("meta").innerHTML = items.join("");
      document.getElementById("subtitle").innerHTML = d.gap_active
        ? `본장 마감 vs Hyperliquid 실시간 괴리 · ${d.reference_date ? esc(d.reference_date) : "기준일 불러오는 중…"}`
        : `Hyperliquid 실시간가 · 환율·빗썸 USDT (${esc(d.gap_window || "주말·휴장일")}에 괴리 표시)`;
      renderHelpPanel(d);
      renderFooterMeta(d);
    }

    function renderBanner(d) {
      const el = document.getElementById("banner");
      if (d.error) {
        el.innerHTML = `<div class="error-banner">${esc(d.error)}</div>`;
        return;
      }
      let html = "";
      if (d.reference_pending) {
        html += `<div class="info-banner">⏳ 본장 마감·괴리율 계산 중… (HL·환율은 이미 표시됨)</div>`;
      }
      if (d.gap_preview) {
        html += `<div class="preview-banner">🔒 <strong>본인 미리보기</strong> — 실제 주말이 아니며 다른 사람에게는 보이지 않습니다. <a href="/preview/exit">미리보기 종료</a></div>`;
      }

      const summaryParts = [];
      if (d.gap_active && d.weekend_summary) {
        const s = d.weekend_summary;
        summaryParts.push(`<div><span class="headline">${esc(s.headline)}</span></div>`);
        summaryParts.push(`<div>${esc(s.up_line)}</div><div>${esc(s.down_line)}</div>`);
        if (s.sector_line) summaryParts.push(`<div>${esc(s.sector_line)}</div>`);
      }
      if (d.macro_events?.length) {
        summaryParts.push(`<div>📅 매크로: ${d.macro_events.map(m => esc(m.label) + " (" + esc(m.date) + ")").join(" · ")}</div>`);
      }
      if (state.earningsLoading) {
        summaryParts.push(`<div>📣 실적 태그 불러오는 중…</div>`);
      } else if (d.earnings_tags && Object.keys(d.earnings_tags).length) {
        const names = Object.entries(d.earnings_tags).slice(0, 8).map(([t, v]) => `${t}(${v.tag})`).join(", ");
        summaryParts.push(`<div>📣 실적: ${esc(names)}${Object.keys(d.earnings_tags).length > 8 ? " …" : ""}</div>`);
      }
      if (d.gap_active) {
        summaryParts.push(`<div class="legend" style="margin:0.5rem 0 0">
          <div class="legend-item"><span class="dot red"></span> +2%↑ 거품</div>
          <div class="legend-item"><span class="dot green"></span> −2%↓ 과매도</div>
          <div class="legend-item"><span class="dot gray"></span> 그 외 정상</div>
        </div>`);
      } else if (!d.gap_active) {
        summaryParts.push(`<div>거래일 모드 — 괴리·진단 미표시 (${esc(d.gap_window)})</div>`);
      }

      if (summaryParts.length) {
        const headline = d.gap_active && d.weekend_summary
          ? esc(d.weekend_summary.headline)
          : "요약";
        html += `<div class="summary-accordion">
          <div class="summary-accordion-head" id="summary-toggle" role="button" tabindex="0">
            <span class="headline">📊 ${headline}</span>
            <span class="summary-accordion-toggle">${state.summaryOpen ? "접기 ▲" : "자세히 ▼"}</span>
          </div>
          <div class="summary-accordion-body${state.summaryOpen ? "" : " hidden"}" id="summary-body">${summaryParts.join("")}</div>
        </div>`;
      }
      el.innerHTML = html;
      document.getElementById("summary-toggle")?.addEventListener("click", () => {
        state.summaryOpen = !state.summaryOpen;
        renderBanner(d);
      });
    }

    function sortRows(rows, key, asc) {
      const copy = [...rows];
      copy.sort((a, b) => {
        let va = a[key], vb = b[key];
        if (va == null && vb == null) return a.ticker.localeCompare(b.ticker);
        if (va == null) return 1;
        if (vb == null) return -1;
        if (typeof va === "string") return asc ? va.localeCompare(vb) : vb.localeCompare(va);
        return asc ? va - vb : vb - va;
      });
      return copy;
    }

    function renderHead(gapActive) {
      if (gapActive) {
        document.getElementById("thead").innerHTML = `<tr>
          <th class="col-ticker">종목</th>
          <th class="sortable num" data-key="reference_close" style="text-align:right" title="직전 거래일 애프터마켓(16~20시 ET) 종가">본장 마감</th>
          <th class="sortable num" data-key="hl_price" style="text-align:right" title="Hyperliquid xyz 실시간">실시간가</th>
          <th class="sortable num" data-key="gap_pct" style="text-align:right" title="HL vs 본장 마감 (%)">USD 괴리 ▼</th>
          <th class="sortable num" data-key="krw_gap_pct" style="text-align:right" title="환율(네이버) vs USDT(빗썸) 반영 괴리">KRW 괴리</th>
          <th class="sortable num" data-key="trust_score" style="text-align:right" title="유동성·괴리 크기 기반 참고 점수">신뢰도</th>
          <th title="괴리율 기반 시장 상태">진단</th>
          <th title="HL 주말 괴리 기반 월요일 갭 예상">월요일 힌트</th>
        </tr>`;
      } else {
        document.getElementById("thead").innerHTML = `<tr>
          <th class="col-ticker">종목</th>
          <th class="sortable num" data-key="hl_price" style="text-align:right">현재가 (USD)</th>
          <th class="sortable num" data-key="hl_price_krw" style="text-align:right">현재가 (KRW)</th>
        </tr>`;
      }
      document.querySelectorAll("th.sortable").forEach(th => {
        th.onclick = () => {
          const key = th.dataset.key;
          if (state.sortKey === key) state.sortAsc = !state.sortAsc;
          else { state.sortKey = key; state.sortAsc = false; }
          renderBody(state.data, { loadChart: !!state.selectedTicker });
        };
      });
    }

    function destroyChart() {
      if (priceChart) { priceChart.destroy(); priceChart = null; }
      if (timelapseChart) { timelapseChart.destroy(); timelapseChart = null; }
    }

    function tickerCellHtml(r) {
      const pinned = isPinned(r.ticker);
      const compared = state.compare.includes(r.ticker);
      const chips = [];
      if (r.sector) chips.push(`<span class="mini-chip">${esc(r.sector)}</span>`);
      if (r.liquidity_label) chips.push(`<span class="liq-badge ${esc(r.liquidity_class || "")}">${esc(r.liquidity_label)}</span>`);
      if (r.earnings_tag) {
        chips.push(`<span class="earn-badge ${esc(r.earnings_tag_class || "earn-amc")}" title="${esc(r.earnings_note || "")}">${esc(r.earnings_tag)}</span>`);
      }
      const hlLink = r.hl_url
        ? `<a class="hl-link" href="${esc(r.hl_url)}" target="_blank" rel="noopener noreferrer" title="Hyperliquid 거래" onclick="event.stopPropagation()">HL</a>` : "";
      const cmpBtn = `<button type="button" class="cmp-btn${compared ? " active" : ""}" data-cmp="${esc(r.ticker)}" title="비교 (최대 3)">⇄</button>`;
      const chipRow = chips.length ? `<div class="chip-row">${chips.join("")}</div>` : "";
      return `<div class="ticker-cell">
        <div class="ticker-line">
          <button type="button" class="pin-btn${pinned ? " pinned" : ""}" data-pin="${esc(r.ticker)}" title="관심종목">${pinned ? "★" : "☆"}</button>
          <span class="ticker">${esc(r.ticker)}</span>
          <span class="ticker-name">${esc(r.name)}</span>
          <span class="row-actions">${hlLink}${cmpBtn}</span>
        </div>${chipRow}
      </div>`;
    }

    function cardHtml(r, gapOn) {
      const pending = state.data?.reference_pending === true;
      const pend = '<span class="na pending">…</span>';
      const selected = state.selectedTicker === r.ticker;
      if (gapOn) {
        const krwGap = r.krw_gap_pct != null ? fmtGap(r.krw_gap_pct) : (pending ? pend : "—");
        const gapUsd = r.gap_pct != null ? fmtGap(r.gap_pct) : (pending ? pend : "—");
        const gapCls = esc(r.krw_gap_class || r.gap_class || "neutral");
        return `<article class="stock-card${selected ? " row-selected" : ""}" data-ticker="${esc(r.ticker)}">
          <div class="card-head">${tickerCellHtml(r)}</div>
          <div class="card-hero">
            <div class="card-hero-label">KRW 괴리</div>
            <div class="card-hero-val gap ${gapCls}">${krwGap}</div>
          </div>
          <div class="card-grid">
            <div><span class="card-lbl">HL</span><span class="card-val">${r.hl_price != null ? fmtUsd(r.hl_price) : "—"}</span></div>
            <div><span class="card-lbl">본장</span><span class="card-val">${r.reference_close != null ? fmtUsd(r.reference_close) : (pending ? pend : "—")}</span></div>
            <div><span class="card-lbl">USD 괴리</span><span class="card-val gap ${esc(r.gap_class || "")}">${gapUsd}</span></div>
          </div>
          ${r.diagnosis || r.monday_hint || r.trust_score != null ? `<div class="card-foot">
            ${r.diagnosis ? `<span class="badge ${esc(r.badge_class)}">${esc(r.diagnosis)}</span>` : ""}
            ${r.trust_score != null ? `<span class="trust-badge ${esc(r.trust_class || "")}">${r.trust_score}점</span>` : ""}
            ${r.monday_hint ? `<span class="hint">${esc(r.monday_hint)}</span>` : ""}
          </div>` : ""}
        </article>`;
      }
      return `<article class="stock-card${selected ? " row-selected" : ""}" data-ticker="${esc(r.ticker)}">
        <div class="card-head">${tickerCellHtml(r)}</div>
        <div class="card-grid" style="grid-template-columns:1fr 1fr">
          <div><span class="card-lbl">USD</span><span class="card-val">${r.hl_price != null ? fmtUsd(r.hl_price) : "—"}</span></div>
          <div><span class="card-lbl">KRW</span><span class="card-val">${r.hl_price_krw != null ? fmtKrw(r.hl_price_krw) : "—"}</span></div>
        </div>
      </article>`;
    }

    function dataRowHtml(r, gapOn) {
      const pending = state.data?.reference_pending === true;
      const pend = '<span class="na pending">…</span>';
      if (gapOn) {
        const krwGap = r.krw_gap_pct != null ? fmtGap(r.krw_gap_pct) : null;
        const krwSub = r.krw_price_component_pct != null && r.usdt_vs_broker_pct != null
          ? `<div class="sub">주가 ${r.krw_price_component_pct >= 0 ? "+" : ""}${r.krw_price_component_pct.toFixed(2)}% · USDT ${r.usdt_vs_broker_pct >= 0 ? "+" : ""}${r.usdt_vs_broker_pct.toFixed(2)}%</div>` : "";
        return `<tr class="row-selectable${state.selectedTicker === r.ticker ? " row-selected" : ""}" data-ticker="${esc(r.ticker)}">
          <td class="col-ticker">${tickerCellHtml(r)}</td>
          <td class="num">${r.reference_close != null ? fmtUsd(r.reference_close) + (r.reference_close_krw ? `<div class="sub">${fmtKrw(r.reference_close_krw)}</div>` : "") : (pending ? pend : '<span class="na">N/A</span>')}</td>
          <td class="num">${r.hl_price != null ? fmtUsd(r.hl_price) + (r.hl_price_krw ? `<div class="sub">${fmtKrw(r.hl_price_krw)}</div>` : "") + (r.hl_asset ? `<div class="sub">${esc(r.hl_asset)}</div>` : "") : '<span class="na">N/A</span>'}</td>
          <td class="num">${r.gap_pct != null ? `<span class="gap ${esc(r.gap_class)}">${fmtGap(r.gap_pct)}</span>` : (pending ? pend : '<span class="na">—</span>')}</td>
          <td class="num">${krwGap ? `<span class="gap ${esc(r.krw_gap_class || r.gap_class)}">${krwGap}</span>${krwSub}` : (pending ? pend : '<span class="na">—</span>')}</td>
          <td class="num">${r.trust_score != null ? `<span class="trust-badge ${esc(r.trust_class || "")}">${r.trust_score}</span>` : (pending ? pend : '<span class="na">—</span>')}</td>
          <td>${r.diagnosis ? `<span class="badge ${esc(r.badge_class)}">${esc(r.diagnosis)}</span>` : (pending ? pend : '<span class="na">—</span>')}</td>
          <td>${r.monday_hint ? `<span class="hint">${esc(r.monday_hint)}</span>` : (pending ? pend : '<span class="na">—</span>')}</td>
        </tr>`;
      }
      return `<tr class="row-selectable${state.selectedTicker === r.ticker ? " row-selected" : ""}" data-ticker="${esc(r.ticker)}">
        <td class="col-ticker">${tickerCellHtml(r)}</td>
        <td class="num">${r.hl_price != null ? fmtUsd(r.hl_price) + (r.hl_asset ? `<div class="sub">${esc(r.hl_asset)}</div>` : "") : '<span class="na">N/A</span>'}</td>
        <td class="num">${r.hl_price_krw != null ? fmtKrw(r.hl_price_krw) : '<span class="na">N/A</span>'}</td>
      </tr>`;
    }

    function chartInsertRowHtml(cols, ticker, name) {
      return `<tr class="chart-insert-row" data-chart-for="${esc(ticker)}">
        <td colspan="${cols}">
          ${chartPanelInnerHtml(ticker, name)}
        </td>
      </tr>`;
    }

    function chartInsertCardHtml(ticker, name) {
      return `<div class="chart-insert-card" data-chart-for="${esc(ticker)}">${chartPanelInnerHtml(ticker, name)}</div>`;
    }

    function chartPanelInnerHtml(ticker, name) {
      return `<div class="inline-chart-panel">
            <div class="chart-header">
              <div>
                <h3>${esc(ticker)} · ${esc(name)}</h3>
                <div class="chart-sub">최근 1개월 본장 종가 + Hyperliquid 실시간가</div>
              </div>
              <button type="button" class="chart-close" data-action="close-chart">닫기 ✕</button>
            </div>
            <div class="chart-loading">차트 불러오는 중…</div>
            <div class="chart-wrap hidden"><canvas class="inline-chart-canvas"></canvas></div>
            <div class="chart-stats"></div>
            <div class="chart-section-title gap-only-section hidden">주말 괴리 타임랩스</div>
            <div class="timelapse-wrap gap-only-section hidden"><canvas class="timelapse-canvas"></canvas></div>
            <div class="chart-section-title">괴리 히스토리</div>
            <div class="history-stats"></div>
          </div>`;
    }

    function removeChartRow() {
      document.querySelector("tr.chart-insert-row")?.remove();
      document.querySelector(".chart-insert-card")?.remove();
    }

    function findTickerEl(ticker) {
      return document.querySelector(`tr.row-selectable[data-ticker="${CSS.escape(ticker)}"]`)
        || document.querySelector(`.stock-card[data-ticker="${CSS.escape(ticker)}"]`);
    }

    function insertChartAfterTickerEl(rowEl, ticker, rowData) {
      removeChartRow();
      const gapOn = state.data?.gap_active === true;
      const cols = gapCols();
      if (rowEl.matches(".stock-card")) {
        rowEl.insertAdjacentHTML("afterend", chartInsertCardHtml(ticker, rowData?.name || ticker));
      } else {
        rowEl.insertAdjacentHTML("afterend", chartInsertRowHtml(cols, ticker, rowData?.name || ticker));
      }
      rowEl.scrollIntoView({ block: "nearest", behavior: "smooth" });
    }

    function rowDataFor(ticker) {
      return state.data?.rows?.find(r => r.ticker === ticker) ?? null;
    }

    function previewChartData(ticker, rowData) {
      if (!rowData || rowData.hl_price == null) return null;
      const ref = rowData.reference_close ?? null;
      const labels = ref != null ? ["기준", "현재(HL)"] : ["현재(HL)"];
      const closes = ref != null ? [ref] : [];
      return {
        ticker,
        name: rowData.name || ticker,
        labels,
        closes,
        hl_price: rowData.hl_price,
        reference_close: ref,
        gap_active: state.data?.gap_active === true,
        partial: true,
      };
    }

    function gapCols() { return state.data?.gap_active ? 8 : 3; }

    function insertChartAfterRow(rowEl, ticker, rowData) {
      insertChartAfterTickerEl(rowEl, ticker, rowData);
    }

    async function renderBody(d, opts = {}) {
      const gapOn = d.gap_active === true;
      const cols = gapCols();
      const tbody = document.getElementById("tbody");
      const cardsWrap = document.getElementById("cards-wrap");
      destroyChart();

      if (d.loading) {
        tbody.innerHTML = `<tr class="empty-row"><td colspan="${cols}">데이터 불러오는 중… (HL·환율)</td></tr>`;
        cardsWrap.innerHTML = `<div class="cards-empty">데이터 불러오는 중…</div>`;
        updateFilterCount(0, 0);
        return;
      }

      const sorted = sortRows(d.rows || [], state.sortKey, state.sortAsc);
      const rows = filterRows(sorted);
      updateFilterCount((d.rows || []).length, rows.length);

      if (rows.length === 0) {
        const msg = state.search.trim()
          ? `「${esc(state.search.trim())}」 검색 결과 없음`
          : "표시할 종목 없음";
        tbody.innerHTML = `<tr class="empty-row"><td colspan="${cols}">${msg}</td></tr>`;
        cardsWrap.innerHTML = `<div class="cards-empty">${msg}</div>`;
        return;
      }

      let tableHtml = "";
      let cardsHtml = "";
      for (const r of rows) {
        tableHtml += dataRowHtml(r, gapOn);
        cardsHtml += cardHtml(r, gapOn);
        if (state.selectedTicker === r.ticker) {
          tableHtml += chartInsertRowHtml(cols, r.ticker, r.name);
          cardsHtml += chartInsertCardHtml(r.ticker, r.name);
        }
      }
      tbody.innerHTML = tableHtml;
      cardsWrap.innerHTML = cardsHtml;

      if (state.selectedTicker && opts.loadChart !== false) {
        const rowEl = findTickerEl(state.selectedTicker);
        if (rowEl) rowEl.scrollIntoView({ block: "nearest" });
        await loadInlineChart(state.selectedTicker, rowDataFor(state.selectedTicker));
      }
    }

    function closeChart() {
      state.selectedTicker = null;
      destroyChart();
      removeChartRow();
      document.querySelectorAll(".row-selected").forEach(r => r.classList.remove("row-selected"));
    }

    async function selectTicker(ticker) {
      if (state.selectedTicker === ticker) {
        closeChart();
        return;
      }

      removeChartRow();
      destroyChart();
      document.querySelectorAll(".row-selected").forEach(r => r.classList.remove("row-selected"));

      state.selectedTicker = ticker;
      const rowEl = findTickerEl(ticker);
      if (!rowEl) {
        state.selectedTicker = null;
        return;
      }

      rowEl.classList.add("row-selected");
      const rowData = rowDataFor(ticker);
      insertChartAfterTickerEl(rowEl, ticker, rowData);
      await loadInlineChart(ticker, rowData);
    }

    async function loadInlineChart(ticker, rowData) {
      const insertRow = document.querySelector(`tr.chart-insert-row[data-chart-for="${CSS.escape(ticker)}"]`)
        || document.querySelector(`.chart-insert-card[data-chart-for="${CSS.escape(ticker)}"]`);
      if (!insertRow) return;

      const panel = insertRow.querySelector(".inline-chart-panel");
      const loading = panel.querySelector(".chart-loading");
      const wrap = panel.querySelector(".chart-wrap");
      const canvas = panel.querySelector(".inline-chart-canvas");
      const statsEl = panel.querySelector(".chart-stats");
      const subEl = panel.querySelector(".chart-sub");

      loading.classList.remove("hidden");
      loading.textContent = "차트 불러오는 중…";
      wrap.classList.add("hidden");
      statsEl.innerHTML = "";

      if (typeof Chart === "undefined") {
        loading.innerHTML = '<span class="chart-error">Chart.js 로드 실패 — 네트워크를 확인해 주세요.</span>';
        return;
      }

      const preview = previewChartData(ticker, rowData);
      if (preview) {
        renderInlineChart(canvas, statsEl, loading, wrap, preview);
        loading.classList.remove("hidden");
        loading.textContent = "Yahoo 이력 불러오는 중…";
      }

      const params = new URLSearchParams();
      if (rowData?.hl_price != null) params.set("hl_price", String(rowData.hl_price));
      if (rowData?.reference_close != null) params.set("reference_close", String(rowData.reference_close));
      const qs = params.toString();
      const url = `/api/chart/${encodeURIComponent(ticker)}${qs ? "?" + qs : ""}`;

      try {
        const controller = new AbortController();
        const timer = setTimeout(() => controller.abort(), 20000);
        const res = await fetch(url, { signal: controller.signal });
        clearTimeout(timer);
        const chartData = await res.json();
        if (!res.ok || chartData.error) throw new Error(chartData.error || `HTTP ${res.status}`);
        renderInlineChart(canvas, statsEl, loading, wrap, chartData);
        if (chartData.partial && subEl) {
          subEl.textContent = "Yahoo 이력 없음 — Hyperliquid 실시간가만 표시";
        } else if (subEl) {
          subEl.textContent = "최근 1개월 본장 종가 + Hyperliquid 실시간가";
        }
        await loadTimelapseAndHistory(ticker, rowData, insertRow);
      } catch (e) {
        if (preview) {
          loading.classList.add("hidden");
          if (subEl) subEl.textContent = "Yahoo 이력 로드 실패 — 표에 있는 가격만 표시";
          statsEl.innerHTML += `<span class="chart-error">${esc(e.name === "AbortError" ? "요청 시간 초과" : e.message)}</span>`;
          await loadTimelapseAndHistory(ticker, rowData, insertRow);
        } else {
          loading.innerHTML = `<span class="chart-error">${esc(e.name === "AbortError" ? "요청 시간 초과" : e.message)}</span>`;
        }
      }
    }

    function renderInlineChart(canvas, statsEl, loading, wrap, d) {
      loading.classList.add("hidden");
      wrap.classList.remove("hidden");

      let labels;
      let closeData;
      let hlData;

      if (d.partial && d.hl_price != null) {
        if (d.reference_close != null) {
          labels = ["기준", "현재(HL)"];
          closeData = [d.reference_close, null];
          hlData = [null, d.hl_price];
        } else {
          labels = ["현재(HL)"];
          closeData = [null];
          hlData = [d.hl_price];
        }
      } else {
        labels = [...(d.labels || [])];
        closeData = [...(d.closes || [])];
        hlData = labels.map(() => null);
        if (d.hl_price != null && labels.length) {
          labels.push("현재(HL)");
          closeData.push(null);
          hlData.push(d.hl_price);
        }
      }

      const datasets = [{
        label: "본장 종가 (Yahoo)",
        data: closeData,
        borderColor: "#58a6ff",
        backgroundColor: "rgba(88,166,255,0.08)",
        fill: true,
        tension: 0.2,
        pointRadius: 2,
        spanGaps: false,
      }];

      if (d.hl_price != null) {
        datasets.push({
          label: "Hyperliquid 실시간",
          data: hlData,
          borderColor: "#3fb950",
          backgroundColor: "#3fb950",
          pointRadius: 6,
          pointHoverRadius: 8,
          showLine: false,
        });
      }

      if (d.gap_active && d.reference_close != null && !d.partial) {
        datasets.push({
          label: "본장 마감 (애프터마켓)",
          data: labels.map((_, i) => (i < (d.labels || []).length ? d.reference_close : null)),
          borderColor: "#8b949e",
          borderDash: [6, 4],
          pointRadius: 0,
          fill: false,
        });
      }

      destroyChart();
      priceChart = new Chart(canvas, {
        type: "line",
        data: { labels, datasets },
        options: {
          responsive: true,
          maintainAspectRatio: false,
          interaction: { mode: "index", intersect: false },
          plugins: {
            legend: { labels: { color: "#8b949e", boxWidth: 12 } },
            tooltip: {
              callbacks: {
                label: (ctx) => {
                  const v = ctx.parsed.y;
                  return v == null ? null : `${ctx.dataset.label}: $${v.toFixed(2)}`;
                },
              },
            },
          },
          scales: {
            x: { ticks: { color: "#8b949e", maxTicksLimit: 8 }, grid: { color: "rgba(48,54,61,0.5)" } },
            y: { ticks: { color: "#8b949e", callback: (v) => "$" + v }, grid: { color: "rgba(48,54,61,0.5)" } },
          },
        },
      });

      const stats = [];
      if ((d.closes || []).length) stats.push(`최근 종가 $${d.closes[d.closes.length - 1].toFixed(2)}`);
      if (d.hl_price != null) stats.push(`HL $${d.hl_price.toFixed(2)}`);
      if (d.reference_close != null) stats.push(`본장 마감 $${d.reference_close.toFixed(2)}`);
      if (d.gap_active && d.reference_close && d.hl_price) {
        const gap = ((d.hl_price - d.reference_close) / d.reference_close * 100).toFixed(2);
        stats.push(`괴리율 ${gap >= 0 ? "+" : ""}${gap}%`);
      }
      statsEl.innerHTML = stats.map(s => `<span>${esc(s)}</span>`).join("");
    }

    async function loadTimelapseAndHistory(ticker, rowData, insertRow) {
      const panel = insertRow.querySelector(".inline-chart-panel");
      const histEl = panel.querySelector(".history-stats");
      const gapSections = panel.querySelectorAll(".gap-only-section");
      const tlCanvas = panel.querySelector(".timelapse-canvas");
      const gapOn = state.data?.gap_active === true;

      gapSections.forEach(el => el.classList.toggle("hidden", !gapOn));
      if (timelapseChart) { timelapseChart.destroy(); timelapseChart = null; }

      try {
        const [statsRes, tlRes] = await Promise.all([
          fetch(`/api/history/stats/${encodeURIComponent(ticker)}`),
          gapOn ? fetch(`/api/timelapse/${encodeURIComponent(ticker)}?reference_date=${encodeURIComponent(state.data?.reference_date || "")}`) : Promise.resolve(null),
        ]);
        const stats = await statsRes.json();
        if (stats.samples > 0) {
          histEl.innerHTML = [
            `기록 ${stats.samples}건`,
            stats.weekend_sessions ? `주말 ${stats.weekend_sessions}회` : null,
            stats.avg_gap_pct != null ? `평균 ${fmtGap(stats.avg_gap_pct)}` : null,
            stats.gap_std != null ? `변동 σ ${stats.gap_std.toFixed(2)}%` : null,
            stats.recent_avg_gap_pct != null ? `최근 ${fmtGap(stats.recent_avg_gap_pct)}` : null,
          ].filter(Boolean).map(s => `<span>${esc(s)}</span>`).join("") + (stats.note ? `<span>${esc(stats.note)}</span>` : "");
        } else {
          histEl.innerHTML = `<span>히스토리 축적 중 — 주말마다 자동 기록됩니다</span>`;
        }

        if (gapOn && tlRes) {
          const tl = await tlRes.json();
          const pts = tl.points || [];
          if (pts.length >= 2 && typeof Chart !== "undefined") {
            const labels = pts.map(p => p.logged_at_et.slice(5, 16));
            timelapseChart = new Chart(tlCanvas, {
              type: "line",
              data: {
                labels,
                datasets: [{
                  label: "괴리율 %",
                  data: pts.map(p => p.gap_pct),
                  borderColor: "#58a6ff",
                  backgroundColor: "rgba(88,166,255,0.1)",
                  fill: true,
                  tension: 0.25,
                  pointRadius: 3,
                }],
              },
              options: {
                responsive: true,
                maintainAspectRatio: false,
                plugins: { legend: { display: false } },
                scales: {
                  x: { ticks: { color: "#8b949e", maxTicksLimit: 6 }, grid: { color: "rgba(48,54,61,0.4)" } },
                  y: { ticks: { color: "#8b949e", callback: v => v + "%" }, grid: { color: "rgba(48,54,61,0.4)" } },
                },
              },
            });
          } else if (rowData?.gap_pct != null) {
            panel.querySelector(".chart-section-title.gap-only-section").textContent = "주말 괴리 타임랩스 (데이터 축적 중)";
          }
        }
      } catch {
        histEl.innerHTML = `<span class="chart-error">히스토리 로드 실패</span>`;
      }
    }

    async function renderAll(d, animate) {
      syncEarningsFromRows(d);
      state.data = d;
      document.body.classList.toggle("gap-mode", d.gap_active === true);
      const gapOn = d.gap_active === true;
      if (gapOn && state.sortKey === "hl_price_krw") state.sortKey = "gap_pct";
      if (gapOn && d.reference_pending && ["gap_pct", "krw_gap_pct", "reference_close", "trust_score"].includes(state.sortKey)) {
        state.sortKey = "hl_price";
      }
      if (!gapOn && (state.sortKey === "krw_gap_pct" || state.sortKey === "gap_pct")) state.sortKey = "hl_price";
      renderMeta(d);
      renderBanner(d);
      renderExtras(d);
      renderHead(gapOn);
      if (state.selectedTicker && !d.rows.some(r => r.ticker === state.selectedTicker)) {
        state.selectedTicker = null;
        destroyChart();
      }
      await renderBody(d, { loadChart: !!state.selectedTicker });
      document.getElementById("search").value = state.search;
      checkBrowserAlerts(d);
      if (animate) document.getElementById("refresh-time")?.classList.add("pulse");
      loadEarningsTagsAsync();
      if (d.gap_active && !d.reference_pending) loadAccuracyAsync();
    }

    function syncEarningsFromRows(d) {
      if (!d?.rows) return;
      const tags = { ...(d.earnings_tags || {}) };
      for (const r of d.rows) {
        if (r.earnings_tag) {
          tags[r.ticker] = {
            tag: r.earnings_tag,
            tag_class: r.earnings_tag_class,
            note: r.earnings_note,
          };
        }
      }
      d.earnings_tags = tags;
    }

    async function loadAccuracyAsync() {
      if (!state.data?.gap_active || state.data.gap_accuracy || state.accuracyLoading) return;
      state.accuracyLoading = true;
      try {
        const res = await fetch("/api/accuracy");
        if (!res.ok) throw new Error("HTTP " + res.status);
        const acc = await res.json();
        if (!state.data) return;
        state.data.gap_accuracy = acc;
        renderAccuracyPanel(state.data);
      } catch (e) {
        console.warn("적중률 로드 실패:", e);
      } finally {
        state.accuracyLoading = false;
      }
    }

    async function loadEarningsTagsAsync() {
      if (state.earningsLoading) return;
      state.earningsLoading = true;
      if (state.data) renderBanner(state.data);
      try {
        const q = new URLSearchParams();
        if (state.data?.reference_date) q.set("reference_date", state.data.reference_date);
        const res = await fetch("/api/earnings?" + q);
        if (!res.ok) throw new Error("HTTP " + res.status);
        const data = await res.json();
        if (!state.data) return;
        if (data.reference_date && state.data.reference_date && state.data.reference_date !== data.reference_date) return;
        state.data.earnings_tags = data.earnings_tags || {};
        applyEarningsTagsToRows(state.data);
        if (data.macro_events?.length) state.data.macro_events = data.macro_events;
        state.data.earnings_pending = false;
        renderBanner(state.data);
        await renderBody(state.data, { loadChart: !!state.selectedTicker });
      } catch (e) {
        console.warn("실적 태그 로드 실패:", e);
      } finally {
        state.earningsLoading = false;
      }
    }

    function applyEarningsTagsToRows(d) {
      for (const row of d.rows || []) {
        row.earnings_tag = null;
        row.earnings_tag_class = null;
        row.earnings_note = null;
        const tag = (d.earnings_tags || {})[row.ticker];
        if (tag) {
          row.earnings_tag = tag.tag;
          row.earnings_tag_class = tag.tag_class;
          row.earnings_note = tag.note;
        }
      }
    }

    document.getElementById("search").addEventListener("input", (e) => {
      state.search = e.target.value;
      if (state.data) renderBody(state.data, { loadChart: !!state.selectedTicker });
    });

    document.getElementById("search").addEventListener("keydown", (e) => {
      if (e.key === "Escape") {
        state.search = "";
        e.target.value = "";
        if (state.data) renderBody(state.data, { loadChart: !!state.selectedTicker });
      }
    });

    document.getElementById("tbody").addEventListener("click", (e) => {
      handleRowInteraction(e);
    });

    document.getElementById("cards-wrap").addEventListener("click", (e) => {
      handleRowInteraction(e);
      const card = e.target.closest(".stock-card[data-ticker]");
      if (card && !e.target.closest("[data-pin]") && !e.target.closest("[data-cmp]") && !e.target.closest("a") && !e.target.closest("[data-action=close-chart]")) {
        selectTicker(card.dataset.ticker);
      }
    });

    function handleRowInteraction(e) {
      const pinBtn = e.target.closest("[data-pin]");
      if (pinBtn) { togglePin(pinBtn.dataset.pin, e); return; }
      const cmpBtn = e.target.closest("[data-cmp]");
      if (cmpBtn) { toggleCompare(cmpBtn.dataset.cmp, e); return; }
      if (e.target.closest("[data-action=close-chart]")) {
        closeChart();
        return;
      }
      const tr = e.target.closest("tr.row-selectable[data-ticker]");
      if (tr) selectTicker(tr.dataset.ticker);
    }

    document.getElementById("sector-heatmap-wrap").addEventListener("click", onSectorHeatmapClick);

    document.getElementById("btn-panels").addEventListener("click", () => {
      state.panelsOpen = !state.panelsOpen;
      if (state.data) {
        renderExtras(state.data);
        if (state.panelsOpen && state.data.gap_active && !state.data.gap_accuracy) loadAccuracyAsync();
      }
    });

    document.getElementById("btn-help").addEventListener("click", () => {
      state.helpOpen = !state.helpOpen;
      if (state.data) renderHelpPanel(state.data);
    });

    document.getElementById("btn-pinned").addEventListener("click", () => {
      state.viewMode = state.viewMode === "pinned" ? "all" : "pinned";
      if (state.data) { renderExtras(state.data); renderBody(state.data, { loadChart: !!state.selectedTicker }); }
    });

    document.getElementById("btn-kst").addEventListener("click", () => {
      state.timeMode = state.timeMode === "kst" ? "dual" : "kst";
      if (state.data) {
        renderExtras(state.data);
        renderMeta(state.data);
      }
    });

    document.getElementById("btn-alert").addEventListener("click", () => {
      const panel = document.getElementById("alert-panel");
      panel.classList.toggle("hidden");
      syncAlertPanel();
    });

    document.getElementById("btn-backtest").addEventListener("click", () => {
      state.backtestOpen = !state.backtestOpen;
      if (state.backtestOpen && !state.backtestData) loadBacktest(true);
      else renderBacktestPanel();
      document.getElementById("btn-backtest").classList.toggle("active", state.backtestOpen);
    });

    ["alert-enabled", "alert-pinned-only", "alert-up", "alert-down"].forEach(id => {
      document.getElementById(id).addEventListener("change", () => persistAlertFromPanel());
      document.getElementById(id).addEventListener("input", () => {
        if (id === "alert-up" || id === "alert-down") persistAlertFromPanel();
      });
    });

    if ("serviceWorker" in navigator) {
      navigator.serviceWorker.register("/sw.js").catch(() => {});
    }

    syncAlertPanel();
    document.getElementById("btn-alert").classList.toggle("active", getAlertConfig().enabled);

    async function fetchDashboard(phase) {
      const res = await fetch("/api/data?phase=" + phase);
      if (!res.ok) throw new Error("HTTP " + res.status);
      return res.json();
    }

    function scheduleGapPoll(ms = 2500) {
      clearTimeout(gapPollTimer);
      gapPollTimer = setTimeout(loadGapPhase, ms);
    }

    async function loadGapPhase() {
      if (state.gapLoading || !state.data?.reference_pending) return;
      state.gapLoading = true;
      renderBanner(state.data);
      try {
        const full = await fetchDashboard("full");
        if (!state.data) return;
        await renderAll(full, true);
        if (full.reference_pending) scheduleGapPoll();
      } catch (e) {
        console.warn("괴리율 로드 실패:", e);
        scheduleGapPoll(5000);
      } finally {
        state.gapLoading = false;
        if (state.data) renderBanner(state.data);
      }
    }

    async function initialLoad() {
      try {
        const core = await fetchDashboard("core");
        await renderAll(core, false);
        if (core.reference_pending) loadGapPhase();
      } catch (e) {
        document.getElementById("banner").innerHTML = `<div class="error-banner">데이터 갱신 실패: ${esc(e.message)}</div>`;
      }
    }

    async function refresh() {
      try {
        const data = await fetchDashboard("full");
        await renderAll(data, true);
        if (data.reference_pending) scheduleGapPoll();
      } catch (e) {
        document.getElementById("banner").innerHTML = `<div class="error-banner">데이터 갱신 실패: ${esc(e.message)}</div>`;
      }
    }

    renderAll(__INITIAL__, false);
    if (__INITIAL__.loading) initialLoad();
    setInterval(refresh, 60000);
  </script>
</body>
</html>
"""


@app.route("/")
def index():
    secret = gap_preview_secret()
    token = (request.args.get("gap_preview") or "").strip()
    if secret and token and preview_tokens_match(token, secret):
        return redirect("/")
    payload = build_shell_payload()
    html = HTML_TEMPLATE.replace("__INITIAL__", json.dumps(payload, ensure_ascii=False))
    return html


@app.route("/api/data")
def api_data():
    phase = (request.args.get("phase") or "full").strip().lower()
    include_reference = phase != "core"
    payload = build_dashboard_payload(include_reference=include_reference)
    attach_earnings_to_payload(payload)
    return jsonify(payload)


def _parse_optional_float(value: str | None) -> float | None:
    if not value:
        return None
    try:
        return float(value)
    except ValueError:
        return None


@app.route("/api/chart/<ticker>")
def api_chart(ticker: str):
    ticker = ticker.upper().strip()
    if not ticker.isalnum() or len(ticker) > 12:
        return jsonify({"error": f"잘못된 티커: {ticker}"}), 400

    hl_price = _parse_optional_float(request.args.get("hl_price"))
    reference_close = _parse_optional_float(request.args.get("reference_close"))

    _, hl_asset = match_hyperliquid_price(ticker, fetch_hyperliquid_prices())
    if hl_asset is None and ticker not in TICKER_KR_NAMES:
        return jsonify({"error": f"종목을 찾을 수 없습니다: {ticker}"}), 404

    try:
        return jsonify(build_chart_payload(ticker, hl_price, reference_close))
    except Exception as exc:
        logger.exception("차트 데이터 조회 실패")
        return jsonify({"error": str(exc)}), 500


@app.route("/api/history")
def api_history():
    ticker = request.args.get("ticker", "").upper()
    limit = min(int(request.args.get("limit", "100")), 500)
    reference_date = request.args.get("reference_date", "")
    if not HISTORY_PATH.exists():
        return jsonify({"rows": []})
    with HISTORY_PATH.open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    if ticker:
        rows = [r for r in rows if r.get("ticker") == ticker]
    if reference_date:
        rows = [r for r in rows if r.get("reference_date") == reference_date]
    return jsonify({"rows": rows[-limit:]})


@app.route("/api/history/stats/<ticker>")
def api_history_stats(ticker: str):
    ticker = ticker.upper().strip()
    return jsonify(get_ticker_history_stats(ticker))


@app.route("/api/timelapse/<ticker>")
def api_timelapse(ticker: str):
    ticker = ticker.upper().strip()
    reference_date = request.args.get("reference_date") or ""
    if not reference_date and is_gap_display_window():
        _, ref_label = get_reference_closes([ticker]) if ticker else ("", "—")
        reference_date = ref_label
    points = get_gap_timelapse(ticker, reference_date or None)
    return jsonify(
        {
            "ticker": ticker,
            "reference_date": reference_date,
            "points": points,
        }
    )


@app.after_request
def persist_gap_preview_cookie(response):
    secret = gap_preview_secret()
    token = (request.args.get("gap_preview") or "").strip()
    if secret and preview_tokens_match(token, secret):
        response.set_cookie(
            GAP_PREVIEW_COOKIE,
            secret,
            max_age=60 * 60 * 24 * 30,
            httponly=True,
            samesite="Lax",
        )
    return response


@app.route("/api/accuracy")
def api_accuracy():
    return jsonify(get_gap_accuracy_report())


@app.route("/api/backtest")
def api_backtest():
    strategy = request.args.get("strategy", "long_oversold")
    try:
        threshold = float(request.args.get("threshold", "2"))
    except ValueError:
        threshold = 2.0
    exit_mode = request.args.get("exit_mode", "monday_close")
    ticker = request.args.get("ticker", "").upper().strip() or None
    return jsonify(get_gap_backtest_report(strategy, threshold, exit_mode, ticker))


@app.route("/api/earnings")
def api_earnings():
    gap_active, _ = resolve_gap_mode()
    ref = (request.args.get("reference_date") or "").strip() or None
    tickers = [item["ticker"] for item in get_watchlist()]

    if gap_active and not ref and tickers:
        _, ref = get_reference_closes(tickers)

    tags = get_earnings_tags_bulk(tickers, ref if gap_active else None)
    macro = get_macro_events_upcoming(14)
    if gap_active and ref:
        seen = {m["date"] for m in macro}
        for ev in get_macro_events_for_weekend(ref):
            if ev["date"] not in seen:
                macro.append(ev)
        macro.sort(key=lambda x: x["date"])

    return jsonify({
        "reference_date": ref if gap_active else None,
        "earnings_tags": tags,
        "macro_events": macro,
    })


@app.route("/manifest.webmanifest")
def pwa_manifest():
    return jsonify(PWA_MANIFEST)


@app.route("/sw.js")
def service_worker():
    return Response(SERVICE_WORKER_JS, mimetype="application/javascript")


@app.route("/icon.svg")
def icon_svg():
    return Response(ICON_SVG, mimetype="image/svg+xml")


@app.route("/embed")
def embed_page():
    return EMBED_TEMPLATE


@app.route("/api/v1/status")
def api_v1_status():
    if not api_key_valid():
        return jsonify({"error": "Invalid or missing API key"}), 401
    gap_active, gap_preview = resolve_gap_mode()
    payload = build_dashboard_payload()
    return jsonify({
        "status": "ok",
        "gap_active": gap_active,
        "gap_preview": gap_preview,
        "reference_date": payload.get("reference_date"),
        "updated_at_kst": payload.get("updated_at_kst"),
        "updated_at_et": payload.get("updated_at_et"),
        "usdt_krw": payload.get("usdt_krw"),
        "ticker_count": len(payload.get("rows") or []),
    })


@app.route("/api/v1/gaps/top")
def api_v1_gaps_top():
    if not api_key_valid():
        return jsonify({"error": "Invalid or missing API key"}), 401
    limit = min(max(int(request.args.get("limit", "10")), 1), 50)
    payload = build_dashboard_payload()
    rows = [
        r for r in (payload.get("rows") or [])
        if r.get("gap_pct") is not None
    ]
    rows.sort(key=lambda r: abs(r["gap_pct"]), reverse=True)
    return jsonify({
        "gap_active": payload.get("gap_active"),
        "gap_preview": payload.get("gap_preview"),
        "reference_date": payload.get("reference_date"),
        "updated_at_kst": payload.get("updated_at_kst"),
        "rows": [public_row(r) for r in rows[:limit]],
    })


@app.route("/api/v1/ticker/<ticker>")
def api_v1_ticker(ticker: str):
    if not api_key_valid():
        return jsonify({"error": "Invalid or missing API key"}), 401
    ticker = ticker.upper().strip()
    payload = build_dashboard_payload()
    row = next((r for r in (payload.get("rows") or []) if r.get("ticker") == ticker), None)
    if not row:
        return jsonify({"error": f"Not found: {ticker}"}), 404
    return jsonify({
        "gap_active": payload.get("gap_active"),
        "reference_date": payload.get("reference_date"),
        "updated_at_kst": payload.get("updated_at_kst"),
        "row": public_row(row),
    })


@app.route("/preview/exit")
def preview_exit():
    resp = redirect("/")
    resp.delete_cookie(GAP_PREVIEW_COOKIE)
    return resp


@app.route("/health")
def health():
    gap_real = is_gap_display_window()
    gap_active, gap_preview = resolve_gap_mode()
    return jsonify({
        "status": "ok",
        "build": APP_BUILD,
        "earnings_tags_loaded": len(_earnings_snapshot),
        "time_et": to_et().isoformat(),
        "time_kst": datetime.now(KOREA).isoformat(),
        "gap_active": gap_active,
        "gap_real": gap_real,
        "gap_preview": gap_preview,
        "preview_configured": bool(gap_preview_secret()),
    })


def _schedule_earnings_warm(delay_seconds: int = 180) -> None:
    def _run() -> None:
        time.sleep(delay_seconds)
        warm_earnings_cache()

    Thread(target=_run, daemon=True).start()


load_env_file()
load_config()

if __name__ == "__main__":
    load_env_file()
    load_config()
    _schedule_earnings_warm()
    debug = os.getenv("FLASK_DEBUG", "1") == "1"
    preferred = int(os.getenv("PORT", "5001"))
    port = pick_listen_port(preferred)
    logger.info("Market24 %s → http://127.0.0.1:%s (실적 태그 3분 후 백그라운드)", APP_BUILD, port)
    app.run(host="0.0.0.0", port=port, debug=debug, threaded=True)
else:
    if not is_vercel_runtime():
        _schedule_earnings_warm()
