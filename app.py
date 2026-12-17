import asyncio, csv, io, json, os, re, sqlite3, sys, threading, urllib.parse, urllib.request
from collections import deque
from contextlib import closing
from datetime import datetime
from pathlib import Path

from fastapi import FastAPI, HTTPException, Request
from fastapi.responses import HTMLResponse, JSONResponse, Response
from fastapi.templating import Jinja2Templates
from playwright.async_api import async_playwright

from categories import CATEGORIES

app = FastAPI()
templates = Jinja2Templates(directory=str(Path(__file__).parent / "templates"))

DB = "leads.db"
CELL = 0.02
WORKERS = int(os.getenv("WORKERS", "3"))                # place pages opened in parallel
HEADLESS = os.getenv("HEADLESS", "1") != "0"            # HEADLESS=0 shows the browser window
FETCH_REVIEWS = os.getenv("FETCH_REVIEWS", "1") != "0"  # 0 = faster, no review texts
RECYCLE_AFTER = 80                                      # restart tabs to release memory
DRY_LIMIT = int(os.getenv("DRY_LIMIT", "25"))           # searches in a row with nothing new before moving on (0 = never)
STATE = {
    "running": False,
    "status": "Idle — ready to extract (100% free local mode)",
    "city": "", "term": "", "term_idx": 0, "term_total": 0,
    "cells_left": 0, "saved_session": 0, "last_place": ""
}
UPDATED = []  # ids of existing leads changed by the repair pass
STOP = threading.Event()
BLOCKED = threading.Event()
worker = None

SOCIAL = (
    "instagram.com", "facebook.com", "justdial.com", "linktr.ee", "wa.me",
    "whatsapp.com", "practo.com", "lybrate.com", "indiamart.com", "sulekha.com"
)


def db(sql, args=()):
    with closing(sqlite3.connect(DB, timeout=30)) as con, con:
        con.row_factory = sqlite3.Row
        return con.execute(sql, args).fetchall()


db("PRAGMA journal_mode=WAL;")
db("""CREATE TABLE IF NOT EXISTS leads(
    id TEXT PRIMARY KEY, city, name, category, searched, phone,
    address, website, site_type, emails, socials, rating, reviews, hours,
    details, plus_code, lat, lng, photos, maps_url, scraped_at,
    calls INTEGER DEFAULT 0, followups INTEGER DEFAULT 0,
    status TEXT DEFAULT 'new', notes TEXT DEFAULT '', last_called TEXT
)""")
db("CREATE TABLE IF NOT EXISTS done(k TEXT PRIMARY KEY, split INTEGER)")
db("CREATE INDEX IF NOT EXISTS idx_leads_phone ON leads(phone)")
db("CREATE INDEX IF NOT EXISTS idx_leads_city_status ON leads(city, status)")


# ---------------- Geography ----------------

def city_bounds(city):
    url = "https://nominatim.openstreetmap.org/search?format=json&limit=1&q=" + urllib.parse.quote(city)
    req = urllib.request.Request(url, headers={"User-Agent": "sns-lead-finder/4.0"})
    found = json.load(urllib.request.urlopen(req, timeout=20))
    if not found:
        raise ValueError(f"City not found: {city}")
    s, n, w, e = map(float, found[0]["boundingbox"])
    return min(s, n - CELL), max(n, s + CELL), min(w, e - CELL), max(e, w + CELL)


def fetch_localities(city_name, s, n, w, e):
    pad = 0.03
    box = f"{s - pad},{w - pad},{n + pad},{e + pad}"
    kinds = '"place"~"suburb|neighbourhood|quarter|locality|town|village"'
    query = f"[out:json][timeout:15];(node[{kinds}]({box});way[{kinds}]({box}););out center 120;"
    localities, seen = [], {city_name.lower()}
    try:
        req = urllib.request.Request(
            "https://overpass-api.de/api/interpreter",
            data=query.encode("utf-8"),
            headers={"User-Agent": "sns-lead-finder/4.0"}
        )
        data = json.load(urllib.request.urlopen(req, timeout=18))
        for el in data.get("elements", []):
            tags = el.get("tags") or {}
            name = (tags.get("name:en") or tags.get("name") or "").strip()
            if len(name) < 3 or name.lower() in seen:
                continue
            seen.add(name.lower())
            lat = el.get("lat") or (el.get("center") or {}).get("lat") or (s + n) / 2
            lng = el.get("lon") or (el.get("center") or {}).get("lon") or (w + e) / 2
            localities.append((name, round(float(lat), 5), round(float(lng), 5)))
    except Exception:
        pass
    return localities


def grid(s, n, w, e):
    cells, lat = [], s + CELL / 2
    while lat - CELL / 2 < n:
        lng = w + CELL / 2
        while lng - CELL / 2 < e:
            cells.append((round(lat, 5), round(lng, 5), CELL, 15))
            lng += CELL
        lat += CELL
    return cells


# ---------------- Parsing ----------------

def parse_count(*texts):
    """Exact review count only. Never guesses from '1.2K' style numbers."""
    for t in texts:
        t = (t or "").replace("\xa0", " ")
        m = (re.search(r"\(\s*(\d[\d,]*)\s*\)", t)
             or re.search(r"(?<![\d.,])(\d[\d,]*)\s*(?:Google\s+)?reviews?\b", t, re.I))
        if m:
            return m[1].replace(",", "")
        if re.search(r"\bno reviews\b", t, re.I):
            return "0"
    return ""


def parse_rating(text, arias):
    m = re.search(r"(?<![\d.,])([1-5]\.\d)(?![\d.,])", text or "")
    for a in arias:
        m = m or re.search(r"([1-5](?:\.\d)?)\s*star", a, re.I)
    return m[1] if m else ""


def from_website(url):
    if not url.startswith("http"):
        return "", ""
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=4) as res:
            html = res.read(600000).decode("utf-8", "ignore")
    except Exception:
        return "", ""
    emails = {
        m for m in re.findall(r"[\w.+-]+@[\w-]+\.[A-Za-z.]{2,}", html)
        if not m.lower().endswith((".png", ".jpg", ".webp", ".gif", ".svg"))
    }
    socials = set(re.findall(r"https?://(?:www\.)?(?:facebook|instagram|linkedin|youtube)\.com/[^\"'\s<>]+", html))
    return ", ".join(sorted(emails)[:5]), "\n".join(sorted(socials)[:6])


def extract_place_id(url):
    m = re.search(r"!1s([^!]+)", url)
    return urllib.parse.unquote(m[1]) if m else url.split("?")[0]


# ---------------- Browser ----------------

class Blocked(Exception):
    pass


# True once the header shows the review count (it loads after the rating)
JS_COUNT_READY = r"""() => {
    const box = document.querySelector('div.F7nice');
    if (!box) return false;
    return /\([\d,]+\)/.test(box.innerText) ||
        [...box.querySelectorAll('[aria-label]')].some(e => /review/i.test(e.getAttribute('aria-label')));
}"""

# All place fields in one round trip
JS_DETAILS = r"""() => {
    const q = s => document.querySelector(s);
    const attr = (s, a) => q(s)?.getAttribute(a) || '';
    const text = s => (q(s)?.innerText || '').trim();
    const box = q('div.F7nice');
    return {
        name: text('h1.DUwDvf'),
        category: text('button[jsaction*="category"]'),
        phone: attr('button[data-item-id^="phone:tel:"]', 'data-item-id').replace('phone:tel:', ''),
        address: attr('button[data-item-id="address"]', 'aria-label').replace(/^Address:\s*/, '').trim(),
        website: q('a[data-item-id="authority"]')?.href || '',
        hours: attr('[aria-label*="Monday"]', 'aria-label') || text('div[jsaction*="openhours"] span'),
        plus_code: attr('button[data-item-id="oloc"]', 'aria-label').replace(/^Plus code:\s*/, '').trim(),
        about: [...document.querySelectorAll('div.RcCsl, div.PYvSYb')]
            .map(e => e.innerText.replace(/\n/g, ' ').trim()).filter(Boolean),
        boxText: (box?.innerText || '').replace(/\s+/g, ' '),
        boxAria: box ? [...box.querySelectorAll('[aria-label]')].map(e => e.getAttribute('aria-label') || '') : [],
        photos: [...document.querySelectorAll('img, [style*="googleusercontent"]')]
            .map(e => e.src || (e.style.backgroundImage.match(/url\("?(.*?)"?\)/) || [])[1])
            .filter(u => u && /googleusercontent\.com\/(p|gps)/.test(u))
    };
}"""

JS_REVIEWS = r"""() => {
    document.querySelectorAll('button.w8nwRe, button[aria-label="See more"]').forEach(b => b.click());
    return [...document.querySelectorAll('div.jftiEf')].slice(0, 5).map(c => {
        const author = (c.querySelector('.d4r55, .WNxzHc')?.innerText || 'Customer').trim();
        const stars = (c.querySelector('span[aria-label*="star"]')?.getAttribute('aria-label') || '').trim();
        const when = (c.querySelector('.rsqaWe, .xRkPPb')?.innerText || '').trim();
        const text = (c.querySelector('.wiI7pd, .MyEned span')?.innerText || '').replace(/\s+/g, ' ').trim();
        if (!text && !stars) return '';
        return `${author} (${stars}${when ? ', ' + when : ''}): ${text || '[Rating only]'}`;
    }).filter(Boolean);
}"""


async def check_page(page):
    """Handle the consent popup and stop cleanly on a CAPTCHA."""
    if "consent.google.com" in page.url:
        try:
            await page.locator('button:has-text("Accept all"), button:has-text("Reject all")').first.click(timeout=3000)
            await page.wait_for_load_state("domcontentloaded")
        except Exception:
            pass
    if "/sorry/" in page.url:
        BLOCKED.set()
        STOP.set()
        raise Blocked()


async def scrape_place(page, url, want_reviews=FETCH_REVIEWS):
    await page.goto(url, wait_until="domcontentloaded", timeout=30000)
    await check_page(page)
    await page.wait_for_selector("h1.DUwDvf", timeout=12000)
    try:
        await page.wait_for_function(JS_COUNT_READY, timeout=3500)
    except Exception:
        pass  # unrated place, or count only visible in the Reviews tab

    d = await page.evaluate(JS_DETAILS)
    rating = parse_rating(d["boxText"], d["boxAria"])
    count = parse_count(d["boxText"], *d["boxAria"])

    snippets = []
    if rating and (want_reviews or not count):
        try:
            tab = page.locator('button[role="tab"][aria-label*="Reviews"], button[role="tab"]:has-text("Reviews")')
            if await tab.count():
                await tab.first.click(timeout=3000)
                await page.wait_for_selector("div.jftiEf, div.jANrlb", timeout=4000)
                if not count:  # fallback: the total printed in the Reviews tab summary
                    summary = page.locator("div.jANrlb")
                    if await summary.count():
                        count = parse_count(await summary.first.inner_text())
                if want_reviews:
                    snippets = await page.evaluate(JS_REVIEWS)
        except Exception:
            pass

    details = " | ".join(d["about"])
    if snippets:
        details += "\n\nTop Customer Reviews:\n• " + "\n• ".join(snippets)

    row = {k: d[k] for k in ("name", "category", "phone", "address", "website", "hours", "plus_code")}
    row.update(
        rating=rating, reviews=count, details=details.strip(),
        photos="\n".join(dict.fromkeys(re.sub(r"=[wsh]\d+[^/]*$", "=w900-h700", u) for u in d["photos"]))
    )
    return row


async def search_cell(page, query_text, lat, lng, zoom):
    url = f"https://www.google.com/maps/search/{urllib.parse.quote(query_text)}/@{lat},{lng},{zoom}z?hl=en"
    await page.goto(url, wait_until="domcontentloaded", timeout=45000)
    await check_page(page)
    await page.wait_for_selector('div[role="feed"], h1.DUwDvf', timeout=20000)
    if "/maps/place/" in page.url:
        return [page.url]

    feed, cards = page.locator('div[role="feed"]'), page.locator("a.hfpxzc")
    end = page.get_by_text(re.compile("reached the end of the list"))
    last = stale = 0
    while stale < 5 and not STOP.is_set():
        await feed.evaluate("e => e.scrollTo(0, e.scrollHeight)")
        await page.wait_for_timeout(800)
        count = await cards.count()
        if await end.count():
            break
        stale = stale + 1 if count == last else 0
        last = count
    return await cards.evaluate_all("els => els.map(e => e.href)")


async def open_tabs(browser, ua, cookies=None):
    ctx = await browser.new_context(
        locale="en-IN", viewport={"width": 1366, "height": 900},
        user_agent=ua, storage_state=cookies
    )
    search = await ctx.new_page()
    pool = asyncio.Queue()
    for _ in range(WORKERS):
        pool.put_nowait(await ctx.new_page())
    return ctx, search, pool


async def with_tab(pool, url, want_reviews=FETCH_REVIEWS):
    """Scrape one place on a free tab. Returns None on failure."""
    page = await pool.get()
    try:
        if STOP.is_set():
            return None
        return await scrape_place(page, url, want_reviews)
    except Exception as err:
        if not isinstance(err, Blocked):
            print(f"[place] {str(err).splitlines()[0] if str(err) else type(err).__name__}")
            # replace a tab that may be stuck or crashed
            try:
                ctx = page.context
                await page.close()
                page = await ctx.new_page()
            except Exception:
                pass
        return None
    finally:
        pool.put_nowait(page)


async def repair_counts(pool, city):
    """Re-read places saved earlier with a rating but no review count."""
    rows = db("SELECT id, maps_url FROM leads WHERE city=? AND rating!='' AND IFNULL(reviews,'')=''", (city,))
    done = 0

    async def fix(r):
        nonlocal done
        row = await with_tab(pool, r["maps_url"], want_reviews=False)
        done += 1
        STATE["status"] = f"Repairing missing review counts {done}/{len(rows)}..."
        if row and row["reviews"]:
            db("UPDATE leads SET reviews=?, rating=? WHERE id=?", (row["reviews"], row["rating"], r["id"]))
            UPDATED.append(r["id"])

    for i in range(0, len(rows), WORKERS * 5):
        if STOP.is_set():
            break
        await asyncio.gather(*(fix(r) for r in rows[i:i + WORKERS * 5]))


async def save_place(pool, url, pid, plat, plng, city, term):
    row = await with_tab(pool, url)
    if not row or not row["name"]:
        return False
    host = urllib.parse.urlparse(row["website"]).netloc.lower().removeprefix("www.")
    social = any(host == d or host.endswith("." + d) for d in SOCIAL)
    emails, socials = "", row["website"] if social else ""
    if row["website"] and not social:  # tab is already free for the next place
        try:
            emails, socials = await asyncio.wait_for(asyncio.to_thread(from_website, row["website"]), 6)
        except Exception:
            pass
    row.update(
        id=pid, city=city, searched=term, lat=plat, lng=plng, maps_url=url,
        emails=emails, socials=socials,
        site_type="social" if social else "website" if row["website"] else "none",
        scraped_at=datetime.now().isoformat(timespec="seconds")
    )
    if row["phone"] and db("SELECT 1 FROM leads WHERE phone=? AND status='not_interested'", (row["phone"],)):
        row["status"] = "not_interested"
    db(f"INSERT OR IGNORE INTO leads({','.join(row)}) VALUES({','.join('?' * len(row))})", tuple(row.values()))
    STATE.update(saved_session=STATE["saved_session"] + 1, last_place=row["name"])
    return True


async def scrape(city, terms, bbox, label):
    if bbox and len(bbox) == 4:
        bs, bn, bw, be = map(float, bbox)
        s, n, w, e = min(bs, bn - CELL), max(bn, bs + CELL), min(bw, be - CELL), max(be, bw + CELL)
    else:
        s, n, w, e = await asyncio.to_thread(city_bounds, city)
    localities = await asyncio.to_thread(fetch_localities, label, s, n, w, e)
    pad = 0.08

    async with async_playwright() as p:
        # Images are switched off in Chromium itself, so the browser cache keeps working
        browser = await p.chromium.launch(
            headless=HEADLESS, channel="chromium", args=["--blink-settings=imagesEnabled=false"]
        )
        try:
            # A "HeadlessChrome" user agent gets Google's limited view, without review counts
            probe = await browser.new_page()
            ua = (await probe.evaluate("navigator.userAgent")).replace("HeadlessChrome", "Chrome")
            await probe.close()
            ctx, search, pool = await open_tabs(browser, ua)
            used = 0

            await repair_counts(pool, label)
            fails = {}  # place id -> failed attempts in this run
            mid_lat, mid_lng = (s + n) / 2, (w + e) / 2

            for t_no, term in enumerate(terms, 1):
                if STOP.is_set():
                    break
                tasks = deque(("grid", f"{term} in {label}", *c) for c in grid(s, n, w, e))
                tasks.extend(("loc", f"{term} in {name}, {label}", a, b, 0.015, 15) for name, a, b in localities)
                # city centre first, outskirts last
                tasks = deque(sorted(tasks, key=lambda t: (t[2] - mid_lat) ** 2 + (t[3] - mid_lng) ** 2))
                STATE.update(term=term, term_idx=t_no, cells_left=len(tasks))
                dry = 0

                while tasks and not STOP.is_set():
                    kind, query_text, lat, lng, size, zoom = tasks.popleft()
                    key = f"{label.lower()}|{query_text.lower()}|{lat}|{lng}|{zoom}"
                    q = size / 4
                    children = [
                        ("grid", query_text, round(lat + a, 5), round(lng + b, 5), size / 2, zoom + 1)
                        for a in (-q, q) for b in (-q, q)
                    ]
                    old = db("SELECT split FROM done WHERE k=?", (key,))
                    if old:
                        if kind == "grid" and old[0]["split"]:
                            tasks.extend(children)
                        STATE["cells_left"] = len(tasks)
                        continue

                    STATE.update(
                        cells_left=len(tasks),
                        status=f"Searching '{query_text}' ({t_no}/{len(terms)}) — {len(tasks)} zones left"
                    )
                    try:
                        urls = await search_cell(search, query_text, lat, lng, zoom)
                    except Blocked:
                        break
                    except Exception as err:
                        STATE["status"] = str(err).split("\n")[0]
                        continue

                    fresh = {}
                    for url in urls:
                        pid = extract_place_id(url)
                        pos = re.search(r"!3d(-?[\d.]+)!4d(-?[\d.]+)", url)
                        plat, plng = (float(pos[1]), float(pos[2])) if pos else (None, None)
                        if pos and not (s - pad <= plat <= n + pad and w - pad <= plng <= e + pad):
                            continue
                        if fails.get(pid, 0) < 2 and not db("SELECT 1 FROM leads WHERE id=?", (pid,)):
                            fresh[pid] = (url, pid, plat, plng)

                    if fresh:
                        STATE["status"] = f"[{query_text}] Extracting {len(fresh)} new places ({len(tasks)} zones left)..."
                    results = await asyncio.gather(*(save_place(pool, *f, label, term) for f in fresh.values()))

                    for pid, ok in zip(fresh, results):
                        if not ok:
                            fails[pid] = fails.get(pid, 0) + 1

                    # go deeper only where a full result list is still producing new places
                    split = kind == "grid" and len(urls) >= 60 and len(fresh) >= 10 and zoom < 17
                    if split:
                        tasks.extend(children)
                    if all(results) and not STOP.is_set():
                        db("INSERT OR REPLACE INTO done VALUES(?,?)", (key, int(split)))

                    dry = 0 if fresh else dry + 1
                    if DRY_LIMIT and dry >= DRY_LIMIT:
                        break  # this category is exhausted here

                    used += len(fresh) + 1
                    if used >= RECYCLE_AFTER:
                        cookies = await ctx.storage_state()
                        await ctx.close()
                        ctx, search, pool = await open_tabs(browser, ua, cookies)
                        used = 0
        finally:
            await browser.close()


def run(city, terms, bbox=None):
    label = city.split(",")[0].strip().title()
    STATE.update(
        running=True, city=label, term="", term_idx=0, term_total=len(terms),
        cells_left=0, saved_session=0, status=f"Finding map boundary & neighborhoods for {label}..."
    )
    # Playwright needs a Proactor loop on Windows
    loop = asyncio.ProactorEventLoop() if sys.platform == "win32" else asyncio.new_event_loop()
    try:
        loop.run_until_complete(scrape(city, terms, bbox, label))
        saved = STATE["saved_session"]
        if BLOCKED.is_set():
            STATE["status"] = f"Google showed a CAPTCHA ({saved} saved). Wait a few hours, then start again to resume."
        else:
            missing = db(
                "SELECT COUNT(*) AS c FROM leads WHERE city=? AND rating!='' AND IFNULL(reviews,'')=''", (label,)
            )[0]["c"]
            note = f" {missing} still lack a review count (try HEADLESS=0)." if missing else ""
            STATE["status"] = f"{'Stopped by user' if STOP.is_set() else 'Finished'} — {saved} new places for {label}.{note}"
    except Exception as err:
        STATE["status"] = f"Error: {err}"
    finally:
        STATE["running"] = False
        loop.close()


# ---------------- API ----------------

@app.get("/", response_class=HTMLResponse)
def index(request: Request):
    return templates.TemplateResponse(request, "index.html", {"categories": CATEGORIES})


@app.get("/api/cities")
def api_cities(q: str = ""):
    q = q.strip()
    if len(q) < 2:
        return JSONResponse({"suggestions": []})
    try:
        url = ("https://nominatim.openstreetmap.org/search?format=json&addressdetails=1"
               "&limit=8&q=" + urllib.parse.quote(q))
        req = urllib.request.Request(url, headers={"User-Agent": "sns-lead-finder/4.0"})
        raw = json.load(urllib.request.urlopen(req, timeout=8))
        suggestions, seen = [], set()
        for item in raw:
            addr = item.get("address", {})
            name = (addr.get("city") or addr.get("town") or addr.get("municipality")
                    or addr.get("state_district") or addr.get("county") or item.get("name") or q.title())
            label = ", ".join(p for p in (name, addr.get("state", ""), addr.get("country", "")) if p)
            if label.lower() in seen:
                continue
            seen.add(label.lower())
            suggestions.append({"city": name, "label": label, "bbox": item.get("boundingbox")})
        return JSONResponse({"suggestions": suggestions})
    except Exception:
        return JSONResponse({"suggestions": []})


@app.get("/api/leads")
def api_leads(after_rowid: int = 0, after_update: int = 0):
    rows = db("SELECT rowid, * FROM leads WHERE rowid > ? ORDER BY rowid ASC", (after_rowid,))
    seq = len(UPDATED)
    updated = []
    for lead_id in UPDATED[after_update:seq]:
        updated += [dict(r) for r in db("SELECT id, rating, reviews FROM leads WHERE id=?", (lead_id,))]
    return JSONResponse({
        "state": STATE, "new_leads": [dict(r) for r in rows],
        "updated": updated, "update_seq": seq
    })


@app.post("/api/start")
async def api_start(request: Request):
    global worker
    data = await request.json()
    city = (data.get("city") or "").strip()
    custom = [c.strip() for c in (data.get("custom") or "").split(",") if c.strip()]
    terms = list(dict.fromkeys(t for t in (data.get("categories") or []) + custom if t))

    if worker and worker.is_alive():
        raise HTTPException(400, "A search is already running. Click Stop first.")
    if not city or not terms:
        raise HTTPException(400, "Enter a city name and pick at least one category.")

    STOP.clear()
    BLOCKED.clear()
    STATE.update(running=True, status=f"Starting extraction in {city.split(',')[0].strip().title()}...")
    worker = threading.Thread(target=run, args=(city, terms, data.get("bbox")), daemon=True)
    worker.start()
    return JSONResponse({"ok": True, "state": STATE})


@app.post("/api/stop")
def api_stop():
    STOP.set()
    STATE["status"] = "Stopping right after current places..."
    return JSONResponse({"ok": True, "state": STATE})


def require_idle(what):
    if worker and worker.is_alive():
        raise HTTPException(400, f"Stop the running search before {what}.")


@app.post("/api/reset-grid")
def api_reset_grid():
    require_idle("resetting map blocks")
    db("DELETE FROM done")
    STATE["status"] = "Map grid cache reset — existing leads kept; next run will scan every neighborhood."
    return JSONResponse({"ok": True, "state": STATE})


@app.post("/api/clear")
def api_clear_front_page():
    require_idle("clearing data")
    db("""DELETE FROM leads WHERE status='new' AND calls=0 AND followups=0
          AND (notes IS NULL OR TRIM(notes)='')""")
    db("DELETE FROM done")
    kept = db("SELECT COUNT(*) AS c FROM leads")[0]["c"]
    STATE.update(
        saved_session=0, cells_left=0, last_place="",
        status=f"Cleared unactioned leads — {kept} saved CRM record(s) preserved."
    )
    return JSONResponse({"ok": True, "state": STATE})


@app.post("/api/clear-all")
def api_clear_all():
    require_idle("deleting all data")
    db("DELETE FROM leads")
    db("DELETE FROM done")
    STATE.update(saved_session=0, cells_left=0, last_place="", status="Deleted all leads and search history.")
    return JSONResponse({"ok": True, "state": STATE})


@app.post("/api/lead/delete")
async def api_delete_lead(request: Request):
    lead_id = ((await request.json()).get("id") or "").strip()
    if not lead_id:
        raise HTTPException(400, "Missing lead id")
    db("DELETE FROM leads WHERE id=?", (lead_id,))
    return JSONResponse({"ok": True, "id": lead_id})


@app.post("/api/lead")
async def api_update_lead(request: Request):
    data = await request.json()
    lead_id = (data.get("id") or "").strip()
    action = (data.get("action") or "").strip()
    if not lead_id:
        raise HTTPException(400, "Missing lead id")

    if action == "call":
        now = datetime.now().strftime("%d %b %Y %H:%M")
        db("UPDATE leads SET calls=calls+1, last_called=? WHERE id=?", (now, lead_id))
    elif action == "followup":
        db("UPDATE leads SET followups=followups+1 WHERE id=?", (lead_id,))
    elif action in ("interested", "not_interested", "new"):
        db("UPDATE leads SET status=? WHERE id=? OR (phone!='' AND phone=(SELECT phone FROM leads WHERE id=?))",
           (action, lead_id, lead_id))
    elif action == "notes":
        db("UPDATE leads SET notes=? WHERE id=?", (data.get("notes", ""), lead_id))

    row = db("SELECT rowid, * FROM leads WHERE id=?", (lead_id,))
    return JSONResponse({"ok": True, "lead": dict(row[0]) if row else None})


@app.get("/export")
def export_csv(tab: str = "all", city: str = "", q: str = ""):
    q_low = q.strip().lower()
    keep = {
        "all": lambda r: r["status"] != "not_interested",
        "no_website": lambda r: r["site_type"] != "website" and r["status"] != "not_interested",
        "unrated": lambda r: (not r["rating"] or r["reviews"] == "0") and r["status"] != "not_interested",
        "new": lambda r: r["status"] == "new" and r["calls"] == 0,
        "called": lambda r: r["calls"] > 0 and r["status"] == "new",
        "interested": lambda r: r["status"] == "interested",
        "not_interested": lambda r: r["status"] == "not_interested",
    }.get(tab, lambda r: True)

    out = io.StringIO()
    writer = csv.writer(out)
    writer.writerow([c["name"] for c in db("PRAGMA table_info(leads)")])
    for r in db("SELECT * FROM leads ORDER BY rowid ASC"):
        if (city and r["city"] != city) or not keep(r):
            continue
        fields = ("name", "phone", "address", "city", "category", "searched")
        if q_low and not any(q_low in str(r[k] or "").lower() for k in fields):
            continue
        writer.writerow(["'" + v if isinstance(v, str) and v.startswith(("=", "@")) else v for v in tuple(r)])
    prefix = f"{city.lower()}_" if city else ""
    return Response(
        "\ufeff" + out.getvalue(), media_type="text/csv",
        headers={"Content-Disposition": f"attachment; filename={prefix}{tab}_leads.csv"}
    )
