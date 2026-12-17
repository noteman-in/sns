import csv, io, json, re, sqlite3, threading, urllib.parse, urllib.request
from collections import deque
from contextlib import closing
from datetime import datetime
from pathlib import Path

from fastapi import FastAPI, HTTPException, Request
from fastapi.responses import HTMLResponse, JSONResponse, Response
from fastapi.templating import Jinja2Templates
from playwright.sync_api import sync_playwright

from categories import CATEGORIES

app = FastAPI()
templates = Jinja2Templates(directory=str(Path(__file__).parent / "templates"))

DB = "leads.db"
CELL = 0.02
PAGE_RECYCLE_LIMIT = 50
STATE = {
    "running": False,
    "status": "Idle — ready to extract (100% free local mode)",
    "city": "",
    "term": "",
    "term_idx": 0,
    "term_total": 0,
    "cells_left": 0,
    "saved_session": 0,
    "last_place": ""
}
STOP = threading.Event()
worker = None

SOCIAL = (
    "instagram.com", "facebook.com", "justdial.com", "linktr.ee", "wa.me",
    "whatsapp.com", "practo.com", "lybrate.com", "indiamart.com", "sulekha.com"
)


def db(sql, args=()):
    with closing(sqlite3.connect(DB, timeout=30)) as con, con:
        con.row_factory = sqlite3.Row
        return con.execute(sql, args).fetchall()


# Enable WAL mode for safe concurrent reads (/api/leads) and writes (scraper thread)
db("PRAGMA journal_mode=WAL;")
db("PRAGMA synchronous=NORMAL;")

db("""CREATE TABLE IF NOT EXISTS leads(
    id TEXT PRIMARY KEY, city, name, category, searched, phone,
    address, website, site_type, emails, socials, rating, reviews, hours,
    details, plus_code, lat, lng, photos, maps_url, scraped_at,
    calls INTEGER DEFAULT 0, followups INTEGER DEFAULT 0,
    status TEXT DEFAULT 'new', notes TEXT DEFAULT '', last_called TEXT
)""")
db("CREATE TABLE IF NOT EXISTS done(k TEXT PRIMARY KEY, split INTEGER)")

# Indexes to prevent full-table scans as leads.db grows
db("CREATE INDEX IF NOT EXISTS idx_leads_phone ON leads(phone)")
db("CREATE INDEX IF NOT EXISTS idx_leads_city_status ON leads(city, status)")


def city_bounds(city):
    url = "https://nominatim.openstreetmap.org/search?format=json&limit=1&q=" + urllib.parse.quote(city)
    req = urllib.request.Request(url, headers={"User-Agent": "sns-lead-finder/3.1"})
    found = json.load(urllib.request.urlopen(req, timeout=20))
    if not found:
        raise ValueError(f"City not found: {city}")
    s, n, w, e = map(float, found[0]["boundingbox"])
    return min(s, n - CELL), max(n, s + CELL), min(w, e - CELL), max(e, w + CELL)


def fetch_localities(city_name, s, n, w, e):
    pad = 0.03
    qs, qn, qw, qe = s - pad, n + pad, w - pad, e + pad
    overpass_query = f"""
    [out:json][timeout:15];
    (
      node["place"~"suburb|neighbourhood|quarter|locality|town|village"]({qs},{qw},{qn},{qe});
      way["place"~"suburb|neighbourhood|quarter|locality|town|village"]({qs},{qw},{qn},{qe});
    );
    out center 120;
    """
    localities = []
    seen = {city_name.lower()}
    try:
        req = urllib.request.Request(
            "https://overpass-api.de/api/interpreter",
            data=overpass_query.encode("utf-8"),
            headers={"User-Agent": "sns-lead-finder/3.1"}
        )
        data = json.load(urllib.request.urlopen(req, timeout=18))
        for el in data.get("elements", []):
            name = (el.get("tags") or {}).get("name:en") or (el.get("tags") or {}).get("name")
            if not name:
                continue
            clean = name.strip()
            if len(clean) < 3 or clean.lower() in seen:
                continue
            seen.add(clean.lower())
            lat = el.get("lat") or (el.get("center") or {}).get("lat") or (s + n) / 2
            lng = el.get("lon") or (el.get("center") or {}).get("lon") or (w + e) / 2
            localities.append((clean, round(float(lat), 5), round(float(lng), 5)))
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


def block_heavy(route):
    """Skip fonts and video/audio to keep page loads fast without losing text or image URLs."""
    if route.request.resource_type in ("font", "media"):
        route.abort()
    else:
        route.continue_()


def new_fast_page(browser):
    page = browser.new_page(locale="en-IN", viewport={"width": 1366, "height": 900})
    page.route("**/*", block_heavy)
    return page


def first(page, selector, attr=None):
    el = page.locator(selector)
    if not el.count():
        return ""
    value = el.first.get_attribute(attr) if attr else el.first.inner_text()
    return (value or "").strip()


def from_website(url):
    if not url.startswith("http"):
        return "", ""
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        html = urllib.request.urlopen(req, timeout=4).read(600000).decode("utf-8", "ignore")
    except Exception:
        return "", ""
    emails = {
        m for m in re.findall(r"[\w.+-]+@[\w-]+\.[A-Za-z.]{2,}", html)
        if not m.lower().endswith((".png", ".jpg", ".webp", ".gif", ".svg"))
    }
    socials = set(re.findall(r"https?://(?:www\.)?(?:facebook|instagram|linkedin|youtube)\.com/[^\"'\s<>]+", html))
    return ", ".join(sorted(emails)[:5]), "\n".join(sorted(socials)[:6])


def extract_rating_and_reviews(page):
    """Reliably extract both star rating and exact review count across all Google Maps DOM variants."""
    data = page.evaluate("""() => {
        const box = document.querySelector('div.F7nice');
        if (!box) return { rating: '', reviews: '' };
        const rawText = (box.innerText || '').replace(/\\s+/g, ' ').trim();
        const ariaLabels = [...box.querySelectorAll('[aria-label]')]
            .map(el => el.getAttribute('aria-label') || '')
            .join(' | ');
        return { rawText, ariaLabels };
    }""")

    raw_text = data.get("rawText", "")
    aria = data.get("ariaLabels", "")

    rating = ""
    m_rat = re.search(r"\b([1-5]\.\d)\b", raw_text) or re.search(r"\b([1-5](?:\.\d)?)\s*star", aria, re.I)
    if m_rat:
        rating = m_rat.group(1)

    reviews = ""
    m_rev_paren = re.search(r"\(([\d,]+)\)", raw_text)
    m_rev_aria = re.search(r"([\d,]+)\s*review", aria, re.I)
    if m_rev_paren:
        reviews = m_rev_paren.group(1).replace(",", "")
    elif m_rev_aria:
        reviews = m_rev_aria.group(1).replace(",", "")

    return rating, reviews


def extract_customer_reviews(page, max_reviews=5):
    """Click the Reviews tab if present and pull real customer review snippets."""
    try:
        rev_tab = page.locator('button[role="tab"][aria-label*="Reviews"], button[role="tab"]:has-text("Reviews")')
        if not rev_tab.count():
            return []
        rev_tab.first.click(timeout=2500)
        page.wait_for_timeout(1100)

        page.evaluate("""() => {
            document.querySelectorAll('button.w8nwRe, button[aria-label="See more"]').forEach(b => b.click());
        }""")
        page.wait_for_timeout(300)

        snippets = page.evaluate("""(limit) => {
            const cards = [...document.querySelectorAll('div.jftiEf')].slice(0, limit);
            return cards.map(c => {
                const author = (c.querySelector('.d4r55')?.innerText || 'Customer').trim();
                const stars = (c.querySelector('span[aria-label*="star"]')?.getAttribute('aria-label') || '').trim();
                const when = (c.querySelector('.rsqaWe')?.innerText || '').trim();
                const text = (c.querySelector('.wiI7pd')?.innerText || '').replace(/\\s+/g, ' ').trim();
                if (!text && !stars) return '';
                return `${author} (${stars}${when ? ', ' + when : ''}): ${text || '[Rating only]'}`;
            }).filter(Boolean);
        }""", max_reviews)

        overview_tab = page.locator('button[role="tab"][aria-label*="Overview"], button[role="tab"]:has-text("Overview")')
        if overview_tab.count():
            overview_tab.first.click(timeout=1500)
            page.wait_for_timeout(300)

        return snippets
    except Exception:
        return []


def scrape_place(page, url):
    page.goto(url, timeout=30000)
    page.wait_for_selector("h1.DUwDvf", timeout=12000)
    page.wait_for_timeout(800)

    website = first(page, 'a[data-item-id="authority"]', "href")
    host = urllib.parse.urlparse(website).netloc.lower().removeprefix("www.")
    social = any(host == d or host.endswith("." + d) for d in SOCIAL)
    emails, socials = ("", website) if social else from_website(website)

    rating, reviews = extract_rating_and_reviews(page)
    about_lines = [t.replace("\n", " ") for t in page.locator("div.RcCsl, div.PYvSYb").all_inner_texts()]

    review_snippets = extract_customer_reviews(page, max_reviews=5) if reviews and reviews != "0" else []
    details_block = " | ".join(about_lines)
    if review_snippets:
        details_block += "\n\nTop Customer Reviews:\n• " + "\n• ".join(review_snippets)

    row = {
        "name": first(page, "h1.DUwDvf"),
        "category": first(page, 'button[jsaction*="category"]'),
        "phone": first(page, 'button[data-item-id^="phone:tel:"]', "data-item-id").replace("phone:tel:", ""),
        "address": first(page, 'button[data-item-id="address"]', "aria-label").removeprefix("Address: "),
        "website": website,
        "site_type": "social" if social else "website" if website else "none",
        "emails": emails,
        "socials": socials,
        "rating": rating,
        "reviews": reviews,
        "hours": first(page, '[aria-label*="Monday"]', "aria-label") or first(page, 'div[jsaction*="openhours"] span'),
        "details": details_block.strip(),
        "plus_code": first(page, 'button[data-item-id="oloc"]', "aria-label").removeprefix("Plus code: "),
    }

    collect = """() => [...document.querySelectorAll('img, [style*="googleusercontent"]')]
        .map(e => e.src || (e.style.backgroundImage.match(/url\\("?(.*?)"?\\)/) || [])[1])
        .filter(u => u && /googleusercontent\\.com\\/(p|gps)/.test(u))"""
    photos = page.evaluate(collect)
    hero = page.locator('button[jsaction*="heroHeaderImage"]')
    if hero.count():
        try:
            hero.first.click(timeout=2000)
            page.wait_for_timeout(1000)
            photos += page.evaluate(collect)
        except Exception:
            pass
    row["photos"] = "\n".join(dict.fromkeys(re.sub(r"=[wsh]\d+[^/]*$", "=w900-h700", u) for u in photos))
    return row


def dismiss_consent(page):
    """Bypass Google consent popup if triggered in headless Chromium."""
    try:
        if "consent.google.com" in page.url:
            btn = page.locator('button:has-text("Accept all"), button:has-text("Reject all"), form button').first
            if btn.count():
                btn.click(timeout=3000)
                page.wait_for_timeout(1000)
    except Exception:
        pass


def search_cell(page, query_text, lat, lng, zoom):
    page.goto(f"https://www.google.com/maps/search/{urllib.parse.quote(query_text)}/@{lat},{lng},{zoom}z?hl=en", timeout=45000)
    dismiss_consent(page)

    if "/sorry/" in page.url:
        STOP.set()
        raise RuntimeError("Google showed a CAPTCHA. Wait a few hours, then start again to resume.")

    page.wait_for_selector('div[role="feed"], h1.DUwDvf', timeout=20000)
    if "/maps/place/" in page.url:
        return [page.url]

    feed, cards = page.locator('div[role="feed"]'), page.locator("a.hfpxzc")
    last = stale = 0
    while stale < 5 and not STOP.is_set():
        feed.evaluate("e => e.scrollTo(0, e.scrollHeight)")
        page.wait_for_timeout(1400)
        count = cards.count()
        stale = stale + 1 if count == last else 0
        last = count
    return cards.evaluate_all("els => els.map(e => e.href)")


def extract_place_id(url):
    """Extract canonical Google Place ID (0x...:0x... or ChIJ...) to prevent duplicate leads."""
    m = re.search(r"!1s([^!]+)", url)
    if m:
        return urllib.parse.unquote(m.group(1))
    return url.split("?")[0]


def run(city, terms, bbox=None):
    saved = 0
    places_on_page = 0
    clean_city_label = city.split(",")[0].strip().title()
    STATE.update(
        running=True, city=clean_city_label, term="", term_idx=0,
        term_total=len(terms), cells_left=0, saved_session=0,
        status=f"Finding map boundary & neighborhoods for {clean_city_label}..."
    )
    try:
        if bbox and len(bbox) == 4:
            bs, bn, bw, be = map(float, bbox)
            s, n, w, e = min(bs, bn - CELL), max(bn, bs + CELL), min(bw, be - CELL), max(be, bw + CELL)
        else:
            s, n, w, e = city_bounds(city)

        localities = fetch_localities(clean_city_label, s, n, w, e)
        pad_bound = 0.08

        with sync_playwright() as p:
            browser = p.chromium.launch(headless=True)
            try:
                page = new_fast_page(browser)

                for t_no, term in enumerate(terms, 1):
                    if STOP.is_set():
                        break

                    tasks = deque()
                    for lat, lng, size, zoom in grid(s, n, w, e):
                        tasks.append(("grid", f"{term} in {clean_city_label}", lat, lng, size, zoom))
                    for loc_name, llat, llng in localities:
                        tasks.append(("loc", f"{term} in {loc_name}, {clean_city_label}", llat, llng, 0.015, 15))

                    STATE.update(term=term, term_idx=t_no, cells_left=len(tasks))

                    while tasks and not STOP.is_set():
                        kind, query_text, lat, lng, size, zoom = tasks.popleft()
                        key = f"{clean_city_label.lower()}|{query_text.lower()}|{lat}|{lng}|{zoom}"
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
                            urls = search_cell(page, query_text, lat, lng, zoom)
                        except Exception as err:
                            STATE["status"] = str(err).split("\n")[0]
                            continue

                        ok = True
                        for idx_u, url in enumerate(urls, 1):
                            if STOP.is_set():
                                break
                            pid = extract_place_id(url)
                            pos = re.search(r"!3d(-?[\d.]+)!4d(-?[\d.]+)", url)
                            plat, plng = (float(pos[1]), float(pos[2])) if pos else (None, None)
                            if pos and not ((s - pad_bound) <= plat <= (n + pad_bound) and (w - pad_bound) <= plng <= (e + pad_bound)):
                                continue
                            if db("SELECT 1 FROM leads WHERE id=?", (pid,)):
                                continue

                            STATE["status"] = f"[{query_text}] Extracting {idx_u}/{len(urls)} ({len(tasks)} zones left)..."
                            try:
                                row = scrape_place(page, url)
                            except Exception:
                                ok = False
                                continue
                            row.update(
                                id=pid, city=clean_city_label, searched=term, lat=plat, lng=plng,
                                maps_url=url, scraped_at=datetime.now().isoformat(timespec="seconds")
                            )
                            if row["phone"] and db("SELECT 1 FROM leads WHERE phone=? AND status='not_interested'", (row["phone"],)):
                                row["status"] = "not_interested"
                            db(
                                f"INSERT OR IGNORE INTO leads({','.join(row)}) VALUES({','.join('?' * len(row))})",
                                tuple(row.values())
                            )
                            saved += 1
                            places_on_page += 1
                            STATE.update(saved_session=saved, last_place=row["name"])

                            # Recycle tab periodically to free Chromium memory
                            if places_on_page >= PAGE_RECYCLE_LIMIT:
                                try:
                                    page.close()
                                except Exception:
                                    pass
                                page = new_fast_page(browser)
                                places_on_page = 0

                        split = (kind == "grid") and (len(urls) >= 25) and (zoom < 18)
                        if split:
                            tasks.extend(children)
                        if ok and not STOP.is_set():
                            db("INSERT OR REPLACE INTO done VALUES(?,?)", (key, int(split)))
            finally:
                browser.close()

        STATE.update(
            running=False,
            status=f"{'Stopped by user' if STOP.is_set() else 'Finished'} — {saved} new places added for {clean_city_label}."
        )
    except Exception as err:
        STATE.update(running=False, status=f"Error: {err}")


@app.get("/", response_class=HTMLResponse)
def index(request: Request):
    return templates.TemplateResponse("index.html", {
        "request": request,
        "categories": CATEGORIES
    })


@app.get("/api/cities")
def api_cities(q: str = ""):
    q = q.strip()
    if len(q) < 2:
        return JSONResponse({"suggestions": []})
    try:
        url = (
            "https://nominatim.openstreetmap.org/search?format=json&addressdetails=1"
            "&limit=8&q=" + urllib.parse.quote(q)
        )
        req = urllib.request.Request(url, headers={"User-Agent": "sns-lead-finder/3.1"})
        raw = json.load(urllib.request.urlopen(req, timeout=8))
        suggestions = []
        seen = set()
        for item in raw:
            addr = item.get("address", {})
            city_name = (
                addr.get("city")
                or addr.get("town")
                or addr.get("municipality")
                or addr.get("state_district")
                or addr.get("county")
                or item.get("name")
                or q.title()
            )
            state = addr.get("state", "")
            country = addr.get("country", "")
            label = ", ".join(p for p in (city_name, state, country) if p)
            if label.lower() in seen:
                continue
            seen.add(label.lower())
            suggestions.append({
                "city": city_name,
                "label": label,
                "bbox": item.get("boundingbox")
            })
        return JSONResponse({"suggestions": suggestions})
    except Exception:
        return JSONResponse({"suggestions": []})


@app.get("/api/leads")
def api_leads(after_rowid: int = 0):
    rows = db("SELECT rowid, * FROM leads WHERE rowid > ? ORDER BY rowid ASC", (after_rowid,))
    return JSONResponse({
        "state": STATE,
        "new_leads": [dict(r) for r in rows]
    })


@app.post("/api/start")
async def api_start(request: Request):
    global worker
    data = await request.json()
    city = (data.get("city") or "").strip()
    bbox = data.get("bbox")
    raw_custom = data.get("custom") or ""
    custom = [c.strip() for c in raw_custom.split(",") if c.strip()]
    cats = data.get("categories") or []
    terms = list(dict.fromkeys(t for t in cats + custom if t))

    if worker and worker.is_alive():
        raise HTTPException(status_code=400, detail="A search is already running. Click Stop first.")
    if not city or not terms:
        raise HTTPException(status_code=400, detail="Enter a city name and pick at least one category.")

    STOP.clear()
    STATE.update(running=True, status=f"Starting extraction in {city.split(',')[0].strip().title()}...")
    worker = threading.Thread(target=run, args=(city, terms, bbox), daemon=True)
    worker.start()
    return JSONResponse({"ok": True, "state": STATE})


@app.post("/api/stop")
def api_stop():
    STOP.set()
    STATE["status"] = "Stopping right after current place..."
    return JSONResponse({"ok": True, "state": STATE})


@app.post("/api/reset-grid")
def api_reset_grid():
    if worker and worker.is_alive():
        raise HTTPException(status_code=400, detail="Stop the running search before resetting map blocks.")
    db("DELETE FROM done")
    STATE["status"] = "Map grid cache reset — existing leads kept; next run will scan every neighborhood."
    return JSONResponse({"ok": True, "state": STATE})


@app.post("/api/clear")
def api_clear():
    if worker and worker.is_alive():
        raise HTTPException(status_code=400, detail="Stop the running search before clearing data.")
    db("DELETE FROM leads")
    db("DELETE FROM done")
    STATE.update(saved_session=0, cells_left=0, last_place="", status="Cleared all leads and search history.")
    return JSONResponse({"ok": True, "state": STATE})


@app.post("/api/lead")
async def api_update_lead(request: Request):
    data = await request.json()
    lead_id = (data.get("id") or "").strip()
    action = (data.get("action") or "").strip()
    if not lead_id:
        raise HTTPException(status_code=400, detail="Missing lead id")

    if action == "call":
        now_str = datetime.now().strftime("%d %b %Y %H:%M")
        db("UPDATE leads SET calls=calls+1, last_called=? WHERE id=?", (now_str, lead_id))
    elif action == "followup":
        db("UPDATE leads SET followups=followups+1 WHERE id=?", (lead_id,))
    elif action in ("interested", "not_interested", "new"):
        db(
            "UPDATE leads SET status=? WHERE id=? OR (phone!='' AND phone=(SELECT phone FROM leads WHERE id=?))",
            (action, lead_id, lead_id)
        )
    elif action == "notes":
        db("UPDATE leads SET notes=? WHERE id=?", (data.get("notes", ""), lead_id))

    row = db("SELECT rowid, * FROM leads WHERE id=?", (lead_id,))
    return JSONResponse({"ok": True, "lead": dict(row[0]) if row else None})


@app.get("/export")
def export_csv(tab: str = "all", city: str = "", q: str = ""):
    rows = [dict(r) for r in db("SELECT * FROM leads ORDER BY rowid ASC")]
    filtered = []
    q_low = q.strip().lower()
    for r in rows:
        if city and r["city"] != city:
            continue
        if tab == "all" and r["status"] == "not_interested":
            continue
        if tab == "no_website" and (r["site_type"] == "website" or r["status"] == "not_interested"):
            continue
        if tab == "unrated" and ((r["rating"] and r["reviews"] not in ("", "0")) or r["status"] == "not_interested"):
            continue
        if tab == "new" and not (r["status"] == "new" and r["calls"] == 0):
            continue
        if tab == "called" and not (r["calls"] > 0 and r["status"] == "new"):
            continue
        if tab == "interested" and r["status"] != "interested":
            continue
        if tab == "not_interested" and r["status"] != "not_interested":
            continue
        if q_low and not any(q_low in str(r.get(k) or "").lower() for k in ("name", "phone", "address", "city", "category", "searched")):
            continue
        filtered.append(r)

    out = io.StringIO()
    writer = csv.writer(out)
    headers = [c["name"] for c in db("PRAGMA table_info(leads)")]
    writer.writerow(headers)
    for r in filtered:
        writer.writerow(["'" + v if isinstance(v, str) and v.startswith(("=", "@")) else v for v in r.values()])
    prefix = f"{city.lower()}_" if city else ""
    return Response(
        "\ufeff" + out.getvalue(),
        media_type="text/csv",
        headers={"Content-Disposition": f"attachment; filename={prefix}{tab}_leads.csv"}
    )