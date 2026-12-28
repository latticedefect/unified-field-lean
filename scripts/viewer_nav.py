#!/usr/bin/env python3
"""scripts/viewer_nav.py — give every page of dag/viewer the same Pages menu: every page, less itself.

Each page generator writes its own Pages menu, and the lists had drifted (most left out the notebook, the overview, the torus,
the shtuka pages and the day pages). PAGES below is the one list. This script rewrites the menu inside
`<details><summary>Pages ▾</summary><nav …>…</nav></details>` of every page, keeping the nav's attributes, and changes nothing else but
two blocks of its own, `#vnav-css` before `</head>` and `#vnav-js` before `</body>`: how the menu looks and where it opens. Run it
after any generator: `/usr/bin/python3 scripts/viewer_nav.py`.

2026-12-27 (Tom: "can you make sure the nav is all good"): with 32 entries the menu was 913 px tall under a header that does not scroll, so on
a laptop the last eight could not be reached, and on a phone the last ten. It now stays inside the window: three columns, or one column that
scrolls on a narrow screen. On a narrow screen a wide table also scrolls in its own box, so the page does not slide sideways. The five pages written by hand had no menu; PLACE says where it goes on each. No library."""
import glob, html, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VIEW = os.path.join(ROOT, 'dag', 'viewer')

PAGES = [('overview.html', 'Overview'), ('film.html', 'The film'), ('notebook.html', 'Notebook'), ('state.html', 'The state map (dag/STATE.md)'), ('shtuka.html', 'The shtuka over ℚ'), ('yangmills.html', 'The Yang–Mills gap'), ('hodge.html', 'Hodge classes'), ('bsd.html', 'Birch and Swinnerton-Dyer'), ('strings.html', 'Strings and M-theory'), ('amplituhedron.html', 'The amplituhedron'), ('collatz.html', 'The Collatz map'), ('density.html', 'Density functionals'), ('penrose.html', 'Penrose'), ('hysteresis.html', 'Hysteresis and condensation'), ('hartnoll.html', 'Hartnoll and Yang'), ('turok.html', 'Boyle and Turok'), ('gallery.html', 'Gallery: the pictures the proofs make'), ('dec28.html', 'New in Lean: 27 and 28 December'), ('dec25.html', 'New in Lean: 25 December'), ('roots.html', 'Root I and Root II, in 3D'),
         ('index.html#/live', 'Statement graph'), ('math.html', 'RH as mathematics'), ('routes.html', 'Routes'),
         ('zeros.html', 'Zeros'), ('cusp.html', 'Photon and cusp'), ('holes.html', 'Holes'), ('torus.html', 'Holes, tori and ζ'),
         ('physics.html', 'The physics'), ('kerr.html', 'Kerr'), ('flow.html', 'Flow'), 
         ('brandt.html', 'Brandt joins'), ('tower.html', 'Tower'), ('levels.html', 'Levels'),
         ('step.html', 'Step'), ('loops.html', 'Loops'), ('orbits.html', 'Orbits'), ('unfold.html', 'Unfold'),
         ('codes.html', 'Codes'), ('geometry.html', 'Geometry'), 
         ('frey3d.html', 'Frey curve over Spec ℤ'), ('results.html', 'New results'),
         ('new.html', 'New in Lean: 20 and 21 November'), ('dec13.html', 'New in Lean: 13 December')]

# the pages with no header of the common kind: the menu's place on the window, or None for the end of the page's own header
PLACE = {'frey3d.html': 'top:12px;right:14px', 'sketch_integers.html': 'top:19px;left:229px', 'sketch_projection.html': 'top:19px;left:229px',
         'sketch_shtuka3d.html': 'top:19px;left:197px', 'sketch_shtuka.html': None}
# pages kept in the repository as they were, not in the menu and not published (.github/workflows/viewer.yml). Tom 2026-12-28, of the shtuka and
# Leech pages: "seems misplaced and a bad page a crank share vs. a notesbook"
SKETCH = 'sketch_'

MENU = re.compile(r'(<details)(?: class="vpages")?(><summary>Pages ▾</summary>\s*<nav\b[^>]*>)(.*?)(</nav>\s*</details>)', re.S)
OWN = re.compile(r'<(style|script) id="vnav-(?:css|js)">.*?</\1>\n', re.S)

CSS = '''<style id="vnav-css">
.vnav{position:fixed;z-index:80}
details.vpages{position:relative;flex:none;margin:0}
details.vpages>summary{list-style:none;cursor:pointer;font:13px/1.5 var(--sans,system-ui,sans-serif);padding:3px 10px;border:1px solid var(--line,var(--rule,#8886));border-radius:6px;white-space:nowrap;color:var(--ink)}
.vnav details.vpages>summary{background:var(--bg)}
details.vpages>summary::-webkit-details-marker{display:none}
details.vpages>nav{position:absolute;right:0;left:auto;top:calc(100% + 6px);z-index:80;display:block;box-sizing:border-box;width:min(740px,calc(100vw - 16px));max-height:calc(100vh - 70px);
  overflow:hidden auto;overscroll-behavior:contain;margin:0;padding:8px;column-count:3;column-gap:4px;text-align:left;white-space:normal;
  background:linear-gradient(var(--panel,transparent),var(--panel,transparent)),var(--bg,#fff);border:1px solid var(--line,var(--rule,#8886));border-radius:10px;box-shadow:0 6px 24px rgba(0,0,0,.28);pointer-events:auto}
details.vpages>nav a{display:block;break-inside:avoid;margin:0;padding:5px 9px;border-radius:6px;font:13px/1.35 var(--sans,system-ui,sans-serif);color:var(--ink);white-space:normal;text-decoration:none}
details.vpages>nav a:hover,details.vpages>nav a:focus-visible{background:var(--soft,rgba(128,140,180,.22));text-decoration:none}
@media (max-width:700px){details.vpages>nav{width:min(340px,calc(100vw - 16px));column-count:1}details.vpages>nav a{padding:9px 10px;font-size:15px}
  main table,#stage~* table{display:block;max-width:100%;overflow-x:auto}main :is(div,p,label,section,span,figure){min-width:0;max-width:100%}main .grow,main .card{min-width:0!important}main .grow{flex-basis:100%}main .card{overflow-x:auto}main :is(.ax,.muted,.note,.legend span){white-space:normal;overflow-wrap:anywhere}main :is(.ctl,.controls,.legend,.seg,label){flex-wrap:wrap}main :is(code,.mono,.thm,p,b,a,td,summary){overflow-wrap:anywhere}main select{max-width:100%}}
</style>
'''
JS = '''<script id="vnav-js">
// the Pages menu opens inside the window, whatever it hangs from; it closes on a click elsewhere, on Escape, or on a link
document.querySelectorAll('details.vpages').forEach(D => { const n = D.querySelector('nav'), s = D.querySelector('summary');
  const place = () => { if (!D.open) return; const b = s.getBoundingClientRect(), d = D.getBoundingClientRect(), W = document.documentElement.clientWidth;
    const x = Math.max(8, Math.min(b.right - n.offsetWidth, W - n.offsetWidth - 8)); n.style.right = 'auto'; n.style.left = (x - d.left) + 'px';
    n.style.maxHeight = Math.max(160, innerHeight - b.bottom - 16) + 'px'; };
  D.addEventListener('toggle', place); addEventListener('resize', place);
  document.addEventListener('click', e => { if (D.open && !D.contains(e.target)) D.open = false; });
  document.addEventListener('keydown', e => { if (e.key === 'Escape' && D.open){ D.open = false; s.focus(); } });
  n.addEventListener('click', e => { if (e.target.closest('a')) D.open = false; }); });
</script>
'''


def nav_for(page):
    return ''.join(f'<a href="{h}">{html.escape(t)}</a>' for h, t in PAGES if h.split('#')[0] != page and os.path.exists(os.path.join(VIEW, h.split('#')[0])))   # a page not built yet is not listed


def give_menu(page, s):
    """A page with no menu gets one: at the end of its own header, or fixed on the window where PLACE says."""
    box = '<details class="vpages"><summary>Pages ▾</summary><nav aria-label="Pages"></nav></details>'
    if PLACE[page] is None:
        return s.replace('</header>', '  ' + box + '\n</header>', 1)
    return re.sub(r'(<body[^>]*>\n?)', lambda m: m.group(1) + f'<div class="vnav" style="{PLACE[page]}">{box}</div>\n', s, count=1)


def main():
    have = {os.path.basename(f) for f in glob.glob(os.path.join(VIEW, '*.html'))}
    missing = [h for h, _ in PAGES if h.split('#')[0] not in have]
    unlisted = sorted(h for h in have - {h.split('#')[0] for h, _ in PAGES} if not h.startswith(SKETCH))
    if missing or unlisted:
        sys.exit(f'viewer_nav: PAGES names missing pages {missing}; pages not in PAGES {unlisted}')
    changed = []
    for page in sorted(have):
        path = os.path.join(VIEW, page)
        s = open(path, encoding='utf-8').read()
        t = OWN.sub('', s)
        if not MENU.search(t):
            if page not in PLACE:
                sys.exit(f'viewer_nav: {page} has no Pages menu and no entry in PLACE')
            t = give_menu(page, t)
        if len(MENU.findall(t)) != 1 or '</head>' not in t or '</body>' not in t:
            sys.exit(f'viewer_nav: {page}: {len(MENU.findall(t))} menus, or no </head> or </body>')
        t = MENU.sub(lambda m: m.group(1) + ' class="vpages"' + m.group(2) + nav_for(page) + m.group(4), t)
        i = t.index('</head>')
        t = t[:i] + CSS + t[i:]
        j = t.rindex('</body>')
        t = t[:j] + JS + t[j:]
        if t != s:
            open(path, 'w', encoding='utf-8').write(t)
            changed.append(page)
    print(f'viewer_nav: {len(PAGES)} pages listed, a menu on every one; {len(changed)} files written')


if __name__ == '__main__':
    main()
