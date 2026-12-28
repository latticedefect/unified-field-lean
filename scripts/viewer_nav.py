#!/usr/bin/env python3
"""scripts/viewer_nav.py — give every page of dag/viewer the same Pages menu: every page, less itself.

Each page generator writes its own Pages menu, and the lists had drifted (most left out the notebook, the overview, the torus,
the shtuka pages and the day pages). PAGES below is the one list. This script rewrites the menu inside
`<details><summary>Pages ▾</summary><nav …>…</nav></details>` of every page that has one, keeping the nav's attributes, and
changes nothing else. Run it after any generator: `/usr/bin/python3 scripts/viewer_nav.py`. Pages without such a menu (the 3D
and projection pages) are listed in it and left as they are. No library."""
import glob, html, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VIEW = os.path.join(ROOT, 'dag', 'viewer')

PAGES = [('overview.html', 'Overview'), ('film.html', 'The film'), ('notebook.html', 'Notebook'), ('gallery.html', 'Gallery: the pictures the proofs make'), ('dec25.html', 'New in Lean: 25 December'), ('roots.html', 'Root I and Root II, in 3D'),
         ('index.html#/live', 'Statement graph'), ('math.html', 'RH as mathematics'), ('routes.html', 'Routes'),
         ('zeros.html', 'Zeros'), ('cusp.html', 'Photon and cusp'), ('holes.html', 'Holes'), ('torus.html', 'Holes, tori and ζ'),
         ('physics.html', 'The physics'), ('kerr.html', 'Kerr'), ('flow.html', 'Flow'), ('shtuka.html', 'Shtuka'),
         ('shtuka3d.html', 'Shtuka in 3D'), ('brandt.html', 'Brandt joins'), ('tower.html', 'Tower'), ('levels.html', 'Levels'),
         ('step.html', 'Step'), ('loops.html', 'Loops'), ('orbits.html', 'Orbits'), ('unfold.html', 'Unfold'),
         ('codes.html', 'Codes'), ('geometry.html', 'Geometry'), ('projection.html', 'Leech, projected'),
         ('integers.html', 'The integers'), ('frey3d.html', 'Frey curve over Spec ℤ'), ('results.html', 'New results'),
         ('new.html', 'New in Lean: 20 and 21 November'), ('dec13.html', 'New in Lean: 13 December')]

MENU = re.compile(r'(<details><summary>Pages ▾</summary>\s*<nav\b[^>]*>)(.*?)(</nav>\s*</details>)', re.S)


def nav_for(page):
    return ''.join(f'<a href="{h}">{html.escape(t)}</a>' for h, t in PAGES if h.split('#')[0] != page)


def main():
    have = {os.path.basename(f) for f in glob.glob(os.path.join(VIEW, '*.html'))}
    missing = [h for h, _ in PAGES if h.split('#')[0] not in have]
    unlisted = sorted(have - {h.split('#')[0] for h, _ in PAGES})
    if missing or unlisted:
        sys.exit(f'viewer_nav: PAGES names missing pages {missing}; pages not in PAGES {unlisted}')
    changed, skipped = [], []
    for page in sorted(have):
        path = os.path.join(VIEW, page)
        s = open(path, encoding='utf-8').read()
        if len(MENU.findall(s)) != 1:
            skipped.append(page)
            continue
        t = MENU.sub(lambda m: m.group(1) + nav_for(page) + m.group(3), s)
        if t != s:
            open(path, 'w', encoding='utf-8').write(t)
            changed.append(page)
    print(f'viewer_nav: {len(PAGES)} pages listed; menus rewritten in {len(changed)}; no menu in {", ".join(skipped) or "none"}')


if __name__ == '__main__':
    main()
