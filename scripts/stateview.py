#!/usr/bin/env python3
"""scripts/stateview.py — write dag/viewer/state.html: the state map, dag/STATE.md, as a page of the viewer.

Tom 2026-12-28: "make sure the dag state map is there". STATE.md is the map of the tree, kept by hand: every session adds its
rows to §5 as it proves things, and where it and a generated file differ the generated file wins (its own words). This page is
that file rendered, word for word: its sections in the header, a filter over every row, item and paragraph, and the rows that
name the last two days marked. File paths in it link to the files. Nothing is added to what the file says.

Run from the repo root with /usr/bin/python3 after STATE.md changes; it rewrites the menus of every page (scripts/viewer_nav.py)."""
import html, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import receiptlib as RL, viewer_nav

SRC = P('dag', 'STATE.md')
OUT = P('dag', 'viewer', 'state.html')
DAYS = tuple(sorted(set(re.findall(r'\b20\d\d-\d\d-\d\d\b', open(SRC, encoding='utf-8').read())))[-2:][::-1])   # the last two days the file names
MON = 'January February March April May June July August September October November December'.split()
day_name = lambda d: f'{int(d[8:])} {MON[int(d[5:7]) - 1]}'                                       # 2026-12-29 -> 29 December

TRACKED = set(subprocess.run(['git', '-C', ROOT, 'ls-files'], capture_output=True, text=True).stdout.split('\n'))
DIRS = {os.path.dirname(f) for f in TRACKED} | {f.rsplit('/', 2)[0] for f in TRACKED if f.count('/') >= 2}


def path_link(code):
    """A code span that names a file or folder of the tree, as a link; otherwise None."""
    c = code.strip().rstrip(',;.')
    c = re.sub(r':\d+(-\d+)?$', '', c)
    if '{' in c:                                   # Vendor/Whole/Dec28/Hysteresis/{DoubleWell, Ladder}.lean: the folder
        c = c.split('{', 1)[0].rstrip('/')
    if c in TRACKED or c.rstrip('/') in DIRS:
        if not c.strip('/ '):   # set braces, as in `{0, 1}`, are not a path
            return f'<code>{html.escape(code)}</code>'
        return f'<a class="mono" href="../../{html.escape(c.rstrip("/"))}">{html.escape(code)}</a>'
    return None


def split_cells(line):
    """The cells of a table row; a | inside a code span (an absolute value, say) does not split."""
    cells, cur, code = [], '', False
    s = line.strip()
    s = s[1:] if s.startswith('|') else s
    s = s[:-1] if s.endswith('|') and not s.endswith('\\|') else s
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == '`':
            code = not code
        if ch == '\\' and i + 1 < len(s) and s[i + 1] == '|':
            cur += '|'; i += 2; continue
        if ch == '|' and not code:
            cells.append(cur); cur = ''
        else:
            cur += ch
        i += 1
    cells.append(cur)
    return [c.strip() for c in cells]


def inline(s):
    """Markdown inline: code spans (linked when they name a file), **bold**, [text](link). Everything else escaped."""
    out, parts = [], s.split('`')
    for k, part in enumerate(parts):
        if k % 2 == 1 and k < len(parts) - 1:
            out.append(path_link(part) or f'<code>{html.escape(part)}</code>')
            continue
        if k % 2 == 1:                              # an unclosed backtick: keep it
            part = '`' + part
        t = html.escape(part)
        t = re.sub(r'\*\*(.+?)\*\*', r'<b>\1</b>', t)

        def link(m):
            text, url = m.group(1), html.unescape(m.group(2))
            if not re.match(r'^[a-z]+:', url):
                url = '../../' + os.path.normpath(os.path.join('dag', url)).replace(os.sep, '/')
            return f'<a href="{html.escape(url)}">{text}</a>'
        t = re.sub(r'\[([^\]]+)\]\(([^)\s]+)\)', link, t)
        out.append(t)
    return ''.join(out)


def mark(text):
    return ' new' if DAYS[0] in text else ' recent' if DAYS[1] in text else ''


def render(md):
    """The subset of Markdown STATE.md uses: headings, paragraphs, lists, tables, code blocks, rules."""
    lines = md.split('\n')
    out, anchors, i, nsec = [], [], 0, 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('```'):
            j = i + 1
            while j < len(lines) and not lines[j].startswith('```'):
                j += 1
            out.append('<pre>' + html.escape('\n'.join(lines[i + 1:j])) + '</pre>')
            i = j + 1
            continue
        m = re.match(r'^(#{1,4})\s+(.*)$', ln)
        if m:
            lvl, text = len(m.group(1)), m.group(2)
            if lvl == 1:
                i += 1
                continue                            # the file's title is the page's
            sid = f's{nsec}'
            nsec += 1
            if lvl == 2:
                short = re.split(r'[:(]', re.sub(r'`', '', text))[0].strip()
                anchors.append((sid, short if len(short) <= 34 else short[:32].rstrip() + '…'))
            out.append(f'<h{lvl} id="{sid}">{inline(text)}</h{lvl}>')
            i += 1
            continue
        if re.match(r'^\s*(---|\*\*\*)\s*$', ln):
            out.append('<hr>')
            i += 1
            continue
        if ln.lstrip().startswith('|'):
            rows = []
            while i < len(lines) and lines[i].lstrip().startswith('|'):
                rows.append(lines[i])
                i += 1
            head = split_cells(rows[0])
            body = [r for r in rows[1:] if not re.match(r'^\s*\|?\s*:?-{3,}', r)]
            t = ['<div class="tw"><table class="st"><thead><tr>' + ''.join(f'<th>{inline(c)}</th>' for c in head) + '</tr></thead><tbody>']
            for r in body:
                cells = split_cells(r)
                if len(cells) > len(head):                  # a | in plain text (an absolute value): back into the last cell
                    cells = cells[:len(head) - 1] + ['|'.join(cells[len(head) - 1:])]
                t.append(f'<tr class="f{mark(r)}">' + ''.join(f'<td>{inline(c)}</td>' for c in cells) + '</tr>')
            out.append(''.join(t) + '</tbody></table></div>')
            continue
        if re.match(r'^\s*([-*]|\d+\.)\s+', ln):
            items = []
            while i < len(lines) and lines[i].strip() and not lines[i].lstrip().startswith('|') and not re.match(r'^#{1,4}\s', lines[i]):
                l2 = lines[i]
                mm = re.match(r'^(\s*)([-*]|\d+\.)\s+(.*)$', l2)
                if mm:
                    items.append([len(mm.group(1)) // 2, mm.group(3)])
                elif items:
                    items[-1][1] += ' ' + l2.strip()
                i += 1
            out.append('<ul>' + ''.join(f'<li class="f{mark(t)}" style="margin-left:{d * 22}px">{inline(t)}</li>' for d, t in items) + '</ul>')
            continue
        if not ln.strip():
            i += 1
            continue
        para = []
        while i < len(lines) and lines[i].strip() and not re.match(r'^(#{1,4}\s|```|\s*\||\s*([-*]|\d+\.)\s+)', lines[i]):
            para.append(lines[i].strip())
            i += 1
        text = ' '.join(para)
        out.append(f'<p class="f{mark(text)}">{inline(text)}</p>')
    return '\n'.join(out), anchors


CSS = r'''
<style>
main{max-width:1240px}
main h2{margin:34px 0 10px;scroll-margin-top:70px} main h3{margin:22px 0 8px;font-size:17px;scroll-margin-top:70px}
main p,main li{font-size:14.5px;line-height:1.55;max-width:1000px}
main code{font:12.5px var(--mono);background:var(--soft,rgba(128,140,180,.13));padding:1px 4px;border-radius:4px;overflow-wrap:anywhere}
main pre{font:12.5px/1.45 var(--mono);background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:10px 12px;overflow-x:auto}
.tw{overflow-x:auto;border:1px solid var(--line);border-radius:10px;background:var(--panel);margin:10px 0}
table.st{border-collapse:collapse;font-size:13px;width:100%}
table.st th{text-align:left;font-weight:600;color:var(--muted);padding:8px 10px;border-bottom:1px solid var(--line);position:sticky;top:0;background:var(--panel)}
table.st td{border-top:1px solid var(--line);padding:8px 10px;vertical-align:top;line-height:1.5}
table.st td:first-child{width:28%;min-width:220px}
tr.new td:first-child,li.new,p.new{box-shadow:inset 3px 0 0 var(--s1,#257de0)} li.new,p.new{padding-left:10px}
tr.recent td:first-child,li.recent,p.recent{box-shadow:inset 3px 0 0 var(--line)} li.recent,p.recent{padding-left:10px}
.bar{display:flex;flex-wrap:wrap;gap:10px;align-items:center;margin:14px 0 6px;position:sticky;top:52px;z-index:5;background:var(--bg);padding:8px 0}
.bar input{font:inherit;flex:1 1 260px;max-width:460px;padding:6px 10px;border:1px solid var(--line);border-radius:8px;background:var(--panel);color:var(--ink)}
.hide{display:none!important}
.tiles{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:10px;margin:12px 0}
.tiles div{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:12px 14px}
.tiles b{display:block;font-size:24px;font-weight:650;line-height:1.2} .tiles span{font-size:13px;color:var(--muted)}
@media (max-width:820px){.tiles{grid-template-columns:repeat(2,minmax(0,1fr))}table.st td:first-child{min-width:160px}.bar{top:0}}
</style>
'''

SCRIPT = r'''
// the state map's filter (scripts/stateview.py): every row, item and paragraph of dag/STATE.md is one element of class f
const items = [...document.querySelectorAll('main .f')];
let only = '';
function apply(){ const q = $('q').value.trim().toLowerCase(); let n = 0;
  items.forEach(e => { const ok = (!q || e.textContent.toLowerCase().includes(q)) && (!only || e.classList.contains('new') || (only === 'two' && e.classList.contains('recent')));
    e.classList.toggle('hide', !ok); if (ok) n++; });
  document.querySelectorAll('main .tw').forEach(t => t.classList.toggle('hide', !t.querySelector('tbody tr:not(.hide)')));
  document.querySelectorAll('main ul').forEach(u => u.classList.toggle('hide', !u.querySelector('li:not(.hide)')));
  $('cnt').textContent = `${n} of ${items.length} shown`;
  ['ball', 'b28', 'b27'].forEach(b => $(b).classList.toggle('on', (b === 'ball' && !only) || (b === 'b28' && only === 'one') || (b === 'b27' && only === 'two'))); }
$('q').addEventListener('input', apply);
$('ball').addEventListener('click', () => { only = ''; apply(); }); $('b28').addEventListener('click', () => { only = 'one'; apply(); }); $('b27').addEventListener('click', () => { only = 'two'; apply(); });
apply();
'''


def main():
    md = open(SRC, encoding='utf-8').read()
    body, anchors = render(md)
    rows = len(re.findall(r'^\|\s*`', md, re.M))
    n28 = sum(1 for l in md.split('\n') if DAYS[0] in l)
    n27 = sum(1 for l in md.split('\n') if DAYS[1] in l)
    when = subprocess.run(['git', '-C', ROOT, 'log', '-1', '--format=%h %ad', '--date=format:%d %B %Y, %H:%M', '--', 'dag/STATE.md'],
                          capture_output=True, text=True).stdout.strip()
    title = re.search(r'^#\s+(.*)$', md, re.M).group(1)
    head = f'''
<section>
  <p class="lede"><b>The map of the tree.</b> This is <a class="mono" href="../../dag/STATE.md">dag/STATE.md</a> ({html.escape(title)}), rendered word for word. It is kept
  by hand: each session adds a row when it proves something, and where it and a generated file differ, the generated file wins. File paths link to the files.
  Rows that name {day_name(DAYS[0])} carry a blue bar, {day_name(DAYS[1])} a grey one.</p>
  <div class="tiles"><div><b>{rows:,}</b><span>rows that name a file of the tree</span></div><div><b>{n28}</b><span>lines that name {day_name(DAYS[0])}</span></div>
    <div><b>{n27}</b><span>lines that name {day_name(DAYS[1])}</span></div><div><b>{len(anchors)}</b><span>sections</span></div></div>
  <p class="note">Last changed in commit {html.escape(when)}. The statement graph, every theorem with what it uses, is <a href="graph.html#/live">another page</a>; the running record is the <a href="notebook.html">notebook</a>.</p>
  <div class="bar"><input id="q" type="search" placeholder="Filter: a theorem, a folder, a word" aria-label="filter the rows">
    <button class="btn on" id="ball" type="button">everything</button><button class="btn" id="b28" type="button">{day_name(DAYS[0])}</button><button class="btn" id="b27" type="button">{int(DAYS[1][8:])} and {day_name(DAYS[0])}</button>
    <span class="note" id="cnt"></span></div>
</section>
'''
    footer = ('Generated by <span class="mono">scripts/stateview.py</span> from <span class="mono">dag/STATE.md</span>, which is kept by hand. Rerun it after the file changes.')
    page = RL.page('state.html', 'The state map', anchors, CSS + head + body, footer, {}, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(page)
    print(f'stateview: {len(anchors)} sections, {rows} rows naming files, {n28} lines naming {day_name(DAYS[0])}; wrote dag/viewer/state.html ({len(page) // 1024} KB)')
    viewer_nav.main()


if __name__ == '__main__':
    main()
