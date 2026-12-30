#!/usr/bin/env python3
"""scripts/notebookview.py — write dag/viewer/notebook.html: the project's proofs laid out as a notebook.

Text: dag/plans/2026-12-25_big_picture.md (section 1 and sections 10.1, 10.2, …, one notebook section each) and README.md (its
first paragraphs, "What we claim this implies", "What is open"). Every backticked name in a section 10.x that is a Lean
declaration gives an In/Out pair: In is the statement read from the Lean source on this run, Out is the sentence of the picture
that names it, with a badge: in the committed tree (the declaration line is in HEAD's copy of the file), on disk and not
committed (all of .lake is: git ignores it), in Mathlib, or not found. The graphics are computed in the browser from formulas in Lean statements; the generator stops if one
of those statements is missing. Nothing is cached. No library, no network. Run from the repo root with /usr/bin/python3;
`--names` also prints the names not found, the names chosen among several declarations, and the spans passed over."""
import collections, html, json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
PICTURE = 'dag/plans/2026-12-25_big_picture.md'
NEAR = ['Vendor', 'Theorems', 'Definitions', '.lake/ym_gap/YMGap']      # searched first
FAR = ['Ports', 'Solutions', 'intake', '.lake/alpo', '.lake/alpoge_dl', '.lake/flt_fetch', '.lake/ym_gap',
       '.lake/packages/mathlib/Mathlib']   # then, for what is left
CAP = 25                                                                # most lines of a statement shown
esc = lambda s: html.escape(s, quote=True)

# ---- markdown ------------------------------------------------------------------------------------------------------------
CODE = re.compile(r'`([^`]+)`')

def inline(s, balance=False):
    """The inline markdown used in the two files: code spans, bold, italics, links."""
    keep = []
    def hold(h):
        keep.append(h)
        return '\x00%d\x00' % (len(keep) - 1)
    s = CODE.sub(lambda m: hold('<code>' + esc(re.sub(r'\s+', ' ', m.group(1))) + '</code>'), s)
    if balance and s.count('**') % 2:
        s = s.replace('**', '')
    def link(m):
        t, u = m.group(1), m.group(2)
        if not re.match(r'[a-z]+:|#', u):
            u = '../../' + u
        return hold('<a href="%s">' % esc(u)) + t + hold('</a>')
    s = re.sub(r'\[([^\]\n]+)\]\(([^)\s]+)\)', link, s)
    s = esc(s)
    s = re.sub(r'\*\*(.+?)\*\*', r'<b>\1</b>', s, flags=re.S)
    s = re.sub(r'(?<![\w*])\*(?![\s*])([^*]+?)(?<!\s)\*(?![\w*])', r'<i>\1</i>', s)
    for _ in range(3):
        s = re.sub('\x00(\\d+)\x00', lambda m: keep[int(m.group(1))], s)
    return s

def blocks(text):
    """Split into blocks: ('p', text), ('li', text), ('ol', number, text), ('table', rows)."""
    out, cur = [], None
    for ln in text.split('\n'):
        if not ln.strip():
            cur = None
            continue
        if ln.startswith('|'):
            if cur is None or cur[0] != 'table':
                cur = ['table', []]
                out.append(cur)
            cur[1].append(ln)
            continue
        m, n = re.match(r'- (.*)', ln), re.match(r'(\d+)\. (.*)', ln)
        if m:
            cur = ['li', m.group(1)]
            out.append(cur)
        elif n and (cur is None or cur[0] == 'ol'):
            cur = ['ol', n.group(2), n.group(1)]
            out.append(cur)
        elif re.fullmatch(r'-{3,}', ln.strip()):
            cur = None
        elif cur is None or cur[0] == 'table':
            # an indented line after a blank line continues the last list item
            if ln.startswith('  ') and out and out[-1][0] in ('li', 'ol'):
                cur = out[-1]
                cur[1] += '\n' + ln.strip()
            else:
                cur = ['p', ln.strip()]
                out.append(cur)
        else:
            cur[1] += '\n' + ln.strip()
    for b in out:
        if b[0] == 'table':
            rows = []
            for ln in b[1]:
                held = []
                t = CODE.sub(lambda m: held.append(m.group(0)) or '\x01%d\x01' % (len(held) - 1), ln)
                cells = [re.sub('\x01(\\d+)\x01', lambda m: held[int(m.group(1))], c).strip() for c in t.strip().strip('|').split('|')]
                if not all(re.fullmatch(r':?-+:?', c) for c in cells):
                    rows.append(cells)
            b[1] = rows
    return out

def btext(b):
    return '\n'.join(' \n'.join(r) for r in b[1]) if b[0] == 'table' else b[1]

def bhtml(b):
    if b[0] == 'table':
        r = b[1]
        return '<table><tr>' + ''.join('<th>%s</th>' % inline(c) for c in r[0]) + '</tr>' + ''.join(
            '<tr>' + ''.join('<td>%s</td>' % inline(c) for c in x) + '</tr>' for x in r[1:]) + '</table>'
    if b[0] == 'li':
        return '<ul><li>%s</li></ul>' % inline(b[1])
    if b[0] == 'ol':
        return '<ol start="%s"><li>%s</li></ol>' % (b[2], inline(b[1]))
    return '<p>%s</p>' % inline(b[1])

def section(text, head, level='## '):
    """The body under a heading that starts with `head`, up to the next heading of the same or a higher level."""
    m = re.search(r'^%s%s.*$' % (re.escape(level), re.escape(head)), text, re.M)
    if not m:
        sys.exit('notebook: no heading "%s%s"' % (level, head))
    rest = text[m.end():]
    e = re.search(r'^#{1,%d} ' % len(level.strip()), rest, re.M)
    return rest[:e.start()] if e else rest

# ---- the sentence that names a declaration -----------------------------------------------------------------------------
def pieces(text, seps):
    """Cut text at the separators, never inside a code span or a bracket."""
    out, start, depth, code, i = [], 0, 0, False, 0
    while i < len(text):
        c = text[i]
        if c == '`':
            code = not code
        elif not code:
            if c in '([':
                depth += 1
            elif c in ')]':
                depth = max(0, depth - 1)
            elif c in seps and depth == 0 and (c == ';' or re.match(r'[.?!](\*\*)?(\s+|$)(?![a-z])', text[i:])):
                j = i + 1
                if text[j:j + 2] == '**' and text[start:i].count('**') % 2:
                    j += 2
                out.append(text[start:j].strip())
                start = j
        i += 1
    out.append(text[start:].strip())
    return [x for x in out if x]

def reading(block, span, k):
    """The sentence of the block that holds the code span's k-th use; its `;`-clause when the sentence is long and the clause has
    words."""
    units = [c for r in block[1] for c in r] if block[0] == 'table' else [block[1]]
    mark = '`\x02' + span[1:]
    for j, u in enumerate(units):
        c = u.count(span)
        if k < c:
            at = -1
            for _ in range(k + 1):
                at = u.index(span, at + 1)
            units = [u[:at] + mark + u[at + len(span):]]
            break
        k -= c
    return sentence(units[0], mark).replace('\x02', '')

def sentence(u, span):
    for u in [u]:
        for s in pieces(u, '.?!'):
            if span in s:
                if len(s) > 260:
                    for c in pieces(s, ';'):
                        words = re.sub(r'[\W\d_]+', ' ', CODE.sub('', c)).split()
                        if span in c and len(words) >= 4:
                            return c.rstrip(';')
                return s
    return ''

# ---- names ---------------------------------------------------------------------------------------------------------------
L0 = r"[^\W\d]"
IDENT = re.compile(r"(?:%s[\w'!?₀-₉]*\.)*(?:%s|_)[\w'!?₀-₉]*" % (L0, L0))

def candidate(span):
    """The identifier a code span is, or starts with when binders follow it."""
    s = re.sub(r'\s+', ' ', span).strip()
    m = IDENT.match(s)
    if not m or s.startswith('_'):
        return None
    n, rest = m.group(0), s[m.end():]
    if re.search(r'\.(lean|html|py|md|jsonl|tsv|sage)$', n) or n in ('native_decide', 'Iff.rfl'):      # files; Lean's own words
        return None
    if rest == '' or (re.match(r' [({]\w+ :', rest) and '_' in n):
        return n
    return None

def namelike(n):
    last = n.rsplit('.', 1)[-1]
    if re.fullmatch(r"[^\W\d_]{1,2}'?_[^\W_]{1,3}", last):          # S_k, a_p, T_p: a formula
        return False
    if re.fullmatch(r'[A-Z]\w{0,3}[₀-₉]|h[A-Z]\w{0,3}', last):         # AdS₅; hT2, a hypothesis
        return False
    return '.' in n or '_' in last or bool(re.search(r'[a-z]\d?[A-Z]', last))

KINDS = 'theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque'
MODS = r'(?:(?:@\[[^\]]*\]|private|protected|noncomputable|nonrec|scoped|local|unsafe|partial)\s+)*'
DECL = re.compile(r"^\s*%s(%s)\s+([^\s:({\[]+)" % (MODS, KINDS))

def rg_lines(args, roots, pattern=None):
    """ripgrep's lines over the roots, in the order of `--sort path`: that option searches on one thread, so search each root on six and sort here."""
    out = []
    for root in roots:
        r = subprocess.run(['rg', '--no-ignore', '--hidden', '-n', '--no-heading', '--with-filename', '-j', '6', '-g', '*.lean', '-g', '!.lake/*/.lake/**'] + args + [root],
                           cwd=ROOT, input=pattern, stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding='utf-8')
        if r.returncode > 1:
            sys.exit('notebook: ripgrep failed: ' + r.stderr[:400])
        out += sorted((ln for ln in r.stdout.split('\n') if ln), key=lambda ln: [x.encode() for x in (ln.split('.lean:', 1)[0] + '.lean').split('/')])
    return out

def rg(names, roots):
    roots = [r for r in roots if os.path.isdir(P(r))]
    if not names or not roots:
        return {}
    alt = '|'.join(re.escape(n) for n in sorted(names, key=lambda x: (-len(x), x)))
    pat = r"^\s*%s(%s)\s+([^\s:({\[]+\.)?(%s)([\s:({\[.]|$)" % (MODS, KINDS, alt)
    hits = collections.defaultdict(list)
    for ln in rg_lines(['-f', '-'], roots, pat + '\n'):
        m = re.match(r'(.*?\.lean):(\d+):(.*)$', ln)
        d = m and DECL.match(m.group(3))
        if d:
            hits[d.group(2).rstrip('.').rsplit('.', 1)[-1]].append({'path': m.group(1), 'line': int(m.group(2)), 'kind': d.group(1),
                                                                   'name': d.group(2), 'src': m.group(3)})
    for h in fills(roots):
        last = h['name'].rsplit('.', 1)[-1]
        if last in names:
            hits[last].append(dict(h))
    return hits

# Theorems made by a command and not written as `theorem`: `fill_root src` (RH.RootFill) and `tie_fill src [as name]`
# (RH.TieOutFill). The name is the one the command gives, inside the namespace open at the line.
FILL = re.compile(r"^\s*(tie_fill|fill_root)\s+(\S+)(?:\s+as\s+(\S+))?\s*$")
FILLS = {}
def fills(roots):
    key = tuple(roots)
    if key not in FILLS:
        out = []
        for ln in rg_lines(['-e', r'^\s*(tie_fill|fill_root)\s+\S+'], list(roots)):
            m = re.match(r'(.*?\.lean):(\d+):(.*)$', ln)
            f = m and FILL.match(m.group(3))
            if not f:
                continue
            n = f.group(3)
            if not n:
                n = f.group(2)
                n = n[3:] if n.startswith('RH.') else n
                n = n[7:] if f.group(1) == 'tie_fill' and n.startswith('TieOut.') else n
                n = re.sub(r'_vendored$', '', n)
                n = re.sub(r'_of_(rh|RH|riemannHypothesis|everyCharacter)$', '', n)
            out.append({'path': m.group(1), 'line': int(m.group(2)), 'kind': 'theorem', 'made': True, 'name': n, 'src': m.group(3)})
        FILLS[key] = out
    return FILLS[key]

FILES = {}
def lines(path):
    if path not in FILES:
        with open(P(path), encoding='utf-8', errors='replace') as f:
            FILES[path] = f.read().split('\n')
    return FILES[path]

NS = {}
def fullname(h):
    """The declaration's full name, from the namespaces open at its line."""
    if h['path'] not in NS:
        at, stack, com = [], [], 0
        for ln in lines(h['path']):
            at.append('.'.join(x for x in stack if x))
            if com == 0:
                m = re.match(r'(?:(?:public|noncomputable|@\[[^\]]*\])\s+)*(namespace|section|mutual|end)\b\s*([^\s-]*)', ln)
                if m and m.group(1) == 'namespace':
                    stack.append(m.group(2))
                elif m and m.group(1) in ('section', 'mutual'):
                    stack.append('')
                elif m and stack:
                    n = m.group(2)
                    stack.pop()
                    k = n.count('.')            # `end A.B` may close `namespace A`, `namespace B`
                    while n and k and stack and not at[-1].endswith(n):
                        stack.pop()
                        k -= 1
            com = max(0, com + ln.count('/-') - ln.count('-/'))
        NS[h['path']] = at
    ns = NS[h['path']][h['line'] - 1]
    n = h['name']
    return n[7:] if n.startswith('_root_.') else (ns + '.' + n if ns else n)

def statement(h):
    """The declaration as written: a theorem up to its `:=`, a definition with its body; at most CAP lines."""
    src = lines(h['path'])[h['line'] - 1:h['line'] - 1 + 80]
    if h.get('made'):                       # a theorem made by `fill_root` or `tie_fill`: the command's line
        return clip(src[:1])
    if h['kind'] == 'field':
        pad = len(src[0]) - len(src[0].lstrip())
        out = src[:1]
        for ln in src[1:]:
            if len(ln) - len(ln.lstrip()) <= pad:
                break
            out.append(ln)
        return clip(out)
    if h['kind'] not in ('theorem', 'lemma', 'instance', 'axiom'):
        out = [src[0]]
        for ln in src[1:]:
            if not ln.strip() or re.match(r'(/--|/-!|end\b|@\[|%s(%s)\b)' % (MODS, KINDS), ln):
                break
            out.append(ln)
        return clip(out)
    depth, out = 0, []
    for ln in src:
        i, com = 0, ln.find('--')
        while i < len(ln):
            if i == com:
                break
            c = ln[i]
            if c in '([{⟨⟪':
                depth += 1
            elif c in ')]}⟩⟫':
                depth = max(0, depth - 1)
            elif depth == 0 and ln.startswith(':=', i):
                before = '\n'.join(out + [ln[:i]])
                if not re.search(r'\b(let|have|letI|haveI)\b[^;\n]*$', before):
                    return clip(out + ([ln[:i].rstrip()] if ln[:i].strip() else []))
            elif depth == 0 and re.match(r'(?<!\w)where\s*$', ln[i:]) and (i == 0 or ln[i - 1] == ' '):
                return clip(out + ([ln[:i].rstrip()] if ln[:i].strip() else []))
            i += 1
        if out and depth == 0 and re.match(r'\s*\|\s', ln):
            return clip(out)
        out.append(ln)
    return clip(out)

def clip(ls):
    cut = len(ls) > CAP
    ls = [x.rstrip() for x in ls[:CAP]]
    pad = min((len(x) - len(x.lstrip()) for x in ls[:1]), default=0)
    ls = [x[pad:] if not x[:pad].strip() else x for x in ls]
    return '\n'.join(ls) + ('\n  …  (statement cut at %d lines)' % CAP if cut else '')

def has_sorry(h):
    """Does the declaration's own text use `sorry` (comments aside)?"""
    if h.get('made'):
        return False
    ls = lines(h['path'])
    out = [ls[h['line'] - 1]]
    for ln in ls[h['line']:]:
        if re.match(r'(/--|/-!|end\b|namespace\b|section\b|@\[|%s(%s)\b)' % (MODS, KINDS), ln):
            break
        out.append(ln.split('--')[0])
    return bool(re.search(r'\bsorry\b', '\n'.join(out)))

def pick(name, hits, near, sect, recent=None):
    """Choose among declarations with this last component: the namespace written in the text, then the file the text names."""
    want, best = name.split('.'), []
    for h in hits:
        full = fullname(h)
        parts = re.sub(r'\.lean$', '', h['path']).split('/')
        exact = ('.' + full).endswith('.' + name)
        if len(want) > 1 and not exact and not set(want[:-1]) <= set(parts):    # the text may qualify by the file's name
            continue
        stem, dirs = parts[-1], set(parts[:-1])
        sc = 8 * (stem in near) + 5 * (stem in sect) + 3 * bool(dirs & near) + 2 * bool(dirs & sect)
        dated = {d for d in dirs if re.fullmatch(r'(Nov|Dec)\d\d', d)}
        sc += bool(dated & sect) + 2 * (recent is not None and (stem == recent or recent in dirs))
        where = sc
        sc += 4 * (len(want) > 1 and exact)
        sc += 0.5 * (h['kind'] in ('theorem', 'lemma')) + 0.4 * (parts[0] == 'Vendor') + 0.3 * (parts[0] == '.lake') - 0.6 * ('Axioms' in parts)
        best.append((sc, where, h, full))
    best.sort(key=lambda x: -x[0])
    return best

def field(name):
    """A field of a structure, written `Structure.field`."""
    if '.' not in name:
        return []
    st, f = name.rsplit('.', 2)[-2:]
    for h in rg({st}, NEAR).get(st, []):
        if h['kind'] in ('structure', 'class'):
            for j, ln in enumerate(lines(h['path'])[h['line']:h['line'] + 200], h['line'] + 1):
                if re.match(r'\S', ln):
                    break
                if re.match(r'\s+%s\s*[:({\[]' % re.escape(f), ln):
                    g = {'path': h['path'], 'line': j, 'kind': 'field', 'name': st + '.' + f, 'src': ln}
                    return [(9, 9, g, fullname(h) + '.' + f)]
    return []

PATHISH = re.compile(r"[A-Z][\w']*")
def stems(text):
    """File and folder names written in the text's code spans."""
    out = set()
    for m in CODE.finditer(text):
        out |= set(PATHISH.findall(m.group(1)))
    return out

# ---- the graphics: section -> (id, title, caption, controls, Lean statements the formula is read from) -------------------
FIGS = {
    '10.10': ('fbits', 'Minimal vectors of the bit tower, and of Leech',
              'Counted in your browser. The first four bars list every integer vector whose reduction modulo 2 is a word of RM(1, m) and '
              'count those on the shell in the statement (y·y = 1, 1, 2, 4). The last bar is the sum of the three shapes '
              '24·2¹² + 4·C(24, 2) + 759·2⁷. The scale is logarithmic.', '',
              ['RH.CodeDescent.units_tower', 'RH.LeechLattice.leechMin_ncard', '*leech_65520']),
    '10.13': ('fhole', 'The two horizons of the hole of λ',
              'The zeros r± = M ± √(M² − a²) of r² − 2Mr + a², at M = λ/4 and a = √q/2, against λ. They meet at the Ramanujan edge '
              'λ = 2√q; for smaller λ ≥ 0 they are complex, and the dashed line is their real part M. At λ = q + 1 they are q/2 and ½.',
              '<label>q <input type="range" min="2" max="13" step="1" value="4"> <output></output></label>',
              ['RH.HeckeHoles.kerrDelta', 'RH.HeckeHoles.kerrDelta_hole']),
    '10.16': ('fsech', 'The contraction 2√q/(q + 1) = sech(½ log q)',
              'Both sides of the identity, computed separately: the line is the left side, the dots are the right side at the integers '
              'q = 1, …, 40.',
              '<label>q <input type="range" min="1" max="40" step="1" value="4"> <output></output></label>', ['*contraction_eq_sech']),
    '10.19': ('fboost', 'The boost of a Kneser step at p',
              'The step’s middle factor sends the plane’s light-cone coordinates (a, b) to (a/p, p·b). On s = a + b and τ = a − b that is '
              'the matrix shown, of rapidity log p. The picture is the unit square of (a, b), blue, and its image, red; the '
              'dashed lines are the light rays. The square’s area stays 1 and each '
              'light ray goes to itself.',
              '<label>p <select><option>2</option><option>3</option><option>5</option><option>7</option></select></label>',
              ['RH.D16Rung.boostU', 'RH.D16Rung.boostU_lorentz']),
    '10.25': ('feuler', 'The Euler factor along real x',
              'E(x) = 1/(1 − λx + px²). Its poles are at x = 1/(2r±), with r± the horizons of the hole M = λ/4, a = √p/2. When λ² < 4p the '
              'horizons are complex and there is no pole on the real line.',
              '<label>p <select><option>2</option><option selected>3</option><option>5</option><option>7</option></select></label> '
              '<label>λ/(2√p) <input type="range" min="0" max="1.6" step="0.01" value="1.15"> <output></output></label>',
              ['*euler_pole_iff_horizon', '*cover_euler']),
    '10.30': ('fcone', 'The light cone |pˢ + p¹⁻ˢ|² ≤ 4p in the s-plane',
              'Shaded: the points s = σ + it where the inequality holds, tested point by point from pˢ and p¹⁻ˢ. The drawn curve is '
              'sinh²((σ − ½) log p) = sin²(t log p), the edge given by the statement. The whole line σ = ½ is inside. For one prime the '
              'region is wider than the line, except at t = kπ/log p, where it pinches to it.',
              '<label>p <select><option>2</option><option>3</option><option>5</option><option>7</option><option>11</option></select></label>',
              ['*PairWithin', '*pairWithin_iff']),
}

LIVEDIR = P('scripts', 'notebook_live')

def live_files():
    """The live cells: scripts/notebook_live/s*.js, each calling LIVE.add(section, spec) with spec.lean the names its formula is read from."""
    out = []
    for f in sorted(os.listdir(LIVEDIR)) if os.path.isdir(LIVEDIR) else []:
        if re.match(r's[\d_]+\.js$', f):
            text = open(os.path.join(LIVEDIR, f), encoding='utf-8').read()
            adds = [m.start() for m in re.finditer(r"LIVE\.add\('", text)]
            for i, a in enumerate(adds):
                chunk = text[a:adds[i + 1] if i + 1 < len(adds) else len(text)]
                sec = re.match(r"LIVE\.add\('(\d+\.\d+)'", chunk).group(1)
                m = re.search(r"lean:\s*\[([^\]]*)\]", chunk)
                names = re.findall(r"'([^']+)'", m.group(1)) if m else []
                out.append((f, sec, names))
            if not adds:
                sys.exit('notebook: %s adds no live cell' % f)
    return out

def main():
    pic = open(P(PICTURE), encoding='utf-8').read()
    lives = live_files()
    readme = open(P('README.md'), encoding='utf-8').read()
    CLAIMS, OPEN = 'docs/record/claims.md', 'docs/record/open.md'   # README's until 2026-12-28
    # their links are written from docs/record/; the notebook wants them from the root, as README's are
    claims_md, open_md = (re.sub(r'\]\((?!https?:|#|\.\.)', '](docs/record/', open(P(*f.split('/')), encoding='utf-8').read().replace('](../../', '](/').replace('](../', '](docs/')).replace('](docs/record//', '](')
                          .replace('](docs/record/docs/', '](docs/') for f in (CLAIMS, OPEN))
    heads = [(m.group(1), m.group(2)) for m in re.finditer(r'^### (10\.\d+) (.*)$', pic, re.M)]
    if len(heads) < 33 or len(set(n for n, _ in heads)) != len(heads):
        sys.exit('notebook: expected at least 33 distinct sections 10.x, found %d' % len(heads))
    secs = [{'n': n, 't': t, 'b': blocks(section(pic, n + ' ', '### '))} for n, t in heads]
    for n in FIGS:
        if n not in dict(heads):
            sys.exit('notebook: no section %s for a graphics cell' % n)
    for f, n, names in lives:
        if n not in dict(heads):
            sys.exit('notebook: %s adds a live cell to section %s, which is not in the picture' % (f, n))
        if not names:
            sys.exit('notebook: a live cell of %s names no Lean statement' % f)

    # every name, in the order of the text
    for s in secs:
        s['stems'] = stems(s['t'] + '\n' + '\n'.join(btext(b) for b in s['b']))
        s['names'] = []                                         # (block, name, span, which use of the span, file named last before it)
        for i, b in enumerate(s['b']):
            use, recent = collections.Counter(), None
            for m in CODE.finditer(btext(b)):
                n = candidate(m.group(1))
                if n:
                    s['names'].append((i, n, m.group(0), use[m.group(0)], recent))
                use[m.group(0)] += 1
                w = PATHISH.findall(m.group(1))
                if w and '_' not in m.group(1) and ' ' not in m.group(1) and w[-1] == re.split(r'[/.]', m.group(1))[-1]:
                    recent = w[-1]
    figs = [x for f in FIGS.values() for x in f[4]] + [x for _, _, ns in lives for x in ns]
    allnames = {n for s in secs for _, n, *_ in s['names']}
    last = {n.rsplit('.', 1)[-1].lstrip('*') for n in allnames | set(figs)}
    hits = rg(last, NEAR)
    files = subprocess.run(['rg', '--no-ignore', '--hidden', '--files', '-g', '*.lean', '-g', '!.lake/*/.lake/**'] + [r for r in NEAR + FAR if os.path.isdir(P(r))],
                           cwd=ROOT, stdout=subprocess.PIPE, encoding='utf-8').stdout.split('\n')
    parts = {c for f in files for c in re.sub(r'\.lean$', '', f).split('/')}

    viewers = {f[:-5] for f in os.listdir(P('dag', 'viewer')) if f.endswith('.html')}
    def resolve(s, i, n, table, recent):
        near = stems(btext(s['b'][i]))
        best = pick(n, table.get(n.rsplit('.', 1)[-1], []), near, s['stems'], recent)
        if not namelike(n):                 # a bare word or a formula letter: only a theorem in a file or folder the section names
            best = [x for x in best if len(n) > 1 and x[1] > 1 and (x[2]['kind'] in ('theorem', 'lemma') or (x[2]['kind'] in ('def', 'abbrev') and len(n) > 3 and n[0].islower()))]
            if n in viewers or len({x[3] for x in best if x[0] > best[0][0] - 0.6}) > 1:       # a page's name; or no telling which
                return []
        return best
    is_file = lambda n: '.' not in n and n[0].isupper() and n in parts
    got, todo = {}, []
    for s in secs:
        for j, (i, n, _, _, rec) in enumerate(s['names']):
            best = resolve(s, i, n, hits, rec)
            if is_file(n) and not (best and best[0][2]['kind'] in ('theorem', 'def', 'structure', 'class') and n not in PATH_WORDS(s)):
                continue
            if best:
                got[s['n'], j] = best
            elif namelike(n) and n not in parts:
                todo.append((s, i, n, j, rec))
    far = rg({t[2].rsplit('.', 1)[-1] for t in todo}, FAR)
    missing = []
    for s, i, n, j, rec in todo:
        best = resolve(s, i, n, far, rec) or field(n)
        if best:
            got[s['n'], j] = best
        elif (s['n'], n) not in [x[:2] for x in missing]:
            missing.append((s['n'], n, [fullname(h) + ' (' + h['path'] + ')' for h in
                            (hits.get(n.rsplit('.', 1)[-1]) or far.get(n.rsplit('.', 1)[-1]) or [])[:3]]))
    # a dotted name that is a namespace, not a declaration
    dotted = sorted({n for _, n, _ in missing if '.' in n})
    if dotted:
        o = subprocess.run(['rg', '--no-ignore', '--hidden', '--no-filename', '-o', '-g', '*.lean', r'^namespace\s+(%s)\b' % '|'.join(
            re.escape(x) for x in dotted)] + [r for r in NEAR if os.path.isdir(P(r))], cwd=ROOT, stdout=subprocess.PIPE, encoding='utf-8').stdout
        spaces = {x.split()[-1] for x in o.split('\n') if x.strip()}
        missing = [x for x in missing if x[1] not in spaces]
    lost = {(a, b) for a, b, _ in missing}

    # the statements the graphics rest on
    anchors = {}
    for x in [x for f in FIGS.values() for x in f[4]] + [x for _, _, ns in lives for x in ns]:
        if True:
            c = [(h, fullname(h)) for h in hits.get(x.rsplit('.', 1)[-1].lstrip('*'), [])]
            c = [(h, u) for h, u in c if x.startswith('*') or u == x]
            c.sort(key=lambda y: (not y[0]['path'].startswith('Vendor'), y[0]['path']))
            if not c:
                sys.exit('notebook: the statement %s, which a graphics or live cell is computed from, is not on disk' % x)
            anchors[x] = c[0]

    # which declarations are in HEAD
    paths = sorted({b[0][2]['path'] for b in got.values()} | {h['path'] for h, _ in anchors.values()})
    raw = subprocess.run(['git', 'cat-file', '--batch'], cwd=ROOT, input='\n'.join('HEAD:' + p for p in paths).encode() + b'\n',
                         stdout=subprocess.PIPE).stdout
    head, k = {}, 0
    for p in paths:
        e = raw.index(b'\n', k)
        info = raw[k:e].split()
        k = e + 1
        if info[-1] == b'missing':
            head[p] = None
            continue
        size = int(info[-1])
        head[p] = {x.rstrip() for x in raw[k:k + size].decode('utf-8', 'replace').split('\n')}
        k += size + 1
    committed = lambda h: head[h['path']] is not None and h['src'].rstrip() in head[h['path']]

    # the page
    count, num, toc, body, nlive = collections.Counter(), 0, [], [], 0
    distinct = {}
    BADGE = {'ok': 'in the committed tree', 'disk': 'on disk, not yet committed', 'none': 'not found', 'lib': 'in Mathlib'}
    several, sorries = [], []
    cell = lambda cls, inner: '<div class="cell %s">%s</div>' % (cls, inner)
    def pair(s, i, n, span, k, best):
        nonlocal num
        num += 1
        note = ''
        if best:
            h, full = best[0][2], best[0][3]
            st = 'lib' if h['path'].startswith('.lake/packages/') else 'ok' if committed(h) else 'disk'
            code = statement(h)
            others = len({x[3] for x in best}) - 1
            if others and best[0][1] <= 1 and '.' not in n:
                note = ' <span class="note">one of %d declarations with this name; the section does not name its file</span>' % (others + 1)
                several.append((s['n'], n, full))
            also = sorted({x[3] for x in best if x[0] > best[0][0] - 0.6} - {full})
            if also and not note:
                note = ' <span class="note">also declared as %s; the text does not say which</span>' % esc(', '.join(also))
            if h['kind'] == 'field':
                note += ' <span class="note">a field of a structure: a hypothesis, not a theorem</span>'
            if h['kind'] == 'axiom':
                note += ' <span class="badge none">an axiom</span>'
            if has_sorry(h):
                note += ' <span class="badge none">its proof has a sorry</span>'
                sorries.append(full)
            src = '<div class="src"><b>%s</b> · %s:%d</div>' % (esc(full), esc(h['path']), h['line'])
            inp = '<pre>%s</pre>' % esc(code)
            distinct[full, h['path']] = st
        else:
            st, src = 'none', '<div class="src"><b>%s</b></div>' % esc(n)
            inp = '<pre class="muted">no declaration of this name was found on disk</pre>'
        count[st] += 1
        rd = reading(s['b'][i], span, k)
        return ('<div class="pair" data-st="%s"><div class="cell in"><span class="lab">In[%d]:=</span><div class="c">%s%s</div></div>'
                '<div class="cell out"><span class="lab">Out[%d]=</span><div class="c"><span class="rd">%s</span> '
                '<span class="badge %s">%s</span>%s</div></div></div>') % (st, num, src, inp, num, inline(rd, True), st, BADGE[st], note)

    def figure(n):
        fid, title, cap, ctl, names = FIGS[n]
        lean = ''.join('<div class="src"><b>%s</b> · %s:%d</div><pre>%s</pre>' % (esc(anchors[x][1]), esc(anchors[x][0]['path']),
                       anchors[x][0]['line'], esc(statement(anchors[x][0]))) for x in names)
        return cell('gfx', '<span class="lab">Graphics</span><div class="c" id="%s"><h3>%s</h3><div class="ctl">%s</div>'
                    '<div class="plot"></div><div class="val mono"></div><p class="note">%s</p>'
                    '<details class="lean"><summary>The Lean statements this is computed from</summary>%s</details></div>'
                    % (fid, esc(title), ctl, esc(cap), lean))

    def group(sid, num_, title, inner, info='', op=False):
        toc.append('<a href="#%s"><span class="tn">%s</span><span>%s</span></a>' % (sid, esc(num_), inline(title)))
        body.append('<details class="sec" id="%s"%s><summary><span class="sn">%s</span><h2>%s</h2><span class="info">%s</span></summary>'
                    '%s</details>' % (sid, ' open' if op else '', esc(num_), inline(title), info, inner))

    group('s1', '1', 'The picture on one page', ''.join(cell('text', bhtml(b)) for b in blocks(section(pic, '1. '))))
    for s in secs:
        c0, out, by = collections.Counter(count), [], collections.defaultdict(list)
        seen = set()                                            # a declaration has one pair in a section, at its first use
        for j, (i, n, span, k, _) in enumerate(s['names']):
            best = got.get((s['n'], j))
            key = best[0][3] if best else n
            if (best or (s['n'], n) in lost) and key not in seen:
                seen.add(key)
                by[i].append((n, span, k, best))
        if s['n'] in FIGS:
            out.append(figure(s['n']))
        for k, _ in enumerate([x for x in lives if x[1] == s['n']]):
            num += 1
            nlive += 1
            out.append('<div class="lpair" data-sec="%s" data-k="%d" data-n="%d"></div>' % (s['n'], k, num))
        for i, b in enumerate(s['b']):
            out.append(cell('text', bhtml(b)))
            if by[i]:
                out.append('<div class="pairs">%s</div>' % ''.join(pair(s, i, *x) for x in by[i]))
        d = count - c0
        info = '%d statements' % sum(d.values()) + (', %d not yet committed' % d['disk'] if d['disk'] else '') + (
            ', %d not found' % d['none'] if d['none'] else '') + (' · graphics' if s['n'] in FIGS else '') + (
            ' · live' if any(x[1] == s['n'] for x in lives) else '')
        group('s' + s['n'].replace('.', '-'), s['n'], s['t'], ''.join(out), info, s['n'] == '10.1')

    # the claims, cut at that page's own labels "*Proved:*", "*Not proved:*", "*Claim:*", "*Conjecture:*", "*Observation ...:*"
    claims = [b for b in blocks(section(claims_md, 'What we claim this implies'))]
    items = [b for b in claims if b[0] == 'ol']
    if [b[2] for b in items] != [str(i + 1) for i in range(len(items))] or not items:
        sys.exit('notebook: the numbered claims of %s were not read in order' % CLAIMS)
    MARK = re.compile(r'(?=\*(?:Proved|Not proved|Claim|Conjecture|Observation, not a theorem):\*)')
    ch, pre, post = [], [b for b in claims[:claims.index(items[0])]], [b for b in claims[claims.index(items[-1]) + 1:]]
    for b in items:
        ps = [x.strip() for x in MARK.split(b[1]) if x.strip()]
        rows = ''.join('<p class="%s">%s</p>' % ('pv' if x.startswith('*Proved:*') else 'np' if x.startswith('*Not proved:*') else 'cl' if MARK.match(x) else 'hd', inline(x)) for x in ps)
        ch.append(cell('text claim', '<span class="lab">%s</span><div class="c">%s</div>' % (b[2], rows)))
    group('claims', 'C', 'What we claim this implies', ''.join(cell('text', bhtml(b)) for b in pre) + ''.join(ch) +
          ''.join(cell('text', bhtml(b)) for b in post), '%d claims · %s' % (len(items), CLAIMS), True)
    opn = blocks(section(open_md, 'The list'))
    nopen = sum(b[0] == 'li' for b in opn)
    if not nopen:
        sys.exit('notebook: %s has no list under "The list"' % OPEN)
    group('open', 'O', 'What is open', ''.join(cell('text', bhtml(b)) for b in opn), '%d items · %s' % (nopen, OPEN), True)

    lead = blocks(readme[re.search(r'^# .*$', readme, re.M).end():])[:2]
    css = open(P('scripts', 'towerbenchview.py'), encoding='utf-8').read()
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    figlinks = ' · '.join('<a href="#%s">%s</a>' % (f[0], esc(f[1])) for f in FIGS.values())
    dc = collections.Counter(distinct.values())
    stat = ('%d sections, %d In/Out cells: %d in the committed tree, %d on disk and not yet committed, %d in Mathlib, %d not found. A theorem named in '
            'two sections has a cell in each; %d different declarations are quoted.'
            % (len(secs), sum(count.values()), count['ok'], count['disk'], count['lib'], count['none'], len(distinct)))
    stat += ' %d live cells in %d sections: In is the computation, Out a Manipulate with its sliders, computed in your browser from the Lean definitions and tested against the theorem.' % (
        nlive, len({x[1] for x in lives}))
    lean = {x: {'p': h['path'], 'l': h['line'], 's': statement(h)} for x, (h, _) in anchors.items()}
    js = ''.join(open(os.path.join(LIVEDIR, f), encoding='utf-8').read() + '\n' for f in ['_lib.js', '_runtime.js']) + \
        'const LEAN = ' + json.dumps(lean, ensure_ascii=False).replace('</', '<\\/') + ';\n' + \
        ''.join(open(os.path.join(LIVEDIR, f), encoding='utf-8').read() + '\n' for f in sorted({x[0] for x in lives}))
    page = PAGE
    for a, b in (('__CSS__', css), ('__TOC__', ''.join(toc)), ('__LEAD__', ''.join(bhtml(b) for b in lead)), ('__STAT__', esc(stat)),
                 ('__FIGS__', figlinks), ('__PIC__', PICTURE), ('__BODY__', '\n'.join(body)), ('__LIVE__', js)):
        page = page.replace(a, b, 1)
    dest = P('dag', 'viewer', 'notebook.html')
    with open(dest, 'w', encoding='utf-8') as f:
        f.write(page)
    print('notebook: %d sections, %d cells: %d committed, %d uncommitted, %d in Mathlib, %d not found (%d different declarations: %d '
          'committed, %d uncommitted); %d graphics, %d claims, %d open items; wrote dag/viewer/notebook.html (%d KB)'
          % (len(secs), sum(count.values()), count['ok'], count['disk'], count['lib'], count['none'], len(distinct), dc['ok'], dc['disk'], len(FIGS), len(items), nopen,
             os.path.getsize(dest) // 1024))
    print('notebook: %d live cells in %d sections' % (nlive, len({x[1] for x in lives})))
    if '--names' in sys.argv:
        print('\nnot found:')
        for a, n, near in missing:
            print(' ', a, n, ('  [same last name: ' + '; '.join(near) + ']') if near else '')
        print('\nchosen among several, file not named in the section:')
        for x in several:
            print('  %s %s -> %s' % x)
        print('\ntied on the evidence of the text:')
        nm = {s['n']: s['names'] for s in secs}
        for (a, j), b in got.items():
            n = nm[a][j][1]
            t = {x[3]: x[2]['path'] for x in b if x[0] > b[0][0] - 0.6}
            if len(t) > 1:
                print(' ', a, n, '->', b[0][3], '| also', [u for u in t if u != b[0][3]][:4])
        print('\nsorry in the declaration:', sorries)
        print('\npassed over:')
        for s in secs:
            print(' ', s['n'], ' '.join(sorted({x[1] for j, x in enumerate(s['names']) if (s['n'], j) not in got and (s['n'], x[1]) not in lost})))
        print('\nbare words read as theorems or definitions:')
        for (a, j), b in got.items():
            if not namelike(nm[a][j][1]):
                print(' ', a, nm[a][j][1], '->', b[0][3], b[0][2]['kind'])


def PATH_WORDS(s):
    """Capitalised names the section uses as files or folders: inside a path, or as a whole span in a "Read" paragraph."""
    if 'pw' not in s:
        w = set()
        for b in s['b']:
            t = btext(b)
            for m in CODE.finditer(t):
                if '/' in m.group(1) or re.match(r'(Read|Still to read|Beside|Not yet read)', t):
                    w |= set(PATHISH.findall(m.group(1)))
            for m in re.finditer(r'\(((?:`[A-Z]\w*`(?:, | and )?)+)\)', t):       # (`FileA`, `FileB`) after a heading phrase
                w |= set(PATHISH.findall(m.group(1)))
        s['pw'] = w
    return s['pw']


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Notebook: the proofs</title>
__CSS__
<style>
#nb{display:grid;grid-template-columns:290px minmax(0,1fr);max-width:1360px;margin:0 auto}
#toc{position:sticky;top:46px;align-self:start;height:calc(100vh - 46px);overflow-y:auto;padding:14px 8px 30px 14px;border-right:1px solid var(--line);font-size:12.5px;line-height:1.35}
#toc a{display:grid;grid-template-columns:42px 1fr;padding:4px 6px;border-radius:6px;color:var(--ink)} #toc a:hover{background:var(--soft);text-decoration:none}
#toc .tn{color:var(--muted);font-family:var(--mono);font-size:11.5px} #toc code{font-size:11.5px}
main{max-width:none;margin:0;padding:18px 22px 80px;min-width:0}
code{font-family:var(--mono);font-size:.88em;background:var(--soft);border-radius:4px;padding:0 3px;overflow-wrap:anywhere}
.cell{position:relative;padding:3px 20px 3px 78px;margin:3px 0;min-width:0}
.cell::after{content:"";position:absolute;right:4px;top:3px;bottom:3px;width:6px;border:1px solid var(--edge);border-left:0}
.cell:hover::after{border-color:var(--accent)}
.cell p{margin:4px 0} .cell ul,.cell ol{margin:2px 0;padding-left:20px}
.cell table{table-layout:fixed} .cell td,.cell th{text-align:left;vertical-align:top;overflow-wrap:anywhere}
.lab{position:absolute;left:0;top:7px;width:70px;text-align:right;font:11px var(--mono);color:var(--accent);white-space:nowrap}
.title h1{font-size:30px;margin:6px 0 2px;line-height:1.2} .title p{color:var(--muted)}
details.sec{position:relative;border-top:1px solid var(--line);margin:0;padding:0 14px 0 0;scroll-margin-top:52px}
details.sec[open]{padding-bottom:14px}
details.sec[open]::after{content:"";position:absolute;right:2px;top:12px;bottom:10px;width:7px;border:1px solid var(--edge);border-left:0}
details.sec>summary{display:grid;grid-template-columns:66px minmax(0,1fr) auto;gap:12px;align-items:baseline;cursor:pointer;padding:9px 6px 9px 0;list-style:none}
details.sec>summary::-webkit-details-marker{display:none}
details.sec>summary h2{font-size:17px;margin:0;color:var(--hi);line-height:1.35} details.sec>summary:hover h2{text-decoration:underline}
.sn{font:12px var(--mono);color:var(--muted);text-align:right} .sn::before{content:"▸ "} details[open]>summary .sn::before{content:"▾ "}
.info{font-size:12px;color:var(--muted);white-space:nowrap}
.pairs{margin:6px 0 12px} .pair{margin:0 0 8px;border-radius:6px}
.in{background:var(--panel);border:1px solid var(--line);border-radius:6px 6px 0 0;margin:0}
.out{border:1px solid var(--line);border-top:0;border-radius:0 0 6px 6px;margin:0;font-size:14px}
.in .lab{color:var(--matter)} .out .lab{color:var(--hi)}
pre{margin:2px 0 4px;font:12.5px/1.45 var(--mono);white-space:pre;overflow-x:auto}
.src{font:11px var(--mono);color:var(--muted);overflow-wrap:anywhere;padding-top:3px} .src b{color:var(--ink)}
.badge{display:inline-block;font-size:11px;line-height:1.5;padding:0 7px;border-radius:9px;border:1px solid;white-space:nowrap}
.badge.ok{color:#2f7d4f} .badge.lib{color:var(--muted)} .badge.disk{color:var(--photon)} .badge.none{color:var(--hi)}
.gfx{margin:8px 0} .gfx .c{background:var(--panel);border:1px solid var(--line);border-radius:6px;padding:10px 14px;scroll-margin-top:60px}
.gfx h3{font-size:15px;margin:0 0 6px} .ctl{display:flex;gap:16px;flex-wrap:wrap;font-size:13px;align-items:center} .ctl input{vertical-align:middle}
.plot svg{max-width:680px;margin:6px 0} .plot text{font:11px var(--sans);fill:var(--muted)} .plot text.k{fill:var(--ink)}
.val{white-space:pre-wrap;color:var(--ink)} .lean summary{font-size:12.5px;color:var(--muted);cursor:pointer}
.claim .hd,.claim .hd+.hd{font-size:15px} .claim .pv{border-left:3px solid #2f7d4f;padding-left:10px} .claim .cl{border-left:3px solid var(--photon);padding-left:10px} .claim .np{border-left:3px solid var(--line);padding-left:10px}
.tools{display:flex;gap:8px;flex-wrap:wrap;align-items:center;font-size:13px} .tools input{font:13px var(--sans);padding:5px 8px;border:1px solid var(--line);border-radius:6px;background:var(--panel);color:var(--ink);width:230px;max-width:100%}
.hide{display:none!important}
.lpair{margin:10px 0 12px} .lpair .in{background:var(--soft)}
.wl{font:12.5px/1.5 var(--mono);color:var(--ink);white-space:pre-wrap;margin:2px 0}
.mani{padding:8px 4px 6px} .mani h3{font-size:15px;margin:0 0 6px}
.mctl{display:grid;grid-template-columns:auto minmax(140px,280px) 64px 34px;gap:6px 10px;align-items:center;font-size:13px;margin:4px 0 6px;
  padding:8px 10px;background:var(--soft);border:1px solid var(--line);border-radius:6px;width:max-content;max-width:100%}
.mctl .mrow{display:contents} .mctl input[type=range]{width:100%} .mctl select{grid-column:span 3;justify-self:start}
.mlab{font:12.5px var(--mono);color:var(--ink);text-align:right} .mval{font-size:12.5px;color:var(--ink)}
.mplay{font-size:11px;line-height:1;padding:3px 6px;border:1px solid var(--line);border-radius:5px;background:var(--panel);color:var(--ink);cursor:pointer}
.mrows{display:grid;grid-template-columns:max-content 1fr;gap:2px 14px;font-size:13px;margin:4px 0} .mrows span{color:var(--muted)} .mrows b{font:500 12.5px var(--mono);overflow-wrap:anywhere}
.mcheck{font-size:13px;margin:4px 0} .ok{color:#2f7d4f} .bad{color:var(--hi)}
@media (max-width:900px){#nb{display:block} #toc{position:static;height:auto;max-height:230px;border-right:0;border-bottom:1px solid var(--line)}
 main{padding:12px 8px 60px} .cell{padding-left:12px} .lab{position:static;display:block;text-align:left;width:auto} details.sec>summary{grid-template-columns:56px minmax(0,1fr)} .info{grid-column:2}}
@media print{#toc,header,.tools{display:none} #nb{display:block}}
</style>
</head>
<body>
<header>
  <h1>Notebook</h1>
  <nav class="sec"><a href="#s1">The picture</a><a href="#s10-1">The proofs</a><a href="#claims">The claims</a><a href="#open">What is open</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="overview.html">Overview</a><a href="torus.html">Holes, tori and ζ</a><a href="physics.html">The physics</a><a href="shtuka.html">Shtuka</a><a href="codes.html">Codes</a><a href="kerr.html">Kerr</a><a href="loops.html">Loops</a><a href="zeros.html">Zeros</a><a href="routes.html">Routes</a><a href="graph.html#/live">Statement graph</a></nav></details>
</header>
<div id="nb">
<nav id="toc" aria-label="Contents">__TOC__</nav>
<main>
<div class="cell title"><h1>Unified Field Lean</h1><p>The proofs, as a notebook</p></div>
<div class="cell text">__LEAD__<p class="note">These paragraphs are the first lines of README.md.</p></div>
<div class="cell text"><p class="note"><b>What is on this page.</b> <b>In</b> is a statement copied from the Lean source when the page was
written: a theorem up to its proof, a definition with its body. Hypotheses that a file declares once for many theorems with
<code>variable</code> are not repeated in the cell; open the file to see them. <b>Out</b> is the sentence of the picture
(<code>__PIC__</code>) that names the theorem. The badge says only where the statement is (files under
<code>.lake</code>, such as <code>.lake/ym_gap</code>, are ignored by git, so theirs says not yet committed): this page did not run Lean, so it is not a
check of the proofs. The graphics are computed in your browser from formulas in the Lean statements listed under each one: pictures of
the definitions, not receipts and not statuses. The claims and the open list are copied from <code>docs/record/claims.md</code> and <code>docs/record/open.md</code>.</p>
<p class="note">__STAT__</p>
<p class="note">Graphics: __FIGS__</p>
<div class="tools"><button id="all">Open all sections</button><button id="none">Close all</button>
<input id="q" type="search" placeholder="Find a theorem name or a word" aria-label="Find in the In/Out cells">
<select id="st" aria-label="Show statements"><option value="">all statements</option><option value="ok">in the committed tree</option><option value="disk">not yet committed</option><option value="lib">in Mathlib</option><option value="none">not found</option></select>
<span id="hits" class="muted"></span></div></div>
__BODY__
</main>
</div>
<script>
const $ = id => document.getElementById(id), secs = [...document.querySelectorAll('details.sec')];
$('all').onclick = () => secs.forEach(d => d.open = true);
$('none').onclick = () => secs.forEach(d => d.open = false);
function go() { const h = decodeURIComponent(location.hash.slice(1)), e = h && $(h); if (!e) return; const d = e.closest('details.sec'); if (d) d.open = true; e.scrollIntoView(); }
addEventListener('hashchange', go);
document.addEventListener('click', e => { const a = e.target.closest('a[href^="#"]'); if (a && a.getAttribute('href') === location.hash) go(); });
const pairs = [...document.querySelectorAll('.pair')];
let timer = null;
function filter() {
  const q = $('q').value.trim().toLowerCase(), st = $('st').value, on = !!(q || st); let n = 0;
  pairs.forEach(p => { const ok = (!st || p.dataset.st === st) && (!q || p.textContent.toLowerCase().includes(q)); p.classList.toggle('hide', !ok); if (ok) n++; });
  secs.forEach(d => { const any = d.querySelector('.pair:not(.hide)'); d.classList.toggle('hide', on && !any); if (on && any) d.open = true;
    d.querySelectorAll('.cell.text,.cell.gfx,.lpair').forEach(c => c.classList.toggle('hide', on)); });
  $('hits').textContent = on ? n + ' of ' + pairs.length + ' cells' : '';
}
$('q').addEventListener('input', () => { clearTimeout(timer); timer = setTimeout(filter, 200); }); $('st').addEventListener('change', filter);

// ---- graphics: every number below is computed here from the formula in the caption ----
__LIVE__
function fig(id, draw) { const e = $(id), c = [...e.querySelectorAll('.ctl input,.ctl select')], run = () => { const [svg, val, out] = draw(...c.map(x => +x.value));
  e.querySelector('.plot').innerHTML = svg; e.querySelector('.val').textContent = val; const o = e.querySelector('output'); if (o) o.textContent = out; };
  c.forEach(x => x.addEventListener('input', run)); run(); }

fig('fhole', q => { // zeros of r^2 - 2Mr + a^2 at M = lam/4, a = sqrt(q)/2
  const a = Math.sqrt(q) / 2, edge = 2 * Math.sqrt(q), top = q + 2, D = l => (l / 4) ** 2 - a * a, r = (l, s) => l / 4 + s * Math.sqrt(D(l));
  const P = plot(0, top, 0, r(top, 1) * 1.05, 'λ', 'r'), xs = [edge, ...range(edge, top, 240).slice(1)], y1 = r(top, 1) * 1.05;
  D(edge); const safe = (l, s) => l / 4 + s * Math.sqrt(Math.max(0, D(l)));
  P.line([[edge, 0], [edge, y1]], 'var(--photon)', 1.5, '4 4').line([[0, 0], [edge, edge / 4]], 'var(--muted)', 1.5, '5 4')
   .line(xs.map(l => [l, safe(l, 1)]), 'var(--hi)', 2.5).line(xs.map(l => [l, safe(l, -1)]), 'var(--matter)', 2.5)
   .dot(q + 1, safe(q + 1, 1), 'var(--hi)').dot(q + 1, safe(q + 1, -1), 'var(--matter)').dot(edge, edge / 4, 'var(--photon)')
   .text(edge, y1, '2√q', 'end', -5, 14).text(q + 1, safe(q + 1, 1), 'r₊', 'end', -8, -4).text(q + 1, safe(q + 1, -1), 'r₋', 'end', -8, -6);
  return [P.svg('Horizons against λ'), `edge 2√q = ${f3(edge)}     at λ = q + 1 = ${q + 1}:  r₊ = ${f3(safe(q + 1, 1))},  r₋ = ${f3(safe(q + 1, -1))},  4r₊r₋ = ${f3(4 * safe(q + 1, 1) * safe(q + 1, -1))}`, q]; });

fig('feuler', (p, k) => { // 1/(1 - lam x + p x^2), poles at 1/(2 r±)
  const lam = 2 * Math.sqrt(p) * k, d = (lam / 4) ** 2 - p / 4, E = x => 1 / (1 - lam * x + p * x * x), real = d >= 0;
  const rr = real ? [lam / 4 + Math.sqrt(d), lam / 4 - Math.sqrt(d)] : [], poles = rr.map(r => 1 / (2 * r)), x1 = Math.max(1.2, ...poles.map(x => x * 1.15));
  const P = plot(-0.4, x1, -12, 12, 'x', 'E(x)'), cuts = [-0.4, ...poles.slice().sort((a, b) => a - b), x1];
  for (let i = 0; i + 1 < cuts.length; i++) if (cuts[i + 1] - cuts[i] > 1e-6) P.line(range(cuts[i], cuts[i + 1], 400).slice(i ? 1 : 0, i + 2 < cuts.length ? 400 : 401).map(x => [x, E(x)]), 'var(--accent)');
  P.line([[-0.4, 0], [x1, 0]], 'var(--edge)', 1); poles.forEach((x, i) => P.line([[x, -12], [x, 12]], i ? 'var(--matter)' : 'var(--hi)', 1.5, '4 4').text(x, i ? -11 : 11, i ? '1/(2r₋)' : '1/(2r₊)', 'start', 4, 0));
  return [P.svg('Euler factor'), `λ = ${f3(lam)}, 2√p = ${f3(2 * Math.sqrt(p))}\n` + (real ? `r₊ = ${f3(rr[0])}, r₋ = ${f3(rr[1])};  poles x = ${f3(poles[0])}, ${f3(poles[1])};  1 − λx + px² there: ${poles.map(x => (Math.abs(1 - lam * x + p * x * x)).toExponential(0)).join(', ')}`
    : `complex horizons ${f3(lam / 4)} ± ${f3(Math.sqrt(-d))} i: no pole on the real line`), k.toFixed(2)]; });

fig('fboost', p => { // (a, b) -> (a/p, p b); on s = a + b, tau = a - b: [[cosh, -sinh], [-sinh, cosh]], rapidity log p
  const R = p + .6, lo = -1.2, hw = (R - lo) * 572 / 270 / 2, P = plot(-hw + 1, hw + 1, lo, R, 's = a + b', '−τ = b − a'), eta = Math.log(p), c = Math.cosh(eta), h = Math.sinh(eta);
  const sq = [[0, 0], [1, 0], [1, 1], [0, 1]], to = ([a, b]) => [a + b, b - a], im = sq.map(([a, b]) => [a / p, p * b]);
  const poly = (q, col) => { const t = q.map(to); P.raw(`<polygon points="${t.map(v => P.X(v[0]) + ',' + P.Y(v[1])).join(' ')}" fill="${col}" fill-opacity=".22" stroke="${col}" stroke-width="2"/>`); };
  P.line([[-R * 3, R * 3], [R * 3, -R * 3]], 'var(--photon)', 1, '4 4').line([[-R * 3, -R * 3], [R * 3, R * 3]], 'var(--photon)', 1, '4 4'); poly(sq, 'var(--matter)'); poly(im, 'var(--hi)');
  const area = Math.abs(im[1][0] * im[3][1] - im[1][1] * im[3][0]);
  return [P.svg('Boost of the unit square'), `rapidity log ${p} = ${f3(eta)}\n(s, τ) ↦ (  ${f3(c)} s − ${f3(h)} τ ,  −${f3(h)} s + ${f3(c)} τ  ),  τ = a − b\ncosh log p = (p + 1/p)/2 = ${f3((p + 1 / p) / 2)},  sinh log p = (p − 1/p)/2 = ${f3((p - 1 / p) / 2)},  cosh² − sinh² = ${f3(c * c - h * h)},  area of the image = ${f3(area)}`]; });

fig('fcone', p => { // |p^s + p^(1-s)|^2 <= 4p
  const L = Math.log(p), T = 3 * Math.PI / L, x0 = -1, x1 = 2, N = 150, M = 210, P = plot(x0, x1, 0, T, 'σ = Re s', 't = Im s', {h: 400}); let cells = '';
  const inside = (s, t) => { const A = Math.exp(L * s), B = Math.exp(L * (1 - s)), re = (A + B) * Math.cos(t * L), im = (A - B) * Math.sin(t * L); return re * re + im * im <= 4 * p; };
  for (let j = 0; j < M; j++) { let a = -1; for (let i = 0; i <= N; i++) { const on = i < N && inside(x0 + (x1 - x0) * (i + .5) / N, T * (j + .5) / M);
    if (on && a < 0) a = i; if (!on && a >= 0) { const X0 = P.X(x0 + (x1 - x0) * a / N), X1 = P.X(x0 + (x1 - x0) * i / N), Y1 = P.Y(T * (j + 1) / M), Y0 = P.Y(T * j / M); cells += `<rect x="${X0.toFixed(1)}" y="${Y1.toFixed(1)}" width="${(X1 - X0).toFixed(1)}" height="${(Y0 - Y1 + .4).toFixed(1)}"/>`; a = -1; } } }
  P.raw(`<g fill="var(--matter)" fill-opacity=".28">${cells}</g>`); const ts = range(0, T, 600), w = t => Math.asinh(Math.abs(Math.sin(t * L))) / L;
  P.line(ts.map(t => [.5 + w(t), t]), 'var(--matter)', 1.5).line(ts.map(t => [.5 - w(t), t]), 'var(--matter)', 1.5).line([[.5, 0], [.5, T]], 'var(--hi)', 2).text(.5, T, 'Re s = ½', 'start', 6, 14);
  return [P.svg('Light cone region'), `p = ${p}: widest half-width arsinh(1)/log p = ${f3(Math.asinh(1) / L)}, pinched at t = kπ/log p = ${[0, 1, 2, 3].map(k => f3(k * Math.PI / L)).join(', ')}`]; });

fig('fbits', () => { // Construction A of RM(1, m): y in Z^(2^m), y mod 2 a word a0 + a.x; count the shell y.y = N
  const count = (m, N) => { const n = 1 << m, words = new Set(); for (let w = 0; w < 2 * n; w++) { let k = 0; for (let x = 0; x < n; x++) { let b = w & 1, v = (w >> 1) & x; while (v) { b ^= v & 1; v >>= 1; } k |= b << x; } words.add(k); }
    const go = (i, left, bits) => { if (i === n) return left === 0 && words.has(bits) ? 1 : 0; let t = 0; for (let v = 0; v * v <= left; v++) t += (v ? 2 : 1) * go(i + 1, left - v * v, bits | (v & 1) << i); return t; }; return go(0, N, 0); };
  const c = [[0, 1], [1, 1], [2, 2], [3, 4]].map(([m, N]) => count(m, N)), sh = [24 * 2 ** 12, 4 * 24 * 23 / 2, 759 * 2 ** 7], leech = sh[0] + sh[1] + sh[2];
  const v = [...c, leech], nm = ['ℤ', 'ℤ²', 'D₄', 'E₈', 'Leech'], W = 640, H = 280, y = x => 240 - 205 * Math.log10(x) / 5.6; let s = '';
  for (let e = 0; e <= 5; e++) s += `<line x1="60" x2="620" y1="${y(10 ** e)}" y2="${y(10 ** e)}" stroke="var(--grid)"/><text x="54" y="${y(10 ** e) + 4}" text-anchor="end">10${'⁰¹²³⁴⁵'[e]}</text>`;
  v.forEach((x, i) => { const X = 85 + i * 108; s += `<rect x="${X}" y="${y(x)}" width="64" height="${240 - y(x)}" rx="2" fill="${i < 4 ? 'var(--matter)' : 'var(--photon)'}"/><text class="k" x="${X + 32}" y="${y(x) - 6}" text-anchor="middle">${x}</text><text class="k" x="${X + 32}" y="258" text-anchor="middle">${nm[i]}</text><text x="${X + 32}" y="273" text-anchor="middle">rank ${[1, 2, 4, 8, 24][i]}</text>`; });
  return [`<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Minimal vector counts">${s}</svg>`, `counted: ${c.join(', ')}\n${sh.join(' + ')} = ${leech} = ${leech / 65520} · 65520`]; });

fig('fsech', q => { // 2 sqrt q/(q+1) against sech((log q)/2)
  const l = x => 2 * Math.sqrt(x) / (x + 1), r = x => 1 / Math.cosh(Math.log(x) / 2), P = plot(1, 40, 0, 1.05, 'q', 'contraction');
  P.line(range(1, 40, 400).map(x => [x, l(x)]), 'var(--accent)'); for (let k = 1; k <= 40; k++) P.dot(k, r(k), 'var(--matter)', 2.4); P.dot(q, l(q), 'var(--hi)', 5);
  return [P.svg('Contraction against q'), `2√q/(q + 1) = ${l(q).toFixed(6)}     sech(½ log q) = ${r(q).toFixed(6)}     ½ log q = ${f3(Math.log(q) / 2)}`, q]; });
liveAll();
go();
</script>
</body>
</html>
"""

if __name__ == '__main__':
    main()
    import viewer_nav  # the one Pages menu, on this page as on the others
    viewer_nav.main()
