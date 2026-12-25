#!/usr/bin/python3
"""stage.py: copy the import cone of project-05's `iocLeB` (P.M69823) and `uniformCondition_12` (P.M19069), the modules of
`cone.txt`, from the release archives (read in memory by release.py; nothing is unpacked) to
`Ports/AlpogeP05/AlpogeP05/<release path>`, e.g. `P/M69823.lean` to `Ports/AlpogeP05/AlpogeP05/P/M69823.lean`.
Writes `MANIFEST.sha256` (the sha256 of every source text as in the archive) and `upstream_*` (project-05's lakefile,
toolchain and manifest). Run from the repository root:

    /usr/bin/python3 -I intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py

The transforms, each marked `-- PORT:` in the file:
  (a) an import of `P.*` or `Q.*` becomes an import of `AlpogeP05.P.*` / `AlpogeP05.Q.*` (a trailing `-- PORT:` names the
      release module);
  (b) the file's declarations are wrapped in `namespace AlpogeP05 … end AlpogeP05`. The release's codes (`w357961`, …) are
      also the codes of Ports/AlpogeZeros (project-zeros, another project of the same release, at the root, with other text
      for 1,775 of these modules), and `Vendor.lean` imports everything. The namespace line goes after the imports, and after
      the file's first command when that is an anonymous section line (`@[expose] public section`, `noncomputable section`).
      The file's scopes are tracked from there: sections and namespaces the file leaves open are closed before
      `end AlpogeP05`, and an `end` that closes a scope opened before the namespace line gets `end AlpogeP05` before it;
  (c) `_root_.w357961.` (44 declarations, meant for the top-level framework namespace) becomes `_root_.AlpogeP05.w357961.`.
      Every other `_root_.` stays: they name Mathlib lemmas (`_root_.map_smul`, …), and the one declaration,
      `private theorem _root_.Filter.Tendsto.w029257` (P.M96634), extends Mathlib's `Filter.Tendsto` for dot notation
      (`h.w029257`); being private, its name carries the module and cannot clash. `Real.w677320` (P.M17746) is declared in
      `namespace w357961.w791443`, so it is `…w791443.Real.w677320` (the structure `w791443.Real`) and moves with the rest.

`unstage(text)` undoes (a)–(c) and the header; `check` (run at the end) asserts that it gives back every source text.
"""
import hashlib, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
REC = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import release

DEST = 'Ports/AlpogeP05/AlpogeP05'
NSNAME = 'AlpogeP05'
TSV = 'intake/raw/plans_2026-12-19/mordell_weil/upstream/sutherland/project05_logmax_closure.tsv'

IMP = re.compile(r'^(\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?)((?:P|Q)\.[\w.]+)(\s*)$')
TOPIMP = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s')
SEC = re.compile(r'^(?:@\[expose\]\s+)?(?:public\s+)?(?:noncomputable\s+)?section(?:\s+([^\s-]\S*))?\s*(?:--.*)?$')
NS = re.compile(r'^namespace\s+(\S+)\s*(?:--.*)?$')
END = re.compile(r'^end(?:\s+([^\s-]\S*))?\s*(?:--.*)?$')
ROOTFIX = re.compile(r'_root_\.w357961\.')

HEAD = ('-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland\'s release, `Arithmetic_part{{6,7}}of14`):\n'
        '-- `src/{rel}`, readable `{readable}`.\n'
        '-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by\n'
        '-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.\n')
NSLINE = f'namespace {NSNAME}  -- PORT: every name of this file is under `{NSNAME}` (the release codes are Ports/AlpogeZeros\'s too)'
ENDLINE = f'end {NSNAME}  -- PORT: see the namespace line'
REOPEN = f'namespace {NSNAME}  -- PORT: reopened after their `end` of a scope opened before the namespace line'
CLOSE_SEC = f'end{{}}  -- PORT: closes a section their file leaves open, before `end {NSNAME}`'
CLOSE_NS = f'end {{}}  -- PORT: closes a namespace their file leaves open, before `end {NSNAME}`'
ROOTWHY = (f'-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `{NSNAME}.w357961`')
IMPMARK = '  -- PORT: their `{}`'


def comment_start_flags(lines):
    """For each line, whether it begins inside a block comment or a string literal."""
    flags, depth, instr = [], 0, False
    for l in lines:
        flags.append(depth > 0 or instr)
        i, n = 0, len(l)
        while i < n:
            c = l[i]
            if instr:
                if c == '\\':
                    i += 2
                    continue
                if c == '"':
                    instr = False
                i += 1
                continue
            if depth > 0:
                if l.startswith('/-', i):
                    depth += 1
                    i += 2
                elif l.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
                continue
            if l.startswith('--', i):
                break
            if l.startswith('/-', i):
                depth += 1
                i += 2
                continue
            if c == '"':
                instr = True
                i += 1
                continue
            if c == "'" and i + 2 < n and l[i + 2] == "'" and l[i + 1] != '\\':
                i += 3
                continue
            if c == "'" and i + 3 < n and l[i + 1] == '\\' and l[i + 3] == "'":
                i += 4
                continue
            i += 1
    return flags


def transform(text, rel, readable):
    lines = text.split('\n')
    flags = comment_start_flags(lines)
    out = []
    i = 0
    is_module = lines[0].strip() == 'module'
    if is_module:
        out.append(lines[0])
        i = 1
    out.extend(HEAD.format(rel=rel, readable=readable).rstrip('\n').split('\n'))
    # the header: imports, blank lines and comments
    n = len(lines)
    last_imp = i - 1
    j = i
    while j < n:
        l = lines[j]
        s = l.strip()
        if not flags[j] and TOPIMP.match(l):
            last_imp = j
        elif s == '' or flags[j] or s.startswith('--') or s.startswith('/-'):
            pass
        else:
            break
        j += 1
    # lines up to and including the last import, with imports renamed
    for k in range(i, last_imp + 1):
        l = lines[k]
        g = IMP.match(l) if not flags[k] else None
        if g:
            l = f'{g.group(1)}{NSNAME}.{g.group(2)}{IMPMARK.format(g.group(2))}'
        out.append(l)
    # first command after the imports
    k = last_imp + 1
    while k < n and (lines[k].strip() == '' or flags[k] or lines[k].strip().startswith('--')
                     or (lines[k].strip().startswith('/-') and not lines[k].strip().startswith('/--'))):
        k += 1
    if k >= n:
        # imports only: nothing to wrap
        out.extend(lines[last_imp + 1:])
        return '\n'.join(out), {'wrapped': False}
    stack = []  # ('sec', name) | ('ns', component) | ('wrap', None)
    body_start = last_imp + 1
    if SEC.match(lines[k]):
        out.extend(lines[body_start:k + 1])
        stack.append(('sec', SEC.match(lines[k]).group(1)))
        out.append('')
        out.append(NSLINE)
        body_start = k + 1
    else:
        out.extend(lines[body_start:k])
        out.append(NSLINE)
        out.append('')
        body_start = k
    stack.append(('wrap', None))
    info = {'wrapped': True, 'closed_secs': 0, 'closed_ns': 0, 'end_before_outer': 0, 'reopened': 0, 'rootfix': 0}
    wrapped = True
    for k in range(body_start, n):
        l = lines[k]
        if flags[k]:
            out.append(l)
            continue
        if not wrapped and l.strip() and not l.strip().startswith('--'):
            out.append(REOPEN)
            stack.append(('wrap', None))
            wrapped = True
            info['reopened'] += 1
        g = NS.match(l)
        if g:
            for p in g.group(1).split('.'):
                stack.append(('ns', p))
            out.append(l)
            continue
        g = SEC.match(l)
        if g:
            stack.append(('sec', g.group(1)))
            out.append(l)
            continue
        g = END.match(l)
        if g:
            cnt = len(g.group(1).split('.')) if g.group(1) else 1
            for _ in range(cnt):
                if stack and stack[-1][0] == 'wrap':
                    out.append(ENDLINE)
                    stack.pop()
                    wrapped = False
                    info['end_before_outer'] += 1
                if stack:
                    stack.pop()
            out.append(l)
            continue
        if ROOTFIX.search(l):
            ind = re.match(r'\s*', l).group(0)
            out.append(ind + ROOTWHY)
            info['rootfix'] += len(ROOTFIX.findall(l))
            l = ROOTFIX.sub(f'_root_.{NSNAME}.w357961.', l)
        out.append(l)
    if wrapped:
        while out and out[-1] == '':
            out.pop()
        closes = []
        while stack and stack[-1][0] != 'wrap':
            kind, name = stack.pop()
            if kind == 'sec':
                closes.append(CLOSE_SEC.format(' ' + name if name else ''))
                info['closed_secs'] += 1
            else:
                closes.append(CLOSE_NS.format(name))
                info['closed_ns'] += 1
        if closes:
            out.append('')
            out.extend(closes)
        out.append('')
        out.append(ENDLINE)
        out.append('')
    return '\n'.join(out), info


def unstage(text):
    """The source text back from a staged one (before any repair)."""
    ls = text.split('\n')
    out = []
    k = 0
    if ls and ls[0] == 'module':
        out.append(ls[0])
        k = 1
    # drop the header (four lines)
    assert ls[k].startswith('-- PORT: Alpöge–Anonymous–Claude project-05'), ls[k]
    k += 4
    skip_blank_after = False
    for l in ls[k:]:
        if skip_blank_after:
            skip_blank_after = False
            if l == '':
                continue
        if l == NSLINE:
            # the namespace line comes with one blank line: before it after a section line, after it otherwise
            if out and out[-1] == '' and SEC.match(out[-2] if len(out) > 1 else ''):
                out.pop()
            else:
                skip_blank_after = True
            continue
        if l in (ENDLINE, REOPEN) or l.lstrip().startswith(ROOTWHY) or l.endswith(f'before `end {NSNAME}`'):
            continue
        g = re.match(r'^(.*import\s+(?:all\s+)?)' + NSNAME + r'\.((?:P|Q)\.[\w.]+)  -- PORT: their `[^`]*`$', l)
        if g:
            l = g.group(1) + g.group(2)
        l = l.replace(f'_root_.{NSNAME}.w357961.', '_root_.w357961.')
        out.append(l)
    return '\n'.join(out)


def main():
    src = release.files()
    cone = open(os.path.join(REC, 'cone.txt')).read().split()
    readable = {}
    for line in open(TSV, encoding='utf-8').read().split('\n')[1:]:
        if line:
            f = line.split('\t')
            readable[f[0]] = f[1]
    assert set(readable) == set(cone), 'cone.txt and the scope table differ'
    rows, stats = [], {}
    for m in cone:
        rel = '/'.join(m.split('.')) + '.lean'
        raw = src[rel]
        rows.append(f'{hashlib.sha256(raw).hexdigest()}  {rel}')
        text = raw.decode('utf-8')
        new, info = transform(text, rel, readable[m])
        stats[m] = info
        p = os.path.join(DEST, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        if os.path.exists(p) and open(p, encoding='utf-8').read() == new:
            continue
        open(p, 'w', encoding='utf-8').write(new)
    open(os.path.join(REC, 'MANIFEST.sha256'), 'w').write('\n'.join(rows) + '\n')
    for name in ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json'):
        open(os.path.join(REC, 'upstream_' + name.replace('.toml', '.toml')), 'wb').write(release.meta(name))
    # check: undoing the transforms gives back every source text
    bad = [m for m in cone if unstage(open(os.path.join(DEST, '/'.join(m.split('.')) + '.lean'), encoding='utf-8').read())
           .rstrip('\n') != src['/'.join(m.split('.')) + '.lean'].decode('utf-8').rstrip('\n')]
    tot = lambda k: sum(s.get(k, 0) for s in stats.values())
    print(len(rows), 'files staged;', sum(s['wrapped'] for s in stats.values()), 'wrapped;',
          'sections closed', tot('closed_secs'), 'namespaces closed', tot('closed_ns'),
          '`end AlpogeP05` before an outer end', tot('end_before_outer'), 'reopened', tot('reopened'),
          '_root_ fixes', tot('rootfix'))
    print('check against the sources:', 'all equal' if not bad else f'{len(bad)} differ: {bad[:10]}')


if __name__ == '__main__':
    main()
