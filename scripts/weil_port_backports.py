"""Wire the backports of Ports/AxiomWeil into the files that use them, 2026-12-27.

`Ports/AxiomWeil/WeilPortMathlib/Backport/<P>.lean` holds the declarations of Mathlib 16edf57's `Mathlib.<P>` that our pin
(0df444a) lacks, copied with their proofs (each preceded by `-- PORT:`). This script reads the names each backport file
declares (namespaces tracked) and adds `public import WeilPortMathlib.Backport.<P>  -- PORT: newer Mathlib lemmas` to every
other port file whose code (comments and strings removed) names one of them: by its full name, by its last two components,
or, for a distinctive last component (an underscore and at least ten characters, or at least sixteen), by that alone or in
dot notation; a short last component counts when the file also names its namespace (`open exteriorPower` … `coe_map`).
Names re-exported from elsewhere (a backport file that only imports, e.g. `OAI.PortShim`) are listed on a
`-- PORT-NAMES:` line. Over-inclusion only adds an import. Files in SKIP (built at our pin) are not touched. Idempotent.

Usage (repository root): /opt/homebrew/bin/python3 -I scripts/weil_port_backports.py Ports/AxiomWeil [skip-list] [--dry]
"""
import os, re, sys

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|public)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|alias|irreducible_def)\s+"
                  r"(?:\(priority[^)]*\)\s+)?([^\s:({\[⦃]+)")
NS = re.compile(r'^namespace\s+(\S+)')
SEC = re.compile(r'^(?:noncomputable\s+)?section\b')
END = re.compile(r'^end\b')
IMP = re.compile(r'^\s*(public\s+)?(meta\s+)?import\s+(all\s+)?([A-Za-z0-9_.«»\']+)')
MARK = '  -- PORT: newer Mathlib lemmas'


def strip(t):
    """Code only: nested block comments, line comments and string literals blanked, left to right."""
    out, i, n, depth = [], 0, len(t), 0
    while i < n:
        if depth:
            if t.startswith('/-', i): depth += 1; i += 2; continue
            if t.startswith('-/', i): depth -= 1; i += 2; continue
            if t[i] == '\n': out.append('\n')
            i += 1; continue
        if t.startswith('/-', i): depth = 1; i += 2; out.append(' '); continue
        if t.startswith('--', i):
            j = t.find('\n', i); i = n if j < 0 else j; continue
        if t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == '\\' else 1
            out.append(' '); i = j + 1; continue
        out.append(t[i]); i += 1
    return ''.join(out)


def declared(text):
    out, stack = [], []
    for line in strip(text).split('\n'):
        m = NS.match(line)
        if m: stack.append(m.group(1)); continue
        if SEC.match(line): stack.append(None); continue
        if END.match(line):
            if stack: stack.pop()
            continue
        m = DECL.match(line)
        if m:
            nm = m.group(1)
            if nm.startswith('_root_.'):
                out.append(nm[7:])
            else:
                ns = '.'.join(s for s in stack if s)
                out.append(ns + '.' + nm if ns else nm)
    return out


def header_last_import(lines):
    depth, last = 0, None
    for i, line in enumerate(lines):
        s = line.strip()
        if depth:
            if '-/' in s: depth = 0
            continue
        if s.startswith('/-'):
            if '-/' not in s[2:]: depth = 1
            continue
        if not s or s.startswith('--') or s == 'module':
            continue
        if IMP.match(line):
            last = i; continue
        break
    return last


def main():
    port = sys.argv[1]
    args = [a for a in sys.argv[2:] if not a.startswith('--')]
    dry = '--dry' in sys.argv
    skip = {l.strip() for l in open(args[0]) if l.strip()} if args else set()
    bdir = os.path.join(port, 'WeilPortMathlib', 'Backport')
    pats = {}
    nsrx = {}
    for root, _, fs in os.walk(bdir):
        for fn in fs:
            if fn.endswith('.lean'):
                p = os.path.join(root, fn)
                mod = os.path.relpath(p, port)[:-5].replace(os.sep, '.')
                alts = []
                src = open(p, encoding='utf-8').read()
                extra = [n for l in src.split('\n') if l.startswith('-- PORT-NAMES:') for n in l.split(':', 1)[1].split()]
                for full in declared(src) + extra:
                    parts = full.split('.')
                    alts.append(re.escape(full))
                    if len(parts) >= 2:
                        alts.append(re.escape('.'.join(parts[-2:])))
                    last = parts[-1]
                    if ('_' in last and len(last) >= 10) or len(last) >= 16:
                        alts.append(re.escape(last))
                    elif len(parts) >= 2:
                        # a short name used inside its namespace (`open exteriorPower` … `coe_map`)
                        nsrx.setdefault(mod, []).append((parts[-2], last))
                if alts:
                    pats[mod] = re.compile(r"(?<![A-Za-z0-9_'])(?:" + '|'.join(sorted(set(alts), key=len, reverse=True))
                                           + r")(?![A-Za-z0-9_'!?])")
    nfiles = nadd = 0
    for root, _, fs in os.walk(port):
        for fn in fs:
            if not fn.endswith('.lean'):
                continue
            p = os.path.join(root, fn)
            mod = os.path.relpath(p, port)[:-5].replace(os.sep, '.')
            if mod in skip or mod.startswith('WeilPortMathlib.Backport.'):
                continue
            t = open(p, encoding='utf-8').read()
            code = strip(t)
            lines = t.split('\n')
            have = {IMP.match(l).group(4) for l in lines if IMP.match(l)}
            toks = None
            def ns_hit(b):
                nonlocal toks
                if b not in nsrx: return False
                if toks is None:
                    toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", code))
                return any(n in toks and s in toks for n, s in nsrx[b])
            need = [b for b, rx in pats.items() if b not in have and b != mod and (rx.search(code) or ns_hit(b))]
            need += [b for b in nsrx if b not in pats and b not in have and b != mod and b not in need and ns_hit(b)]
            if not need:
                continue
            nfiles += 1; nadd += len(need)
            if not dry:
                last = header_last_import(lines)
                if last is None:  # no imports: insert after the `module` line, else at the top
                    last = next((i for i, l in enumerate(lines) if l.strip() == 'module'), -1)
                ismod = any(l.strip() == 'module' for l in lines[:last + 1])
                kw = 'public import' if ismod else 'import'
                lines[last + 1:last + 1] = [f'{kw} {b}{MARK}' for b in sorted(need)]
                open(p, 'w', encoding='utf-8').write('\n'.join(lines))
    print(f'{len(pats)} backport modules; {nadd} imports added to {nfiles} files')


if __name__ == '__main__':
    main()
