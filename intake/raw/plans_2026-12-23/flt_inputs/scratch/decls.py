"""decls.py: full names of the top-level declarations of Lean files, by a reading of namespace/section/end lines (not Lean).
Usage: python3 -I decls.py OUT.tsv ROOT... ; writes `name<TAB>path` per declaration."""
import os, re, sys
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|protected|private|partial|unsafe|nonrec)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)\s+([^\s:({\[]+)")
NS = re.compile(r'^namespace\s+(\S+)'); SEC = re.compile(r'^(?:noncomputable\s+)?section\b\s*(\S*)'); END = re.compile(r'^end\b\s*(\S*)')
out = open(sys.argv[1], 'w')
for root in sys.argv[2:]:
    for d, ds, fs in os.walk(root):
        if '/.lake' in d or '/.git' in d: ds[:] = []; continue
        for f in fs:
            if not f.endswith('.lean'): continue
            p = os.path.join(d, f); stack = []; cm = 0
            for ln in open(p, encoding='utf-8', errors='replace'):
                s = ln.strip()
                cm += s.count('/-') - s.count('-/')
                if cm > 0 or s.startswith('--'): continue
                m = NS.match(s)
                if m: stack.append(('n', m[1].split('.'))); continue
                m = SEC.match(s)
                if m: stack.append(('s', [])); continue
                m = END.match(s)
                if m and stack: stack.pop(); continue
                m = DECL.match(s)
                if m and not s.startswith('private') and m[1] != 'instance':
                    n = m[2]
                    full = n[len('_root_.'):] if n.startswith('_root_.') else '.'.join(sum((x[1] for x in stack), []) + [n])
                    out.write(full + '\t' + p + '\n')
