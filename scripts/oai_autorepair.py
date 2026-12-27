"""Reads scripts/oai_cone.py's output on stdin and applies one repair by itself: when a module's failure carries Lean's note
"not type-correct under the `implicit` transparency level", or the module is in BSD.RADCOM (where every failure looked at
on 2026-12-25 had that cause, note or not) or in BirchSwinnertonDyer (the SAC port, 2026-12-27: the failures looked at were
instance diamonds on `Algebra ℚ (AlgebraicClosure ℚ)` and `CompleteSpace Xᵒᵈ`, all fixed by the option), and its file does not yet set the option, it runs
scripts/oai_transparency.py on it (oai_cone.py then retries the module, since its source changed). Prints one line per
failure: `AUTO <module>` for a repair applied, `LOOK <module>: <first error>` for every other failure (including a module
that fails again with the option already set), and the run's `END` line.
Usage (repository root):  tail -n +1 -f <oai_cone.py output> | /opt/homebrew/bin/python3 -I scripts/oai_autorepair.py
"""
import os, re, subprocess, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
NOTE = 'not type-correct under the `implicit` transparency level'
def src(m): return os.path.join(ROOT, 'Ports', 'OpenaiErh', *m.split('.')) + '.lean'
cur, note, first = None, False, ''
def finish():
    global cur
    if cur is None: return
    # file-wide only: set before the first `namespace`, not `… in` on one declaration nor inside a section (2026-12-27)
    ls = open(src(cur), encoding='utf-8').read().split('\n')
    k = next((i for i, l in enumerate(ls) if l.startswith('namespace ')), len(ls))
    has = any('respectTransparency false' in l and not l.rstrip().endswith(' in') for l in ls[:k])
    if (note or cur.startswith('OAI.NumberTheory.BSD.RADCOM.') or cur.startswith('OAI.NumberTheory.BirchSwinnertonDyer.')) and not has:
        r = subprocess.run([sys.executable, '-I', os.path.join(ROOT, 'scripts', 'oai_transparency.py'), cur],
                           cwd=ROOT, capture_output=True, text=True)
        print(f'AUTO {cur}' if r.returncode == 0 else f'LOOK {cur}: oai_transparency.py failed: {r.stderr[-200:]}', flush=True)
    else:
        print(f'LOOK {cur}: {"option already set; " if has else ""}{first}', flush=True)
    cur = None
for line in sys.stdin:
    line = line.rstrip('\n')
    m = re.match(r'^FAIL (\S+) exit', line)
    if m:
        finish(); cur, note, first = m.group(1), False, ''
        continue
    if cur is not None:
        if NOTE in line: note = True
        if not first and line.startswith('error:'): first = line[:240]
        if re.match(r'^\d+/\d+ built', line): finish()
    if line.startswith('PAUSE'):
        print(line[:300], flush=True)
    if line.startswith('END'):
        finish(); print(line, flush=True)
