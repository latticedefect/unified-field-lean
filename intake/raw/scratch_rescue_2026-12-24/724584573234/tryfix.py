#!/usr/bin/python3
"""tryfix.py FILE OLDFILE NEWFILE [apply]: replace the text of OLDFILE (once) by NEWFILE's in FILE, compile the result with
lake env lean, print its errors; with `apply`, write it back to FILE when it has no error."""
import subprocess, sys, os, re
f, o, n = sys.argv[1:4]
old, new = open(o).read(), open(n).read()
s = open(f).read()
assert s.count(old) == 1, ('old text found', s.count(old))
t = s.replace(old, new)
tmp = '/private/tmp/claude-501/s/724584573234/scratchpad/try_' + os.path.basename(f)
open(tmp, 'w').write(t)
p = subprocess.run(['lake', 'env', 'lean', tmp], capture_output=True, text=True, timeout=1500)
errs = [l for l in (p.stdout + p.stderr).split('\n\n') if ': error' in l.split('\n')[0] or l.startswith(tmp) and 'error' in l.split('\n')[0]]
out = p.stdout + p.stderr
e = [b for b in re.split(r'\n(?=/private)', out) if re.match(r'\S+:\d+:\d+: error', b)]
print('\n'.join(x[:1500] for x in e) if e else 'OK')
if not e and len(sys.argv) > 4:
    open(f, 'w').write(t); print('applied')
