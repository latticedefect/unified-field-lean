"""Adds `set_option backward.isDefEq.respectTransparency false`, with its `-- PORT:` note, to files of Ports/OpenaiErh.

The weakBSD port's most common repair (2026-12-25): at openai/math's pin `simp` discharges side goals by `rfl` lemmas and
`rw` accepts motives that are type-correct only up to unfolding; at ours both check at instance transparency, and Lean's
error says "not type-correct under the `implicit` transparency level". The option is placed before the file's first
`namespace`, inside its `public section`, so it holds to the end of the file. The kernel still checks every proof.
Idempotent. Usage (repository root):
  /opt/homebrew/bin/python3 -I scripts/oai_transparency.py OAI.Module.Name ... | Ports/OpenaiErh/OAI/.../File.lean ...
"""
import os, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
NOTE = [
    "-- PORT: at their pin `simp` discharges side goals such as `(X.incl U).src = X.sub U` by `rfl` lemmas and `rw` accepts",
    "-- motives that are type-correct only up to unfolding; ours checks at instance transparency. The kernel still checks every proof.",
    "set_option backward.isDefEq.respectTransparency false",
    "",
]
for a in sys.argv[1:]:
    p = a if a.endswith('.lean') else os.path.join('Ports', 'OpenaiErh', *a.split('.')) + '.lean'
    p = os.path.join(ROOT, p)
    lines = open(p, encoding='utf-8').read().split('\n')
    k0 = next((i for i, l in enumerate(lines) if l.startswith('namespace ')), len(lines))
    if any('respectTransparency false' in l and not l.rstrip().endswith(' in') for l in lines[:k0]):  # file-wide only (2026-12-27)
        print('already', a)
        continue
    k = next(i for i, l in enumerate(lines) if l.startswith('namespace '))
    lines[k:k] = NOTE
    open(p, 'w', encoding='utf-8').write('\n'.join(lines))
    print('added', a, 'before line', k + 1)
