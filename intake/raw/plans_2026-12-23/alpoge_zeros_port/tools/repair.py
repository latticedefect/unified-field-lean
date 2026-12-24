#!/usr/bin/python3
"""repair.py: the port's repairs, applied to Ports/AlpogeZeros/AlpogeZeros in place. Run from the repository root; running
it twice changes nothing.

1. Every file that uses, as a whole word, a name of project-zeros' pin that ours lacks (the names stated in
   `AlpogeZeros/PortShim.lean`, with the ones it re-exports from `OAI.PortShim`) gets the shim's import after its last
   top-level import line, marked `-- PORT:`.
2. The call-site repairs in EDITS: each replaces one exact text in one file and adds a `-- PORT:` line above it.
"""
import os, re, sys

ROOT = 'Ports/AlpogeZeros/AlpogeZeros'
SHIM_NAMES = [
    # from OAI.PortShim
    'ite_eq_left', 'ite_eq_right', 'dite_eq_left', 'dite_eq_right', 'prod_le_prod₀', 'prod_le_one₀', 'one_le_prod₀',
    'monomial_mul_monomial', 'isIntegral_I', 'isClosed_of_discreteTopology', 'mapDomain_apply_of_injective',
    'finprod_le_finprod₀', 'logDeriv_fun_mul', 'logDeriv_fun_prod',
    # from AlpogeZeros.PortShim
    'dite_eq_left_of_eq_true', 'dite_eq_right_of_eq_false', 'ite_eq_left_of_eq_true', 'ite_eq_right_of_eq_false',
    'mem_inertia', 'of_eval', 'isMaximal_of_isIntegral_of_isMaximal_under', 'eq_bot_of_under_eq_bot',
]
MARK = '-- PORT: names of their pin missing at ours (AlpogeZeros/PortShim.lean)'

# (file under ROOT, old text, new text, why)
EDITS = [
    ('P/M76478.lean', 'MeromorphicOn.fun_sum fun k _ =>', 'MeromorphicOn.fun_sum fun k =>',
     'our `MeromorphicOn.fun_sum` takes `∀ σ, MeromorphicOn (f σ) U`, theirs `∀ σ ∈ s, …`'),
] + [(f'P/{m}.lean', '.out 1 2).mp', '.out 0 1).mp',
      'our `IsGalois.tfae` begins with `IsGalois F E` (index 0); theirs has one more statement before it')
     for m in ('M45137', 'M29016', 'M30947', 'M42707')] + [
    ('P/M19830.lean', 'haveI hnorm : Normal ℚ M := inferInstance', 'haveI hnorm : Normal ℚ M := normalClosure.normal ℚ L A',
     'instance search at our pin does not see through `let M := normalClosure ℚ L A`'),
    ('P/M21374.lean', 'convert key using 1\n  funext c', 'convert key using 1\n  case e\'_3 => rfl\n  funext c',
     'our `convert` leaves the instance goal `Complex.instAddCommMonoid = Complex.addCommGroup.toAddCommMonoid`'),
]

# (pattern, replacement, why): applied in every file; a `-- PORT:` line goes above each line it changes
REGEX_EDITS = [
    (r'(?<![\w.(])isIntegral_algebraMap_iff\.mp\b', '(isIntegral_algebraMap_iff (algebraMap _ _).injective).mp',
     'our `isIntegral_algebraMap_iff` takes the injectivity of `algebraMap A B` explicitly'),
    (r'isIntegral_algebraMap_iff \(R := ℤ\) \(A := L\) \(B := M\)(?! \(algebraMap)',
     'isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := M) (algebraMap L M).injective',
     'our `isIntegral_algebraMap_iff` takes the injectivity of `algebraMap A B` explicitly'),
]

# (names, module, mark): every file (not under Backport/, not the module itself) using one of the names as a whole word
# gets the module's import after its last top-level import line
SHIMS = [
    (SHIM_NAMES, 'AlpogeZeros.PortShim', MARK),
    (['map_inertia_of_surjective', 'map_stabilizer_of_surjective', 'stabilizer_quotient', 'inertia_quotient'],
     'AlpogeZeros.Backport.InvariantBasic',
     '-- PORT: a section of Mathlib newer than our pin (AlpogeZeros/Backport/InvariantBasic.lean)'),
]
top_import = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s')
for names, module, mark in SHIMS:
    word = re.compile(r'(?<![\w.₀-₉\'])(?:[\w.]*\.)?(' + '|'.join(map(re.escape, names)) + r')(?![\w\'₀-₉])')
    own = os.path.join(ROOT, *module.split('.')[1:]) + '.lean'
    changed = 0
    for dirpath, _, files in os.walk(ROOT):
        if os.path.relpath(dirpath, ROOT).startswith('Backport'):
            continue
        for fn in files:
            p = os.path.join(dirpath, fn)
            if not fn.endswith('.lean') or os.path.samefile(p, own) or fn == 'PortShim.lean' and dirpath == ROOT:
                continue
            lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
            if any(mark in l for l in lines):
                continue
            body = ''.join(l for l in lines if not top_import.match(l))
            if not word.search(body):
                continue
            is_module = lines and lines[0].strip() == 'module'
            last = max((i for i, l in enumerate(lines) if top_import.match(l)), default=0 if is_module else -1)
            kw = 'public import' if is_module else 'import'
            lines.insert(last + 1, f'{kw} {module}  {mark}\n')
            open(p, 'w', encoding='utf-8').write(''.join(lines))
            changed += 1
    print(changed, 'files given', module)

for pat, new, why in REGEX_EDITS:
    rx = re.compile(pat)
    for dirpath, _, files in os.walk(ROOT):
        for fn in files:
            if not fn.endswith('.lean'):
                continue
            p = os.path.join(dirpath, fn)
            lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
            out, hit = [], False
            for line in lines:
                if rx.search(line):
                    indent = re.match(r'\s*', line).group(0)
                    out.append(f'{indent}-- PORT: {why}\n')
                    line = rx.sub(new, line)
                    hit = True
                out.append(line)
            if hit:
                open(p, 'w', encoding='utf-8').write(''.join(out))
                print('pattern edit', os.path.relpath(p, ROOT))

for rel, old, new, why in EDITS:
    p = os.path.join(ROOT, rel)
    s = open(p, encoding='utf-8').read()
    if new in s and old not in s:
        continue
    assert s.count(old) == 1, (rel, old, s.count(old))
    i = s.index(old)
    j = s.rindex('\n', 0, i) + 1
    indent = re.match(r'\s*', s[j:]).group(0)
    s = s[:j] + f'{indent}-- PORT: {why}\n' + s[j:i] + new + s[i + len(old):]
    open(p, 'w', encoding='utf-8').write(s)
    print('edited', rel)
