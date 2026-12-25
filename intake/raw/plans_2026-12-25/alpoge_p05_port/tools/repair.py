#!/usr/bin/python3
"""repair.py: the port's repairs, applied to Ports/AlpogeP05/AlpogeP05 in place. Run from the repository root; running it
twice changes nothing. Adapted from ../../plans_2026-12-23/alpoge_zeros_port/tools/repair.py (project-zeros, the same
release on the same pins), whose repairs these are.

1. SHIMS: every file that uses, as a whole word, a name of their pin that ours lacks and that `AlpogeZeros.PortShim` states
   (with the names it re-exports from `OAI.PortShim`) gets that module's import after its last import line, marked
   `-- PORT:`. The module is imported, not copied: its names are root names, and a second copy would stop any module
   importing both ports.
2. REGEX_EDITS: renames applied in every file; a `-- PORT:` line goes above each line changed.
3. EDITS: call-site repairs, each one exact text in one file, with a `-- PORT:` line above it.
4.–8. Repairs read off the last build errors of a module (build_errors/<module>.txt, when newer than the file), as in the
   project-zeros port: instance goals left by `convert`, `∈ Iio` read as `<`, ambiguous names, `noncomputable`, the `zero`
   case of `TensorProduct` inductions.
"""
import os, re, sys

ROOT = 'Ports/AlpogeP05/AlpogeP05'
HERE = 'intake/raw/plans_2026-12-25/alpoge_p05_port'
ERRDIR = os.path.join(HERE, 'build_errors')
LOG = os.path.join(HERE, 'build_log.tsv')

SHIM_NAMES = [
    # from OAI.PortShim (re-exported by AlpogeZeros.PortShim)
    'ite_eq_left', 'ite_eq_right', 'dite_eq_left', 'dite_eq_right', 'prod_le_prod₀', 'prod_le_one₀', 'one_le_prod₀',
    'monomial_mul_monomial', 'isIntegral_I', 'isClosed_of_discreteTopology', 'mapDomain_apply_of_injective',
    'finprod_le_finprod₀', 'logDeriv_fun_mul', 'logDeriv_fun_prod',
    # from AlpogeZeros.PortShim
    'dite_eq_left_of_eq_true', 'dite_eq_right_of_eq_false', 'ite_eq_left_of_eq_true', 'ite_eq_right_of_eq_false',
    'mem_inertia', 'isMaximal_of_isIntegral_of_isMaximal_under', 'eq_bot_of_under_eq_bot', 'logDeriv_prod_pi',
    'zorn_ge_nonempty₀',
]
SHIMS = [
    (SHIM_NAMES, 'AlpogeZeros.PortShim',
     '-- PORT: names of their pin missing at ours (Ports/AlpogeZeros/AlpogeZeros/PortShim.lean, imported, not copied)'),
    # their `convert` closes instance equalities at its pre-step (`preTransparency := .instances`); every file using the
    # tactic gets it (AlpogeP05/Backport/Convert.lean, a copy of the project-zeros port's, which 385 of its files import)
    (['convert', 'convert_to'], 'AlpogeP05.Backport.Convert',
     "-- PORT: their pin's `convert`, which closes instance equalities (AlpogeP05/Backport/Convert.lean)"),
    (['of_tendsto_charFun', 'tendstoInDistribution_iff_tendsto_charFun', 'tendsto_charFun'],
     'AlpogeP05.Backport.LevyConvergence',
     '-- PORT: lemmas of Mathlib newer than our pin (AlpogeP05/Backport/LevyConvergence.lean)'),
]

# (pattern, replacement, why): applied in every file; a `-- PORT:` line goes above each line it changes
REGEX_EDITS = [
    (r'(?<![\w.])TensorProduct\.inductionOn\b', 'TensorProduct.induction_on',
     'their `TensorProduct.inductionOn` is our `TensorProduct.induction_on`'),
    (r'(?<![\w.])EventuallyEqSet\.countable_iUnion\b', 'Filter.EventuallyEq.countable_iUnion',
     'their `EventuallyEqSet.countable_iUnion` is our `Filter.EventuallyEq.countable_iUnion`'),
    (r'(?<![\w.])Measure\.map_smul _ \(by fun_prop\)', 'Measure.map_smul',
     'our `Measure.map_smul` takes `c μ f` and no measurability'),
    (r'(?<![\w.])((?:Finset\.)?)prod_le_prod_of_subset_of_one_le(?![\w\'₀])', "\\1prod_le_prod_of_subset_of_one_le'",
     "their `prod_le_prod_of_subset_of_one_le` is our primed one"),
    (r'(?<![\w.@])Measurable\.of_eval\b', 'measurable_pi_lambda _',
     'their `Measurable.of_eval` is our `measurable_pi_lambda` (the function explicit)'),
    (r'\.lipschitzWith(?![\w\'₀-₉])', '.lipschitz',
     'their `Isometry.lipschitzWith` is our `Isometry.lipschitz` (every `.lipschitzWith` here is on an isometry)'),
]

# (file under ROOT, old text, new text, why)
IIO = 'our unifier does not read `x ∈ Set.{}` as the inequality against a lemma with open arguments; go through `Set.mem_{}`'
EDITS = [
    ('P/M39137.lean', 'iInf₂_le_of_le (max b.1 c.1) (max_lt b.2 c.2) ?_',
     'iInf₂_le_of_le (max b.1 c.1) (Set.mem_Iio.mpr (max_lt b.2 c.2)) ?_', IIO.format('Iio', 'Iio')),
    ('P/M54542.lean', '(neg_le_neg (not_le.1 hb).le)', '(neg_le_neg (not_le.1 (Set.mem_Ici.not.1 ((Set.mem_compl_iff _ _).1 hb))).le)',
     IIO.format('(Ici _)ᶜ', 'compl_iff`, `Set.mem_Ici')),
    ('P/M54542.lean', 'biInf_mono fun c hc => lt_trans hc hb)',
     'biInf_mono fun c hc => Set.mem_Iio.2 (lt_trans (Set.mem_Iio.1 hc) (Set.mem_Iio.1 hb)))', IIO.format('Iio', 'Iio')),
    ('P/M96915.lean', 'continuous_neg.continuousWithinAt fun s hs => neg_le_neg hs }',
     'continuous_neg.continuousWithinAt fun s hs => Set.mem_Iic.2 (neg_le_neg hs) }', IIO.format('Iic', 'Iic')),
    ('P/M96915.lean', '(hp.symm ▸ mem_univ p : p ∈ ⋃ q, E q)', '(show (⋃ q, E q) p from hp.symm ▸ mem_univ p : p ∈ ⋃ q, E q)',
     'our `▸` does not read `p ∈ ⋃ q, E q` as `(⋃ q, E q) p`; state the latter'),
    ('P/M87619.lean', '⟨a + b, lt_sub_iff_add_lt.1 ha⟩', '⟨a + b, Set.mem_Iio.mpr (lt_sub_iff_add_lt.1 (Set.mem_Iio.mp ha))⟩',
     IIO.format('Iio', 'Iio')),
    ('P/M52006.lean', '| empty => exact ⟨⊥, by rw [w792494]⟩', '| empty => exact ⟨⊥, by rw [w792494]; exact Filter.EventuallyEq.rfl⟩',
     'our `rw` does not close `∅ =ᵐ[ν] ∅` with `rfl`'),
    ('P/M41338.lean', 'Int.ceil_mono (by linarith [hb.le])', 'Int.ceil_mono (by linarith [(Set.mem_Iio.mp hb).le])',
     IIO.format('Iio', 'Iio')),
    ('P/M53546.lean', '''secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h''', '''secant_mono Set.self_mem_Ici
    (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hφ))) (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hφ')))
    (ne_of_gt (Set.mem_Ioi.mp hφ)) (ne_of_gt (Set.mem_Ioi.mp hφ')) h''', IIO.format('Ioi`/`Ici', 'Ioi`, `Set.mem_Ici')),
    ('P/M78890.lean', 'unfold w010032; infer_instance', 'unfold w010032; exact Measure.isProbabilityMeasure_map (by fun_prop)',
     'the image of a probability measure is not found by instance search at our pin (as in AlpogeZeros P/M78890)'),
    ('P/M98918.lean', 'h.w049265 n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos)',
     'h.w049265 n (Set.mem_Ioi.mpr (lt_max_of_lt_right one_pos)) (Set.mem_Ioi.mpr (lt_max_of_lt_right one_pos))',
     IIO.format('Ioi', 'Ioi')),
    ('P/M13674.lean', 'integral_nonneg (μ := μ) fun ω => sq_nonneg (|X ω| - m)',
     'integral_nonneg (μ := μ) (f := fun ω => (|X ω| - m) ^ 2) fun ω => sq_nonneg (|X ω| - m)',
     'our `integral_nonneg` is for any ordered codomain; name the function'),
    ('P/M15178.lean', 'have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm',
     'have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := funext fun x => by cases x <;> rfl',
     'our `Sum.elim_zero_zero` states `Sum.elim 0 0 = 0`, which does not unify with `fun _ => 0` here'),
    ('P/M15178.lean', 'have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm',
     'have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := funext fun x => by cases x <;> rfl',
     'our `Sum.elim_zero_zero` states `Sum.elim 0 0 = 0`, which does not unify with `fun _ => 0` here'),
]


def rel_of(mod):
    return os.path.join(*mod.split('.')[1:]) + '.lean'


# modules whose last build succeeded: the global passes leave them alone, so that Lake never finds a built module
# changed (it would rebuild it inside another module's build, beside it)
BUILT = set()
if os.path.exists(LOG):
    _st = {}
    for line in open(LOG):
        _m, _s = line.split('\t')[:2]
        _st[_m] = _s
    BUILT = {m for m, s in _st.items() if s == 'built'}


def all_files():
    for dirpath, _, files in os.walk(ROOT):
        if os.path.relpath(dirpath, ROOT).startswith('Backport'):
            continue
        for fn in files:
            if fn.endswith('.lean') and not (fn == 'PortShim.lean' and dirpath == ROOT):
                p = os.path.join(dirpath, fn)
                if 'AlpogeP05.' + os.path.relpath(p, ROOT)[:-5].replace('/', '.') in BUILT:
                    continue
                yield p


def is_comment(line):
    return line.lstrip().startswith('--')


top_import = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s')
for names, module, mark in SHIMS:
    word = re.compile(r'(?<![\w.₀-₉\'])(?:[\w.]*\.)?(' + '|'.join(map(re.escape, names)) + r')(?![\w\'₀-₉])')
    changed = 0
    for p in all_files():
        lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
        if any(mark in l for l in lines):
            continue
        body = ''.join(l for l in lines if not top_import.match(l) and not is_comment(l))
        if not word.search(body):
            continue
        is_module = lines and lines[0].strip() == 'module'
        last = max((i for i, l in enumerate(lines) if top_import.match(l)), default=-1)
        if last < 0:  # no import line: after the `module` line and the header comment
            last = max(i for i, l in enumerate(lines[:8]) if l.startswith('-- PORT:') or l.strip() == 'module')
        kw = 'public import' if is_module else 'import'
        lines.insert(last + 1, f'{kw} {module}  {mark}\n')
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        changed += 1
    if changed:
        print(changed, 'files given', module)

for pat, new, why in REGEX_EDITS:
    rx = re.compile(pat)
    for p in all_files():
        lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
        out, hit = [], False
        for line in lines:
            if rx.search(line) and not is_comment(line):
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
    if old in new:
        done_already = new in s and s.count(new) >= s.count(old)
    elif new in old:
        done_already = old not in s
    else:
        done_already = old not in s and new in s
    if done_already:
        continue
    assert s.count(old) == 1, (rel, old, s.count(old))
    i = s.index(old)
    j = s.rindex('\n', 0, i) + 1
    indent = re.match(r'\s*', s[j:]).group(0)
    s = s[:j] + f'{indent}-- PORT: {why}\n' + s[j:i] + new + s[i + len(old):]
    open(p, 'w', encoding='utf-8').write(s)
    print('edited', rel)


# --- repairs read off the last build errors --------------------------------------------------------------------------
last = {}
if os.path.exists(LOG):
    for line in open(LOG):
        mod, st = line.split('\t')[:2]
        last[mod] = st
SKIP = set(os.environ.get('REPAIR_SKIP', '').split())


def failures():
    """(module, path, error text normalised to `error: <file>:L:C: msg` blocks) for each module whose last build failed
    and whose error file is newer than its source."""
    for mod, st in sorted(last.items()):
        if st != 'failed' or mod.split('.')[-1] in SKIP:
            continue
        rel = rel_of(mod)
        p, e = os.path.join(ROOT, rel), os.path.join(ERRDIR, mod + '.txt')
        if not os.path.exists(e) or os.path.getmtime(e) < os.path.getmtime(p):
            continue
        me = os.path.join(ROOT, rel) + ':'
        text = re.sub(re.escape(me) + r'(\d+):(\d+): error: ', lambda g: 'error: ' + me + g.group(1) + ':' + g.group(2) + ': ',
                      open(e, encoding='utf-8').read())
        yield mod, p, me, text


# 4. instance goals left by `convert`
INSTANCE_GOALS = ['Complex.instAddCommMonoid = Complex.addCommGroup.toAddCommMonoid',
                  'Real.normedAddCommGroup = NonUnitalNormedRing.toNormedAddCommGroup']
CONVERT_FIX = 'all_goals try with_reducible_and_instances rfl'
CONVERT_WHY = "-- PORT: our `convert` leaves an instance goal theirs closes (a shortcut instance of our Mathlib)"
for mod, p, me, text in failures():
    hits = sorted({int(b.split(':')[1]) for b in ('\n' + text).split('\nerror: ')[1:]
                   if b.startswith(me) and (any(g in b for g in INSTANCE_GOALS) or re.search(r"\ncase e'_\d+", b))},
                  reverse=True)
    if not hits:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = set()
    for ln in hits:
        i = ln - 1
        while i >= 0 and not re.match(r'\s*(?:·\s*)?convert\b', lines[i]):
            i -= 1
        if i < 0 or i in done:
            continue
        ind = len(re.match(r'\s*(?:·\s*)?', lines[i]).group(0))
        j = i + 1
        while j < len(lines) and lines[j].strip() and len(lines[j]) - len(lines[j].lstrip()) > ind:
            j += 1
        if any(CONVERT_FIX in l for l in lines[j:j + 2]):
            continue
        pad = ' ' * ind
        lines[j:j] = [f'{pad}{CONVERT_WHY}\n', f'{pad}{CONVERT_FIX}\n']
        done.add(i)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('convert fix', os.path.relpath(p, ROOT), sorted(done))

# 5. `x ∈ Set.Iio c` where `x < c` is expected
MEM = {'Iio': 'Set.mem_Iio.mp', 'Ioi': 'Set.mem_Ioi.mp', 'Iic': 'Set.mem_Iic.mp', 'Ici': 'Set.mem_Ici.mp'}
mism = re.compile(r'(\d+):(\d+): Application type mismatch: The argument\n\s+(\S+)\nhas type\n\s+.* ∈ (?:Set\.)?(Iio|Ioi|Iic|Ici) .*\n'
                  r'but is expected to have type\n\s+\S+ [<≤] \S+')
for mod, p, me, text in failures():
    sites = []
    for chunk in text.split('error: ' + me)[1:]:
        g = mism.match(chunk)
        if g:
            sites.append((int(g.group(1)), int(g.group(2)), g.group(3), g.group(4)))
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    for ln, col, arg, kind in sorted(sites, reverse=True):
        line = lines[ln - 1]
        if ln >= 3 and '-- PORT:' in lines[ln - 2] and '-- PORT:' in lines[ln - 3]:
            continue                # repaired twice already: left for a hand repair
        if line[col:col + 1] == '(':
            depth, k = 0, col
            while k < len(line):
                depth += {'(': 1, ')': -1}.get(line[k], 0)
                k += 1
                if depth == 0:
                    break
            arg = line[col:k]
        else:
            g = re.match(r"[\w.'₀-₉!?]+", line[col:])
            if not g:
                continue
            # `hb.le` where Lean names the argument `hb`: the membership is `hb`'s, wrap `hb` alone
            arg = arg if g.group(0).startswith(arg + '.') else g.group(0)
        lines[ln - 1] = line[:col] + f'({MEM[kind]} {arg})' + line[col + len(arg):]
        ind = re.match(r'\s*', line).group(0)
        lines[ln - 1:ln - 1] = [f'{ind}-- PORT: our pin does not read `∈ {kind}` as the inequality here\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('interval fix', os.path.relpath(p, ROOT), done)

# 6. an ambiguous name takes the `_root_` reading
amb = re.compile(r'(\d+):(\d+): Ambiguous term\n\s+([\w.\'₀-₉]+)\nPossible interpretations:(?:\n.*)*?\n\s+_root_\.\3 :')
for mod, p, me, text in failures():
    sites = []
    for chunk in text.split('error: ' + me)[1:]:
        g = amb.match(chunk)
        if g:
            sites.append((int(g.group(1)), int(g.group(2)), g.group(3)))
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    for ln, col, name in sorted(set(sites), reverse=True):
        line = lines[ln - 1]
        if line[col:col + len(name)] != name:
            continue
        lines[ln - 1] = line[:col] + '_root_.' + name + line[col + len(name):]
        ind = re.match(r'\s*', line).group(0)
        lines[ln - 1:ln - 1] = [f'{ind}-- PORT: `{name}` is ambiguous at our pin (another namespace opened here has it too)\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('ambiguity fix', os.path.relpath(p, ROOT), done)

# 7. `noncomputable` where Lean says so
nonc = re.compile(r"(\d+):(\d+): failed to compile definition, consider marking it as 'noncomputable' because it depends on '([^']+)'")
for mod, p, me, text in failures():
    sites = sorted({(int(g.group(1)), g.group(3)) for chunk in text.split('error: ' + me)[1:]
                    for g in [nonc.match(chunk)] if g}, reverse=True)
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    for ln, dep in sites:
        i = ln - 1
        while i >= 0 and not re.match(r'\s*(?:@\[[^]]*\]\s*)?(?:private\s+|protected\s+)?(?:def|instance|abbrev)\b', lines[i]):
            i -= 1
        if i < 0 or 'noncomputable' in lines[i]:
            continue
        g = re.match(r'(\s*(?:@\[[^]]*\]\s*)?)', lines[i])
        lines[i] = g.group(1) + 'noncomputable ' + lines[i][g.end():]
        ind = re.match(r'\s*', lines[i]).group(0)
        lines[i:i] = [ind + f'-- PORT: our `{dep}` is noncomputable\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('noncomputable fix', os.path.relpath(p, ROOT), done)

# 8. the `zero` case of a `TensorProduct` induction
zalt = re.compile(r'(\d+):(\d+): Alternative `zero` has not been provided')
for mod, p, me, text in failures():
    sites = sorted({int(g.group(1)) for chunk in text.split('error: ' + me)[1:] for g in [zalt.match(chunk)] if g},
                   reverse=True)
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    for ln in sites:
        i = ln - 1
        if not re.search(r'\binduction\b.*\bwith\s*$', lines[i]):
            continue
        j = i + 1
        if j >= len(lines) or not lines[j].lstrip().startswith('|') or '| zero' in lines[j]:
            continue
        ind = re.match(r'\s*', lines[j]).group(0)
        lines[j:j] = [ind + '-- PORT: our `TensorProduct` induction has a `zero` case\n', ind + '| zero => simp\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('zero-case fix', os.path.relpath(p, ROOT), done)

# 9. Interval membership against an inequality, both ways, where our unifier (Lean v4.33.1) does not see through
# `x ∈ Set.Iio a` with open arguments and theirs (v4.34.1) does: an argument or a term whose type is the inequality where
# the membership is expected is wrapped in `Set.mem_<I>.mpr (…)`, and one whose type is the membership where the
# inequality is expected in `Set.mem_<I>.mp (…)`. The term is the one at the error's position: a bracketed term, a name
# with projections, or (for a whole-term mismatch) everything up to the closing bracket, comma or end of line.
INTERVALS = r'(Iio|Ioi|Iic|Ici|Icc|Ico|Ioc|Ioo)'
memty = re.compile(r'∈ (?:Set\.)?' + INTERVALS + r'\b')
blk = re.compile(r'(\d+):(\d+): (Application type mismatch: The argument|Type mismatch)\n\s+(.*?)\nhas type\n\s+(.*?)\n'
                 r'but is expected to have type\n\s+(.*?)(?:\n|$)', re.S)
ctor = re.compile(r'(\d+):(\d+): Invalid ⟨...⟩ notation: The expected type\n\s+(.*?)\nis not an inductive type', re.S)


def term_end(line, col, whole):
    """End column of the term starting at `col`, or None when it runs past the line."""
    opens, closes = '([⟨{', ')]⟩}'
    if line[col:col + 1] in opens:
        depth, k = 0, col
        while k < len(line):
            if line[k] in opens:
                depth += 1
            elif line[k] in closes:
                depth -= 1
                if depth == 0:
                    return k + 1
            k += 1
        return None
    if not whole:
        g = re.match(r"[\w.'₀-₉!?]+", line[col:])
        return col + len(g.group(0)) if g else None
    depth, k = 0, col
    while k < len(line):
        c = line[k]
        if line.startswith('--', k):
            break
        if c in opens:
            depth += 1
        elif c in closes:
            if depth == 0:
                return k
            depth -= 1
        elif depth == 0 and (c == ',' or line.startswith(' :=', k) or line.startswith(' with', k) or line.startswith(' <;>', k)):
            return k
        k += 1
    if depth == 0:
        end = len(line.rstrip('\n'))
        while end > col and line[end - 1] == ' ':
            end -= 1
        return end
    return None


for mod, p, me, text in failures():
    sites = []
    for chunk in text.split('error: ' + me)[1:]:
        g = blk.match(chunk)
        if g:
            ln, col, kind, _, have, want = int(g.group(1)), int(g.group(2)), g.group(3), g.group(4), g.group(5), g.group(6)
            gw, gh = memty.search(want), memty.search(have)
            # the whole term when Lean reports one, or an argument that is an application (printed with a space)
            whole = kind.startswith('Type') or ' ' in re.sub(r'\([^()]*\)|⟨[^⟨⟩]*⟩', '', g.group(4).strip())
            if gw and not gh:
                sites.append((ln, col, whole, f'Set.mem_{gw.group(1)}.mpr', gw.group(1), g.group(4).strip()))
            elif gh and not gw and re.search(r'[<≤]|∧', want):
                sites.append((ln, col, whole, f'Set.mem_{gh.group(1)}.mp', gh.group(1), g.group(4).strip()))
            continue
        g = ctor.match(chunk)
        if g:
            gw = memty.search(g.group(3))
            if gw:
                sites.append((int(g.group(1)), int(g.group(2)), False, f'Set.mem_{gw.group(1)}.mpr', gw.group(1), ''))
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    byline = {}
    for ln, col, whole, fn, iv, printed in sorted(set(sites)):
        byline.setdefault(ln, []).append((col, whole, fn, iv, printed))
    for ln in sorted(byline, reverse=True):
        line = lines[ln - 1]
        if ln >= 3 and '-- PORT:' in lines[ln - 2] and '-- PORT:' in lines[ln - 3]:
            continue                # repaired twice already: left for a hand repair
        ivs = []
        for col, whole, fn, iv, printed in sorted(byline[ln], reverse=True):
            end = term_end(line, col, whole)
            if end is None or end <= col or line[col:end].startswith(fn):
                continue
            tok = line[col:end]
            if printed and not whole and tok.startswith(printed + '.') and re.fullmatch(r"[\w'₀-₉!?]+", printed):
                end = col + len(printed)
            line = line[:col] + f'({fn} {line[col:end]})' + line[end:]
            ivs.append(fn)
        if not ivs:
            continue
        lines[ln - 1] = line
        ind = re.match(r'\s*', line).group(0)
        fns = ', '.join(f'`{f}`' for f in dict.fromkeys(ivs))
        lines[ln - 1:ln - 1] = [f'{ind}-- PORT: our unifier does not read interval membership as the inequality here; go through {fns}\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('membership fix', os.path.relpath(p, ROOT), done)
