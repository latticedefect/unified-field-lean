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
    'logDeriv_prod_pi', 'zorn_ge_nonempty₀',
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
] + [(f'P/{m}.lean', 'hf.lipschitzWith (hf.dist_eq', 'hf.lipschitz (hf.dist_eq',
      "their `Isometry.lipschitzWith` is our `Isometry.lipschitz`") for m in ('M08623', 'M03765')] + [
    ('P/M15486.lean', 'def conv (r : ℕ)', 'noncomputable def conv (r : ℕ)',
     "our `Int.instConditionallyCompleteLinearOrder` is noncomputable"),
    ('P/M39168.lean', '  clear h\n  induction z with\n  | tmul p x =>', '  clear h\n  induction z with\n  | zero => simp\n  | tmul p x =>',
     "our `TensorProduct` induction has a `zero` case"),
    ('P/M39168.lean', '  induction z with\n  | tmul p a => simp', '  induction z with\n  | zero => simp\n  | tmul p a => simp',
     "our `TensorProduct` induction has a `zero` case"),
    ('P/M91757.lean', 'norm_num [v599770, A, Fin.sum_univ_three]', 'norm_num [v599770, A, Fin.sum_univ_three, Matrix.cons_val_two]',
     "our `norm_num` does not reduce `![…] 2` without `Matrix.cons_val_two`"),
    ('P/M25147.lean', '(tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))',
     '(tendsto_measure_iUnion_accumulate (μ := C.ν) (f := E))', "our `tendsto_measure_iUnion_accumulate` calls the family `f`"),
    ('P/M04798.lean', 'exact Measure.map_smul _ measurable_fst.aemeasurable', 'exact Measure.map_smul _ _ _',
     "our `Measure.map_smul` takes `c μ f` and no measurability"),
    ('P/M29129.lean', "      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (w943557 i).pow (k i)) using 1\n      ext s",
     "      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (w943557 i).pow (k i)) using 1\n      all_goals try with_reducible_and_instances rfl\n      ext s",
     "our `convert` leaves instance goals (`Complex.addCommGroup = …`)"),
    ('P/M64718.lean', '(by convert h.w117086)⟩', '(by convert h.w117086 <;> try with_reducible_and_instances rfl)⟩',
     "our `convert` leaves the instance goal `Nat.instPreorder.toLE = instLENat`"),
    ('P/M17649.lean', '(by unfold wt at hS; convert hS)', '(by unfold wt at hS; convert hS <;> try with_reducible_and_instances rfl)',
     "our `convert` leaves the instance goal `Nat.instPreorder.toLE = instLENat`"),
    ('P/M30363.lean', "  show logDeriv ((fun w => ∏ i, (w - ρ i)) * g) z = _\n  rw [logDeriv_mul z", "  rw [logDeriv_mul z",
     "their `logDeriv_mul` is for `f * g`, ours for `fun z => f z * g z`: the goal is already in our form, so no `show`"),
    ('P/M31527.lean', "  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1\n  ext a",
     "  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1\n  all_goals try with_reducible_and_instances rfl\n  ext a",
     "our `convert` leaves an instance goal (`ContinuousENorm ℝ`) before the main one"),
    ('P/M46753.lean', 'by convert w163393 u1 using 1⟩', 'by convert w163393 u1 using 2 <;> first | rfl | (funext i; simp)⟩',
     "our `convert … using 1` leaves the membership `↔`; one level deeper, `rfl` and `funext; simp` close it"),
]

# (pattern, replacement, why): applied in every file; a `-- PORT:` line goes above each line it changes
REGEX_EDITS = [
    (r'(?<![\w.])ite_eq_(left_of_eq_true|right_of_eq_false) _ _ \(', r'ite_eq_\1 (',
     "their core `ite_eq_left_of_eq_true`/`ite_eq_right_of_eq_false` take `a b` explicitly; the shim's take only `h`"),
    (r'(?<=\bgcongr); norm_num$', ' <;> norm_num', 'our `gcongr` leaves numeral side goals (`1 ≤ 4`) after the one `norm_num` closed'),
    (r'(?<![\w.])EventuallyEqSet\.countable_iUnion\b', 'EventuallyEq.countable_iUnion',
     'their `EventuallyEqSet.countable_iUnion` is our `EventuallyEq.countable_iUnion`'),
    (r'(?<![\w.])TensorProduct\.inductionOn\b', 'TensorProduct.induction_on',
     'their `TensorProduct.inductionOn` is our `TensorProduct.induction_on`'),
    (r'(?<![\w.])(?:Filter\.)?eventuallyEqSet_iff\b', 'Filter.eventuallyEq_set',
     'their `eventuallyEqSet_iff` is our `Filter.eventuallyEq_set`'),
    (r'Finset\.prod_le_prod(?![\w\'₀])', "Finset.prod_le_prod'",
     "their `Finset.prod_le_prod` (ordered monoids) is our `Finset.prod_le_prod'`; our unprimed one is their `₀`"),
    (r'(?<![\w.])((?:Finset\.)?)prod_le_prod_of_subset_of_one_le(?![\w\'₀])', "\\1prod_le_prod_of_subset_of_one_le'",
     "their `prod_le_prod_of_subset_of_one_le` is our primed one (Mathlib dropped the prime later)"),
    (r'^(public import )Mathlib\.Basic\.Real\.Basic\b', '\\1Mathlib.Data.Real.Basic',
     'their Mathlib moved `Mathlib.Data.Real.Basic` to `Mathlib.Basic.Real.Basic`'),
    (r'(?<![\w.])logDeriv_prod(?![\w\'₀-₉])', 'logDeriv_prod_pi',
     'their `logDeriv_prod` (a product of functions) is `logDeriv_prod_pi` here; ours is for `fun x => ∏ i ∈ s, f i x`'),
    (r'(?<![\w.(])isIntegral_algebraMap_iff\.mp\b', '(isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective _ _)).mp',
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
    (['inertia_smul'], 'AlpogeZeros.Backport.IdealPointwise',
     '-- PORT: a lemma of Mathlib newer than our pin (AlpogeZeros/Backport/IdealPointwise.lean)'),
    (['add_divByMonic', 'smul_divByMonic', 'divByMonicHom', 'divByMonicHom_apply'], 'AlpogeZeros.Backport.PolynomialDivByMonic',
     '-- PORT: a lemma of Mathlib newer than our pin (AlpogeZeros/Backport/PolynomialDivByMonic.lean)'),
    (['adjoin_simple_add_algebraMap'], 'AlpogeZeros.Backport.AdjoinSimpleAdd',
     '-- PORT: a lemma of Mathlib newer than our pin (AlpogeZeros/Backport/AdjoinSimpleAdd.lean)'),
    (['ncard_Ico'], 'AlpogeZeros.Backport.SetCardIco',
     '-- PORT: a lemma of Mathlib newer than our pin (AlpogeZeros/Backport/SetCardIco.lean)'),
    (['house_pow'], 'AlpogeZeros.Backport.NumberFieldHouse',
     '-- PORT: a lemma of Mathlib newer than our pin (AlpogeZeros/Backport/NumberFieldHouse.lean)'),
    (['prod_mono_of_subset_of_le_one₀', 'prod_le_prod_of_subset_of_le_one₀'], 'AlpogeZeros.Backport.FinsetProdLeOne',
     '-- PORT: a lemma of Mathlib newer than our pin (AlpogeZeros/Backport/FinsetProdLeOne.lean)'),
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
        if os.path.relpath(dirpath, ROOT).startswith('Backport'):
            continue
        for fn in files:
            if not fn.endswith('.lean') or fn == 'PortShim.lean' and dirpath == ROOT:
                continue
            p = os.path.join(dirpath, fn)
            lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
            out, hit = [], False
            for line in lines:
                if rx.search(line) and not line.lstrip().startswith('--'):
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
    # already applied? (old and new can contain each other)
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


# 3. After a `convert`, our pin can leave an instance goal that theirs closes: our Mathlib has shortcut instances (such as
# `instance : AddCommMonoid ℂ`, Data/Complex/Basic.lean:416) that `convert`'s reducible `rfl` does not unfold. For every
# module whose last failure shows such a goal, a line closing it goes after the `convert` that precedes each error.
INSTANCE_GOALS = ['Complex.instAddCommMonoid = Complex.addCommGroup.toAddCommMonoid',
                  'Real.normedAddCommGroup = NonUnitalNormedRing.toNormedAddCommGroup']
CONVERT_FIX = 'all_goals try with_reducible_and_instances rfl'
CONVERT_WHY = "-- PORT: our `convert` leaves an instance goal theirs closes (a shortcut instance of our Mathlib)"
HERE = 'intake/raw/plans_2026-12-23/alpoge_zeros_port'
last = {}
if os.path.exists(os.path.join(HERE, 'build_log.tsv')):
    for line in open(os.path.join(HERE, 'build_log.tsv')):
        mod, st = line.split('\t')[:2]
        last[mod] = st
for mod, st in sorted(last.items()):
    if st != 'failed':
        continue
    rel = os.path.join(*mod.split('.')[1:]) + '.lean'
    p, e = os.path.join(ROOT, rel), os.path.join(HERE, 'build_errors', mod + '.txt')
    if not os.path.exists(e) or os.path.getmtime(e) < os.path.getmtime(p):
        continue                    # the error is older than the file: rebuild first
    text = open(e, encoding='utf-8').read()
    me = 'error: ' + os.path.join('Ports/AlpogeZeros/AlpogeZeros', rel) + ':'
    me0 = os.path.join('Ports/AlpogeZeros/AlpogeZeros', rel) + ':'
    text = re.sub(re.escape(me0) + r'(\d+):(\d+): error: ', lambda g: me + g.group(1) + ':' + g.group(2) + ': ', text)
    blocks = text.split('\nerror: ')
    hits = sorted({int(b.split(':')[1]) for b in ('\n' + text).split('\nerror: ')[1:]
                   if b.startswith(me[len('error: '):])
                   and (any(g in b for g in INSTANCE_GOALS) or re.search(r"\ncase e'_\d+", b))}, reverse=True)
    if not hits:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = set()
    for ln in hits:
        i = ln - 1                  # the convert may be on the error's own line
        while i >= 0 and not re.match(r'\s*(?:·\s*)?convert\b', lines[i]):
            i -= 1
        if i < 0 or i in done:
            continue
        ind = len(re.match(r'\s*(?:·\s*)?', lines[i]).group(0))
        j = i + 1                   # past the convert's continuation lines
        while j < len(lines) and lines[j].strip() and len(lines[j]) - len(lines[j].lstrip()) > ind:
            j += 1
        if any(CONVERT_FIX in l for l in lines[j:j + 2]):
            continue
        pad = ' ' * ind
        lines[j:j] = [f'{pad}{CONVERT_WHY}\n', f'{pad}{CONVERT_FIX}\n']
        done.add(i)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('convert fix', rel, sorted(done))


# 4. At their pin a hypothesis `x ∈ Set.Iio c` passes where `x < c` is expected; at ours it does not. For every module
# whose last failure is "Application type mismatch" with the argument of type `… ∈ Iio …` (Ioi, Iic, Ici) where an
# inequality is expected, the argument at the error's position is wrapped in `Set.mem_Iio.mp (…)`.
MEM = {'Iio': 'Set.mem_Iio.mp', 'Ioi': 'Set.mem_Ioi.mp', 'Iic': 'Set.mem_Iic.mp', 'Ici': 'Set.mem_Ici.mp'}
mism = re.compile(r'(\d+):(\d+): Application type mismatch: The argument\n\s+(\S+)\nhas type\n\s+.* ∈ (?:Set\.)?(Iio|Ioi|Iic|Ici) .*\n'
                  r'but is expected to have type\n\s+\S+ [<≤] \S+')
SKIP = set(os.environ.get('REPAIR_SKIP', '').split())
for mod, st in sorted(last.items()):
    if st != 'failed' or mod.split('.')[-1] in SKIP:
        continue
    rel = os.path.join(*mod.split('.')[1:]) + '.lean'
    p, e = os.path.join(ROOT, rel), os.path.join(HERE, 'build_errors', mod + '.txt')
    if not os.path.exists(e) or os.path.getmtime(e) < os.path.getmtime(p):
        continue
    text = open(e, encoding='utf-8').read()
    me = os.path.join('Ports/AlpogeZeros/AlpogeZeros', rel) + ':'
    sites = []
    # both forms: Lake's `error: <file>:L:C: msg` and lean's `<file>:L:C: error: msg`
    text = re.sub(re.escape(me) + r'(\d+):(\d+): error: ', lambda g: 'error: ' + me + g.group(1) + ':' + g.group(2) + ': ', text)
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
        # the term at the error's column (the printed `arg` can differ from the source, `c'.2` against `c'.property`)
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
            arg = g.group(0)
        lines[ln - 1] = line[:col] + f'({MEM[kind]} {arg})' + line[col + len(arg):]
        ind = re.match(r'\s*', line).group(0)
        lines[ln - 1:ln - 1] = [f'{ind}-- PORT: our pin does not read `∈ {kind}` as the inequality here\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('interval fix', rel, done)


# 5. An ambiguous name (our pin has, say, both `_root_.not_imp` and `Classical.not_imp` under `open Classical`) takes the
# `_root_` reading at the error's position.
amb = re.compile(r'(\d+):(\d+): Ambiguous term\n\s+([\w.\'₀-₉]+)\nPossible interpretations:(?:\n.*)*?\n\s+_root_\.\3 :')
for mod, st in sorted(last.items()):
    if st != 'failed' or mod.split('.')[-1] in SKIP:
        continue
    rel = os.path.join(*mod.split('.')[1:]) + '.lean'
    p, e = os.path.join(ROOT, rel), os.path.join(HERE, 'build_errors', mod + '.txt')
    if not os.path.exists(e) or os.path.getmtime(e) < os.path.getmtime(p):
        continue
    me = os.path.join('Ports/AlpogeZeros/AlpogeZeros', rel) + ':'
    text = re.sub(re.escape(me) + r'(\d+):(\d+): error: ', lambda g: 'error: ' + me + g.group(1) + ':' + g.group(2) + ': ',
                  open(e, encoding='utf-8').read())
    sites = []
    for chunk in text.split('error: ' + me)[1:]:
        g = amb.match(chunk)
        if g:
            sites.append((int(g.group(1)), int(g.group(2)), g.group(3)))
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
        print('ambiguity fix', rel, done)


# 6. A definition our pin cannot compile because an instance it uses is noncomputable here (`Int.instConditionally…`)
# gets `noncomputable`, where Lean says so.
nonc = re.compile(r"(\d+):(\d+): failed to compile definition, consider marking it as 'noncomputable' because it depends on '([^']+)'")
for mod, st in sorted(last.items()):
    if st != 'failed' or mod.split('.')[-1] in SKIP:
        continue
    rel = os.path.join(*mod.split('.')[1:]) + '.lean'
    p, e = os.path.join(ROOT, rel), os.path.join(HERE, 'build_errors', mod + '.txt')
    if not os.path.exists(e) or os.path.getmtime(e) < os.path.getmtime(p):
        continue
    me = os.path.join('Ports/AlpogeZeros/AlpogeZeros', rel) + ':'
    text = re.sub(re.escape(me) + r'(\d+):(\d+): error: ', lambda g: 'error: ' + me + g.group(1) + ':' + g.group(2) + ': ',
                  open(e, encoding='utf-8').read())
    sites = sorted({(int(g.group(1)), g.group(3)) for chunk in text.split('error: ' + me)[1:]
                    for g in [nonc.match(chunk)] if g}, reverse=True)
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
        print('noncomputable fix', rel, done)


# 7. A `TensorProduct` induction (`induction z with`, `induction z using … with`) at our pin has a `zero` alternative: where
# Lean says "Alternative `zero` has not been provided", a `| zero => simp` case goes in before the first alternative.
zalt = re.compile(r'(\d+):(\d+): Alternative `zero` has not been provided')
for mod, st in sorted(last.items()):
    if st != 'failed' or mod.split('.')[-1] in SKIP:
        continue
    rel = os.path.join(*mod.split('.')[1:]) + '.lean'
    p, e = os.path.join(ROOT, rel), os.path.join(HERE, 'build_errors', mod + '.txt')
    if not os.path.exists(e) or os.path.getmtime(e) < os.path.getmtime(p):
        continue
    me = os.path.join('Ports/AlpogeZeros/AlpogeZeros', rel) + ':'
    text = re.sub(re.escape(me) + r'(\d+):(\d+): error: ', lambda g: 'error: ' + me + g.group(1) + ':' + g.group(2) + ': ',
                  open(e, encoding='utf-8').read())
    sites = sorted({int(g.group(1)) for chunk in text.split('error: ' + me)[1:] for g in [zalt.match(chunk)] if g},
                   reverse=True)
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
        print('zero-case fix', rel, done)
