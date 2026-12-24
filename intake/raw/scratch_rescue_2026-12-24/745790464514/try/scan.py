import os, re, sys, collections
ROOT = 'Ports/AlpogeZeros/AlpogeZeros'
LOG = 'intake/raw/plans_2026-12-23/alpoge_zeros_port/build_log.tsv'
names = set(open(sys.argv[1]).read().split('\n'))
extra_src = sys.argv[2:]
suff = set()
def add(n):
    parts = n.split('.')
    for i in range(len(parts)):
        suff.add('.'.join(parts[i:]))
for n in names: add(n)
prefixes = set()
for n in names:
    ps = n.split('.')
    for i in range(1, len(ps)): prefixes.add('.'.join(ps[:i]))
decl = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|nonrec\s+|scoped\s+|local\s+)*'
                  r'(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque|axiom)\s+([^\s:({\[]+)')
field = re.compile(r'^\s+([^\s:({\[|]+)\s*:')            # structure fields, roughly
ctor = re.compile(r'^\s*\|\s*([^\s:({\[]+)')
last = {}
for line in open(LOG):
    m, s = line.split('\t')[:2]; last[m] = s
files = []
for sub in ('P', 'Q', 'Statements', 'Backport'):
    for fn in os.listdir(os.path.join(ROOT, sub)):
        if fn.endswith('.lean'): files.append((sub, fn))
srcs = [os.path.join(ROOT, a, b) for a, b in files] + [os.path.join(ROOT, 'PortShim.lean')] + extra_src
for p in srcs:
    for l in open(p, encoding='utf-8'):
        for rx in (decl, field, ctor):
            g = rx.match(l)
            if g: add(g.group(1))
STOP = set('''field_simp norm_num exact_mod_cast push_cast with_reducible_and_instances with_reducible simp_rw simp_all
nth_rw nth_rewrite rw_mod_cast norm_cast split_ifs by_cases by_contra fin_cases interval_cases simp_arith positivity
ext1 refine_lift apply_fun push_neg set_option unfold_let filter_upwards induction_on lift_lets ring_nf field_simps
change_at gcongr_discharger linear_combination exists_intro use_discharger simp_intro conv_lhs conv_rhs rename_i
apply_rules by_contra! all_goals any_goals on_goal case' exact? apply? simpa? show_term decreasing_by
termination_by decreasing_tactic native_decide aesop_cat match_target bound_tac unfold_projs subst_vars
compute_degree monicity monicity! dsimp_only simp_only fun_prop measurability continuity borelize'''.split())
ident = re.compile(r"(?<![\w.'₀-₉!?])([A-Za-z_αβγδεζηθικλμνξοπρστυφχψωΑ-Ωℓ𝓝𝓛][\w.'₀-₉!?ℓ]*)")
report = collections.defaultdict(set)
for sub, fn in files:
    mod = f'AlpogeZeros.{sub}.{fn[:-5]}'
    if sub == 'Backport' or last.get(mod) == 'built': continue
    txt = open(os.path.join(ROOT, sub, fn), encoding='utf-8').read()
    txt = re.sub(r'/-.*?-/', ' ', txt, flags=re.S)
    txt = re.sub(r'--[^\n]*', ' ', txt)
    txt = re.sub(r'"(?:\\.|[^"\\])*"', ' ', txt)
    for line in txt.split('\n'):
        if re.match(r'\s*(public\s+)?(meta\s+)?import\s', line): continue
        for t in ident.findall(line):
            t = t.rstrip('.')
            parts = t.split('.')
            if len(parts) == 1:
                if '_' not in t or t in STOP or t in suff or t.startswith('_'): continue
                report[t].add(f'{sub}.{fn[:-5]}'); continue
            if parts[0] not in prefixes and parts[0] not in suff: continue      # a local or bound variable
            # longest known head; the rest is projections / dot notation
            k = max((i for i in range(1, len(parts) + 1) if '.'.join(parts[:i]) in suff or '.'.join(parts[:i]) in prefixes), default=0)
            if k == 0 or k == len(parts): continue
            head = '.'.join(parts[:k])
            if head in prefixes:     # a namespace: its next component should be a name in it
                miss = head + '.' + parts[k]
                if parts[k].isdigit() or parts[k] in ('mp', 'mpr', 'symm', 'trans', 'le', 'lt', 'ne'): continue
                report[miss].add(f'{sub}.{fn[:-5]}')
for t, fs in sorted(report.items(), key=lambda x: -len(x[1])):
    print(f'{len(fs):4d}  {t:50s} {" ".join(sorted(fs)[:4])}')
