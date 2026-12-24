import json, re, collections
rows = [json.loads(l) for l in open('dag/routes.jsonl')]
proj = re.compile(r'^(RH|RHIntake|YM\w*|YangMills|OAI|Alpoge|New|Lib|StatementsV3|Framework|P2MW|Thermo47|CerednikDrinfeld|ModularCurve|WeierstrassCurve)\.')
cnt = collections.Counter(); n_named = 0; n_inline = 0; n_none = 0
conclProved = {}
for r in rows:
    if not r['hyps']: conclProved[r['concl'].strip()] = r['name']
for r in rows:
    hs = r['hyps']; nm = set()
    props = 0
    for h in hs:
        m = re.match(r'^[\(\{\[⦃]\s*([^:]+?)\s*:\s*(.*?)[\)\}\]⦄]$', h.strip(), re.S)
        if not m: continue
        binder, t = m.group(1), m.group(2).strip()
        head = t.split(' ')[0].strip('()')
        last = head.rsplit('.',1)[-1]
        if re.search(r'[=≤<≥>≠∈∣↔→∀∃∧∨¬]', t.split(' ')[0]) is None and re.search(r'^[=≤<≥>≠]', t) is None:
            pass
        isrel = bool(re.search(r'\s(=|≤|<|≥|>|≠|∈|∣|↔)\s', ' '+t+' ')) and not proj.match(head)
        if isrel or t.startswith(('∀','∃','¬')): props += 1
        if proj.match(head) and last[:1].isupper() and binder.split()[0].startswith('h'):
            nm.add(head)
    if not hs: n_none += 1
    elif nm: n_named += 1; [cnt.update([h]) for h in nm]
    else: n_inline += 1
print(f'statements {len(rows)}: no binders at all {n_none}; binders but no named project proposition {n_inline}; at least one named project proposition as a hypothesis {n_named}')
print('distinct named project propositions carried as hypotheses:', len(cnt))
proved_names = set(r['name'] for r in rows)
print('--- the 70 most carried (count = statements carrying it) ---')
for h,c in cnt.most_common(70): print(f'{c:5d}  {h}')
json.dump(cnt, open('/private/tmp/claude-501/s/093040277377/scratchpad/hyp_counts.json','w'))
