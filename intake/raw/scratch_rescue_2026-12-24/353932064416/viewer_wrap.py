import sys, os
sys.path.insert(0, os.path.join(os.getcwd(), 'scripts'))
import viewer
orig = viewer.read_jsonl
def read_jsonl(path):
    rows = orig(path)
    if str(path).endswith('routes.jsonl'):
        have = {r['name'] for r in rows}
        add = 0
        for g in orig(viewer.P('dag', 'graph.jsonl')):
            if g['name'] not in have:
                rows.append({'name': g['name'], 'module': g['module'], 'open': False, 'door': False, 'equiv': False,
                             'live': False, 'hyps': [], 'concl': '', 'reaches_open': [], 'used_by_doors': []})
                add += 1
        print(f'added {add} statements from graph.jsonl without route flags', flush=True)
    return rows
viewer.read_jsonl = read_jsonl
viewer.main()
