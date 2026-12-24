#!/usr/bin/env python3
"""drop_inst.py NAME REASON: remove the instance NAME from the `attribute [-instance]` lines of the laid-out files not yet built.

For an instance name that exists nowhere in the tree (the upstream file that declares it is replaced by a Vendor/P2M copy in which
the fact is not an instance), removing it from `attribute [-instance]` changes nothing. Each changed line keeps its other names and
gets a `-- PORT:` comment with REASON; a line left with no name becomes the comment. Each change is recorded in ../flt_ports.json as
[old line, new line]. Files already built (../build/build_log.tsv) are left alone. Run from the repository root."""
import json, os, re, sys

HERE = 'intake/raw/plans_2026-12-23/flt_inputs'
PORTS = os.path.join(HERE, 'flt_ports.json')
name, reason = sys.argv[1], sys.argv[2]
built = set()
log = os.path.join(HERE, 'build', 'build_log.tsv')
if os.path.exists(log):
    for line in open(log):
        m, s = line.split('\t')[:2]
        (built.add if s == 'built' else built.discard)(m)
ports = json.load(open(PORTS, encoding='utf-8')) if os.path.exists(PORTS) else {}
tok = re.compile(r'(?<![\w.\'])' + re.escape(name) + r'(?![\w\'])')
n = 0
for rel in open(os.path.join(HERE, 'build', 'written.txt')).read().split():
    mod = 'Vendor.FLT.' + rel[:-5].replace('/', '.')
    if mod in built:
        continue
    dst = os.path.join('Vendor/FLT', rel)
    lines = open(dst, encoding='utf-8').read().splitlines(keepends=True)
    changed = False
    for i, ln in enumerate(lines):
        if ln.startswith('attribute [-instance] ') and tok.search(ln):
            body, comment = (ln.rstrip('\n').split(' -- ', 1) + [''])[:2]
            names = [x for x in body[len('attribute [-instance] '):].split() if x != name]
            note = '-- PORT: removed ' + name.split('.')[-1][:40] + '…: ' + reason
            new = ('attribute [-instance] ' + ' '.join(names) + ' ' + note if names else note) + '\n'
            if comment:
                new = new.rstrip('\n') + ' (and: ' + comment + ')\n'
            assert ''.join(lines).count(ln) == 1, ('line not unique', dst)
            ports.setdefault(rel, []).append([ln, new])
            lines[i] = new
            changed = True
            n += 1
    if changed:
        open(dst, 'w', encoding='utf-8').write(''.join(lines))
json.dump(ports, open(PORTS, 'w', encoding='utf-8'), indent=1, ensure_ascii=False)
print(n, 'lines changed')
