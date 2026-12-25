#!/usr/bin/python3
"""failures.py [N]: the modules whose last entry in build_log.tsv is `failed` (or `stopped`), each with its first N error
blocks (default 1) from build_errors/<module>.txt. Run from the repository root."""
import os, re, sys
HERE = 'intake/raw/plans_2026-12-25/alpoge_p05_port'
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1
last = {}
for line in open(os.path.join(HERE, 'build_log.tsv')):
    m, s = line.split('\t')[:2]
    last[m] = s
for m in sorted(k for k, s in last.items() if s in ('failed', 'stopped')):
    text = open(os.path.join(HERE, 'build_errors', m + '.txt'), encoding='utf-8').read()
    blocks = [b for b in re.split(r'\n(?=error: )', text) if b.startswith('error: Ports/')]
    print('==', m, last[m], f'({len(blocks)} errors)')
    for b in blocks[:N]:
        print(b[:1500])
