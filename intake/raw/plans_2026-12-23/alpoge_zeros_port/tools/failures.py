#!/usr/bin/python3
"""failures.py: the modules whose last entry in build_log.tsv is `failed`, each with its first error line in its own file
(from build_errors/<module>.txt). Run from the repository root."""
import os, re
HERE = 'intake/raw/plans_2026-12-23/alpoge_zeros_port'
last = {}
for line in open(os.path.join(HERE, 'build_log.tsv')):
    m, s = line.split('\t')[:2]
    last[m] = s
for m in sorted(k for k, s in last.items() if s == 'failed'):
    rel = 'Ports/AlpogeZeros/' + m.replace('.', '/') + '.lean'
    errs = [l for l in open(os.path.join(HERE, 'build_errors', m + '.txt'), encoding='utf-8')
            if l.startswith('error: ' + rel)]
    print(m, '::', errs[0][len('error: ' + rel):].strip()[:200] if errs else '(no error line of its own)')
