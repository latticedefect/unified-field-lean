#!/usr/bin/env python3
"""scripts/milestones_due.py — the Lean committed since the last milestone pass that README.md does not name yet.

Tom 2026-12-30: "why don't you update the milestonres as they have come in", "update the milestone for the new commits are you paying attaendiong". Run it at
the start of every viewer pass and again right before the commit: it lists, for each commit with new Lean, the namespaces and the headline theorems (bold in
their docstrings) that README.md has no word of. Exit 1 when something is due. A
milestone commit carries the line `Milestones-through: SHA` in its message, the last commit it read, and the next run starts there: starting at the last README commit
would hide what is due whenever another session commits README. `--since REV` starts elsewhere, `--all` prints the named ones too. Reads git only; no Lean."""
import re, subprocess, sys

git = lambda *a: subprocess.run(['git', *a], capture_output=True, text=True, check=True).stdout
since = sys.argv[sys.argv.index('--since') + 1] if '--since' in sys.argv else (re.findall(r'^Milestones-through: (\w+)', git('log', '-1', '--grep=^Milestones-through: ', '--format=%B'), re.M) or [git('log', '-1', '--format=%H', '--', 'README.md').strip()])[-1]
readme, due = open('README.md', encoding='utf-8').read(), 0
THM = re.compile(r'/--((?:(?!-/).)*?)-/\s*theorem ([\w\'.]+)', re.S)
for line in git('log', '--reverse', '--format=%h %ad %s', '--date=format:%H:%M', f'{since}..HEAD').splitlines():
    sha = line.split()[0]
    files = [f for f in git('show', '--name-only', '--format=', '--diff-filter=AM', sha, '--', 'Vendor/*.lean').split() if 'Axioms' not in f and f != 'Vendor.lean']
    names = {}
    for f in files:
        new = '\n'.join(x[1:] for x in git('show', '--format=', '-U0', sha, '--', f).splitlines() if x.startswith('+') and not x.startswith('+++'))
        head = [n for d, n in THM.findall(new) if '**' in d]
        if head:
            names[f] = head
    if not names:
        continue
    named = any(re.search(r'\b' + re.escape(n.split('.')[-1]) + r'\b', readme) for h in names.values() for n in h)
    due += not named
    if named and '--all' not in sys.argv:
        continue
    print(('      ' if named else 'DUE   ') + line[:140])
    for f, h in names.items():
        print('        ' + f.replace('Vendor/Whole/', '') + ': ' + ', '.join(h[:7]) + (f' … {len(h)}' if len(h) > 7 else ''))
print(f'milestones_due: {due} commits with new Lean that README.md does not name, since {since[:9]}')
sys.exit(1 if due else 0)
