#!/usr/bin/env python3
"""scripts/blob_commit.py — commit text edits to shared files without sweeping other sessions' lines.

Reads a JSON spec on stdin:
  {"message_file": "<path>", "edits": [{"path": "...", "op": "after"|"before"|"replace"|"append", "anchor": "...", "text": "..."}]}
Each edit is applied, in order, to the file as it stands at HEAD and to the working file; an anchor must occur exactly once in
both. The HEAD versions are committed through a private index (read-tree HEAD, hash-object, commit-tree) and main is moved with
update-ref as a compare-and-swap, so a commit by another session in between makes this fail with nothing written. Only after the
commit lands are the working files rewritten (each read again first), which keeps other sessions' uncommitted lines in place.
The shared index is then reset to HEAD for the committed paths."""
import json, os, subprocess, sys, tempfile

def git(*args, env=None, inp=None):
    r = subprocess.run(['git', *args], capture_output=True, text=True, env=env, input=inp)
    if r.returncode != 0:
        sys.exit(f'git {" ".join(args)} failed: {r.stderr.strip()}')
    return r.stdout

def apply(src, e, where):
    op, text = e['op'], e['text']
    if op == 'append':
        return src + ('' if src.endswith('\n') else '\n') + text
    a = e['anchor']
    n = src.count(a)
    if n != 1:
        sys.exit(f'{e["path"]} ({where}): anchor occurs {n} times: {a[:80]!r}')
    if op == 'after':
        return src.replace(a, a + text)
    if op == 'before':
        return src.replace(a, text + a)
    if op == 'replace':
        return src.replace(a, text)
    sys.exit(f'unknown op {op}')

spec = json.load(sys.stdin)
base = git('rev-parse', 'HEAD').strip()
paths = list(dict.fromkeys(e['path'] for e in spec['edits']))
head = {p: git('show', f'{base}:{p}') for p in paths}
work = {}
for p in paths:
    with open(p, encoding='utf-8') as f:
        work[p] = f.read()
work_orig = dict(work)
for e in spec['edits']:
    head[e['path']] = apply(head[e['path']], e, 'HEAD')
    work[e['path']] = apply(work[e['path']], e, 'working file')

fd, idx = tempfile.mkstemp(prefix='blob_commit_index_')
os.close(fd)
os.remove(idx)
env = dict(os.environ, GIT_INDEX_FILE=idx)
try:
    git('read-tree', base, env=env)
    for p in paths:
        sha = git('hash-object', '-w', '--stdin', '--path', p, inp=head[p]).strip()
        mode = git('ls-tree', base, '--', p).split()[0]
        git('update-index', '--cacheinfo', f'{mode},{sha},{p}', env=env)
    tree = git('write-tree', env=env).strip()
finally:
    if os.path.exists(idx):
        os.remove(idx)
commit = git('commit-tree', tree, '-p', base, '-F', spec['message_file']).strip()
git('update-ref', 'refs/heads/main', commit, base)

for p in paths:
    with open(p, encoding='utf-8') as f:
        now = f.read()
    new = work[p]
    if now != work_orig[p]:
        # the working file moved since it was read: apply the edits again to what is there now
        new = now
        for e in spec['edits']:
            if e['path'] == p:
                new = apply(new, e, 'working file (reread)')
    data = new
    with open(p, 'w', encoding='utf-8') as f:
        f.write(data)
git('reset', '-q', '--', *paths)
print(commit)
