"""Walk the Lean import closure of one module of openai/math at a fixed commit, file by file.

Fetches each file of the closure (raw.githubusercontent.com at the commit; files already under <out dir>/files are
reused), never the repository. For each file it records
whether the tree already holds the same blob under Ports/OpenaiErh/ (byte-identical, by git blob sha), a different
version, or nothing. Mathlib, Batteries, Lean and other non-OAI imports are not walked.

Usage: python3 walk_closure.py <commit> <root module> <out dir>
Writes <out dir>/closure.tsv (module, path, status, blob sha, bytes) and keeps every fetched file under
<out dir>/files/<path> so a port reads them from disk.
"""
import base64
import concurrent.futures as cf
import hashlib
import json
import os
import re
import subprocess
import sys

COMMIT, ROOT, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..'))
PORT = os.path.join(REPO, 'Ports', 'OpenaiErh')
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)', re.M)


def git_blob_sha(data: bytes) -> str:
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def fetch(path: str):
    """The file at the commit, from disk when an earlier run fetched it, else from raw.githubusercontent.com (not counted
    against the API rate limit). Returns (bytes, git blob sha), or (None, None) on a 404."""
    dest = os.path.join(OUT, 'files', path)
    if os.path.exists(dest):
        data = open(dest, 'rb').read()
        return data, git_blob_sha(data)
    url = f'https://raw.githubusercontent.com/openai/math/{COMMIT}/lean/{path}'
    for _ in range(4):
        r = subprocess.run(['curl', '-sS', '-w', '%{http_code}', '-o', '-', url], capture_output=True)
        code = r.stdout[-3:].decode()
        if code == '200':
            data = r.stdout[:-3]
            return data, git_blob_sha(data)
        if code == '404':
            return None, None
    raise RuntimeError(f'{url}: HTTP {code}')


def module_path(mod: str) -> str:
    return mod.replace('.', '/') + '.lean'


def main():
    os.makedirs(os.path.join(OUT, 'files'), exist_ok=True)
    seen, rows, frontier = set(), [], [ROOT]
    seen.add(ROOT)
    with cf.ThreadPoolExecutor(max_workers=16) as ex:
        while frontier:
            futs = {ex.submit(fetch, module_path(m)): m for m in frontier}
            frontier = []
            for fut in cf.as_completed(futs):
                mod = futs[fut]
                path = module_path(mod)
                data, sha = fut.result()
                if data is None:
                    rows.append((mod, path, 'not-found', '', 0))
                    continue
                dest = os.path.join(OUT, 'files', path)
                os.makedirs(os.path.dirname(dest), exist_ok=True)
                with open(dest, 'wb') as f:
                    f.write(data)
                local = os.path.join(PORT, path)
                if os.path.exists(local):
                    status = 'same' if git_blob_sha(open(local, 'rb').read()) == sha else 'changed'
                else:
                    status = 'missing'
                rows.append((mod, path, status, sha, len(data)))
                for imp in IMPORT.findall(data.decode('utf-8', 'replace')):
                    if imp.startswith('OAI.') and imp not in seen:
                        seen.add(imp)
                        frontier.append(imp)
            print(f'walked {len(rows)}, next {len(frontier)}', flush=True)
    rows.sort()
    with open(os.path.join(OUT, 'closure.tsv'), 'w') as f:
        f.write('module\tpath\tstatus\tblob\tbytes\n')
        for r in rows:
            f.write('\t'.join(map(str, r)) + '\n')
    from collections import Counter
    c = Counter(r[2] for r in rows)
    b = Counter()
    for r in rows:
        b[r[2]] += r[4]
    for k in sorted(c):
        print(f'{k}: {c[k]} files, {b[k] / 1e6:.2f} MB')


main()
