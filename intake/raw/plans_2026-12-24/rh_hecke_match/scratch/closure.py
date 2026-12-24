# Walk the import closure of this unit's modules inside the repository and list the
# files of that closure that git does not track.  Usage, from the repository root:
#   /usr/bin/python3 intake/raw/plans_2026-12-24/rh_hecke_match/scratch/closure.py
import os, re, subprocess, sys
ROOTS = ["Vendor.Whole.Dec24.HeckeMatchLevelOne." + m for m in
         ["LevelOnePlaces", "GeomFibreCount", "OggPlaces", "DegeneracyLegs"]]
imp = re.compile(r'^(?:public\s+)?import\s+(\S+)')
def path_of(mod):
    p = mod.replace('.', '/') + '.lean'
    return p if os.path.isfile(p) else None
seen, todo, files = set(), list(ROOTS), []
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    p = path_of(m)
    if p is None:
        continue
    files.append(p)
    with open(p, encoding='utf-8') as f:
        for line in f:
            m2 = imp.match(line)
            if m2 and not line.startswith(' '):
                todo.append(m2.group(1))
tracked = set(subprocess.run(['git', 'ls-files', '--'] + files, capture_output=True, text=True).stdout.split())
untracked = sorted(f for f in files if f not in tracked)
print(f"closure files in repo: {len(files)}; untracked: {len(untracked)}")
for f in untracked:
    print(f)
