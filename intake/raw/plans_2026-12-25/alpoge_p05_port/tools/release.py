#!/usr/bin/python3
"""release.py: project-05 of the Alpöge–Anonymous–Claude release (anonymised edition, Sutherland's site), read in memory
from the two archives that hold it, `.lake/alpoge_dl/tar/Arithmetic_part6of14.tar.gz` and `…part7of14.tar.gz`. Nothing is
unpacked. `files()` maps each source path under `src/` (e.g. `P/M69823.lean`) to its bytes. Run from the repository root."""
import tarfile

PARTS = ['.lake/alpoge_dl/tar/Arithmetic_part6of14.tar.gz', '.lake/alpoge_dl/tar/Arithmetic_part7of14.tar.gz']
PREFIX = 'Arithmetic/project-05/src/'


def files():
    out = {}
    for part in PARTS:
        with tarfile.open(part) as t:
            for m in t.getmembers():
                if m.isfile() and m.name.startswith(PREFIX) and m.name.endswith('.lean'):
                    rel = m.name[len(PREFIX):]
                    data = t.extractfile(m).read()
                    assert rel not in out or out[rel] == data, rel
                    out[rel] = data
    return out


def meta(name):
    """A top-level file of project-05 (lakefile.toml, lean-toolchain, lake-manifest.json), from whichever part has it."""
    for part in PARTS:
        with tarfile.open(part) as t:
            try:
                return t.extractfile('Arithmetic/project-05/' + name).read()
            except KeyError:
                pass
    raise KeyError(name)
