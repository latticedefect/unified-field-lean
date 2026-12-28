"""Heartbeat budgets for Ports/AxiomWeil declarations that time out at our pin, 2026-12-28.

Lean v4.33.1 / Mathlib 0df444a elaborate some of the port's proofs more slowly than v4.34.0-rc2 / Mathlib 16edf57, where
they were written. For every `(deterministic) timeout` in a build log this puts, on the one declaration that times out,
`set_option maxHeartbeats 800000 in` (elaboration or kernel) or `set_option synthInstance.maxHeartbeats 80000 in`
(instance search), each marked `-- PORT: heartbeats`. A declaration that times out again under a budget this pass put
there moves up one step (800000, 1600000, 4000000; 80000, 200000); past the last step it is left for a proof repair, and
a budget the authors wrote is never changed. A resource setting only: nothing is assumed. Each run is idempotent for its
log.

Usage (repository root): /opt/homebrew/bin/python3 -I scripts/weil_port_heartbeats.py <build log> [--dry]
"""
import re, sys, collections

DECL = re.compile(r"^(?:(?:private|protected|noncomputable|nonrec|public|partial|unsafe|scoped)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|example|irreducible_def|opaque)\b")


MAIN = (800000, 1600000, 4000000)      # elaboration and kernel; a timeout past the last is a proof repair
SYNTH = (80000, 200000)


def main():
    log = sys.argv[1]
    dry = '--dry' in sys.argv
    hits = collections.defaultdict(set)   # file -> {(line, kind)}
    lines = open(log, encoding='utf8', errors='replace').read().split('\n')
    for i, l in enumerate(lines):
        m = re.match(r'^error: (Ports/AxiomWeil/\S+?\.lean):(\d+):(\d+): (.*)', l)
        if not m:
            continue
        msg = m.group(4) + ' ' + (lines[i + 1] if i + 1 < len(lines) else '')
        if 'deterministic) timeout' not in msg and '(kernel) deterministic timeout' not in msg:
            continue
        kind = 'synth' if 'at `typeclass`' in msg else 'main'
        hits[m.group(1)].add((int(m.group(2)), int(m.group(3)), kind))
    nfiles = ndecl = 0
    for path, hs in sorted(hits.items()):
        src = open(path, encoding='utf-8').read().split('\n')
        starts = {}
        for ln, col, kind in hs:
            j = min(ln - 1, len(src) - 1)
            if col == 0 and (src[j].startswith(('/--', '@[')) or DECL.match(src[j])):
                # reported at the declaration's own start, its docstring or attributes
                starts.setdefault(j, set()).add(kind)
                continue
            while j >= 0 and not DECL.match(src[j]):
                j -= 1
            if j < 0:
                continue
            # move up over attributes and the docstring
            k = j
            while k > 0 and src[k - 1].startswith('@['):
                k -= 1
            if k > 0 and src[k - 1].rstrip().endswith('-/'):
                d = k - 1
                while d >= 0 and not src[d].lstrip().startswith('/--'):
                    d -= 1
                if d >= 0:
                    k = d
            starts.setdefault(k, set()).add(kind)
        added = 0
        for k in sorted(starts, reverse=True):
            # options already put on this declaration, just above it
            above = k
            while above > 0 and src[above - 1].startswith('set_option '):
                above -= 1
            opts = src[above:k]
            new = []
            bumped = False
            for kind, key, ladder, text in (
                    ('main', 'maxHeartbeats', MAIN, 'slower elaboration at our pin'),
                    ('synth', 'synthInstance.maxHeartbeats', SYNTH, 'instance search')):
                if kind not in starts[k]:
                    continue
                pat = re.compile(r'^set_option ' + re.escape(key) + r' (\d+) in')
                have = [(i, int(m.group(1))) for i, o in enumerate(opts) for m in [pat.match(o)] if m]
                if not have:
                    new.append(f'set_option {key} {ladder[0]} in  -- PORT: heartbeats ({text})')
                    continue
                i, v = have[0]
                if '-- PORT: heartbeats' not in opts[i]:
                    continue   # the authors' own budget: a proof repair, not this pass
                up = [x for x in ladder if x > v]
                if up:
                    src[above + i] = f'set_option {key} {up[0]} in  -- PORT: heartbeats ({text})'
                    bumped = True
            if new:
                src[k:k] = new
            if new or bumped:
                added += 1
        if added:
            nfiles += 1; ndecl += added
            if not dry:
                open(path, 'w', encoding='utf-8').write('\n'.join(src))
    print(f'{ndecl} declarations in {nfiles} files')


if __name__ == '__main__':
    main()
