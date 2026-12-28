"""Source edits for Ports/AxiomWeil (AxiomMath/Weil @ 27cdb20, AxiomMath/Stacks @ 012108f) at our pin, 2026-12-27.

The port was written for Lean v4.34.0-rc2 / Mathlib 16edf57; ours is Lean v4.33.1 / Mathlib 0df444a. Mechanical changes:

  TFAE   Mathlib #42663 (between the pins) made `List.TFAE.out` 1-based: `h.out i j` there is `h.out (i-1) (j-1)` here, and
         its two new side arguments (`i ≠ 0`, `j ≠ 0`, passed explicitly as `(by decide) (by decide)`) do not exist here.
  CORE   Lean v4.34 renamed core lemmas: `if_pos`/`if_neg`/`dif_pos`/`dif_neg` became `ite_eq_left`/`ite_eq_right`/
         `dite_eq_left`/`dite_eq_right`, and `ite_cond_eq_true`/`ite_cond_eq_false`/`dite_cond_eq_true`/`dite_cond_eq_false`
         became `ite_eq_left_of_eq_true`/`ite_eq_right_of_eq_false`/`dite_eq_left_of_eq_true`/`dite_eq_right_of_eq_false`.
         The old names are used back.
  RENAME Mathlib renames between the pins (16edf57 keeps the old names as deprecated aliases): `Set.equivOfEq` is our
         `Equiv.setCongr`, `Set.orderIsoOfEq` our `OrderIso.setCongr`, with their `_apply`/`_symm_apply` simp lemmas.

Comments are left alone. Every edited line ends with `-- PORT: <pass>`. Files named in SKIP (built at our pin unedited) are
not touched. Usage (repository root): /opt/homebrew/bin/python3 -I scripts/weil_port_source_edits.py Ports/AxiomWeil [skip-list]
Idempotent: an edited line carries its marker and is not edited again.
"""
import os, re, sys

CORE = {
    'ite_eq_left': 'if_pos', 'ite_eq_right': 'if_neg', 'dite_eq_left': 'dif_pos', 'dite_eq_right': 'dif_neg',
    'ite_eq_left_of_eq_true': 'ite_cond_eq_true', 'ite_eq_right_of_eq_false': 'ite_cond_eq_false',
    'dite_eq_left_of_eq_true': 'dite_cond_eq_true', 'dite_eq_right_of_eq_false': 'dite_cond_eq_false',
}
RENAME = {
    'Set.equivOfEq': 'Equiv.setCongr', 'Set.equivOfEq_apply': 'Equiv.setCongr_apply',
    'Set.equivOfEq_symm_apply': 'Equiv.setCongr_symm_apply',
    'Set.orderIsoOfEq': 'OrderIso.setCongr', 'Set.orderIsoOfEq_apply': 'OrderIso.setCongr_apply',
    'Set.orderIsoOfEq_symm_apply': 'OrderIso.setCongr_symm_apply',
}
RENAME_RE = re.compile(r"(?<![A-Za-z0-9_'.])(" + '|'.join(re.escape(k) for k in sorted(RENAME, key=len, reverse=True))
                       + r")(?![A-Za-z0-9_'!?])")
CORE_RE = re.compile(r"(?<![A-Za-z0-9_'.])(" + '|'.join(sorted(CORE, key=len, reverse=True)) + r")(?![A-Za-z0-9_'!?])")
OUT_RE = re.compile(r"(?<!Fact)\.out(\s+)(\d+)(\s+)(\d+)(?![0-9])")
DECIDE_RE = re.compile(r"(\.out\s+\(?\d+\)?\s+\(?\d+\)?\s+(?:\(by rfl\)|rfl)\s+(?:\(by rfl\)|rfl))\s+\(by decide\)\s+\(by decide\)")


def code_spans(line, in_block):
    """Split a line into (is_code, text) pieces, tracking /- -/ nesting; returns pieces and new nesting depth."""
    pieces, i, depth, buf, code = [], 0, in_block, '', in_block == 0
    while i < len(line):
        if depth == 0 and line.startswith('--', i):
            if buf: pieces.append((True, buf))
            pieces.append((False, line[i:]))
            return pieces, depth
        if line.startswith('/-', i):
            if depth == 0 and buf:
                pieces.append((True, buf)); buf = ''
            depth += 1; buf += '/-'; i += 2; continue
        if depth > 0 and line.startswith('-/', i):
            depth -= 1; buf += '-/'; i += 2
            if depth == 0:
                pieces.append((False, buf)); buf = ''
            continue
        if depth == 0 and line[i] == '"':
            j = i + 1
            while j < len(line) and line[j] != '"':
                j += 2 if line[j] == '\\' else 1
            pieces.append((True, buf)); buf = ''
            pieces.append((False, line[i:j + 1])); i = j + 1; continue
        buf += line[i]; i += 1
    if buf: pieces.append((depth == 0, buf))
    return pieces, depth


def edit(text):
    out, depth, counts = [], 0, {'TFAE': 0, 'CORE': 0, 'RENAME': 0}
    for line in text.split('\n'):
        pieces, depth2 = code_spans(line, depth)
        depth = depth2
        if '-- PORT:' in line:
            out.append(line); continue
        tags, new = [], []
        for is_code, s in pieces:
            if is_code:
                s2 = DECIDE_RE.sub(r'\1', s)
                s2, n1 = OUT_RE.subn(lambda m: f'.out{m.group(1)}{int(m.group(2)) - 1}{m.group(3)}{int(m.group(4)) - 1}'
                                     if int(m.group(2)) > 0 and int(m.group(4)) > 0 else m.group(0), s2)
                if s2 != s and n1:
                    tags.append('TFAE'); counts['TFAE'] += 1
                s3, n2 = CORE_RE.subn(lambda m: CORE[m.group(1)], s2)
                if n2:
                    tags.append('CORE'); counts['CORE'] += n2
                s3, n3 = RENAME_RE.subn(lambda m: RENAME[m.group(1)], s3)
                if n3:
                    tags.append('RENAME'); counts['RENAME'] += n3
                new.append(s3)
            else:
                new.append(s)
        nl = ''.join(new)
        if tags:
            nl = nl.rstrip() + '  -- PORT: ' + ' '.join(sorted(set(tags)))
        out.append(nl)
    return '\n'.join(out), counts


def main():
    port = sys.argv[1]
    skip = set()
    if len(sys.argv) > 2:
        skip = {l.strip() for l in open(sys.argv[2]) if l.strip()}
    tot = {'TFAE': 0, 'CORE': 0, 'RENAME': 0}; nfiles = 0
    for root, _, files in os.walk(port):
        for fn in files:
            if not fn.endswith('.lean'):
                continue
            p = os.path.join(root, fn)
            mod = os.path.relpath(p, port)[:-5].replace(os.sep, '.')
            if mod in skip:
                continue
            with open(p, encoding='utf-8') as f:
                t = f.read()
            new, c = edit(t)
            if new != t:
                with open(p, 'w', encoding='utf-8') as f:
                    f.write(new)
                nfiles += 1
                for k in tot: tot[k] += c[k]
    print(f"TFAE lines {tot['TFAE']}, core renames {tot['CORE']}, Mathlib renames {tot['RENAME']}, in {nfiles} files")


if __name__ == '__main__':
    main()
