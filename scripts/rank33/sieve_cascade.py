#!/opt/homebrew/bin/python3
"""sieve_cascade.py: after a box of the sieve, the rescore cascade C -> PARI and the record (job B of rank33_search).

  background            2000 random coprime fibers of |a| <= 3e6, 1 <= b <= 3e6 and the five leaderboard fibers of the
                        fibration (#4239, #6534 rank 32; #5160, #4594, #4647), rescored in PARI at 10^4, 3*10^4, 10^5,
                        10^6 over 211 < p: the family background for the z-scores; writes calibration.tsv.
  box NAME DESC RAW...  the cascade for one box, RAW = sieve_box survivors (S1 over 211 < p <= 10^4 at z >= 4.5):
                        C at P = 3*10^4 for all of them; the top 100000 by PARI at 10^5; the top 5000 by PARI at 10^6;
                        z at every depth against the background; root numbers (sieve_rootno.py) for the top 50 by S1 at
                        10^6 and on down the list until 10 have root number -1 (at most 100); then appends the box's
                        top 500 and every flagged one to candidates.tsv, its top 10000 from the C stages to
                        candidates_sieve.tsv, and a line to NOTES.md (State, Job B).
Flags (for job C): "z>r32,w=-1": z at 10^6 above both rank-32 fibers' and root number -1; "top10 w=-1": among the box's
10 best by S1 at 10^6 with root number -1.
Work files go to the scratchpad WORK; the record folder gets only the files above.
"""
import heapq, math, os, random, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
REC = os.environ.get("RANK33_REC", os.path.join(ROOT, "intake/raw/plans_2026-12-25/rank33_search"))
WORK = os.environ.get("RANK33_WORK", "/private/tmp/claude-501/s/196955477348/scratchpad/rank33_work")
SIEVE = os.environ.get("RANK33_SIEVE", "/private/tmp/claude-501/s/196955477348/scratchpad/sieve_box")
GP = "/opt/homebrew/bin/gp"
PY = "/opt/homebrew/bin/python3"
CUT = 211
N5 = int(os.environ.get("RANK33_N5", 100000))   # rescored at 10^5
N6 = int(os.environ.get("RANK33_N6", 5000))     # rescored at 10^6
NROOT = int(os.environ.get("RANK33_NROOT", 50))  # root numbers for the top NROOT, then on until 10 with w = -1
CURVES35 = os.environ.get("RANK33_CURVES35", "300")
DEPTHS = [10**4, 3 * 10**4, 10**5, 10**6]
KNOWN = [(-2868768, 362209, "#4239", 32), (-248188, 1981293, "#6534", 32), (870, 737, "#5160", 24), (125, 11, "#4594", 25),
         (-17, 6, "#4647", 21)]
os.makedirs(WORK, exist_ok=True)


def log(msg):
    line = time.strftime("%Y-%m-%d %H:%M:%S ") + msg
    print(line, flush=True)
    with open(os.path.join(REC, "sieve_run.log"), "a") as f:
        f.write(line + "\n")


def pari_rescore(pairs, xs, tag):
    """S1c, S2c over 211 < p <= X for each X in xs, from sieve_rescore.gp. Returns {(a,b): {X: (S1c, S2c, nprimes)}}."""
    inp = os.path.join(WORK, f"{tag}_in.gp")
    with open(inp, "w") as f:
        for a, b in pairs:
            f.write(f"[{a},{b}]\n")
    xs_s = "[" + ",".join(str(x) for x in xs) + "]"
    code = f'IN="{inp}"; XS={xs_s}; CUT={CUT}; NT=8; read("scripts/rank33/sieve_rescore.gp")'
    r = subprocess.run([GP, "-q", "-s", "2000000000"], input=code, capture_output=True, text=True, cwd=ROOT)
    out = {}
    for l in r.stdout.strip().split("\n"):
        v = l.split("\t")
        if len(v) < 9:
            continue
        a, b = (int(t) for t in v[0].split("/"))
        X, n = int(v[2]), int(v[3])
        out.setdefault((a, b), {})[X] = (float(v[6]), float(v[7]), n)
    if len(out) != len(pairs):
        log(f"WARNING {tag}: PARI returned {len(out)} of {len(pairs)}; stderr: {r.stderr[-500:]}")
    return out


def background():
    random.seed(20261225)
    R = []
    while len(R) < 2000:
        a, b = random.randint(-3 * 10**6, 3 * 10**6), random.randint(1, 3 * 10**6)
        if math.gcd(a, b) == 1:
            R.append((a, b))
    allp = R + [(a, b) for a, b, _, _ in KNOWN]
    t0 = time.time()
    res = pari_rescore(allp, DEPTHS, "background")
    log(f"background: {len(res)} fibers rescored to 10^6 in {time.time() - t0:.0f}s")
    rows = ["# family background: 2000 random coprime fibers T = a/b, |a| <= 3e6, 1 <= b <= 3e6 (seed 20261225); "
            "S1c = sum log(N_p/p), S2c = sum (1-(p-1)/N_p) log p over 211 < p <= X, from PARI ellap",
            "# kind\tlabel\trank\tX\tnprimes\tS1c\tS2c\tz1\tz2\tregion"]
    stats = {}
    for X in DEPTHS:
        v1 = [res[p][X][0] for p in R]
        v2 = [res[p][X][1] for p in R]
        m1, m2 = sum(v1) / len(v1), sum(v2) / len(v2)
        s1 = math.sqrt(sum((x - m1) ** 2 for x in v1) / len(v1))
        s2 = math.sqrt(sum((x - m2) ** 2 for x in v2) / len(v2))
        stats[X] = (m1, s1, m2, s2, res[R[0]][X][2])
        mx = max(v1)
        rows.append(f"background\tall\t-1\t{X}\t{res[R[0]][X][2]}\t{m1:.5f}\t{m2:.5f}\t{s1:.5f}\t{s2:.5f}\tmean/sd; max z1 {(mx - m1) / s1:.2f}")
        for reg, sel in [("A", lambda a, b: abs(a) <= 10**6 and b <= 10**6), ("B", lambda a, b: abs(a) > 10**6 and b <= 10**6),
                         ("C", lambda a, b: b > 10**6)]:
            w = [res[p][X][0] for p in R if sel(*p)]
            rows.append(f"background\tbox{reg}\t-1\t{X}\t\t{sum(w) / len(w):.5f}\t\t{math.sqrt(sum((x - sum(w) / len(w)) ** 2 for x in w) / len(w)):.5f}\t\tmean/sd of S1c over {len(w)} fibers in box {reg}")
    for a, b, lab, rk in KNOWN:
        for X in DEPTHS:
            m1, s1, m2, s2, n = stats[X]
            S1, S2, n = res[(a, b)][X]
            rows.append(f"known\t{lab} {a}/{b}\t{rk}\t{X}\t{n}\t{S1:.5f}\t{S2:.5f}\t{(S1 - m1) / s1:.3f}\t{(S2 - m2) / s2:.3f}\t")
    with open(os.path.join(REC, "calibration.tsv"), "w") as f:
        f.write("\n".join(rows) + "\n")
    log("calibration.tsv written")


def load_background():
    stats, known = {}, {}
    for l in open(os.path.join(REC, "calibration.tsv")):
        if l.startswith("#"):
            continue
        v = l.rstrip("\n").split("\t")
        if v[0] == "background" and v[1] == "all":
            stats[int(v[3])] = (float(v[5]), float(v[7]), float(v[6]), float(v[8]))
        if v[0] == "known":
            known.setdefault(v[1].split()[0], {})[int(v[3])] = (float(v[7]), float(v[8]))
    return stats, known


def box(name, desc, raws):
    stats, known = load_background()
    zr32 = max(known["#4239"][10**6][0], known["#6534"][10**6][0])
    # raw survivors, streamed to the pairs file (the C boxes give millions: nothing is held in memory but the top lists)
    inp = os.path.join(WORK, f"{name}_pairs.txt")
    nraw = 0
    with open(inp, "w") as f:
        for fn in raws:
            for l in open(fn):
                if l.startswith("#") or not l.strip():
                    continue
                v = l.split("\t", 2)
                f.write(f"{v[0]} {v[1]}\n")
                nraw += 1
    log(f"box {name}: {nraw} sieve survivors (S1 over 211 < p <= 10^4 at z >= 4.5)")
    # C at 3e4 (PV = 10^4, so the C output also carries S1 over 211 < p <= 10^4)
    t0 = time.time()
    outp = os.path.join(WORK, f"{name}_c30k.tsv")
    with open(inp) as fi, open(outp, "w") as fo:
        subprocess.run([SIEVE, "mode=pairs", "P=30000", f"cut={CUT}", "PV=10000", "PG=30000", "threads=8"], stdin=fi, stdout=fo,
                       check=True)
    log(f"box {name}: C rescore at 3e4 in {time.time() - t0:.0f}s")

    def c30rows():
        for l in open(outp):
            v = l.split("\t")
            yield (float(v[2]), int(v[0]), int(v[1]), float(v[3]), float(v[5]))  # S1_3e4, a, b, S2_3e4, S1_1e4

    best = heapq.nlargest(max(N5, 10000), c30rows())
    order = [(a, b) for _, a, b, _, _ in best]
    # record the C stages' top 10000
    with open(os.path.join(REC, "candidates_sieve.tsv"), "a") as f:
        if f.tell() == 0:
            f.write("# box\ta\tb\tS1_1e4\tS1_3e4\tS2_3e4\t(S1, S2 over 211 < p <= X from the C tables)\n")
        for s1, a, b, s2, s1k in best[:10000]:
            f.write(f"{name}\t{a}\t{b}\t{s1k:.5f}\t{s1:.5f}\t{s2:.5f}\n")
    del best
    # PARI at 1e5 for the top 100000
    t0 = time.time()
    top = order[:N5]
    r5 = pari_rescore(top, [10**5], f"{name}_p1e5")
    log(f"box {name}: PARI rescore of {len(top)} at 1e5 in {time.time() - t0:.0f}s")
    order5 = sorted(r5, key=lambda k: -r5[k][10**5][0])
    t0 = time.time()
    top = order5[:N6]
    r6 = pari_rescore(top, DEPTHS, f"{name}_p1e6")
    log(f"box {name}: PARI rescore of {len(top)} at 1e6 in {time.time() - t0:.0f}s")
    order6 = sorted(r6, key=lambda k: -r6[k][10**6][0])

    def z(k, X, i=0):
        m1, s1, m2, s2 = stats[X]
        v = r6[k][X][i]
        return (v - m1) / s1 if i == 0 else (v - m2) / s2

    # root numbers: top 50, then on until 10 with w = -1 (at most 100)
    t0 = time.time()
    rn = {}
    want = order6[:NROOT]
    while True:
        todo = [k for k in want if k not in rn]
        if todo:
            inp = os.path.join(WORK, f"{name}_rootno_in.txt")
            with open(inp, "w") as f:
                for a, b in todo:
                    f.write(f"{a} {b}\n")
            r = subprocess.run([PY, os.path.join(ROOT, "scripts/rank33/sieve_rootno.py"), "--procs", "8", "--curves35", CURVES35, inp],
                               capture_output=True, text=True, cwd=ROOT)
            for l in r.stdout.strip().split("\n"):
                v = l.split("\t")
                if len(v) >= 11:
                    rn[(int(v[0]), int(v[1]))] = v[2:]
        neg = [k for k in order6 if k in rn and rn[k][0] == "-1"]
        if len(neg) >= 10 or len(want) >= min(2 * NROOT, len(order6)):
            break
        want = order6[:min(len(want) + 10, 2 * NROOT)]
    log(f"box {name}: root numbers for {len(rn)} candidates in {time.time() - t0:.0f}s "
        f"({sum(1 for v in rn.values() if v[1] == 'factored')} factored)")
    top10neg = [k for k in order6 if k in rn and rn[k][0] == "-1"][:10]
    # append to candidates.tsv
    path = os.path.join(REC, "candidates.tsv")
    new = not os.path.exists(path)
    flagged = []
    with open(path, "a") as f:
        if new:
            f.write("# box\ta\tb\tS1\tS2\tz1_1e4\tz1_3e4\tz1_1e5\tz1_1e6\tz2_1e6\tnprimes\tP\troot_number\trootno_status\t"
                    "w_if_2\tflag\t(S1, S2 over the nprimes primes 211 < p <= P = 10^6, from PARI ellap; z against the family background in "
                    "calibration.tsv; w_if_2: the root number if the unfactored cofactor has exactly two prime factors)\n")
        for i, k in enumerate(order6):
            w = rn.get(k)
            flag = []
            if w and w[0] == "-1" and z(k, 10**6) > zr32:
                flag.append("z>r32,w=-1")
            if k in top10neg:
                flag.append("top10 w=-1")
            if i >= 500 and not flag:
                continue
            if flag:
                flagged.append((k, ",".join(flag)))
            f.write(f"{name}\t{k[0]}\t{k[1]}\t{r6[k][10**6][0]:.5f}\t{r6[k][10**6][1]:.5f}\t" +
                    "\t".join(f"{z(k, X):.3f}" for X in DEPTHS) + f"\t{z(k, 10**6, 1):.3f}\t{r6[k][10**6][2] - 46}\t1000000\t" +
                    (f"{w[0]}\t{w[1]}" + (f" ({w[5]} digits)" if w[1] == "unfactored" else "") + f"\t{w[6]}" if w else "\t\t") +
                    f"\t{','.join(flag)}\n")
    best = order6[0]
    bw = rn.get(best, ["?"])[0]
    lines = [f"box {name} flagged for job C: {len(flagged)}"]
    for k, fl in flagged:
        lines.append(f"  {k[0]}/{k[1]}  z1(1e6) {z(k, 10**6):.2f}  S1 {r6[k][10**6][0]:.4f}  w {rn[k][0]}  [{fl}]")
    for l in lines:
        log(l)
    # NOTES line
    sl = open(os.path.join(WORK, f"{name}_sieve_wall.txt")).read().strip() if os.path.exists(
        os.path.join(WORK, f"{name}_sieve_wall.txt")) else "?"
    nflag = sum(1 for _, fl in flagged if "z>r32" in fl)
    note = (f"- Box {name} ({desc}): {sl}; {nraw} survivors at z ≥ 4.5 (10⁴), cascade 3·10⁴ → 10⁵ (top 10⁵) → 10⁶ "
            f"(top 5000); best z at 10⁶ = {z(best, 10**6):.2f} at T = {best[0]}/{best[1]} (w = {bw}); the rank-32 fibers "
            f"are at z = {known['#4239'][10**6][0]:.2f} (#4239), {known['#6534'][10**6][0]:.2f} (#6534); "
            f"{nflag} with z above both and w = −1; top 10 with w = −1 flagged in candidates.tsv.\n")
    with open(os.path.join(REC, "NOTES.md"), "a") as f:
        f.write(note)
    log("NOTES.md: " + note.strip())


if __name__ == "__main__":
    if sys.argv[1] == "background":
        background()
    elif sys.argv[1] == "box":
        box(sys.argv[2], sys.argv[3], sys.argv[4:])
