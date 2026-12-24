import sys
st = 'dag/STATE.md'; bl = 'dag/backlog.tsv'
S = open(st, encoding='utf-8').read()
B = open(bl, encoding='utf-8').read()
def rep(t, old, new):
    assert t.count(old) == 1, (old[:60], t.count(old))
    return t.replace(old, new)
S2 = rep(S, "WaveGlue, BianchiHecke}`", "WaveGlue, BianchiHecke, Slices}`")
S2 = rep(S2, "`RH.Glue`, 83 theorems, standard axioms; quick tests in `scratch/`", "`RH.Glue`, 117 theorems, standard axioms; quick tests in `scratch/`")
S2 = rep(S2, "with area transform `(1 − 2^{−2s})Γ(s)ζ(2s)` (`RH.YangMillsTheta.mellin_heatTraceSO3`). How the record",
 "with area transform `(1 − 2^{−2s})Γ(s)ζ(2s)` (`RH.YangMillsTheta.mellin_heatTraceSO3`). The slices (Tom: \"Build the slices and the Ramanujan bound for the wave\"): the operators of `Gam ℤ`, `Gam ℤ[i]`, `Gam ℤ[ω]` keep `ℍ²`, `ℍ³` (`RH.QuaternionRung.ints_slice`, `gaussian_slice`, `eisenstein_slice`), and on `ℍ²` the operator of `Gam ℤ` is `RH.BilliardBound`'s `T_p` (`ints_hecke_eq_billiard`). Attack point: Ramanujan–Petersson `|λ_p| ≤ 2√p` for the wave, the hypothesis of `RH.Glue.wave_adelic`; open for Maaß forms (best accepted bound Kim–Sarnak's `7/64`; A. Unterberger's `SL(2, ℤ)` preprints arXiv:2004.00284, 2001.10956 unchecked). How the record")
S2 = rep(S2, "their octavian next step is the record's `E8Harmonic`/`E8Jitterbug`; the waves of `RH.BilliardBound` vanish on Hartnoll–Zhiboedov's M-theory billiard walls. Ten stitches in `NOTES.md` |",
 "their octavian next step is the record's `E8Harmonic`/`E8Jitterbug`. Twelve stitches in `NOTES.md` |")
B2 = rep(B, "the Bianchi generators (bianchi_generators); open: the slices H^2, H^3 in H^5; no route)",
 "the Bianchi generators (bianchi_generators); the slices H^2, H^3 in Slices.lean; no route)")
assert B2.endswith('\n')
row = ("UNFILED(joins RH.QuaternionRung to RH.BilliardBound (Tom: \"Build the slices and the Ramanujan bound for the wave\"): "
 "a matrix with entries in a plane of the quaternions closed under sums, products, conjugation and real scaling keeps that plane's slice (act_plane), "
 "so the operators of Gam Z, Gam Z[i], Gam Z[omega] keep H^2, H^3 (ints_slice, gaussian_slice, eisenstein_slice); "
 "on H^2 [[a, b], [0, d]] acts as z -> (az + b)/d (act_upper); RH.BilliardBound's coset matrices represent the cosets of Gam Z in Hk(p^2) (isReps_ints); "
 "so the operator of Gam Z on H^2 is RH.BilliardBound.heckeOp (ints_hecke_eq_billiard, ints_hecke_slice_billiard); "
 "the Ramanujan bound for the wave not built: open for Maass forms; no route)\t34\t0\tVendor/Whole/Dec22/HartnollAdelic/Slices.lean\n")
B2 = B2 + row
# write only after all checks passed
open(st, 'w', encoding='utf-8').write(S2)
open(bl, 'w', encoding='utf-8').write(B2)
print('ok')
