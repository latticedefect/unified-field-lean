# Weil I for the cancellation: the plan, mapped to the tree (2026-12-19)

Tom: "Start on it". The last open node of `DeligneBound` is the uniform error of `RH.RankinPower.UniformError`. The
`Sym^k` towers of `τ`'s pair must be `O((p^{11k/2} E)ⁿ)` with one `E` for every `k`. By the tensor-power trick
(`ramanujan_iff_uniformError`) that is Ramanujan for `τ`. Deligne's source for it is Weil I on the powers of the Kuga–Sato
variety. Its chain is below, step by step against the tree.

## The chain (Deligne, *La conjecture de Weil I*, 1974)

| Step | Statement | In the tree |
|---|---|---|
| 1. Rationality and trace formula | `Z(X, t) = ∏ det(1 − tF ∣ Hⁱ)^{(−1)^{i+1}}`; point counts are alternating traces (Grothendieck–Lefschetz, with coefficients) | For curves only: `WeilConjectures.weil_conjectures_curves` (P2M, proved: rationality, functional equation, RH). grh-compact has `ellAdicCohom`, the Galois action and `congruence_relation` for proper smooth schemes, but no trace formula. For the `j`-line with `Sym¹⁰`, the tower node `RH.TowerCancellation.TowerLefschetz` |
| 1a. Rationality with coefficients (done) | the `Sym^m` point sums of the Weierstrass family along `𝔽_{pⁿ}` are exponential sums | Proved: `RH.DworkCoeff.symSum_tower_isExpSum`, from Dwork (`pointCount_isExpSum`) and the fibre powers (`RH.TraceCoeff`); open: the signs and weights of the bases (`H¹_c` versus `H²_c`) |
| 2. Main Lemma (Weil I 3.2) | `F` lisse on a curve `U`, with real traces, pointwise pure of weight `β` at one point, `H²_c(U, F^{⊗2k})` of weight `2kβ + 2`: then `F` is pure of weight `β` at every point | **Analytic core proved now** (`RH.WeilOne`): Rankin positivity, Euler domination, Pringsheim and the tensor-power limit, with the geometric inputs (the trace formula for `F^{⊗2k}`, the weight of `H²_c`) as hypotheses |
| 3. Lefschetz pencils | a pencil on `X ⊂ Pᴺ`, the blow-up `X̃ → P¹`, vanishing cycles, Picard–Lefschetz, the monodromy of the vanishing cycles is big (Kazhdan–Margulis), so `H²_c` of its tensor powers is the coinvariants | Not in the tree. Mathlib has projective space and some schemes; no pencils, no vanishing cycles |
| 4. The trivial estimate on the pencil | pointwise purity makes the Euler product of `H¹(P¹, j_*E)` converge for `|t| < q^{−(β/2+1)}`, so its weights are at most `β + 2`. In middle degree that is slack `½` | Sequence analog for the `j`-line: `RH.RankinPower.tau_window` (`|τ(p)| ≤ 2p⁶`, from Hasse, which is in the tree) |
| 5. Induction on dimension | purity of `H^{d−1}` of the fibres, together with step 4, gives `|α| ≤ q^{d/2 + 1/2}` on `H^d(X)` | Base case, curves: in the tree (step 1) |
| 6. Tensor-power trick | apply step 5 to `X^k`: `|α|^k ≤ q^{dk/2 + 1/2}`, so `|α| ≤ q^{d/2}` | Proved: `RH.RankinPower.tensor_power_trick`, `ramanujan_iff_uniformError` |
| 7. The Kuga–Sato variety | a smooth projective model of the 10-fold fibre power of the universal elliptic curve over a modular curve (Deligne, Scholl), with `ρ_Δ` in its `H¹¹` | Not in the tree. FLT has the modular curves `X₀(N)` as function fields (`modularFunctionFieldC`), their places and Frobenius on places; Kronecker's congruence is proved (`RH.KroneckerVanishing`) |

## What the uniform error needs, concretely

For each `k`, step 5 on `KS^k` (dimension `11k`) with slack `½`. The slack does not grow with `k` because the induction
uses exact purity of the fibres, and only the last step, `H¹` on the pencil line, contributes `½`. Fibring `Y^k` by
products, `Y` the modular curve, does not do this: Künneth multiplies the slack by `k`. A pencil is needed.

## Order of work

1. The Main Lemma's analytic core (this step, `RH.WeilOne`). Lemmas:
   - mean-square of unit exponential sums;
   - extraction: a sum `O(Rⁿ)` has all bases of modulus at most `R`;
   - Pringsheim positivity: a nonnegative exponential sum has a positive real dominant base with positive coefficient;
   - pointwise purity from positivity.
2. The trace formula with coefficients for a curve, stated as a node in the record's terms. The curves' case of the
   P2M Weil statement is its constant-coefficient instance.
3. Pencils on `Y^k`, the vanishing-cycle sheaf and its monodromy, as nodes. Then step 4 on the pencil, from step 2 and
   the Main Lemma.
4. The induction (step 5) and the tensor-power trick (step 6, proved), giving `UniformError p √p` from the nodes of
   1–3.

Each of steps 2–3 is a theorem of the étale theory. They are named as nodes until built.
