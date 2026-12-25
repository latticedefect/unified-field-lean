import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.ZeroBoost
import Vendor.Whole.Dec24.PlaneJoins.BoostWick
import Vendor.Whole.Dec24.PlaneJoins.PlaneForms
import Vendor.Whole.Dec19.MordellWeil.HeightDoor
import Vendor.Whole.Dec20.BsdRank.FrobeniusGraphs
import Vendor.Whole.Dec20.BsdRank.QuotientShtuka
import Vendor.FLT.Definitions.Def_DualIsogenyAPI
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_isDualPair_of_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id
import Vendor.Nov02.E8Hodge
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_addMonoidHom_coe_eq_veluPointMap2
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_Affine_IsogenyEndDatum_exists_dualEndData_dual_mem_and_norm_eq_finrankAlong
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_Affine_IsogenyEndDatum_exists_sq_lt_four_mul_and_forall_exists_finrankAlong_eq
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_Affine_natCard_ker_pointMapOfPushforward_eq_finrankAlong

/-!
# The isogeny step and the boost: heights scale by the degree, and the degree is the boost's

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree".

What the tree had, read through: the canonical height `RH.MordellWeil.canon` with `canon (n • P) = n² canon P` and its
pairing `RH.MordellWeil.pair` (`Dec19/MordellWeil/HeightDoor`); OpenAI's canonical height with `height_zsmul` and
`height_auto` (`Ports/OpenaiErh/OAI/NumberTheory/ShaFiniteness/Green/Height.lean`, not built here); the dual isogeny
`AddMonoidHom.IsDualPair φ ψ n` (`ψ ∘ φ = [n]`, `φ ∘ ψ = [n]`) and, on elliptic curves over an algebraically closed field,
a dual for every nonzero rational homomorphism (`WeierstrassCurve.exists_isDualPair_of_mem_rationalHomSet`) and for every
nonzero endomorphism with its trace (`WeierstrassCurve.exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id`), from the
FLT vendor; the degree changes `−k log p` (`RH.BsdRank.commonQuotientMod_degChange`) and `−log N`
(`RH.BsdRank.quotMod_degChange`); OpenAI's `main.tex` states the isogeny adjunction `P(fx, y) = P(x, f̂ y)` of the
biextension (line 2629), in prose only. The statement "a degree-`n` isogeny multiplies the canonical height by `n`" is not
in the tree's Lean in any form; the abstract algebra of it is proved here, with the geometric input named.

* `boostU_iterate`: `k` boosts by `c` are the boost by `cᵏ` (rapidity `k log c`).
* **`step_degChange_boost`**: the change of degree `−k log p` of the common quotient is minus the rapidity of the boost
  by `pᵏ`, minus `k` times the vacuum rapidity of the rung `p²`, and minus `k` times the photon's touch angle.
* `kneser_degChange_boost`: a Kneser step goes down index `p` and up index `p`, the two factors of the boost
  `(a, b) ↦ (a/p, p b)`; each has logarithm the rapidity `log p`, and the change of degree is `0`.
* `quotMod_degChange_boost`: `−log N` is the sum over `p ∣ N` of `−v_p(N)` times the rapidity of the rung `p²`.
* **`canon_step_rung`**: `ĥ(pP) = p² ĥ(P) = exp(2 log p) ĥ(P)` and `⟨pP, pQ⟩ = p² ⟨P, Q⟩`: multiplication by `p`
  scales the height by the larger eigenvalue `p²` of `p · boostU p`, the rung `q = p²` whose rapidity `½ log q` is the
  step's `log p` (`step_rung`).
* `polar_zsmul_right`, `polar_zsmul_left`: the polarisation of a function with the parallelogram law is `ℤ`-linear.
* `isog_pair_scale`: if `H' ∘ φ = d · H` then `⟨φP, φQ⟩' = d ⟨P, Q⟩` (no other hypothesis).
* **`isog_height_iff_adjoint`**: for a dual pair `(φ, ψ)` of degree `n ≠ 0` and heights with the parallelogram law,
  `H' ∘ φ = n · H` holds exactly when `⟨φP, Q⟩' = ⟨P, ψQ⟩` (the isogeny adjunction); `isog_dual_height`: then also
  `H ∘ ψ = n · H'`.
* `mulBy_isDualPair`, **`canon_mulBy_adjoint`**: `[m]` is its own dual of degree `m²`, and on the tree's canonical height
  the hypothesis holds unconditionally (`canon_zsmul`), so `⟨mP, Q⟩ = ⟨P, mQ⟩`.
* **`curve_isog_adjoint`**: every nonzero rational homomorphism `ρ : E₁ → E₂` of elliptic curves over an algebraically
  closed field has a dual `σ` with `σ ∘ ρ = [n]`, `n > 0`, and for every pair of quadratic heights `H₂ ∘ ρ = n · H₁` is
  equivalent to the adjunction, and gives `H₁ ∘ σ = n · H₂`.
* **`endo_norm_form`**, `endo_trace_sq_le`, **`endo_graphPositive`**: for an endomorphism `α` with dual `σ`, `α + σ = [t]`,
  `σ ∘ α = [n]`, and a height with `H ∘ α = n · H`: `H(aP + b αP) = (a² + t a b + n b²) H(P)`; if `H ≥ 0` and `H(P) > 0`
  then `t² ≤ 4n`, which is `RH.BsdRank.GraphPositive (t / √n)` (`ramanujan_iff_graphPositive`). With `curve_endo_graphPositive`
  for every nonzero endomorphism of an elliptic curve.
* `toIdx_zero_plane`, **`mw_lattice_step`**: on the Mordell–Weil lattice of the rational elliptic surface
  (`shioda_e8_vendored`: `T⊥ = E8(−1)`, positive definite, `240` sections of height `2`), every Kneser step of `E8` keeps
  `latB`, and so keeps the Shioda height of every section.

Second pass (coordinator, 2026-12-24: "turn the named hypothesis into a theorem on the tree's canonical height"):

* **`limit_scale`**, **`canon_scale`**, `canon_isog_of_bound`: if an additive `φ` between two curves satisfies
  `|h(φP) − d h(P)| ≤ C` for the naive height, then `canon (φ P) = d · canon P` (from `canon_tendsto` on both curves and
  `φ(2ᵐP) = 2ᵐ φ(P)`); with a dual of degree `n` the adjunction and the dual scaling follow on `canon`.
* **`abs_logHeight_eval_sub_le`**, `naiveHeight_bound_of_forms`: a map given by homogeneous forms of degree `N` with
  Nullstellensatz certificates (Mathlib's `logHeight_eval_le'`, `logHeight_eval_ge'`) changes heights by `N` up to a
  constant, on vectors and on points.
* `velu2Forms`, `velu2Cert` (+ `_hom`, `_spec`): the forms `[X² − aXZ + gZ² : XZ − aZ²]` of a 2-isogeny and their
  certificates, `g ≠ 0`.
* `velu2_disc`, `velu2_disc_ne`, `velu2_quotient`: for a rational root `a` of `x³ + Ax + B`, Vélu's quotient
  (`WeierstrassCurve.veluQuotient2`, FLT vendor) is `y² = x³ + A'x + B'`, `A' = A − 5(3a² + A)`, `B' = B − 7a(3a² + A)`,
  with `4A'³ + 27B'² = −16 (3a² + A)(3a² + 4A)²` against `4A³ + 27B² = (3a² + 4A)(3a² + A)²`.
* `velu2Hom`, `velu2Hom_xRep`, `velu2Hom_forms`, **`velu2_canon`**: Vélu's point map, additive by
  `WeierstrassCurve.exists_addMonoidHom_coe_eq_veluPointMap2`, as a map `E_{A,B}(ℚ) →+ E_{A',B'}(ℚ)`; its `x`-map is
  `velu2Forms`, so `|h(φP) − 2h(P)| ≤ C`, and **`canon (φ P) = 2 · canon P`** and `⟨φP, φQ⟩ = 2⟨P, Q⟩` with no
  hypothesis; `φ` kills `(a, 0) ≠ 0`.
* **`endDatum_degree_adjoint`**: for an isogeny endomorphism `IsogenyEndDatum`, the dual pair of
  `exists_dualEndData_dual_mem_and_norm_eq_finrankAlong` has `n = finrankAlong` (the degree), `n > 0`, `#ker = n`
  (`natCard_ker_pointMapOfPushforward_eq_finrankAlong`), and the adjunction / trace bound / graph positivity hold with
  that `n`.
* `mw_lattice_signature`: the Kneser step keeps `latB`, of signature `(1, 9)` (`lattice_signature_1_9_vendored`).

Why it is here: the BSD side of the neighbour step. The step at `p` is a boost of rapidity `log p`; the degree of the
leg modification is measured in that rapidity; multiplication by `p` scales heights by the boost's eigenvalue `p²`; and
for a general isogeny, scaling by its degree is the same statement as the adjunction `⟨φP, Q⟩ = ⟨P, φ̂Q⟩`.

Not here: the naive-height bound for an arbitrary isogeny over `ℚ` (it is proved for the 2-isogenies `velu2Hom`; for
others it is the hypothesis of `canon_scale`); the dual of `velu2Hom` as a map back to `E_{A,B}(ℚ)` (the FLT theorem
`exists_variableChange_eq_veluQuotient2_veluQuotient2_comp_eq_two_smul_of_two_ne_zero` gives `φ̂ ∘ φ = [2]` up to a
change of variables, not composed here); the curves over an algebraically closed field of (c) carry no `canon`.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Real RH.D16Rung

/-! ## (a) The change of degree is measured by the boost's rapidity -/

section Degree

/-- `k` boosts by `c` are the boost by `cᵏ`. -/
theorem boostU_iterate {V : Type*} [AddCommGroup V] [Module ℚ V] (c : ℚ) (k : ℕ) (X : V × ℚ × ℚ) :
    (boostU c)^[k] X = boostU (c ^ k) X := by
  induction k with
  | zero =>
    obtain ⟨x, a, b⟩ := X
    simp [boostU_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    obtain ⟨x, a, b⟩ := X
    simp only [boostU_apply, pow_succ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show a / c ^ k / c = a / (c ^ k * c)
      rw [div_div]
    · show c * (c ^ k * b) = c ^ k * c * b
      ring

/-- **The change of degree of the common quotient is minus the rapidity of the boost by `pᵏ`.** It is `−k log p`,
`−log pᵏ` with `cosh (log pᵏ) = (pᵏ + p⁻ᵏ)/2` (`boost_rapidity`), and `−k` times the vacuum rapidity of the rung `p²` and
the photon's touch angle (`step_rapidity_touch`). -/
theorem step_degChange_boost {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (RH.BsdRank.commonQuotientMod hp k).degChange = -(k * Real.log p) ∧
      (RH.BsdRank.commonQuotientMod hp k).degChange = -Real.log ((p : ℝ) ^ k) ∧
      Real.cosh (Real.log ((p : ℝ) ^ k)) = ((p : ℝ) ^ k + ((p : ℝ) ^ k)⁻¹) / 2 ∧
      (RH.BsdRank.commonQuotientMod hp k).degChange = -(k * RH.BoostRotation.rapidity ((p : ℝ) ^ 2)) ∧
      (RH.BsdRank.commonQuotientMod hp k).degChange = -(k * RH.TouchStep.touch (((p ^ 2 : ℕ) : ℝ) + 1)) := by
  have h := RH.BsdRank.commonQuotientMod_degChange hp k
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨ht, -, -, hr⟩ := step_rapidity_touch hp.one_lt
  refine ⟨h, ?_, (boost_rapidity (pow_pos hp0 k)).1, ?_, ?_⟩
  · rw [h, Real.log_pow]
  · rw [h, ← hr]
  · rw [h, ← ht]

/-- **A Kneser step is the boost on the indices.** It goes down index `p` and up index `p`, the factors `1/p` and `p` of
`boostU p`; each has logarithm `log p`, the rapidity, with `cosh = (p + 1/p)/2`; the change of degree is `0`. -/
theorem kneser_degChange_boost {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}
    (K : RH.AbsoluteShtuka.KneserData B) :
    Real.log K.toLegModification.down = Real.log K.p ∧ Real.log K.toLegModification.up = Real.log K.p ∧
      Real.cosh (Real.log K.toLegModification.up) = ((K.p : ℝ) + (K.p : ℝ)⁻¹) / 2 ∧
      K.toLegModification.degChange = 0 ∧
      Real.log K.toLegModification.up = RH.BoostRotation.rapidity ((K.p : ℝ) ^ 2) := by
  obtain ⟨-, hd, hu, -, h0, -⟩ := K.kneser_shtuka
  have hp0 : (0 : ℝ) < K.p := by exact_mod_cast K.hp.pos
  refine ⟨by rw [hd], by rw [hu], by rw [hu]; exact (boost_rapidity hp0).1, h0, ?_⟩
  rw [hu, (step_rapidity_touch K.hp.one_lt).2.2.2]

/-- **`−log N` in rapidities:** the change of degree of `quotMod` is the sum over the primes of `N` of `−v_p(N)` times
the vacuum rapidity of the rung `p²`, the rapidity of the step at `p`. -/
theorem quotMod_degChange_boost {N : ℕ} (hN : 0 < N) :
    (RH.BsdRank.quotMod hN).degChange = -Real.log N ∧
      (RH.BsdRank.quotMod hN).degChange =
        ∑ p ∈ N.primeFactors, -((N.factorization p : ℝ) * RH.BoostRotation.rapidity ((p : ℝ) ^ 2)) := by
  refine ⟨RH.BsdRank.quotMod_degChange hN, ?_⟩
  rw [RH.BsdRank.quotMod_degChange_eq_sum hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← (step_rapidity_touch (Nat.prime_of_mem_primeFactors hp).one_lt).2.2.2]

end Degree

/-! ## (b) Multiplication by `p` on the canonical height is the rung `q = p²` -/

section Canon

open RH.MordellWeil Alpoge.Corollaries

variable {A B : ℤ}

/-- The height pairing scales by `n²` under `[n]`. -/
theorem canon_pair_zsmul (hd : negCubicDiscr A B ≠ 0) (n : ℤ) (P Q : ShortWeierstrassPoint A B) :
    pair (n • P) (n • Q) = (n : ℝ) ^ 2 * pair P Q := by
  simp only [pair, polar]
  rw [← zsmul_add, canon_zsmul hd, canon_zsmul hd, canon_zsmul hd]
  ring

/-- **Multiplication by `p` is the rung `q = p²` of the step.** `ĥ(pP) = p² ĥ(P) = exp(2 log p) ĥ(P)` and
`⟨pP, pQ⟩ = p² ⟨P, Q⟩`; `p²` is the larger eigenvalue of `p · boostU p` on the plane (`boostU_scaled`); and at an odd
prime the rapidity of the step is `½ log q` at `q = p²` (`step_rung`). -/
theorem canon_step_rung (hd : negCubicDiscr A B ≠ 0) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module ℚ V] :
    (∀ P : ShortWeierstrassPoint A B, canon ((p : ℤ) • P) = (p : ℝ) ^ 2 * canon P) ∧
      (∀ P : ShortWeierstrassPoint A B, canon ((p : ℤ) • P) = Real.exp (2 * Real.log p) * canon P) ∧
      (∀ P Q : ShortWeierstrassPoint A B, pair ((p : ℤ) • P) ((p : ℤ) • Q) = (p : ℝ) ^ 2 * pair P Q) ∧
      (∀ X : V × ℚ × ℚ, (p : ℚ) * (boostU (p : ℚ) X).2.1 = X.2.1 ∧
        (p : ℚ) * (boostU (p : ℚ) X).2.2 = (p : ℚ) ^ 2 * X.2.2) ∧
      Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) / 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨fun P => ?_, fun P => ?_, fun P Q => ?_, fun X => boostU_scaled hpq X, (step_rung p hp2).2.1⟩
  · rw [canon_zsmul hd]; push_cast; ring
  · rw [canon_zsmul hd, show 2 * Real.log p = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
    push_cast; ring
  · rw [canon_pair_zsmul hd]; push_cast; ring

end Canon

/-! ## (c) Heights and dual pairs -/

section Isogeny

open RH.MordellWeil Alpoge.Corollaries

/-- The polarisation of a function with the parallelogram law is `ℤ`-linear in the second argument. -/
theorem polar_zsmul_right {G : Type*} [AddCommGroup G] {H : G → ℝ}
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (P Q : G) (n : ℤ) :
    polar H P (n • Q) = n * polar H P Q := by
  let f : G →+ ℝ := AddMonoidHom.mk' (polar H P) (polar_add_right hH P)
  have := map_zsmul f n Q
  simpa [f, zsmul_eq_mul] using this

/-- … and in the first. -/
theorem polar_zsmul_left {G : Type*} [AddCommGroup G] {H : G → ℝ}
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (P Q : G) (n : ℤ) :
    polar H (n • P) Q = n * polar H P Q := by
  rw [polar_comm, polar_zsmul_right hH, polar_comm]

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {H₁ : G₁ → ℝ} {H₂ : G₂ → ℝ}

/-- **If `H₂ ∘ φ = d · H₁`, the pairings scale by `d`.** Only additivity of `φ` is used. -/
theorem isog_pair_scale (φ : G₁ →+ G₂) (d : ℝ) (h : ∀ P, H₂ (φ P) = d * H₁ P) (P Q : G₁) :
    polar H₂ (φ P) (φ Q) = d * polar H₁ P Q := by
  simp only [polar]
  rw [← map_add, h, h, h]
  ring

/-- The adjunction gives the scaling: `H₂(φP) = ⟨φP, φP⟩ = ⟨P, ψφP⟩ = ⟨P, nP⟩ = n H₁(P)`. -/
theorem isog_height_of_adjoint (h₁ : ∀ P Q, H₁ (P + Q) + H₁ (P - Q) = 2 * H₁ P + 2 * H₁ Q)
    (h₂ : ∀ P Q, H₂ (P + Q) + H₂ (P - Q) = 2 * H₂ P + 2 * H₂ Q)
    {φ : G₁ →+ G₂} {ψ : G₂ →+ G₁} {n : ℤ} (hd : AddMonoidHom.IsDualPair φ ψ n)
    (hadj : ∀ P Q, polar H₂ (φ P) Q = polar H₁ P (ψ Q)) (P : G₁) : H₂ (φ P) = n * H₁ P := by
  rw [← polar_self h₂, hadj, hd.comp_left, polar_zsmul_right h₁, polar_self h₁]

/-- The scaling gives the adjunction when `n ≠ 0`: `n ⟨φP, Q⟩ = ⟨φP, φψQ⟩ = n ⟨P, ψQ⟩`. -/
theorem isog_adjoint_of_height (h₂ : ∀ P Q, H₂ (P + Q) + H₂ (P - Q) = 2 * H₂ P + 2 * H₂ Q)
    {φ : G₁ →+ G₂} {ψ : G₂ →+ G₁} {n : ℤ} (hd : AddMonoidHom.IsDualPair φ ψ n) (hn : n ≠ 0)
    (h : ∀ P, H₂ (φ P) = n * H₁ P) (P : G₁) (Q : G₂) : polar H₂ (φ P) Q = polar H₁ P (ψ Q) := by
  have e : (n : ℝ) * polar H₂ (φ P) Q = n * polar H₁ P (ψ Q) := by
    rw [← polar_zsmul_right h₂, ← hd.comp_right, isog_pair_scale φ n h]
  exact mul_left_cancel₀ (by exact_mod_cast hn) e

/-- **Scaling by the degree is the isogeny adjunction.** For a dual pair of degree `n ≠ 0` and heights with the
parallelogram law: `H₂ ∘ φ = n · H₁` exactly when `⟨φP, Q⟩₂ = ⟨P, ψQ⟩₁` for all `P, Q`. -/
theorem isog_height_iff_adjoint (h₁ : ∀ P Q, H₁ (P + Q) + H₁ (P - Q) = 2 * H₁ P + 2 * H₁ Q)
    (h₂ : ∀ P Q, H₂ (P + Q) + H₂ (P - Q) = 2 * H₂ P + 2 * H₂ Q)
    {φ : G₁ →+ G₂} {ψ : G₂ →+ G₁} {n : ℤ} (hd : AddMonoidHom.IsDualPair φ ψ n) (hn : n ≠ 0) :
    (∀ P, H₂ (φ P) = n * H₁ P) ↔ ∀ P Q, polar H₂ (φ P) Q = polar H₁ P (ψ Q) :=
  ⟨fun h => isog_adjoint_of_height h₂ hd hn h, fun h => isog_height_of_adjoint h₁ h₂ hd h⟩

/-- **The dual scales the other way by the same degree.** Under the adjunction, `H₁(ψQ) = n H₂(Q)`. -/
theorem isog_dual_height (h₁ : ∀ P Q, H₁ (P + Q) + H₁ (P - Q) = 2 * H₁ P + 2 * H₁ Q)
    (h₂ : ∀ P Q, H₂ (P + Q) + H₂ (P - Q) = 2 * H₂ P + 2 * H₂ Q)
    {φ : G₁ →+ G₂} {ψ : G₂ →+ G₁} {n : ℤ} (hd : AddMonoidHom.IsDualPair φ ψ n)
    (hadj : ∀ P Q, polar H₂ (φ P) Q = polar H₁ P (ψ Q)) (Q : G₂) : H₁ (ψ Q) = n * H₂ Q := by
  rw [← polar_self h₁, ← hadj, hd.comp_right, polar_zsmul_left h₂, polar_self h₂]

/-- `[m]` is its own dual, of degree `m²`. -/
theorem mulBy_isDualPair {G : Type*} [AddCommGroup G] (m : ℤ) :
    AddMonoidHom.IsDualPair (zsmulAddGroupHom (α := G) m) (zsmulAddGroupHom m) (m ^ 2) :=
  ⟨fun a => by simp only [zsmulAddGroupHom_apply, smul_smul, sq],
    fun a => by simp only [zsmulAddGroupHom_apply, smul_smul, sq]⟩

/-- **On the tree's canonical height the hypothesis holds for `[m]`.** `canon ∘ [m] = m² · canon` (`canon_zsmul`), `[m]`
is its own dual of degree `m²`, so for `m ≠ 0` the adjunction `⟨mP, Q⟩ = ⟨P, mQ⟩` follows from `isog_adjoint_of_height`,
and the dual scales by `m²` too. -/
theorem canon_mulBy_adjoint {A B : ℤ} (hd : negCubicDiscr A B ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    (∀ P : ShortWeierstrassPoint A B, canon (zsmulAddGroupHom m P) = ((m ^ 2 : ℤ) : ℝ) * canon P) ∧
      (∀ P Q : ShortWeierstrassPoint A B, pair (m • P) Q = pair P (m • Q)) ∧
      ∀ Q : ShortWeierstrassPoint A B, canon (m • Q) = ((m ^ 2 : ℤ) : ℝ) * canon Q := by
  have hpar := canon_parallelogram hd (A := A) (B := B)
  have hs : ∀ P : ShortWeierstrassPoint A B, canon (zsmulAddGroupHom m P) = ((m ^ 2 : ℤ) : ℝ) * canon P := fun P => by
    rw [zsmulAddGroupHom_apply, canon_zsmul hd]; push_cast; ring
  have hadj := isog_adjoint_of_height hpar (mulBy_isDualPair m) (pow_ne_zero 2 hm) hs
  exact ⟨hs, fun P Q => hadj P Q, fun Q => isog_dual_height hpar hpar (mulBy_isDualPair m) hadj Q⟩

/-- **Every isogeny of elliptic curves, with its dual.** For a nonzero rational homomorphism `ρ : E₁(k) → E₂(k)` over an
algebraically closed `k` there are a rational `σ` and `n > 0` with `σ ∘ ρ = [n]`, `ρ ∘ σ = [n]`
(`WeierstrassCurve.exists_isDualPair_of_mem_rationalHomSet`); and for all heights `H₁`, `H₂` with the parallelogram law,
`H₂ ∘ ρ = n · H₁` is equivalent to the adjunction `⟨ρP, Q⟩₂ = ⟨P, σQ⟩₁`, and gives `H₁ ∘ σ = n · H₂`. -/
theorem curve_isog_adjoint {F : Type*} [Field F] (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k] [DecidableEq k]
    (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic]
    {ρ : (W₁.baseChange k).toAffine.Point →+ (W₂.baseChange k).toAffine.Point}
    (hρ : ρ ∈ WeierstrassCurve.rationalHomSet k W₁ W₂) (hρ0 : ρ ≠ 0) :
    ∃ σ ∈ WeierstrassCurve.rationalHomSet k W₂ W₁, ∃ n : ℤ, 0 < n ∧ AddMonoidHom.IsDualPair ρ σ n ∧
      ∀ (H₁ : (W₁.baseChange k).toAffine.Point → ℝ) (H₂ : (W₂.baseChange k).toAffine.Point → ℝ),
        (∀ P Q, H₁ (P + Q) + H₁ (P - Q) = 2 * H₁ P + 2 * H₁ Q) →
        (∀ P Q, H₂ (P + Q) + H₂ (P - Q) = 2 * H₂ P + 2 * H₂ Q) →
        ((∀ P, H₂ (ρ P) = n * H₁ P) ↔ ∀ P Q, polar H₂ (ρ P) Q = polar H₁ P (σ Q)) ∧
        ((∀ P, H₂ (ρ P) = n * H₁ P) → ∀ Q, H₁ (σ Q) = n * H₂ Q) := by
  obtain ⟨σ, hσ, n, hn, hd⟩ := WeierstrassCurve.exists_isDualPair_of_mem_rationalHomSet k W₁ W₂ hρ hρ0
  refine ⟨σ, hσ, n, hn, hd, fun H₁ H₂ h₁ h₂ => ⟨isog_height_iff_adjoint h₁ h₂ hd hn.ne', fun h Q => ?_⟩⟩
  exact isog_dual_height h₁ h₂ hd (isog_adjoint_of_height h₂ hd hn.ne' h) Q

/-- **The norm form of an endomorphism.** For `α` with dual `σ`, `α + σ = [t]`, `σ ∘ α = [n]`, `n ≠ 0`, and a height with
the parallelogram law and `H ∘ α = n · H`: `H(aP + b αP) = (a² + t a b + n b²) H(P)`. -/
theorem endo_norm_form {G : Type*} [AddCommGroup G] {H : G → ℝ}
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) {α σ : G →+ G} {t n : ℤ}
    (hd : AddMonoidHom.IsDualPair α σ n) (hn : n ≠ 0) (htr : α + σ = t • AddMonoidHom.id G)
    (h : ∀ P, H (α P) = n * H P) (P : G) (a b : ℤ) :
    H (a • P + b • α P) = ((a : ℝ) ^ 2 + t * a * b + n * b ^ 2) * H P := by
  have hσ : σ P = t • P - α P := by
    have := DFunLike.congr_fun htr P
    simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply] at this
    rw [← this]; abel
  have hadj := isog_adjoint_of_height hH hd hn h P P
  rw [hσ, sub_eq_add_neg, polar_add_right hH, polar_zsmul_right hH, polar_self hH] at hadj
  have hneg : polar H P (-(α P)) = -polar H P (α P) := by
    have := polar_zsmul_right hH P (α P) (-1)
    simpa using this
  rw [hneg, polar_comm] at hadj
  -- `2 ⟨P, αP⟩ = t H(P)`
  have hpa : 2 * polar H P (α P) = t * H P := by linarith
  have hexp : H (a • P + b • α P) =
      polar H (a • P) (a • P) + 2 * polar H (a • P) (b • α P) + polar H (b • α P) (b • α P) := by
    rw [polar_self hH, polar_self hH]
    simp only [polar]; ring
  rw [hexp, polar_zsmul_left hH, polar_zsmul_right hH, polar_zsmul_left hH, polar_zsmul_right hH,
    polar_zsmul_left hH, polar_zsmul_right hH, polar_self hH, polar_self hH, h]
  linear_combination (a : ℝ) * b * hpa

/-- **The trace bound.** With `H ≥ 0` and `H(P) > 0` at some `P`: `t² ≤ 4n` (take `a = −t`, `b = 2`). -/
theorem endo_trace_sq_le {G : Type*} [AddCommGroup G] {H : G → ℝ}
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (hpos : ∀ P, 0 ≤ H P) {α σ : G →+ G} {t n : ℤ}
    (hd : AddMonoidHom.IsDualPair α σ n) (hn : n ≠ 0) (htr : α + σ = t • AddMonoidHom.id G)
    (h : ∀ P, H (α P) = n * H P) {P : G} (hP : 0 < H P) : (t : ℝ) ^ 2 ≤ 4 * n := by
  have e := endo_norm_form hH hd hn htr h P (-t) 2
  have := hpos ((-t) • P + (2 : ℤ) • α P)
  rw [e] at this
  push_cast at this
  nlinarith

/-- **The trace bound is graph positivity.** For `n > 0` the bound `t² ≤ 4n` is `RH.BsdRank.GraphPositive (t / √n)`, the
positivity of the Frobenius graphs (`ramanujan_iff_graphPositive`). -/
theorem endo_graphPositive {G : Type*} [AddCommGroup G] {H : G → ℝ}
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (hpos : ∀ P, 0 ≤ H P) {α σ : G →+ G} {t : ℤ} {n : ℕ}
    (hn : 0 < n) (hd : AddMonoidHom.IsDualPair α σ (n : ℤ)) (htr : α + σ = t • AddMonoidHom.id G)
    (h : ∀ P, H (α P) = ((n : ℤ) : ℝ) * H P) {P : G} (hP : 0 < H P) :
    (t : ℝ) ^ 2 ≤ 4 * n ∧ RH.BsdRank.GraphPositive ((t : ℝ) / Real.sqrt n) := by
  have hb := endo_trace_sq_le hH hpos hd (by exact_mod_cast hn.ne') htr h hP
  push_cast at hb
  exact ⟨hb, (RH.BsdRank.ramanujan_iff_graphPositive hn (t : ℝ)).1 hb⟩

/-- **For every nonzero endomorphism of an elliptic curve.** Over an algebraically closed `k`, a nonzero rational
endomorphism `α` has a dual `σ`, a trace `t` and a degree `n > 0` (`exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id`);
for every non-negative height with the parallelogram law and `H ∘ α = n · H`, positive somewhere, `t² ≤ 4n` and the
Frobenius graphs of `t / √n` are positive. -/
theorem curve_endo_graphPositive {F : Type*} [Field F] (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k]
    [DecidableEq k] (W : WeierstrassCurve F) [W.IsElliptic]
    {α : (W.baseChange k).toAffine.Point →+ (W.baseChange k).toAffine.Point}
    (hα : α ∈ WeierstrassCurve.rationalHomSet k W W) (hα0 : α ≠ 0) :
    ∃ σ ∈ WeierstrassCurve.rationalHomSet k W W, ∃ t n : ℤ, 0 < n ∧ AddMonoidHom.IsDualPair α σ n ∧
      α + σ = t • AddMonoidHom.id _ ∧
      ∀ H : (W.baseChange k).toAffine.Point → ℝ, (∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) →
        (∀ P, 0 ≤ H P) → (∀ P, H (α P) = n * H P) → (∃ P, 0 < H P) →
        (t : ℝ) ^ 2 ≤ 4 * n ∧ RH.BsdRank.GraphPositive ((t : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨σ, hσ, t, n, hn, hd, htr⟩ := WeierstrassCurve.exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id k W hα hα0
  refine ⟨σ, hσ, t, n, hn, hd, htr, fun H hH hpos h ⟨P, hP⟩ => ?_⟩
  have hnn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
  have hd' : AddMonoidHom.IsDualPair α σ ((n.toNat : ℕ) : ℤ) := by rw [hnn]; exact hd
  have h' : ∀ P, H (α P) = (((n.toNat : ℕ) : ℤ) : ℝ) * H P := by rw [hnn]; exact h
  have := endo_graphPositive hH hpos (by omega) hd' htr h' hP
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnn
  rw [hcast] at this
  exact this

end Isogeny

/-! ## (d) The Mordell–Weil lattice of the rational elliptic surface and the step -/

section MWLattice

open RH.AbsoluteShtuka RH.E8Hodge Matrix

/-- A section with no plane part is the class `ι8` of `T⊥`. -/
theorem toIdx_zero_plane (x : Fin 8 → ℚ) : toIdx (x, 0, 0) = ι8 fun i => (x i : ℝ) := by
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [toIdx, ι8]
  · simp [toIdx, ι8]

/-- **The Mordell–Weil lattice and the step, as one theorem.** For a Kneser step of `E8` (any prime): it keeps `latB`
on the Hodge model `U ⊕ E8(−1)` (`latB_nbrIso`); `T⊥` is `E8(−1)`, its height `−latB` is the Cartan form and positive
definite (`shioda_e8_vendored`), with `240` sections of height `2` (`e8_height_two_card_vendored`); and the step keeps the
Shioda height `xᵀ C8 x` of every section `x`. -/
theorem mw_lattice_step (K : KneserData cartanQ) :
    (∀ X Y : (Fin 8 → ℚ) × ℚ × ℚ, latB (toIdx (nbrIso cartanQ K.p K.v K.y X)) (toIdx (nbrIso cartanQ K.p K.v K.y Y)) =
      latB (toIdx X) (toIdx Y)) ∧
    ((∀ D ∈ perp latB Tu, ∃ w, D = ι8 w) ∧
      (∀ w : Fin 8 → ℝ, -latB (ι8 w) (ι8 w) = w ⬝ᵥ (C8 *ᵥ w)) ∧
      (∀ w : Fin 8 → ℝ, w ≠ 0 → 0 < -latB (ι8 w) (ι8 w))) ∧
    {v : Fin 8 → ℤ | -latB (ι8 fun i => (v i : ℝ)) (ι8 fun i => (v i : ℝ)) = 2}.ncard = 240 ∧
    ∀ x : Fin 8 → ℚ,
      -latB (toIdx (nbrIso cartanQ K.p K.v K.y (x, 0, 0))) (toIdx (nbrIso cartanQ K.p K.v K.y (x, 0, 0))) =
        (fun i => (x i : ℝ)) ⬝ᵥ (C8 *ᵥ fun i => (x i : ℝ)) := by
  refine ⟨latB_nbrIso K, shioda_e8_vendored, e8_height_two_card_vendored, fun x => ?_⟩
  rw [latB_nbrIso, toIdx_zero_plane, latB_ι8, neg_neg]

/-- **The step keeps a form of signature `(1, 9)`.** Every Kneser step of `E8` keeps `latB`
(`latB_nbrIso`), whose signature on `ℝ¹⁰` is `(1, 9)` (`lattice_signature_1_9_vendored`). -/
theorem mw_lattice_signature (K : KneserData cartanQ) :
    (∀ X Y : (Fin 8 → ℚ) × ℚ × ℚ, latB (toIdx (nbrIso cartanQ K.p K.v K.y X)) (toIdx (nbrIso cartanQ K.p K.v K.y Y)) =
      latB (toIdx X) (toIdx Y)) ∧
    Module.finrank ℝ (Idx → ℝ) = 10 ∧
    (∃ W : Submodule ℝ (Idx → ℝ), Module.finrank ℝ W = 9 ∧ ∀ w ∈ W, w ≠ 0 → latB w w < 0) ∧
    (∀ W : Submodule ℝ (Idx → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < latB w w) → Module.finrank ℝ W ≤ 1) ∧
    (∃ W : Submodule ℝ (Idx → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < latB w w) ∧ Module.finrank ℝ W = 1) :=
  ⟨latB_nbrIso K, lattice_signature_1_9_vendored⟩

end MWLattice

/-! ## (e) From a naive-height bound to the canonical height -/

section Limit

open Filter Topology Height

/-- **The limit step.** If `c₁`, `c₂` are the limits of `h(2ᵐ P)/4ᵐ` on two curves and an additive `φ` satisfies
`|h(φP) − d h(P)| ≤ C`, then `c₂ ∘ φ = d · c₁`. -/
theorem limit_scale {F : Type*} [Field F] [AdmissibleAbsValues F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (c₁ : W₁.Point → ℝ) (c₂ : W₂.Point → ℝ)
    (hc₁ : ∀ P, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (c₁ P)))
    (hc₂ : ∀ P, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (c₂ P)))
    (φ : W₁.Point →+ W₂.Point) (d C : ℝ) (hφ : ∀ P, |(φ P).naiveHeight - d * P.naiveHeight| ≤ C)
    (P : W₁.Point) : c₂ (φ P) = d * c₁ P := by
  have t := (hc₂ (φ P)).sub ((hc₁ P).const_mul d)
  have h4 : Tendsto (fun m : ℕ => C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have z : Tendsto (fun m : ℕ => ((2 ^ m) • φ P).naiveHeight / 4 ^ m -
      d * (((2 ^ m) • P).naiveHeight / 4 ^ m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) h4
    rw [Real.norm_eq_abs, ← map_nsmul, mul_div_assoc', ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    exact div_le_div_of_nonneg_right (hφ _) (by positivity)
  have := tendsto_nhds_unique t z
  linarith

open RH.MordellWeil Alpoge.Corollaries

/-- **On the tree's canonical height:** for an additive `φ : E_{A,B}(ℚ) → E_{A',B'}(ℚ)` with
`|h(φP) − d h(P)| ≤ C`, `canon (φ P) = d · canon P` (from `canon_tendsto` on both curves). -/
theorem canon_scale {A B A' B' : ℤ} (hd : negCubicDiscr A B ≠ 0) (hd' : negCubicDiscr A' B' ≠ 0)
    (φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A' B') (d C : ℝ)
    (hφ : ∀ P, |(φ P).naiveHeight - d * P.naiveHeight| ≤ C) (P : ShortWeierstrassPoint A B) :
    canon (φ P) = d * canon P :=
  limit_scale _ _ (canon_tendsto hd) (canon_tendsto hd') φ d C hφ P

/-- With the bound, the pairing scales by `d`; and for a dual `ψ` of degree `n` with `|h(φP) − n h(P)| ≤ C`, the
adjunction `⟨φP, Q⟩ = ⟨P, ψQ⟩` holds on `canon` and the dual scales by `n` (`isog_adjoint_of_height`,
`isog_dual_height`): the named hypothesis of (c) reduced to a naive-height bound. -/
theorem canon_isog_of_bound {A B A' B' : ℤ} (hd : negCubicDiscr A B ≠ 0) (hd' : negCubicDiscr A' B' ≠ 0)
    {φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A' B'}
    {ψ : ShortWeierstrassPoint A' B' →+ ShortWeierstrassPoint A B} {n : ℤ}
    (hdual : AddMonoidHom.IsDualPair φ ψ n) (hn : n ≠ 0) (C : ℝ)
    (hφ : ∀ P, |(φ P).naiveHeight - n * P.naiveHeight| ≤ C) :
    (∀ P, canon (φ P) = n * canon P) ∧ (∀ P Q, pair (φ P) (φ Q) = n * pair P Q) ∧
      (∀ P Q, pair (φ P) Q = pair P (ψ Q)) ∧ ∀ Q, canon (ψ Q) = n * canon Q := by
  have hs : ∀ P, canon (φ P) = n * canon P := canon_scale hd hd' φ n C hφ
  have hadj := isog_adjoint_of_height (canon_parallelogram hd') hdual hn hs
  exact ⟨hs, isog_pair_scale φ n hs, hadj,
    isog_dual_height (canon_parallelogram hd) (canon_parallelogram hd') hdual hadj⟩

end Limit

/-! ## (f) The naive-height bound for a map given by coprime forms -/

section FormBound

open Height MvPolynomial

/-- **A map by homogeneous forms of degree `N` with Nullstellensatz certificates of degree `M`** changes the
logarithmic height by `N` up to a constant: `|h(p(x)) − N h(x)| ≤ C`
(`logHeight_eval_le'`, `logHeight_eval_ge'`, as in Mathlib's doubling bound). -/
theorem abs_logHeight_eval_sub_le {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] {M N : ℕ} {p : ι' → MvPolynomial ι K} {q : ι × ι' → MvPolynomial ι K}
    (hp : ∀ j, (p j).IsHomogeneous N) (hq : ∀ a, (q a).IsHomogeneous M)
    (hcert : ∀ x : ι → K, ∀ k, ∑ j, (q (k, j)).eval x * (p j).eval x = x k ^ (M + N)) :
    ∃ C, ∀ x : ι → K, |logHeight (fun j => (p j).eval x) - N * logHeight x| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := logHeight_eval_le' hp
  obtain ⟨C₂, h⟩ := logHeight_eval_ge' (N := N) hq
  refine ⟨max C₁ (-C₂), fun x => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have := hC₁ x; linarith [le_max_left C₁ (-C₂)]
  · have := h p (hcert x); linarith [le_max_right C₁ (-C₂)]

/-- **The bound on points.** If `φ` sends `P` to a point whose `x`-representative is, up to a nonzero scalar, the forms
`p` evaluated at that of `P`, then `|h(φP) − N h(P)| ≤ C`. -/
theorem naiveHeight_bound_of_forms {K : Type*} [Field K] [AdmissibleAbsValues K]
    {W₁ W₂ : WeierstrassCurve.Affine K} (φ : W₁.Point → W₂.Point) {M N : ℕ}
    {p : Fin 2 → MvPolynomial (Fin 2) K} {q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K}
    (hp : ∀ j, (p j).IsHomogeneous N) (hq : ∀ a, (q a).IsHomogeneous M)
    (hcert : ∀ x : Fin 2 → K, ∀ k, ∑ j, (q (k, j)).eval x * (p j).eval x = x k ^ (M + N))
    (hφ : ∀ P, ∃ c : K, c ≠ 0 ∧ (fun j => (p j).eval P.xRep) = c • (φ P).xRep) :
    ∃ C, ∀ P, |(φ P).naiveHeight - N * P.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_eval_sub_le hp hq hcert
  refine ⟨C, fun P => ?_⟩
  obtain ⟨c, hc, he⟩ := hφ P
  have := hC P.xRep
  rwa [he, logHeight_smul_eq_logHeight _ hc] at this

/-- The forms of the `x`-map of a 2-isogeny with kernel `(a, 0)`: `[X : Z] ↦ [X² − aXZ + gZ² : XZ − aZ²]`. -/
noncomputable def velu2Forms {K : Type*} [Field K] (a g : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C 1 * X 0 ^ 2 + C (-a) * X 0 * X 1 + C g * X 1 ^ 2, C 1 * X 0 * X 1 + C (-a) * X 1 ^ 2]

/-- Its certificates: `(X + βZ) p₀ + (γX + δZ) p₁ = X³`, `(Z/g) p₀ − (X/g) p₁ = Z³`. -/
noncomputable def velu2Cert {K : Type*} [Field K] (a g : K) : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K :=
  fun ij => ![![C 1 * X 0 + C (a * (a ^ 2 - g) / g) * X 1, C (a * (2 * g - a ^ 2) / g) * X 0 + C (a ^ 2 - g) * X 1],
    ![C (1 / g) * X 1, C (-1 / g) * X 0]] ij.1 ij.2

theorem velu2Forms_hom {K : Type*} [Field K] (a g : K) (j : Fin 2) : (velu2Forms a g j).IsHomogeneous 2 := by
  have CXX : ∀ (i : Fin 2) (c : K), (C c * X (R := K) i ^ 2).IsHomogeneous 2 := fun i c =>
    isHomogeneous_C_mul_X_pow c i 2
  have CXY : ∀ (i k : Fin 2) (c : K), (C c * X (R := K) i * X k).IsHomogeneous 2 := fun i k c =>
    (isHomogeneous_C_mul_X c i).mul (isHomogeneous_X K k)
  fin_cases j
  · exact ((CXX _ _).add (CXY _ _ _)).add (CXX _ _)
  · exact (CXY _ _ _).add (CXX _ _)

theorem velu2Cert_hom {K : Type*} [Field K] (a g : K) (ij : Fin 2 × Fin 2) : (velu2Cert a g ij).IsHomogeneous 1 := by
  have CX : ∀ (i : Fin 2) (c : K), (C c * X (R := K) i).IsHomogeneous 1 := fun i c => isHomogeneous_C_mul_X c i
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j
  · exact (CX _ _).add (CX _ _)
  · exact (CX _ _).add (CX _ _)
  · exact CX _ _
  · exact CX _ _

theorem velu2Cert_spec {K : Type*} [Field K] {a g : K} (hg : g ≠ 0) (x : Fin 2 → K) (k : Fin 2) :
    ∑ j, (velu2Cert a g (k, j)).eval x * (velu2Forms a g j).eval x = x k ^ (1 + 2) := by
  fin_cases k <;>
    simp [velu2Cert, velu2Forms, Fin.sum_univ_two] <;> (field_simp; ring)

end FormBound

/-! ## (g) A 2-isogeny of the family `y² = x³ + Ax + B`, with its height theorem -/

section Velu2

open WeierstrassCurve WeierstrassCurve.Affine RH.MordellWeil Alpoge.Corollaries

/-- Equal curves have the same points: the cast, additive, keeping `xRep`. -/
def ptCast {F : Type*} [Field F] [DecidableEq F] {W W' : WeierstrassCurve F} (h : W = W') :
    W.toAffine.Point →+ W'.toAffine.Point := by
  subst h; exact AddMonoidHom.id _

theorem xRep_ptCast {F : Type*} [Field F] [DecidableEq F] {W W' : WeierstrassCurve F} (h : W = W')
    (P : W.toAffine.Point) : (ptCast h P).xRep = P.xRep := by
  subst h; rfl

/-- The target of the 2-isogeny with kernel `(a, 0)`: `A' = A − 5(3a² + A)`. -/
def velu2A (A a : ℤ) : ℤ := A - 5 * (3 * a ^ 2 + A)

/-- … and `B' = B − 7a(3a² + A)`. -/
def velu2B (A B a : ℤ) : ℤ := B - 7 * a * (3 * a ^ 2 + A)

theorem velu2_disc {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) :
    negCubicDiscr A B = (3 * a ^ 2 + 4 * A) * (3 * a ^ 2 + A) ^ 2 ∧
      negCubicDiscr (velu2A A a) (velu2B A B a) = -16 * (3 * a ^ 2 + A) * (3 * a ^ 2 + 4 * A) ^ 2 := by
  have hB : B = -a ^ 3 - A * a := by linarith
  subst hB
  constructor <;> (simp only [negCubicDiscr, velu2A, velu2B]; ring)

/-- **The isogenous curve is again elliptic.** -/
theorem velu2_disc_ne {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    negCubicDiscr (velu2A A a) (velu2B A B a) ≠ 0 ∧ 3 * a ^ 2 + A ≠ 0 := by
  obtain ⟨e1, e2⟩ := velu2_disc h
  rw [e1] at hd
  have h1 : 3 * a ^ 2 + 4 * A ≠ 0 := left_ne_zero_of_mul hd
  have h2 : 3 * a ^ 2 + A ≠ 0 := fun h0 => hd (by rw [h0]; ring)
  refine ⟨?_, h2⟩
  rw [e2]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h2) (pow_ne_zero 2 h1)

theorem velu2_equation {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) :
    (shortWeierstrass A B).toAffine.Equation (a : ℚ) 0 := by
  rw [Affine.equation_iff]
  simp only [shortWeierstrass]
  have : ((a ^ 3 + A * a + B : ℤ) : ℚ) = 0 := by rw [h]; simp
  push_cast at this
  linear_combination -this

theorem velu2_gy (A B a : ℤ) : (shortWeierstrass A B).veluGy (a : ℚ) 0 = 0 := by
  simp [veluGy, shortWeierstrass]

theorem velu2_gx (A B a : ℤ) : (shortWeierstrass A B).veluGx (a : ℚ) 0 = ((3 * a ^ 2 + A : ℤ) : ℚ) := by
  simp [veluGx, shortWeierstrass]

/-- **Vélu's quotient of `E_{A,B}` by `(a, 0)` is `E_{A', B'}`.** -/
theorem velu2_quotient (A B a : ℤ) :
    (shortWeierstrass A B).veluQuotient2 (a : ℚ) 0 = shortWeierstrass (velu2A A a) (velu2B A B a) := by
  have hgx := velu2_gx A B a
  ext <;> simp only [veluQuotient2_a₁, veluQuotient2_a₂, veluQuotient2_a₃, veluQuotient2_a₄, veluQuotient2_a₆,
    hgx] <;> simp [shortWeierstrass, velu2A, velu2B, b₂]
  all_goals ring

theorem velu2_Δ {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    ((shortWeierstrass A B).veluQuotient2 (a : ℚ) 0).Δ ≠ 0 := by
  rw [velu2_quotient]
  have := (isElliptic_shortWeierstrass (velu2_disc_ne h hd).1).isUnit
  exact this.ne_zero

/-- **The 2-isogeny `E_{A,B}(ℚ) → E_{A',B'}(ℚ)` with kernel `(a, 0)`**: Vélu's point map, additive by
`WeierstrassCurve.exists_addMonoidHom_coe_eq_veluPointMap2`, carried to the short form by `velu2_quotient`. -/
noncomputable def velu2Hom {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    ShortWeierstrassPoint A B →+ ShortWeierstrassPoint (velu2A A a) (velu2B A B a) :=
  haveI := isElliptic_shortWeierstrass hd
  (ptCast (velu2_quotient A B a)).comp (Classical.choose (exists_addMonoidHom_coe_eq_veluPointMap2
    (shortWeierstrass A B) two_ne_zero (velu2_equation h) (velu2_gy A B a) (velu2_Δ h hd)))

theorem velu2Hom_xRep {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0)
    (P : ShortWeierstrassPoint A B) :
    (velu2Hom h hd P).xRep = (veluPointMap2 two_ne_zero (velu2_equation h) (velu2_gy A B a) (velu2_Δ h hd) P).xRep := by
  have := isElliptic_shortWeierstrass hd
  have hs := Classical.choose_spec (exists_addMonoidHom_coe_eq_veluPointMap2
    (shortWeierstrass A B) two_ne_zero (velu2_equation h) (velu2_gy A B a) (velu2_Δ h hd))
  simp only [velu2Hom, AddMonoidHom.coe_comp, Function.comp_apply, xRep_ptCast]
  rw [hs]

/-- **The `x`-map of the 2-isogeny is the forms `velu2Forms a g`**, `g = 3a² + A`, up to a nonzero scalar. -/
theorem velu2Hom_forms {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0)
    (P : ShortWeierstrassPoint A B) : ∃ c : ℚ, c ≠ 0 ∧
      (fun j => (velu2Forms (a : ℚ) ((3 * a ^ 2 + A : ℤ) : ℚ) j).eval P.xRep) = c • (velu2Hom h hd P).xRep := by
  have hg : ((3 * a ^ 2 + A : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (velu2_disc_ne h hd).2
  rw [velu2Hom_xRep]
  cases P with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    funext j; fin_cases j <;> simp [velu2Forms, Point.xRep]
  | some x y hxy =>
    by_cases hx : x = (a : ℚ)
    · rw [veluPointMap2_some_of_eq _ _ _ _ hxy hx]
      refine ⟨((3 * a ^ 2 + A : ℤ) : ℚ), hg, ?_⟩
      subst hx
      funext j; fin_cases j <;> simp [velu2Forms, Point.xRep]
      all_goals ring
    · rw [veluPointMap2_some_of_ne _ _ _ _ hxy hx]
      have hd0 : x - a ≠ 0 := sub_ne_zero.mpr hx
      refine ⟨x - a, hd0, ?_⟩
      funext j; fin_cases j
      · simp [velu2Forms, velu2X, velu2_gx]
        field_simp
        ring
      · simp [velu2Forms]
        ring

/-- **`ĥ(φP) = 2 ĥ(P)` for the 2-isogeny, with no hypothesis.** For `y² = x³ + Ax + B` with `4A³ + 27B² ≠ 0` and a
rational root `a` of `x³ + Ax + B`: the 2-isogeny `φ` onto `y² = x³ + A'x + B'` (`A' = A − 5(3a² + A)`,
`B' = B − 7a(3a² + A)`, again elliptic) satisfies `|h(φP) − 2h(P)| ≤ C`, so `canon (φ P) = 2 · canon P` and
`⟨φP, φQ⟩ = 2 ⟨P, Q⟩`; it kills `(a, 0) ≠ 0`, so it is not a multiplication map. -/
theorem velu2_canon {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    negCubicDiscr (velu2A A a) (velu2B A B a) ≠ 0 ∧
      (∃ C, ∀ P, |(velu2Hom h hd P).naiveHeight - 2 * P.naiveHeight| ≤ C) ∧
      (∀ P, canon (velu2Hom h hd P) = 2 * canon P) ∧
      (∀ P Q, pair (velu2Hom h hd P) (velu2Hom h hd Q) = 2 * pair P Q) ∧
      ∃ T : ShortWeierstrassPoint A B, T ≠ 0 ∧ T.xRep = ![(a : ℚ), 1] ∧ velu2Hom h hd T = 0 := by
  have hd' := (velu2_disc_ne h hd).1
  have hg : ((3 * a ^ 2 + A : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (velu2_disc_ne h hd).2
  obtain ⟨C, hC⟩ := naiveHeight_bound_of_forms (velu2Hom h hd) (velu2Forms_hom _ _) (velu2Cert_hom _ _)
    (velu2Cert_spec hg) (velu2Hom_forms h hd)
  have hC' : ∀ P, |(velu2Hom h hd P).naiveHeight - (2 : ℝ) * P.naiveHeight| ≤ C := fun P => by
    simpa using hC P
  have hs : ∀ P, canon (velu2Hom h hd P) = 2 * canon P := canon_scale hd hd' _ 2 C hC'
  have := isElliptic_shortWeierstrass hd
  have hns : (shortWeierstrass A B).toAffine.Nonsingular (a : ℚ) 0 :=
    ((shortWeierstrass A B).toAffine.equation_iff_nonsingular).mp (velu2_equation h)
  refine ⟨hd', ⟨C, hC'⟩, hs, isog_pair_scale _ 2 hs, .some _ _ hns, by simp, rfl, ?_⟩
  have e := velu2Hom_xRep h hd (.some _ _ hns)
  rw [veluPointMap2_some_of_eq _ _ _ _ hns rfl] at e
  cases hφ : velu2Hom h hd (.some _ _ hns) with
  | zero => rfl
  | some x y hxy =>
    rw [hφ] at e
    have e1 := congrFun e 1
    simp [Point.xRep] at e1

end Velu2

/-! ## (h) The degree of an isogeny endomorphism is the `n` of its dual pair -/

section DegreeNorm

open WeierstrassCurve WeierstrassCurve.Affine AlgebraicCurve

/-- **The `n` of the dual pair is the degree.** For an isogeny endomorphism given by a function-field map `D.ι`
(`IsogenyEndDatum`), `IsogenyEndDatum.exists_dualEndData_dual_mem_and_norm_eq_finrankAlong` gives a dual `σ` with
`σ ∘ α = α ∘ σ = [deg]`, `deg = finrankAlong F D.ι`, and `α + σ = [t]`. Then for every height with the parallelogram law,
`H ∘ α = deg · H` is the adjunction (`isog_height_iff_adjoint`, `deg > 0`), and with `H ≥ 0`, positive somewhere,
`t² ≤ 4 deg` and the Frobenius graphs of `t/√deg` are positive (`endo_graphPositive`). -/
theorem endDatum_degree_adjoint {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F] [CharZero F]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic]
    [GenusOnePlaceGate W] [GenusOnePlaceGate.IsCentred W] [AbelTheorem W]
    (hNs : ∀ D : IsogenyEndDatum W, NormFormulaAlong F D.ι D.hfin) (D : IsogenyEndDatum W) :
    ∃ σ ∈ isogenyEndSubring W hNs, ∃ t : ℤ,
      AddMonoidHom.IsDualPair (D.pointEnd (hNs D)) σ (finrankAlong F D.ι : ℤ) ∧
      ((D.pointEnd (hNs D) : W.Point →+ W.Point) + σ : W.Point →+ W.Point) =
        (t • AddMonoidHom.id W.Point : W.Point →+ W.Point) ∧ 0 < finrankAlong F D.ι ∧
      Nat.card (D.pointEnd (hNs D) : W.Point →+ W.Point).ker = finrankAlong F D.ι ∧
      ∀ H : W.Point → ℝ, (∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) →
        ((∀ P, H (D.pointEnd (hNs D) P) = ((finrankAlong F D.ι : ℤ) : ℝ) * H P) ↔
          ∀ P Q, RH.MordellWeil.polar H (D.pointEnd (hNs D) P) Q = RH.MordellWeil.polar H P (σ Q)) ∧
        ((∀ P, 0 ≤ H P) → (∀ P, H (D.pointEnd (hNs D) P) = ((finrankAlong F D.ι : ℤ) : ℝ) * H P) →
          (∃ P, 0 < H P) → (t : ℝ) ^ 2 ≤ 4 * (finrankAlong F D.ι : ℕ) ∧
            RH.BsdRank.GraphPositive ((t : ℝ) / Real.sqrt (finrankAlong F D.ι : ℕ))) := by
  obtain ⟨DD, hmem, hnorm⟩ := IsogenyEndDatum.exists_dualEndData_dual_mem_and_norm_eq_finrankAlong hNs D
  have hdp : AddMonoidHom.IsDualPair (D.pointEnd (hNs D)) DD.dual (finrankAlong F D.ι : ℤ) := by
    rw [← hnorm]; exact DD.isDualPair
  have htr : ((D.pointEnd (hNs D) : W.Point →+ W.Point) + DD.dual : W.Point →+ W.Point) =
      (DD.trace • AddMonoidHom.id W.Point : W.Point →+ W.Point) := by
    refine AddMonoidHom.ext fun P => ?_
    have := DFunLike.congr_fun DD.add_dual P
    rw [AddMonoid.End.intCast_apply] at this
    exact this
  have hpos : 0 < finrankAlong F D.ι := by
    exact P2MW.S_WeierstrassCurve_Affine_IsogenyEndDatum_exists_sq_lt_four_mul_and_forall_exists_finrankAlong_eq.Ws13S7.finrankAlong_pos
      D.ι D.hfin
  have hn : ((finrankAlong F D.ι : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hker : Nat.card (D.pointEnd (hNs D) : W.Point →+ W.Point).ker = finrankAlong F D.ι :=
    natCard_ker_pointMapOfPushforward_eq_finrankAlong W W D.ι D.hι D.hfin (hNs D)
  refine ⟨DD.dual, hmem, DD.trace, hdp, htr, hpos, hker, fun H hH => ⟨isog_height_iff_adjoint hH hH hdp hn,
    fun h0 hs ⟨P, hP⟩ => endo_graphPositive hH h0 hpos hdp htr hs hP⟩⟩

end DegreeNorm

end RH.PlaneJoins

#print axioms RH.PlaneJoins.boostU_iterate
#print axioms RH.PlaneJoins.step_degChange_boost
#print axioms RH.PlaneJoins.kneser_degChange_boost
#print axioms RH.PlaneJoins.quotMod_degChange_boost
#print axioms RH.PlaneJoins.canon_pair_zsmul
#print axioms RH.PlaneJoins.canon_step_rung
#print axioms RH.PlaneJoins.polar_zsmul_right
#print axioms RH.PlaneJoins.polar_zsmul_left
#print axioms RH.PlaneJoins.isog_pair_scale
#print axioms RH.PlaneJoins.isog_height_of_adjoint
#print axioms RH.PlaneJoins.isog_adjoint_of_height
#print axioms RH.PlaneJoins.isog_height_iff_adjoint
#print axioms RH.PlaneJoins.isog_dual_height
#print axioms RH.PlaneJoins.mulBy_isDualPair
#print axioms RH.PlaneJoins.canon_mulBy_adjoint
#print axioms RH.PlaneJoins.curve_isog_adjoint
#print axioms RH.PlaneJoins.endo_norm_form
#print axioms RH.PlaneJoins.endo_trace_sq_le
#print axioms RH.PlaneJoins.endo_graphPositive
#print axioms RH.PlaneJoins.curve_endo_graphPositive
#print axioms RH.PlaneJoins.toIdx_zero_plane
#print axioms RH.PlaneJoins.mw_lattice_step
#print axioms RH.PlaneJoins.limit_scale
#print axioms RH.PlaneJoins.canon_scale
#print axioms RH.PlaneJoins.canon_isog_of_bound
#print axioms RH.PlaneJoins.abs_logHeight_eval_sub_le
#print axioms RH.PlaneJoins.naiveHeight_bound_of_forms
#print axioms RH.PlaneJoins.velu2Forms_hom
#print axioms RH.PlaneJoins.velu2Cert_hom
#print axioms RH.PlaneJoins.velu2Cert_spec
#print axioms RH.PlaneJoins.xRep_ptCast
#print axioms RH.PlaneJoins.velu2_disc
#print axioms RH.PlaneJoins.velu2_disc_ne
#print axioms RH.PlaneJoins.velu2_equation
#print axioms RH.PlaneJoins.velu2_gy
#print axioms RH.PlaneJoins.velu2_gx
#print axioms RH.PlaneJoins.velu2_quotient
#print axioms RH.PlaneJoins.velu2_Δ
#print axioms RH.PlaneJoins.velu2Hom_xRep
#print axioms RH.PlaneJoins.velu2Hom_forms
#print axioms RH.PlaneJoins.velu2_canon
#print axioms RH.PlaneJoins.endDatum_degree_adjoint
#print axioms RH.PlaneJoins.mw_lattice_signature
