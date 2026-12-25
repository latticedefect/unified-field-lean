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

Why it is here: the BSD side of the neighbour step. The step at `p` is a boost of rapidity `log p`; the degree of the
leg modification is measured in that rapidity; multiplication by `p` scales heights by the boost's eigenvalue `p²`; and
for a general isogeny, scaling by its degree is the same statement as the adjunction `⟨φP, Q⟩ = ⟨P, φ̂Q⟩`.

Not here: the geometric input `ĥ' ∘ φ = deg φ · ĥ` for a Néron–Tate height and a non-integer isogeny (the see-saw of
`main.tex` 2626–2629). It is the named hypothesis of `isog_height_iff_adjoint`, `curve_isog_adjoint`, `endo_norm_form`.
The `n` of the FLT dual pair is the `n` with `σ ∘ ρ = [n]`; its identification with `finrankAlong` is
`IsogenyEndDatum.exists_dualEndData_dual_mem_and_norm_eq_finrankAlong` (not composed here).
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

end MWLattice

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
