import Vendor.Whole.Dec29.SpinSlip.RayCount

/-!
# Why gravity takes two swings from light, whatever the number of its kinds

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "all thre if you can": the three ray ideas. This is the first, "The graviton is the photon squared; look for a reason it takes exactly two swings".

**What the tree had**, used here by name. Photon and graviton have two swings each (`RH.GravityLaw.Linearised.finrank_photon`, `finrank_graviton`), and the graviton's are the squares of the photon's (`graviton_eq_photon_squared`). `RayCount.lean`: a ray in `D` dimensions swings `D − 2` ways, and in the tree's gravity all kinds of light together lose two swings (`gravity_takes_two`).

**1. A graviton has two ears.** Put in: light turns into gravity linearly, as it does on its way through a field that stands still (Gertsenshtein, 1962).
* **`two_heard`**: then of the `2n` swings of `n` kinds of light at least `2n − 2` do not turn into gravity at all, and exactly `2n − 2` when every graviton can be made. The number lost is the graviton's own, and does not know `n`.
* **`one_mixture`**: a field that stands still picks one mixture of the kinds; that mixture turns into gravity, both its swings, and `n − 1` mixtures pass.
So this is a reason for the two.

**2. Why the graviton's own number is light's.** A graviton is light squared: the symmetric pairs of light's `w` swings, less the trace.
* **`square_count`**: that is `w(w + 1)/2 − 1` swings. **`alike_only_four`**: it is `w` only for `w = 2`. So light and gravity swing alike in four dimensions and in no other.
* **`pull_is_excess`**: and light's swings less gravity's are `(D − 1)/2` times the pull `4 − D`. The pull counts by how much light swings more than gravity does.

**3. Who shares.** **`half_spin_silent`**: what changes sign under a whole turn cannot turn into gravity by itself, since the graviton does not (`graviton_whole_turn`). So matter of spin one half does not share the two swings.

**4. With its own dimension.** **`pull_quadratic`**: let the swings lost be those a graviton has in the dimension light sees. Then the pull of each of `n` kinds is a root of `p² − (2n + 5) p + 4 = 0`; the other root is `4/p`.

**What it teaches.** The two is explained, and the explanation says that light shares it alone: the spinors do not hear gravity in this way. That takes away the count of `96` from `RayCount.lean`, which had come near, and leaves twelve kinds, `1/α_Y = 6.4`, or `7.7` with the quadratic, where `55.5` is needed. The reason is better than
the number.

**Put in:** that the swings which turn into gravity are the pull. That is a reading.

**Triviality check.** `two_heard` is the rank of a linear map into a space of dimension two; `alike_only_four` is `(w − 2)(w + 1) = 0`. `pull_quadratic` has the form of the tree's quadratic with the product four, which is light's two and two; no prime and no hole is behind it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open RH.GravityLaw.Linearised

variable {k : Fin 4 → ℝ}

/-! ## Two ears -/

theorem photon_finite (hk : IsNull k) : Module.Finite ℂ (Photon (toC k)) := Module.finite_of_finrank_pos (by rw [finrank_photon hk]; norm_num)

theorem graviton_finite (hk : IsNull k) : Module.Finite ℂ (Graviton (toC k)) := Module.finite_of_finrank_pos (by rw [finrank_graviton hk]; norm_num)

/-- **Gravity hears two swings, whatever the number of kinds of light**: if the swings of `n` kinds turn into gravity by a linear law `T`, at least `2n − 2` of the `2n` do not, and exactly `2n − 2` if every graviton can be made. -/
theorem two_heard (hk : IsNull k) (n : ℕ) (T : (Fin n → Photon (toC k)) →ₗ[ℂ] Graviton (toC k)) :
    2 * n - 2 ≤ Module.finrank ℂ (LinearMap.ker T) ∧ (Function.Surjective T → Module.finrank ℂ (LinearMap.ker T) + 2 = 2 * n) := by
  haveI := photon_finite hk
  haveI := graviton_finite hk
  haveI : Module.Free ℂ (Photon (toC k)) := Module.Free.of_divisionRing ℂ _
  have h2 : Module.finrank ℂ (Fin n → Photon (toC k)) = 2 * n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_photon hk, smul_eq_mul, mul_comm]
  have h1 : Module.finrank ℂ (LinearMap.range T) + Module.finrank ℂ (LinearMap.ker T) = 2 * n := (LinearMap.finrank_range_add_finrank_ker T).trans h2
  have h3 : Module.finrank ℂ (LinearMap.range T) ≤ 2 := (LinearMap.range T).finrank_le.trans (finrank_graviton hk).le
  refine ⟨by omega, fun hs => ?_⟩
  have h4 : Module.finrank ℂ (LinearMap.range T) = 2 := by rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_graviton hk]
  omega

/-- **A field that stands still picks one mixture**, `∑ uᵢ aᵢ`: whatever way that mixture's two swings go over into the graviton's two, every graviton can be made, and light of the kinds with `∑ uᵢ aᵢ = 0` passes. -/
theorem one_mixture (hk : IsNull k) {n : ℕ} {u : Fin n → ℂ} (hu : u ≠ 0) (S : Photon (toC k) ≃ₗ[ℂ] Graviton (toC k)) :
    Function.Surjective ((S : Photon (toC k) →ₗ[ℂ] Graviton (toC k)) ∘ₗ ∑ i, u i • (LinearMap.proj i : (Fin n → Photon (toC k)) →ₗ[ℂ] Photon (toC k))) ∧
      Module.finrank ℂ (LinearMap.ker ((S : Photon (toC k) →ₗ[ℂ] Graviton (toC k)) ∘ₗ ∑ i, u i • (LinearMap.proj i : (Fin n → Photon (toC k)) →ₗ[ℂ] Photon (toC k)))) + 2 = 2 * n := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by by_contra hc; push Not at hc; exact hu (funext hc)
  have hs : Function.Surjective ((S : Photon (toC k) →ₗ[ℂ] Graviton (toC k)) ∘ₗ ∑ i, u i • (LinearMap.proj i : (Fin n → Photon (toC k)) →ₗ[ℂ] Photon (toC k))) := by
    intro g
    refine ⟨Pi.single j ((u j)⁻¹ • S.symm g), ?_⟩
    have h : (∑ i, u i • (LinearMap.proj i : (Fin n → Photon (toC k)) →ₗ[ℂ] Photon (toC k))) (Pi.single j ((u j)⁻¹ • S.symm g)) = S.symm g := by
      rw [LinearMap.sum_apply, Finset.sum_eq_single j]
      · simp [smul_smul, mul_inv_cancel₀ hj]
      · intro i _ hi; simp [Pi.single_apply, hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [LinearMap.comp_apply, h]; simp
  exact ⟨hs, (two_heard hk n _).2 hs⟩

/-! ## Light squared -/

/-- Pairs of `w` swings, in no order, with no trace: gravity's swings across a ray. -/
def squares (w : ℕ) : Submodule ℂ (Sym2 (Fin w) → ℂ) := LinearMap.ker (∑ i : Fin w, (LinearMap.proj s(i, i) : (Sym2 (Fin w) → ℂ) →ₗ[ℂ] ℂ))

/-- **Light squared has `w(w + 1)/2 − 1` swings.** -/
theorem square_count {w : ℕ} (hw : 1 ≤ w) : Module.finrank ℂ (squares w) + 1 = w * (w + 1) / 2 := by
  set φ : (Sym2 (Fin w) → ℂ) →ₗ[ℂ] ℂ := ∑ i : Fin w, (LinearMap.proj s(i, i) : (Sym2 (Fin w) → ℂ) →ₗ[ℂ] ℂ) with hφ
  have hne : φ ≠ 0 := fun h => by
    have h1 := congrArg (fun f => f (Pi.single s(⟨0, hw⟩, ⟨0, hw⟩) 1)) h
    simp only [hφ, LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.zero_apply] at h1
    rw [Finset.sum_eq_single (⟨0, hw⟩ : Fin w)] at h1
    · simp at h1
    · intro i _ hi
      refine Pi.single_eq_of_ne (fun h => hi ?_) _
      simpa using h
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self, Module.finrank_pi, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel] at h1
  have h2 : Module.finrank ℂ (squares w) = Module.finrank ℂ (LinearMap.ker φ) := rfl
  rw [h2, add_comm, h1, mul_comm]

/-- **Light and gravity swing alike in four dimensions only**: `w = D − 2` ways each exactly for `w = 2`, which is the tree's count of both. -/
theorem alike_only_four (hk : IsNull k) {w : ℕ} (hw : 1 ≤ w) : (Module.finrank ℂ (squares w) = w ↔ w = 2) ∧ Module.finrank ℂ (squares 2) = Module.finrank ℂ (Graviton (toC k)) := by
  have h2 := square_count (w := 2) (by norm_num)
  refine ⟨?_, by rw [finrank_graviton hk]; omega⟩
  have h := square_count hw
  constructor
  · intro e
    rw [e] at h
    obtain ⟨m, hm⟩ : 2 ∣ w * (w + 1) := (Nat.even_mul_succ_self w).two_dvd
    have h3 : 2 * (w + 1) = w * (w + 1) := by omega
    exact (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos w) h3).symm
  · rintro rfl; omega

/-- **The pull is how much more light swings than gravity**: in `D` dimensions light has `D − 2` swings and gravity `D(D − 3)/2`, and the difference is `(D − 1)/2` times the pull. -/
theorem pull_is_excess (D : ℝ) : (D - 2) - D * (D - 3) / 2 = (D - 1) / 2 * pullOf D := by rw [pullOf]; ring

/-! ## Who shares -/

/-- **A whole turn leaves the graviton as it is.** -/
theorem graviton_whole_turn (hk : IsNull k) : gravitonRotation hk (2 * Real.pi : ℝ) = LinearMap.id := by
  obtain ⟨ε, hγ, hG, bγ, bG, h1, h2, h3, h4⟩ := exists_helicity_basis hk
  refine bG.ext fun i => ?_
  have hw : weight ((2 * Real.pi : ℝ) : ℂ) i ^ 2 = 1 := by
    fin_cases i
    · exact (weight_sq _).1.trans (Complex.exp_eq_one_iff.2 ⟨-2, by push_cast; ring⟩)
    · exact (weight_sq _).2.trans (Complex.exp_eq_one_iff.2 ⟨2, by push_cast; ring⟩)
  rw [LinearMap.id_apply, h4 ((2 * Real.pi : ℝ) : ℂ) i, hw, one_smul]

/-- **What changes sign under a whole turn does not turn into gravity by itself**: matter of spin one half does not share gravity's two swings. -/
theorem half_spin_silent (hk : IsNull k) {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] Graviton (toC k)) (h : ∀ v, T (-v) = gravitonRotation hk (2 * Real.pi : ℝ) (T v)) : T = 0 := by
  ext v
  have h1 := h v
  rw [graviton_whole_turn hk, LinearMap.id_apply, map_neg] at h1
  have h2 : (2 : ℂ) • T v = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  simpa using h2

/-- **With the graviton's swings counted in the dimension light sees**, `D = 4 − p`, the pull `p` of each of `n` kinds is a root of one quadratic, and `4/p` is the other. -/
theorem pull_quadratic {n p : ℝ} (hp : p ≠ 0) :
    (n * p = (4 - p) * ((4 - p) - 3) / 2 ↔ p ^ 2 - (2 * n + 5) * p + 4 = 0) ∧ (p ^ 2 - (2 * n + 5) * p + 4 = 0 → (4 / p) ^ 2 - (2 * n + 5) * (4 / p) + 4 = 0) := by
  constructor
  · constructor <;> intro h <;> nlinarith
  · intro h
    have e : (4 / p) ^ 2 - (2 * n + 5) * (4 / p) + 4 = 4 / p ^ 2 * (p ^ 2 - (2 * n + 5) * p + 4) := by field_simp; ring
    rw [e, h, mul_zero]

end RH.SpinSlip

end
