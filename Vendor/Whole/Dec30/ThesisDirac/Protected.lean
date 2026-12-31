import Vendor.Whole.Dec30.ThesisDirac.WaysRicci

/-!
# Goldstone's protection on the ways

Tom, 2026-12-30: "don't we have stuff like goldstone protection and stuff". Thirtieth file of the folder. A field that is pulled back has a range (`field_range`), and light and gravity must have none. This file says what forbids the pull back.

**Where it was.** `Framework/Bedrock/PhotonGoldstone.lean` has the photon as the kernel of `3 − B₂(167)`, `L·𝟙 = 0`. The thesis calls it the Goldstone mode (§10.2.1, §13.1.12) and says what is missing for the name: a continuous symmetry that acts, and what breaks it. On the ways both are there: the moves of the sites, and the even network.

* **`even_is_move`**: a change of the metric that is the same everywhere, `h(v, v)` on every way, is only the move `x ↦ x + H x` of the sites. **`slope_is_move`**: a metric with an even slope is a move too, of second degree, the one of Christoffel's symbols.
* **`turns_stay`**: of the 16 moves `x ↦ x + H x` the even network keeps those that leave all 24 ways as long as they are, the 6 turns. The 10 it does not keep are the ten components of the metric.
* **`no_pull_back`**: let a rule give nothing on every move. If it answers an even change of the metric with `−l` times itself, `l = 0`. The rule may be any, linear or not. **`no_mass`**: so `wayCurv + l` is blind to the moves only for `l = 0`.
* **`long_waves_free`**: a rule that reads finitely many ways and is blind to the moves answers a wave of the metric with nothing that is constant in the wave number `k` and nothing that is linear: it begins with `k²`. `wayCurv_long_waves`: the curvature of the ways is such a rule.
* **`even_is_turn`**, **`light_no_mass`**: the same for light. An even field `A·v` is only a turn of the phases by `A·x`, so no rule blind to the turns pulls it back.

**What it teaches.** The metric is to the moves of the sites what the photon is to the turns of the phase. The even network picks one length for its ways; every even change of it is another even network, as good as the first, so nothing can pull it back, and what differs little from an even change is pulled back little, by `k²`. A curvature that is blind to the moves cannot give gravity a range, whatever else it is. That is a test for the action of this folder, and it says which of its parts is wrong for long distances: the network's own answer, `−l u` with `l > 0` for every field inside a site (`NearSites.lean`, computed), is not blind.

**Triviality check.** Two one-line identities and a derivative. Known for long: the graviton as the Goldstone mode of the linear maps broken to the turns (Isham, Salam and Strathdee 1971; Borisov and Ogievetsky 1974; Nakanishi and Ojima 1979), the photon as that of the turns by `A·x` (Ferrari and Picasso 1971). New here is only that it holds on the ways, exactly, for every rule.
**What it is not.** It is the classical half of Goldstone's theorem: no pull back. That quantum corrections respect it needs that they are blind as well, and is not shown. That the action of the folder is blind is not so: only the curvature `wayCurv` is. And it says nothing on `L·𝟙 = 0` for `B₂(167)`: that one is a constant on a graph of 15 classes and not a field on the ways.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## What is even is only a move -/

/-- **An even change of the metric is a move of the sites**: `h(v, v)`, the same at every site, is what the move `x ↦ x + H x` does to the ways. -/
theorem even_is_move (H : Matrix (Fin 4) (Fin 4) ℝ) (x v : Fin 4 → ℤ) : quad H v = moved (fun x μ => ∑ ν, H μ ν * x ν) x v := by
  simp only [quad, moved, Pi.add_apply, Int.cast_add, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **An even slope of the metric is a move too**: `h(v, v) (k·y)`, taken along the way, is what a move of second degree does to the ways, the one that Christoffel's symbols give. -/
theorem slope_is_move {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ μ ν, H μ ν = H ν μ) (k : Fin 4 → ℝ) (x v : Fin 4 → ℤ) :
    quad H v * ∑ μ, k μ * ((x μ : ℝ) + v μ / 2) = moved (fun x α => (∑ β, H α β * x β) * (∑ μ, k μ * x μ) - 1 / 2 * k α * quad H x) x v := by
  simp only [quad, moved, Fin.sum_univ_four, Pi.add_apply, Int.cast_add, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]; ring

/-- **What the even network breaks and what it keeps.** The moves `x ↦ x + H x` that leave the length of all 24 ways as it is are the turns, `H` antisymmetric: 6 of 16. The other 10 are the ten components of the metric. -/
theorem turns_stay (H : Matrix (Fin 4) (Fin 4) ℝ) : (∀ v ∈ ways, quad H v = 0) ↔ ∀ μ ν, H μ ν = -H ν μ := by
  have t : ∀ v, quad Hᵀ v = quad H v := fun v => by
    simp only [quad, Matrix.transpose_apply]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · intro h μ ν
    have z := quad_inj (H := H + Hᵀ) (fun μ ν => by simp only [Matrix.add_apply, Matrix.transpose_apply]; ring) fun v hv => by rw [quad_add, t, h v hv, add_zero]
    have := congrFun (congrFun z μ) ν
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at this; linarith
  · intro h v _
    have e : H = -Hᵀ := by ext μ ν; simpa using h μ ν
    have n : quad (-Hᵀ) v = -quad Hᵀ v := by simp only [quad, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have := congrArg (fun M => quad M v) e
    simp only [n, t] at this; linarith

/-! ## No rule that is blind to moves pulls it back -/

/-- **Goldstone's protection.** Let a rule give nothing on every move of the sites. If it answers an even change of the metric with a pull back, `−l` times itself, then `l = 0`. The rule need not be linear, nor near, nor ours. -/
theorem no_pull_back {L : ((Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) → (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} (blind : ∀ ξ x, ∀ v ∈ ways, L (moved ξ) x v = 0) {H : Matrix (Fin 4) (Fin 4) ℝ} {l : ℝ}
    (answer : ∀ x, ∀ v ∈ ways, L (fun _ v => quad H v) x v = -l * quad H v) {v : Fin 4 → ℤ} (hv : v ∈ ways) (hH : quad H v ≠ 0) : l = 0 := by
  have e : (fun _ v => quad H v) = moved (fun x μ => ∑ ν, H μ ν * x ν) := by funext x v; exact even_is_move H x v
  have := answer 0 v hv
  rw [e, blind _ 0 v hv] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · linarith
  · exact absurd h hH

/-- So the curvature of the ways cannot be given a mass: `wayCurv + l` is blind to the moves only for `l = 0`. -/
theorem no_mass {l : ℝ} : (∀ ξ x, ∀ v ∈ ways, wayCurv (moved ξ) x v + l * moved ξ x v = 0) ↔ l = 0 := by
  constructor
  · intro h
    have hv : ![1, 1, 0, 0] ∈ ways := by decide
    have a := h (fun x μ => ∑ ν, (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν * x ν) 0 _ hv
    rw [wayCurv_blind _ _ hv, ← even_is_move, zero_add] at a
    rcases mul_eq_zero.1 a with h | h
    · exact h
    · simp [quad, Fin.sum_univ_four, Matrix.one_apply] at h
  · rintro rfl ξ x v hv; rw [wayCurv_blind ξ x hv]; ring

/-- **Long waves are free.** Take any rule that reads finitely many ways, each with its weight, and is blind to the moves of the sites. On a wave of the metric, `h(v, v) cos(φ + t k·y)` at the middle of each way, its answer has no part without `t` and none that goes with `t`: it begins with the square of the wave number. -/
theorem long_waves_free {ι : Type*} (I : Finset ι) (c : ι → ℝ) (y w : ι → Fin 4 → ℤ) (blind : ∀ ξ, ∑ i ∈ I, c i * moved ξ (y i) (w i) = 0) {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ μ ν, H μ ν = H ν μ) (k : Fin 4 → ℝ) (φ : ℝ) :
    ∑ i ∈ I, c i * (quad H (w i) * Real.cos (φ + 0 * ∑ μ, k μ * ((y i μ : ℝ) + w i μ / 2))) = 0 ∧ HasDerivAt (fun t : ℝ => ∑ i ∈ I, c i * (quad H (w i) * Real.cos (φ + t * ∑ μ, k μ * ((y i μ : ℝ) + w i μ / 2)))) 0 0 := by
  constructor
  · have := blind fun x μ => ∑ ν, H μ ν * x ν
    simp only [← even_is_move] at this
    simp only [zero_mul, add_zero, ← mul_assoc]; rw [← Finset.sum_mul, this, zero_mul]
  · have b := blind fun x α => (∑ β, H α β * x β) * (∑ μ, k μ * x μ) - 1 / 2 * k α * quad H x
    simp only [← slope_is_move hs] at b
    have d : ∀ i ∈ I, HasDerivAt (fun t : ℝ => c i * (quad H (w i) * Real.cos (φ + t * ∑ μ, k μ * ((y i μ : ℝ) + w i μ / 2)))) (-Real.sin φ * (c i * (quad H (w i) * ∑ μ, k μ * ((y i μ : ℝ) + w i μ / 2)))) 0 := fun i _ => by
      refine (((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add φ).cos.const_mul _).const_mul _).congr_deriv ?_
      simp only [id, zero_mul, add_zero]; ring
    refine (HasDerivAt.fun_sum d).congr_deriv ?_
    rw [← Finset.mul_sum, b, mul_zero]

/-- The curvature of a way is such a rule. -/
theorem wayCurv_long_waves {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ μ ν, H μ ν = H ν μ) (k : Fin 4 → ℝ) (φ : ℝ) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) :
    HasDerivAt (fun t : ℝ => wayCurv (fun y w => quad H w * Real.cos (φ + t * ∑ μ, k μ * ((y μ : ℝ) + w μ / 2))) x v) 0 0 := by
  have f : ∀ ψ : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ, wayCurv ψ x v = ∑ i ∈ ways.disjSum corners, Sum.elim (fun w => (spoke v w : ℝ) / 4) (fun p => (rim v p : ℝ) / 4) i * ψ (Sum.elim (fun _ => x) (fun p => x + p.1) i) (Sum.elim id (fun p => p.2 - p.1) i) := fun ψ => by
    rw [Finset.sum_disjSum, wayCurv, add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Sum.elim_inl, Sum.elim_inr, id]; ring
  simp only [f]
  exact (long_waves_free _ _ _ _ (fun ξ => by rw [← f]; exact wayCurv_blind ξ x hv) hs k φ).2

/-! ## The same for light -/

/-- What turning the phase of every site by `χ` does to the phases of the ways. -/
def turned (χ : (Fin 4 → ℤ) → ℝ) (x v : Fin 4 → ℤ) : ℝ := χ (x + v) - χ x

/-- An even field of light, `A·v` on every way, is only a turn of the phases of the sites, by `A·x`. -/
theorem even_is_turn (A : Fin 4 → ℝ) (x v : Fin 4 → ℤ) : ∑ μ, A μ * v μ = turned (fun x => ∑ μ, A μ * x μ) x v := by
  simp only [turned, Pi.add_apply, Int.cast_add, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- So no rule that is blind to the turns pulls an even field of light back: the photon has no mass. -/
theorem light_no_mass {L : ((Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) → (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} (blind : ∀ χ x, ∀ v ∈ ways, L (turned χ) x v = 0) {A : Fin 4 → ℝ} {l : ℝ}
    (answer : ∀ x, ∀ v ∈ ways, L (fun _ v => ∑ μ, A μ * v μ) x v = -l * ∑ μ, A μ * v μ) {v : Fin 4 → ℤ} (hv : v ∈ ways) (hA : ∑ μ, A μ * (v μ : ℝ) ≠ 0) : l = 0 := by
  have e : (fun (_ : Fin 4 → ℤ) (v : Fin 4 → ℤ) => ∑ μ, A μ * (v μ : ℝ)) = turned (fun x => ∑ μ, A μ * x μ) := by funext x v; exact even_is_turn A x v
  have := answer 0 v hv
  rw [e, blind _ 0 v hv] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · linarith
  · exact absurd h hA

end RH.ThesisDirac
