import Vendor.Whole.Jan01.ClosedSums.Closed
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec30.ThesisDirac.SpaceField
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Theorems.Thm_YangMills_level167_two_ramanujan

/-!
# The closed networks of the tree: what has no field there

`Closed.lean` at work on three closed spaces.

* **`walk_source`**: on any reversible walk `w`, `f − P f = s` has a solution exactly when the source, weighed by the masses `π`, sums to zero over each joined piece.
* **`family_source`**: on a network with Ramanujan's bound there is one piece (`family_joined`), and the equation `(q + 1) f − B f = s` has a solution exactly when `∑ m_i s_i = 0`: when `s` has no part along the photon, the wave that is the same everywhere.
  **`source_167`**: at 167, `3 f − B₂ f = s`. **`prime_level_source`**: at every prime level and for the step at every other prime, with the places of the supersingular curves and the Hecke matrix itself.
* **`ways_source`**: on the lattice of the 24 ways closed on itself, the field equation of matter, `K Δa = −γ D`, has a solution exactly when `D` sums to zero over each piece. **`no_matter_alone`**: so matter, whose density is nowhere negative, has no field there at
  all unless there is none of it; **`no_electron_alone`**: with `D = |χ|²`, unless `χ = 0`. On the open lattice it has one (`RH.ThesisDirac.matter_field_exists`).

**What it teaches.** The photon is what a closed network cannot answer. The wave that is the same everywhere costs nothing (`RH.Thesis.RicciClip.H167_ker_eq_span_photon`), and for that same reason a source with a part along it finds no field: the total charge is the overlap with the photon.

**Triviality check.** `walk_source` and `ways_source` translate; the content is `field_iff`. That one piece follows from Ramanujan's bound uses the bound: a second piece would be a second wave with the photon's value. The electron that was wanted on a closed lattice needs something of the
other sign beside it, or a term that takes the source up (the answer `−l u` of `RH.ThesisDirac.field_range`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClosedSums

open Finset ModularCurve
open scoped Classical

/-! ## Walks and the Hecke networks -/

section Walks

variable {ι : Type*} [Fintype ι]

/-- The weight of the way from `i` to `j`. -/
def flow (w : YangMills.Walk ι) (e : ι × ι) : ℝ := w.π e.1 * w.P e.1 e.2

theorem flow_nonneg (w : YangMills.Walk ι) (e : ι × ι) : 0 ≤ flow w e := mul_nonneg (w.π_pos _).le (w.P_nonneg _ _)

theorem fieldOp_walk (w : YangMills.Walk ι) (f : ι → ℝ) (i : ι) : fieldOp Prod.fst Prod.snd (flow w) f i = 2 * (w.π i * (f i - ∑ j, w.P i j * f j)) := by
  simp only [fieldOp, div, Fintype.sum_prod_type, sum_sub_distrib, flow]
  have h1 : ∑ x, ∑ y, (if x = i then w.π x * w.P x y * (f x - f y) else 0) = w.π i * (f i - ∑ j, w.P i j * f j) := by
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true]
    have : f i = ∑ j, w.P i j * f i := by rw [← sum_mul, w.ward, one_mul]
    conv_rhs => rw [this, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ x, ∑ y, (if y = i then w.π x * w.P x y * (f x - f y) else 0) = -(w.π i * (f i - ∑ j, w.P i j * f j)) := by
    simp only [sum_ite_eq', mem_univ, if_true]
    rw [← h1, sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [w.balance j i]; ring
  rw [h1, h2]; ring

theorem balanced_mul {V E : Type*} [Fintype V] [Fintype E] {src tgt : E → V} {on : Set E} {r : ℝ} (hr : r ≠ 0) (s : V → ℝ) : Balanced src tgt on (fun x => r * s x) ↔ Balanced src tgt on s := by
  simp only [Balanced, ← mul_sum, mul_eq_zero, hr, false_or]

/-- **On a reversible walk a source has a field exactly when its weighed sum over each piece is zero.** -/
theorem walk_source (w : YangMills.Walk ι) (s : ι → ℝ) :
    (∃ f : ι → ℝ, ∀ i, f i - ∑ j, w.P i j * f j = s i) ↔ Balanced Prod.fst Prod.snd {e | 0 < flow w e} fun i => w.π i * s i := by
  rw [← balanced_mul two_ne_zero, ← field_iff (flow_nonneg w)]
  refine exists_congr fun f => ⟨fun h => funext fun i => by rw [fieldOp_walk, h], fun h i => ?_⟩
  have := congrFun h i
  rw [fieldOp_walk] at this
  exact mul_left_cancel₀ (w.π_pos i).ne' (mul_left_cancel₀ two_ne_zero this)

variable (F : YangMills.HalfStepFamily ι)

/-- **Ramanujan's bound puts the network in one piece.** -/
theorem family_joined (hR : F.Ramanujan) (hq : 2 ≤ F.q) (x y : ι) : Joined Prod.fst Prod.snd {e | 0 < flow F.walk e} x y := by
  obtain ⟨g, hg⟩ : ∃ g : ι → ℝ, g = fun z => if Joined Prod.fst Prod.snd {e | 0 < flow F.walk e} x z then 1 else 0 := ⟨_, rfl⟩
  have step : ∀ i j, (F.count i j : ℝ) * g j = F.count i j * g i := fun i j => by
    rcases Nat.eq_zero_or_pos (F.count i j) with h | h
    · rw [h]; simp
    · have p : (i, j) ∈ {e | 0 < flow F.walk e} := by
        show 0 < F.mass i * ((F.count i j : ℝ) / ((F.q : ℝ) + 1))
        have := F.mass_pos i
        have : (0 : ℝ) < F.count i j := by exact_mod_cast h
        positivity
      have k := joined_arrow (src := Prod.fst) (tgt := Prod.snd) p
      have : Joined Prod.fst Prod.snd {e | 0 < flow F.walk e} x i ↔ Joined Prod.fst Prod.snd {e | 0 < flow F.walk e} x j := ⟨fun h => h.trans _ _ _ k, fun h => h.trans _ _ _ k.symm⟩
      rw [hg]; simp only [this]
  have row : ∀ i, ∑ j, (F.count i j : ℝ) = F.q + 1 := fun i => by exact_mod_cast F.ward i
  have W : 0 < ∑ i, F.mass i := sum_pos (fun i _ => F.mass_pos i) ⟨x, mem_univ x⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (∑ i, F.mass i * g i) / ∑ i, F.mass i := ⟨_, rfl⟩
  have h0 : ∑ i, F.mass i * (g i - t) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, ht]; field_simp; ring
  have h1 := hR (fun i => g i - t) h0
  have h2 : ∀ i, ∑ j, (F.count i j : ℝ) * (g j - t) = (F.q + 1) * (g i - t) := fun i => by
    simp only [mul_sub, step, sum_sub_distrib]
    rw [← sum_mul, ← sum_mul, row]
  simp only [h2, mul_pow] at h1
  have h3 : ∑ i, F.mass i * (((F.q : ℝ) + 1) ^ 2 * (g i - t) ^ 2) = ((F.q : ℝ) + 1) ^ 2 * ∑ i, F.mass i * (g i - t) ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h3] at h1
  have pos : ∀ i ∈ (univ : Finset ι), 0 ≤ F.mass i * (g i - t) ^ 2 := fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)
  have q2 : (2 : ℝ) ≤ F.q := by exact_mod_cast hq
  have h4 : ∑ i, F.mass i * (g i - t) ^ 2 = 0 := by
    have := sum_nonneg pos
    nlinarith [mul_nonneg this (sq_nonneg ((F.q : ℝ) - 2)), mul_nonneg this (sub_nonneg.2 q2)]
  have h5 : ∀ i, g i = t := fun i => by
    have := (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg pos).1 h4 i (mem_univ i))).resolve_left (F.mass_pos i).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h6 : g x = 1 := by rw [hg]; exact if_pos (.refl x)
  have h7 : g y = 1 := by rw [h5, ← h5 x, h6]
  by_contra h
  rw [hg] at h7
  simp only [if_neg h] at h7
  exact zero_ne_one h7

/-- **On a network with Ramanujan's bound a source has a field exactly when it has no part along the photon.** -/
theorem family_source (hR : F.Ramanujan) (hq : 2 ≤ F.q) (s : ι → ℝ) :
    (∃ f : ι → ℝ, ∀ i, (F.q + 1) * f i - ∑ j, (F.count i j : ℝ) * f j = s i) ↔ ∑ i, F.mass i * s i = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨fun _ => sum_eq_zero fun i _ => h.elim i, fun _ => ⟨0, fun i => h.elim i⟩⟩
  have q0 : (F.q : ℝ) + 1 ≠ 0 := by positivity
  have k := walk_source F.walk fun i => ((F.q : ℝ) + 1)⁻¹ * s i
  have e : (fun i => F.walk.π i * (((F.q : ℝ) + 1)⁻¹ * s i)) = fun i => ((F.q : ℝ) + 1)⁻¹ * (F.mass i * s i) := funext fun i => by
    show F.mass i * _ = _; ring
  rw [e, balanced_mul (inv_ne_zero q0), balanced_iff_sum (family_joined F hR hq)] at k
  rw [← k]
  refine exists_congr fun f => forall_congr' fun i => ?_
  have e2 : ∑ j, F.walk.P i j * f j = ((F.q : ℝ) + 1)⁻¹ * ∑ j, (F.count i j : ℝ) * f j := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    show (F.count i j : ℝ) / ((F.q : ℝ) + 1) * f j = _; ring
  rw [e2]
  constructor
  · intro h; rw [← h]; field_simp
  · intro h
    have := congrArg (fun t => ((F.q : ℝ) + 1) * t) h
    field_simp at this
    linarith

end Walks

/-- **At 167**: `3f − B₂(167) f = s` has a solution exactly when `∑ m_i s_i = 0`, with the masses `m = 6/w`. -/
theorem source_167 (s : Fin 15 → ℝ) :
    (∃ f : Fin 15 → ℝ, ∀ i, 3 * f i - ∑ j, (YangMills.level167_two.count i j : ℝ) * f j = s i) ↔ ∑ i, YangMills.level167_two.mass i * s i = 0 := by
  have h := family_source YangMills.level167_two YangMills.level167_two_ramanujan (le_refl 2) s
  have e : ((YangMills.level167_two.q : ℕ) : ℝ) + 1 = 3 := by show ((2 : ℕ) : ℝ) + 1 = 3; norm_num
  rwa [e] at h

/-- **At every prime level, for the step at every other prime**: `(ℓ + 1) f − T_ℓ f = s` on the supersingular places has a solution exactly when `∑ s_i / w_i = 0`. -/
theorem prime_level_source (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (s : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) :
    (∃ f : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ, ∀ i, ((ℓ : ℕ) + 1) * f i - ∑ j, (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i : ℝ) * f j = s i) ↔
      ∑ i, s i / (placeWidthChar p 1 i.1 : ℝ) = 0 := by
  obtain ⟨F, h1, h2, h3, h4⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have h := family_source F h4 (by rw [h1]; exact ℓ.2.two_le) s
  have e : ∀ i j, (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i : ℝ) = F.count i j := fun i j => by rw [← h2]; push_cast; rfl
  simp only [e]
  rw [h1] at h
  rw [h]
  have : ∀ i, F.mass i * s i = s i / (placeWidthChar p 1 i.1 : ℝ) := fun i => by rw [h3]; ring
  simp only [this]

/-! ## The lattice of the 24 ways, closed on itself -/

section Ways

open RH.ThesisDirac (ways ways_neg spread much much_nonneg)

variable {X : Type*} [AddCommGroup X] [Fintype X] {d : (Fin 4 → ℤ) → X}

theorem fieldOp_ways (hd : ∀ v, d (-v) = -d v) (u : X → ℝ) (x : X) :
    fieldOp (fun e : X × ways => e.1) (fun e => e.1 + d e.2) (fun _ => 1) u x = -2 * spread d u x := by
  simp only [fieldOp, div, Fintype.sum_prod_type, sum_sub_distrib, one_mul]
  have h1 : ∑ y : X, ∑ v : ways, (if y = x then u y - u (y + d v) else 0) = -spread d u x := by
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true]
    rw [spread, ← sum_neg_distrib, ← sum_coe_sort ways]
    exact sum_congr rfl fun v _ => by ring
  have h2 : ∑ y : X, ∑ v : ways, (if y + d v = x then u y - u (y + d v) else 0) = spread d u x := by
    rw [sum_comm]
    have : ∀ v : ways, ∑ y : X, (if y + d v = x then u y - u (y + d v) else 0) = u (x + d (-(v : Fin 4 → ℤ))) - u x := fun v => by
      rw [sum_eq_single (x - d v) (fun y _ hy => if_neg fun h => hy (eq_sub_of_add_eq h)) (by simp), if_pos (sub_add_cancel _ _), sub_add_cancel, hd, ← sub_eq_add_neg x]
    simp only [this]
    rw [sum_coe_sort ways fun v => u (x + d (-v)) - u x, spread]
    exact sum_nbij' (fun v => -v) (fun v => -v) ways_neg ways_neg (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => rfl
  rw [h1, h2]; ring

/-- **Matter on a closed lattice has a field exactly when its density sums to zero over each piece.** -/
theorem ways_source (hd : ∀ v, d (-v) = -d v) {K γ : ℝ} (hK : K ≠ 0) (hγ : γ ≠ 0) (D : X → ℝ) :
    (∃ a : X → ℝ, ∀ x, K * spread d a x = -(γ * D x)) ↔ Balanced (fun e : X × ways => e.1) (fun e => e.1 + d e.2) Set.univ D := by
  have hr : 2 * γ / K ≠ 0 := by positivity
  have e : {e : X × ways | (0 : ℝ) < 1} = Set.univ := Set.eq_univ_of_forall fun _ => (zero_lt_one : (0 : ℝ) < 1)
  rw [← balanced_mul hr, ← e, ← field_iff fun _ => zero_le_one]
  refine exists_congr fun a => ⟨fun h => funext fun x => ?_, fun h x => ?_⟩
  · rw [fieldOp_ways hd]; have := h x; field_simp; linear_combination -this
  · have := congrFun h x
    rw [fieldOp_ways hd] at this
    field_simp at this; linarith

/-- **Matter alone has no field on a closed lattice.** -/
theorem no_matter_alone (hd : ∀ v, d (-v) = -d v) {K γ : ℝ} (hK : K ≠ 0) (hγ : γ ≠ 0) {D : X → ℝ} (D0 : ∀ x, 0 ≤ D x) : (∃ a : X → ℝ, ∀ x, K * spread d a x = -(γ * D x)) ↔ D = 0 := by
  have e : {e : X × ways | (0 : ℝ) < 1} = Set.univ := Set.eq_univ_of_forall fun _ => (zero_lt_one : (0 : ℝ) < 1)
  rw [ways_source hd hK hγ, ← e, ← field_iff fun _ => zero_le_one, no_lone_source D0]

/-- **An electron alone has no field on a closed lattice.** -/
theorem no_electron_alone (hd : ∀ v, d (-v) = -d v) {K γ : ℝ} (hK : K ≠ 0) (hγ : γ ≠ 0) (χ : X → Fin 4 → ℂ) : (∃ a : X → ℝ, ∀ x, K * spread d a x = -(γ * much (χ x))) ↔ χ = 0 := by
  rw [no_matter_alone hd hK hγ fun x => much_nonneg (χ x)]
  refine ⟨fun h => funext fun x => funext fun i => ?_, fun h => funext fun x => by simp [h, much]⟩
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖χ x i‖).1 (congrFun h x) i (mem_univ i)
  simpa using this

end Ways

end RH.ClosedSums
