import Vendor.Whole.Dec30.ThesisDirac.WaysEinstein
import Vendor.Whole.Dec29.DimensionVelocity.Shells
import Vendor.Whole.Dec29.DimensionVelocity.LehmerDesigns
import Vendor.Whole.Dec30.LeechDesigns.Design

/-!
# Einstein's equation on every round set of vectors: the 24 ways, every shell of `E₈`, the 196560 of Leech

Tom, 2026-12-30: "please eserach rigoursly for things to join onto , everywhr and broadly".

In plain words:  if the vectors to the neighbours look round up to the fourth power, then one number along each of them is the whole of Einstein's weak equation.
Shape:           a count, a main term and an error: the main term is the round sphere, the error is a cusp form, and here there is none.
Searched:        @e8 @leech @tau, `IsDesign`, `sum_quad_sq`, `eutactic`, `perfect form`, `Voronoi`, `fourth moment`, `196560`, `240`, `2/(n+2)`, `lattice gas`.
Same as:         `Dec29/DimensionVelocity/Spread.lean:71` `Round4`: this roundness, in any dimension; `sum_quad_sq` is the case `A = B` of `sum_quad_mul`.
                 `Dec29/DimensionVelocity/Rungs.lean:60` `typ D ² = 2/(D + 2)`: the spread of the velocities under a projection is the number at the trace in Einstein's equation (`number_is_spread`).
                 `Dec30/ThesisDirac/WaysEinstein.lean` `way_by_way`, `third_is_einstein`: the case of the 24 ways, `n = 4`, with `1/3`.
                 `Dec24/PackingJoins/DesignsGegenbauer.lean:732`, `Dec30/LeechDesigns/Design.lean:186`: the 240 and the 196560 are designs, so round.
                 `Dec14/Jitterbug/Jitterbug.lean:494` `isDesign_four_iff`: of the forms of the jitterbug only the golden one is round to the fourth power.
                 Outside: a lattice whose nearest neighbours are round to the fourth power is Venkov's strongly perfect lattice; that they then determine every symmetric tensor is Voronoi's word perfect.

* **`perfect`**: a round set determines every symmetric tensor by its values `x·H·x`.
* **`einstein_on_round`**: for vectors of length² `r` in `n` dimensions, `Ric(x,x) − 2/(n+2) r tr Ric = κ (T(x,x) − 1/(n+2) r tr T)` on all of them exactly if `Ric − ½ tr Ric = κ T`. **`action_on_round`**: `2/(n+2)` is the one number for which the left side is the slope of Einstein's action. **`number_is_spread`**, `e8_number`: it is `typ n ²`, `⅓` in four dimensions and `⅕` in eight, where the rapidity of `typ` is `log φ`.
* **`ways_round`**, **`einstein_on_e8`**, **`einstein_on_leech`**: the 24 ways, any one shell of `E₈`, the 196560. **`e8Shell_isDesign_seven`**: every shell of `E₈` is a 7-design, with no condition on `τ(n)`; at 8 the condition begins (`e8Shell_isDesign_iff`).
* **`space_needs_time`**: the 12 ways in space alone are not round, the 12 that go in time make up what they lack.

**What it teaches.** What lets a lattice carry Einstein's equation on its nearest neighbours is that they are round to the fourth power, and why they are is number theory. A departure of a shell of `E₈` in the fourth degree would be a coefficient of a cusp form of weight `4 + 4 = 8`, and there is none (`RH.DimensionVelocity.thetaV_four_eq_zero`); the first that can be is of weight 12, and it is `Δ`. For Leech the form is `Δ` times one of weight 4, and there is none of those (`RH.LeechDesigns.leech_harmonic_eq_zero`). In space alone no lattice does it: the 12 neighbours of a cell are round only at the golden turn of the jitterbug, where they are no lattice. The ways in time do for space what that turn does.
The same fact makes the 24 ways the lattice on which a gas of particles flows by Navier and Stokes (d'Humières, Lallemand and Frisch 1986, who went to four dimensions for it): there the tensor is the flux of momentum.

**Triviality check.** `einstein_on_round` is linear algebra once the set is perfect; that Venkov's lattices are perfect is known. The joins are the number `typ²`, and that the condition is the one the tree has proved from modular forms.
**What it is not.** For `E₈` and Leech this is the equation between numbers along their vectors, with `Ric` any symmetric matrix. That the lattice itself has a curvature is shown for the 24 ways (`wayCurv`). For the 240 it is computed: with `2` for the way, `−1/14` for the 112 ways that make a triangle with it and `1/126` for the 756 opposite to it, a rule that no move of the sites changes, equal to `5/21` of `Ric(v,v) − ⅕ R g(v,v)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Finset Matrix RH.DimensionVelocity RH.GluedGenus RH.E8Anisotropy RH.LisiTriality
attribute [-instance] Classical.decEq Classical.propDecidable

variable {ι : Type*} {n : ℕ} {S : Finset ι} {x : ι → Fin n → ℝ} {r : ℝ}

/-! ## 1. A round set of vectors, in any dimension -/

/-- Two tensors on a round set. -/
theorem sum_quad_mul (h : Round4 S x r) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ∑ i ∈ S, (x i ⬝ᵥ (A *ᵥ x i)) * (x i ⬝ᵥ (B *ᵥ x i)) = S.card * r ^ 2 / (n * (n + 2)) * (A.trace * B.trace + 2 * (A * B).trace) := by
  have s := h.sum_quad_sq (A + B); have a := h.sum_quad_sq A; have b := h.sum_quad_sq B
  have e : ∑ i ∈ S, (x i ⬝ᵥ ((A + B) *ᵥ x i)) ^ 2 = ∑ i ∈ S, (x i ⬝ᵥ (A *ᵥ x i)) ^ 2 + 2 * ∑ i ∈ S, (x i ⬝ᵥ (A *ᵥ x i)) * (x i ⬝ᵥ (B *ᵥ x i)) + ∑ i ∈ S, (x i ⬝ᵥ (B *ᵥ x i)) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [add_mulVec, dotProduct_add]; ring
  rw [e, a, b] at s
  simp only [transpose_add, hA, hB, Matrix.add_mul, Matrix.mul_add, trace_add, trace_mul_comm B A] at s
  linarith

/-- **A round set is perfect** in Voronoi's sense: its directions determine every symmetric tensor. -/
theorem perfect (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (z : ∀ i ∈ S, x i ⬝ᵥ (H *ᵥ x i) = 0) : H = 0 := by
  have hn := h.pos hS hr
  have c : (0 : ℝ) < S.card * r ^ 2 / (n * (n + 2)) := by have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
                                                          positivity
  have s := h.sum_quad_sq H
  rw [sum_congr rfl fun i hi => by rw [z i hi]] at s
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at s
  have t : (H * Hᵀ).trace = ∑ a, ∑ b, H a b ^ 2 := by simp [trace, mul_apply, sq]
  have t' : (H * H).trace = ∑ a, ∑ b, H a b ^ 2 := by rw [← t, hH]
  rw [t, t'] at s
  have p : 0 ≤ ∑ a, ∑ b, H a b ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have q : ∑ a, ∑ b, H a b ^ 2 = 0 := by
    rcases mul_eq_zero.1 s.symm with h0 | h0
    · exact absurd h0 c.ne'
    · nlinarith [sq_nonneg H.trace]
  ext a b
  have := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg (H a b)).1 q a (mem_univ a)
  have := (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (H a b)).1 this b (mem_univ b)
  simpa using this

theorem quad_one (h : Round4 S x r) {i : ι} (hi : i ∈ S) (c : ℝ) : x i ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x i) = c * r := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, h.norm i hi, smul_eq_mul]

/-- **Einstein's weak equation on a round set, in every dimension.** For vectors `x` of length² `r` with the second and fourth moments of the sphere: `Ric(x,x) − 2/(n+2) · r tr Ric = κ (T(x,x) − 1/(n+2) · r tr T)` on all of them exactly if `Ric − ½ tr Ric = κ T`. -/
theorem einstein_on_round (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {Ric T : Matrix (Fin n) (Fin n) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ i ∈ S, x i ⬝ᵥ (Ric *ᵥ x i) - 2 / (n + 2) * r * Ric.trace = κ * (x i ⬝ᵥ (T *ᵥ x i) - 1 / (n + 2) * r * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin n) (Fin n) ℝ) = κ • T := by
  have hn := h.pos hS hr
  have n2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have t1 : (1 : Matrix (Fin n) (Fin n) ℝ).trace = n := by simp
  constructor
  · intro e
    set l := (2 * Ric.trace - κ * T.trace) / (n + 2) with hl
    have z := perfect h hS hr (H := Ric - κ • T - l • 1) (by simp only [transpose_sub, transpose_smul, transpose_one, hR, hT]) fun i hi => by
      rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, quad_one h hi, smul_mulVec, dotProduct_smul, smul_eq_mul, hl]
      have := e i hi
      have w : (2 * Ric.trace - κ * T.trace) / (n + 2) * r = 2 / (n + 2) * r * Ric.trace - κ * (1 / (n + 2) * r * T.trace) := by ring
      rw [w]; linarith
    have t := congrArg Matrix.trace z
    rw [trace_sub, trace_sub, trace_smul, trace_smul, t1, trace_zero, smul_eq_mul, smul_eq_mul] at t
    have l2 : l * (n + 2) = 2 * Ric.trace - κ * T.trace := by rw [hl]; field_simp
    have : l = 1 / 2 * Ric.trace := by linarith
    rw [← this]; have w := sub_eq_zero.1 z; rw [sub_eq_iff_eq_add] at w ⊢; rw [w, add_comm]
  · intro e i hi
    have t := congrArg Matrix.trace e
    rw [trace_sub, trace_smul, trace_smul, t1, smul_eq_mul, smul_eq_mul] at t
    have q := congrArg (fun M => x i ⬝ᵥ (M *ᵥ x i)) e
    simp only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, h.norm i hi] at q
    have k : κ * T.trace = Ric.trace * (1 - n / 2) := by linarith
    have w : κ * (x i ⬝ᵥ T *ᵥ x i - 1 / (n + 2) * r * T.trace) = κ * (x i ⬝ᵥ T *ᵥ x i) - 1 / (n + 2) * r * (κ * T.trace) := by ring
    rw [w, ← q, k]; field_simp; ring

/-- **The number of Einstein's action in every dimension**: against a change `H` of the metric `Ric(x,x) − b r tr Ric`, summed over the set, is `H·(Ric − ½ tr Ric)` times a number exactly for `b = 2/(n+2)`. -/
theorem action_on_round (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {H Ric : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (hR : Ricᵀ = Ric) (b : ℝ) :
    ∑ i ∈ S, (x i ⬝ᵥ (H *ᵥ x i)) * (x i ⬝ᵥ (Ric *ᵥ x i) - b * r * Ric.trace) = 2 * (S.card * r ^ 2 / (n * (n + 2))) * ((H * Ric).trace - 1 / 2 * H.trace * Ric.trace) + S.card * r ^ 2 / n * (2 / (n + 2) - b) * (H.trace * Ric.trace) := by
  have hn := h.pos hS hr
  have e : ∑ i ∈ S, (x i ⬝ᵥ (H *ᵥ x i)) * (x i ⬝ᵥ (Ric *ᵥ x i) - b * r * Ric.trace) = ∑ i ∈ S, (x i ⬝ᵥ (H *ᵥ x i)) * (x i ⬝ᵥ (Ric *ᵥ x i)) - b * r * Ric.trace * ∑ i ∈ S, x i ⬝ᵥ (H *ᵥ x i) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e, sum_quad_mul h hH hR, h.sum_quad]; field_simp; ring

/-- That number is the spread of the velocities under a projection to half of the dimensions, `typ²`. -/
theorem number_is_spread (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) : 2 / ((n : ℝ) + 2) = typ n ^ 2 := (typ_sq (h.pos hS hr)).symm

/-! ## 2. The sets that number theory gives -/

/-- The 24 ways are round. -/
theorem ways_round : Round4 RH.ThesisDirac.ways (fun v a => ((v a : ℤ) : ℝ)) 2 := by
  refine ⟨fun v hv => ?_, fun a b => ?_, fun a b c d => ?_⟩
  · have : ∑ i, v i * v i = 2 := (by decide +kernel : ∀ v ∈ RH.ThesisDirac.ways, ∑ i, v i * v i = 2) v hv
    rw [dotProduct]; exact_mod_cast this
  · have := RH.ThesisDirac.ways_pair a b
    have e : ∑ v ∈ RH.ThesisDirac.ways, ((v a : ℤ) : ℝ) * ((v b : ℤ) : ℝ) = if a = b then 12 else 0 := by exact_mod_cast this
    rw [e, RH.ThesisDirac.ways_card, one_apply]; split_ifs <;> norm_num
  · have := RH.ThesisDirac.ways_four a b c d
    have e : ∑ v ∈ RH.ThesisDirac.ways, ((v a : ℤ) : ℝ) * ((v b : ℤ) : ℝ) * (((v c : ℤ) : ℝ) * ((v d : ℤ) : ℝ)) = 4 * ((if a = b then 1 else 0) * (if c = d then 1 else 0) + (if a = c then 1 else 0) * (if b = d then 1 else 0) + (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by exact_mod_cast this
    rw [e, RH.ThesisDirac.ways_card]; simp only [one_apply]; norm_num

/-- **Every monomial sum of degree at most 7 on every shell of `E₈` is the round sphere's**: no condition on `τ(n)`. -/
theorem msum_round_seven (n : ℕ) {k : ℕ} (hk : k ≤ 7) (α : Fin 8 → ℕ) (hdeg : ∑ i, α i = k) :
    (RH.LisiTriality.msum n α : ℚ) = lam k * (RH.E8Anisotropy.e8ShellDbl n).card * n ^ (k / 2) * ∏ i, gq (α i) := by
  have hodd : ∀ k' : ℕ, k' % 2 = 1 → ∑ i, α i = k' → (msum n α : ℚ) = lam k' * (e8ShellDbl n).card * n ^ (k' / 2) * ∏ i, gq (α i) := by
    intro k' hk' hd
    obtain ⟨i, j, hi, hj⟩ := mixed_of_odd α hd hk'
    rw [msum_mixed n hi hj, Finset.prod_eq_zero (Finset.mem_univ i) (gq_odd hi)]; simp
  interval_cases k
  · have hα : α = 0 := funext fun i => (Finset.sum_eq_zero_iff.mp hdeg) i (Finset.mem_univ i)
    subst hα; simp [msum, mono, lam, gq]
  · exact hodd 1 rfl hdeg
  · rw [msum_eq_classVal2 n α hdeg, classVal2_closed, ← prodg_eq2 α hdeg]; simp only [κ2, lam]; norm_num; ring
  · exact hodd 3 rfl hdeg
  · rw [msum_eq_classVal4 n α hdeg, classVal4_closed, ← prodg_eq4 α hdeg]; simp only [κ4, lam]; norm_num; ring
  · exact hodd 5 rfl hdeg
  · rw [msum_eq_classVal6 n α hdeg, classVal6_closed, ← prodg_eq6 α hdeg]; simp only [κ6, lam]; norm_num; ring
  · exact hodd 7 rfl hdeg

/-- **Every shell of `E₈` is a spherical 7-design.** (Of strength 8 exactly if `τ(n) = 0`: `e8Shell_isDesign_iff`.) -/
theorem e8Shell_isDesign_seven (n : ℕ) : IsDesign 7 (2 * n) (e8Shell n) := by
  intro k hk u
  have p : ∑ v ∈ e8Shell n, (v ⬝ᵥ u) ^ k = lam k / 2 ^ k * (e8ShellDbl n).card * n ^ (k / 2) * gq k * (u ⬝ᵥ u) ^ (k / 2) := by
    rw [e8Shell, Finset.sum_image fun a _ b _ h => halve_injective_vendored h]
    have hd : ∀ y : Fin 8 → ℤ, (halve y ⬝ᵥ u) ^ k = (∑ i, (y i : ℚ) * u i) ^ k / 2 ^ k := fun y => by
      rw [← div_pow]; congr 1; simp only [dotProduct, halve, Finset.sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun y _ => hd y, ← Finset.sum_div, shell_dot_pow]
    have hw : ∀ f : Fin k → Fin 8, (∏ j, u (f j)) * (msum n (cnt f) : ℚ) = lam k * (e8ShellDbl n).card * n ^ (k / 2) * ((∏ j, u (f j)) * Bsum 8 (fun x => ∏ i, x i ^ cnt f i)) := fun f => by
      rw [msum_round_seven n hk (cnt f) (cnt_deg f), Bsum_mono (cnt f) fun i => (cnt_le f i).trans (hk.trans (by norm_num))]; ring
    rw [Finset.sum_congr rfl fun f _ => hw f, ← Finset.mul_sum, ← Bsum_dot_pow, Bsum_pow 8 k (hk.trans (by norm_num)) u]
    have hu : ∑ i, u i ^ 2 = u ⬝ᵥ u := by simp only [dotProduct, sq]
    rw [hu]; ring
  rw [p, e8Shell_card, sphereMoment_eq (hk.trans (by norm_num)), mul_pow]; field_simp

theorem e8Shell_round (m : ℕ) : Round4 (e8Shell m) (fun y a => ((y a : ℚ) : ℝ)) (2 * m) := by
  have := Round4.of_isDesign (X := e8Shell m) (ρ := 2 * m) (fun v hv => ((mem_e8Shell m v).1 hv).2) fun k hk u => e8Shell_isDesign_seven m k (by omega) u
  exact_mod_cast this

/-- The 196560 nearest neighbours of the Leech lattice are round. -/
theorem leech_round : Round4 RH.LeechDesigns.minQ (fun y a => ((y a : ℚ) : ℝ)) 32 := by
  have := Round4.of_isDesign (X := RH.LeechDesigns.minQ) (ρ := 32) RH.LeechDesigns.minQ_norm fun k hk u => RH.LeechDesigns.minQ_isDesign k (by omega) u
  exact_mod_cast this

/-- **Einstein's weak equation on every shell of `E₈`**, in eight dimensions: `Ric(y,y) − ⅕ R y² = κ (T(y,y) − ⅒ tr T y²)` on the vectors of length² `2m`, any one shell that is not empty, exactly if `Ric − ½ R = κ T`. The first shell is the 240 roots. -/
theorem einstein_on_e8 {m : ℕ} (hm : 0 < m) (hS : (e8Shell m).Nonempty) {Ric T : Matrix (Fin 8) (Fin 8) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ y ∈ e8Shell m, (fun a => ((y a : ℚ) : ℝ)) ⬝ᵥ (Ric *ᵥ fun a => ((y a : ℚ) : ℝ)) - 1 / 5 * (2 * m) * Ric.trace = κ * ((fun a => ((y a : ℚ) : ℝ)) ⬝ᵥ (T *ᵥ fun a => ((y a : ℚ) : ℝ)) - 1 / 10 * (2 * m) * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin 8) (Fin 8) ℝ) = κ • T := by
  have := einstein_on_round (e8Shell_round m) hS (by positivity) hR hT κ
  norm_num at this ⊢; exact this

/-- **And on the 196560 of the Leech lattice**, in twenty-four dimensions, with `1/13` and `1/26`. -/
theorem einstein_on_leech {Ric T : Matrix (Fin 24) (Fin 24) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ y ∈ RH.LeechDesigns.minQ, (fun a => ((y a : ℚ) : ℝ)) ⬝ᵥ (Ric *ᵥ fun a => ((y a : ℚ) : ℝ)) - 1 / 13 * 32 * Ric.trace = κ * ((fun a => ((y a : ℚ) : ℝ)) ⬝ᵥ (T *ᵥ fun a => ((y a : ℚ) : ℝ)) - 1 / 26 * 32 * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin 24) (Fin 24) ℝ) = κ • T := by
  have := einstein_on_round leech_round (card_pos.1 (by rw [RH.LeechDesigns.minQ_card]; norm_num)) (by norm_num) hR hT κ
  norm_num at this ⊢; exact this

/-- In eight dimensions the number is `typ 8 ² = ⅕`, and the rapidity of `typ 8` is `log φ`. -/
theorem e8_number : 2 / ((8 : ℝ) + 2) = typ 8 ^ 2 ∧ RH.BoostRotation.rapidity (doppler (typ 8)) = Real.log Real.goldenRatio := ⟨(typ_sq (by norm_num)).symm, rapidity_eight⟩

/-! ## 3. Space alone is not round -/

/-- **The twelve ways in space are not round, and the twelve that go in time make them so.** With all 24 ways the fourth moments over the axes of space are `4·(3, 1)`, the sphere's three to one. Without those that go in time they are `8` and `4`. -/
theorem space_needs_time : (∀ i j : Fin 3, ∑ v ∈ RH.ThesisDirac.ways, v i.succ ^ 2 * v j.succ ^ 2 = if i = j then 12 else 4) ∧
    ∀ i j : Fin 3, ∑ v ∈ RH.ThesisDirac.ways with v 0 = 0, v i.succ ^ 2 * v j.succ ^ 2 = if i = j then 8 else 4 := by constructor <;> decide +kernel

end RH.WaysJoins
