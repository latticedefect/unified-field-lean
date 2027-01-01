import Vendor.Whole.Jan01.TorsionForms.Universe

/-!
# The torsion term of the bounce is the spin of the dust

`RH.TorsionBounce` has a flat universe with dust `M/a³` and a term `−S/a⁶`, and says of that term: "a fluid in Einstein's equations here, not derived from the Einstein–Cartan action". Here it is derived.

**In plain words.** Let the connection have torsion and let the torsion be the spin of matter (Cartan's second equation, `uni_tors`). Einstein's equation is asked of that connection, with plain dust on the right side: no pressure and no negative fluid. Written for the metric alone the same equation has the extra term `−S/a⁶` in the density and in the pressure, and `S = 2πG |w|²`, `w` the spin in the volume `1`.

* `einA_metric`: with no spin `einA` is the tree's `einsteinTensor`.
* **`torsion_is_fluid`**: for any scale `a`: dust in the connection with torsion, exactly if dust and the torsion term in the metric.
* **`friedmann_of_spin`**: then `H² = (8πG/3)(M/a³ − S/a⁶)`.
* **`spin_bounce`**: the universe `sheared G M S 0` of `TorsionBounce`, with `S = 2πG|w|²`, has exactly one connection that keeps the metric and has the torsion of the spin `w`, and Einstein's tensor of that connection is `8πG` times the dust, and nothing else.
* **`spread`**: spins in several directions, averaged: only the mean of `|w|²` is left, so the average direction may be zero.
* `aligned_half`: spin ½ for each of `n` particles, `|w| = n/2`: `S = 8πG n²/16` and the cell is `3/(16 m²)`. `poplawski`: his `S = 8πG n²/32` is `|w|² = n²/8`.

**What it teaches.** Nothing negative is put in. The torsion is fixed at the point by the spin, and going round a small loop in such a space turns one by the square of it. That square is the `−S/a⁶`, and the bounce is the spin's.

**What is assumed about the average.** For spins all in one direction, nothing: the solution is exact, and its pressure is the same in all directions although the spin points in one. For spins in many directions: one metric for all, and Einstein's tensor averaged over the directions with the metric held fixed. Popławski's coefficient asks for `|w|² = n²/8`, half of what `n` spins of `½` have when each counts with its full size `½` (`n²/4`). The derivation here gives the coefficient in terms of `|w|²` and does not give that half: it is in how his source averages the square of the spin.

**What it is not.** The spin is classical and at rest, as in the spin fluid; Dirac's field, whose spin is antisymmetric in all three places, is another source, and it gives no turn (`Field.lean`, `field_no_turn`). The action is not written: what is used are its two equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix Real RH.GravityLaw RH.GravityLaw.Covariance RH.TorsionBounce

/-- The square of the spin. -/
def sq3 (w : Fin 3 → ℝ) : ℝ := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2

section

variable {a a' a'' : ℝ → ℝ} (ha : ∀ t, 0 < a t) (h1 : ∀ t, HasDerivAt a (a' t) t) (h2 : ∀ t, HasDerivAt a' (a'' t) t) (hc : Continuous a'')
include ha h1 h2 hc

theorem uni_metric : IsMetricOn (uni a) Set.univ where
  smooth p _ k j := by
    have s : ContDiffAt ℝ 2 (fun q : Coord 4 => a (q 0) ^ 2) p := (((contDiff_two h1 h2 hc).comp (contDiff_apply ℝ ℝ (0 : Fin 4))).pow 2).contDiffAt
    have c : ∀ c : ℝ, ContDiffAt ℝ 2 (fun _ : Coord 4 => c) p := fun c => contDiffAt_const
    fin_cases k <;> fin_cases j <;> first | exact c _ | exact s
  symm _ _ := Matrix.isSymm_diagonal _
  nondeg p _ := uni_det ha p

/-- Without spin the connection is the metric's own, and so is Einstein's tensor. -/
theorem einA_metric (p : Coord 4) (k j : Fin 4) : einA (uni a) (spinConn3 0 0 a a') p k j = einsteinTensor (uni a) k j p := by
  have g := fun q => (tors_zero_iff (uni_metric ha h1 h2 hc) isOpen_univ (Set.mem_univ q) (uni_keeps ha h1 0 0 q)).1 (by rw [uni_tors ha, zero_smul])
  exact einA_gamma (fun i => Filter.Eventually.of_forall fun q => g q i) k j

/-- **Spin is a fluid, seen from the metric.** Einstein's equation for the connection whose torsion is the spin, with dust of density `ρ` alone, is Einstein's equation for the metric with the density `ρ − 2πG|w|²/a⁶` and the pressure `−2πG|w|²/a⁶`. -/
theorem torsion_is_fluid (G ρ : ℝ) (w : Fin 3 → ℝ) (p : Coord 4) :
    einA (uni a) (spinConn3 (8 * π * G) w a a') p = (8 * π * G * ρ) • uu ↔
      ∀ k j, einsteinTensor (uni a) k j p = 8 * π * G * Friedmann.perfectFluid (uni a) (fun q => ρ - 2 * π * G * sq3 w / a (q 0) ^ 6) (fun q => -(2 * π * G * sq3 w / a (q 0) ^ 6)) rest p k j := by
  have hb := (ha (p 0)).ne'
  have e : ∀ k j, 8 * π * G * Friedmann.perfectFluid (uni a) (fun q => ρ - 2 * π * G * sq3 w / a (q 0) ^ 6) (fun q => -(2 * π * G * sq3 w / a (q 0) ^ 6)) rest p k j =
      ((8 * π * G * ρ) • uu - ((8 * π * G) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (4 * a (p 0) ^ 6)) • (uni a p + (2 : ℝ) • uu)) k j := fun k j => by
    have r : rest p k * rest p j = uu k j := by fin_cases k <;> fin_cases j <;> simp [rest, uu]
    simp only [Friedmann.perfectFluid, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, r, sq3]
    field_simp; ring
  rw [uni_ein ha h1 h2, ← eq_sub_iff_add_eq, ← Matrix.ext_iff]
  exact forall_congr' fun k => forall_congr' fun j => by rw [e, einA_metric ha h1 h2 hc]

omit hc in
/-- **The equation of the bounce** comes out. -/
theorem friedmann_of_spin {G M : ℝ} {w : Fin 3 → ℝ} {p : Coord 4} (h : einA (uni a) (spinConn3 (8 * π * G) w a a') p = (8 * π * G * (M / a (p 0) ^ 3)) • uu) :
    (a' (p 0) / a (p 0)) ^ 2 = 8 * π * G / 3 * (M / a (p 0) ^ 3 - 2 * π * G * sq3 w / (a (p 0) ^ 3) ^ 2) := by
  have hb := (ha (p 0)).ne'
  have := congrFun (congrFun h 0) 0
  rw [uni_ein_entries ha h1 h2] at this
  simp only [uu, Matrix.smul_apply, diagonal_apply_eq, Matrix.cons_val_zero, smul_eq_mul, mul_one] at this
  have e : 2 * π * G * sq3 w / (a (p 0) ^ 3) ^ 2 * (8 * π * G) = (8 * π * G) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (4 * a (p 0) ^ 6) := by rw [sq3]; field_simp; ring
  linear_combination 1 / 3 * this + 1 / 3 * e

/-- **Spins in many directions.** With shares `c i` of the spins `w i`, Einstein's tensor averaged over them is that of the dust exactly if the metric has the torsion term of the mean of `|w|²`. Nothing is left of the mean of `w`. -/
theorem spread {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc1 : ∑ i, c i = 1) (W : ι → Fin 3 → ℝ) (G ρ : ℝ) (p : Coord 4) :
    ∑ i, c i • einA (uni a) (spinConn3 (8 * π * G) (W i) a a') p = (8 * π * G * ρ) • uu ↔
      ∀ k j, einsteinTensor (uni a) k j p = 8 * π * G * Friedmann.perfectFluid (uni a) (fun q => ρ - 2 * π * G * (∑ i, c i * sq3 (W i)) / a (q 0) ^ 6) (fun q => -(2 * π * G * (∑ i, c i * sq3 (W i)) / a (q 0) ^ 6)) rest p k j := by
  have hb := (ha (p 0)).ne'
  have e : ∀ k j, 8 * π * G * Friedmann.perfectFluid (uni a) (fun q => ρ - 2 * π * G * (∑ i, c i * sq3 (W i)) / a (q 0) ^ 6) (fun q => -(2 * π * G * (∑ i, c i * sq3 (W i)) / a (q 0) ^ 6)) rest p k j =
      ((8 * π * G * ρ) • uu - ((8 * π * G) ^ 2 * (∑ i, c i * sq3 (W i)) / (4 * a (p 0) ^ 6)) • (uni a p + (2 : ℝ) • uu)) k j := fun k j => by
    have r : rest p k * rest p j = uu k j := by fin_cases k <;> fin_cases j <;> simp [rest, uu]
    simp only [Friedmann.perfectFluid, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, r]
    field_simp; ring
  have s : ∑ i, c i • einA (uni a) (spinConn3 (8 * π * G) (W i) a a') p = einA (uni a) (spinConn3 0 0 a a') p + ((8 * π * G) ^ 2 * (∑ i, c i * sq3 (W i)) / (4 * a (p 0) ^ 6)) • (uni a p + (2 : ℝ) • uu) := by
    have t : ∀ i, c i • einA (uni a) (spinConn3 (8 * π * G) (W i) a a') p = c i • einA (uni a) (spinConn3 0 0 a a') p + (c i * sq3 (W i)) • (((8 * π * G) ^ 2 / (4 * a (p 0) ^ 6)) • (uni a p + (2 : ℝ) • uu)) := fun i => by
      rw [uni_ein ha h1 h2 (8 * π * G) (W i), smul_add, smul_smul, smul_smul, sq3]; congr 2; ring
    simp only [t, sum_add_distrib, ← sum_smul, hc1, one_smul, smul_smul]
    rw [← sum_mul]; congr 2; ring
  rw [s, ← eq_sub_iff_add_eq, ← Matrix.ext_iff]
  exact forall_congr' fun k => forall_congr' fun j => by rw [e, einA_metric ha h1 h2 hc]

end

/-! ## The universe of `TorsionBounce` -/

variable {G M S : ℝ}

/-- It is the flat universe with the scale `V^{1/3}`. -/
theorem sheared_uni : sheared G M S (fun _ _ => 0) = uni (scale G M S) := by
  funext p
  have e : Real.exp (2 * (Real.log (vol G M S (p 0)) / 3 + 0)) = scale G M S (p 0) ^ 2 := by rw [scale, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  unfold sheared uni
  congr 1; funext i
  refine Fin.cases rfl (fun i => ?_) i
  rw [Fin.cons_succ, e]; fin_cases i <;> rfl

/-- **The bounce is the spin's.** Dust at rest with the mass `M` and the spin `w ≠ 0` in the volume `1`, and `S = 2πG|w|²`. On the universe `sheared G M S 0` of `TorsionBounce` there is exactly one connection that keeps the metric and has for its torsion `8πG` times the spin, and Einstein's tensor of this connection is `8πG` times the dust. -/
theorem spin_bounce (hG : 0 < G) (hM : 0 < M) {w : Fin 3 → ℝ} (hw : w ≠ 0) (hS : S = 2 * π * G * sq3 w) :
    ∃! A : Conn 4, (∀ p, Keeps (sheared G M S fun _ _ => 0) A p ∧ cartanL (tors A p) = (8 * π * G) • spinDensity w (scale G M S) p) ∧
      ∀ p, einA (sheared G M S fun _ _ => 0) A p = (8 * π * G * (M / vol G M S (p 0))) • uu := by
  have hπ := pi_pos
  have hq : 0 < sq3 w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have := sq_pos_of_ne_zero hi
    have h := fun i => sq_nonneg (w i)
    unfold sq3
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> linarith [h 0, h 1, h 2]
  have hS0 : 0 < S := by rw [hS]; positivity
  have a0 : ∀ t, 0 < scale G M S t := fun t => Real.exp_pos _
  have hV := fun t => vol_pos hG hM hS0 t
  have d1 : ∀ t, HasDerivAt (scale G M S) (scale G M S t * rate G M S t) t := fun t => (hasDerivAt_logScale hG hM hS0 t).exp
  have d2 : ∀ t, HasDerivAt (fun t => scale G M S t * rate G M S t) (scale G M S t * rate G M S t * rate G M S t + scale G M S t * (4 * π * G * M / vol G M S t - 3 * rate G M S t ^ 2)) t :=
    fun t => (d1 t).mul (hasDerivAt_rate hG hM hS0 t)
  have c1 : Continuous (scale G M S) := continuous_iff_continuousAt.2 fun t => (d1 t).continuousAt
  have c2 : Continuous (rate G M S) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_rate hG hM hS0 t).continuousAt
  have c3 : Continuous (vol G M S) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_vol G M S t).continuousAt
  have hc : Continuous fun t => scale G M S t * rate G M S t * rate G M S t + scale G M S t * (4 * π * G * M / vol G M S t - 3 * rate G M S t ^ 2) :=
    ((c1.mul c2).mul c2).add (c1.mul ((continuous_const.div c3 fun t => (hV t).ne').sub (continuous_const.mul (c2.pow 2))))
  have T := fun p => uni_tors (a' := fun t => scale G M S t * rate G M S t) a0 (8 * π * G) w p
  have V3 : ∀ t, scale G M S t ^ 6 = vol G M S t ^ 2 := fun t => by rw [← scale_cube hG hM hS0]; ring
  have E := fun p k j => sheared_einstein (β := fun _ _ => 0) (s := 0) hG hM hS0 (by simp) (fun i t => by simpa using hasDerivAt_const t (0 : ℝ)) p k j
  have full0 : full G S 0 = S := by simp [full]
  rw [sheared_uni] at E ⊢
  refine ⟨spinConn3 (8 * π * G) w (scale G M S) fun t => scale G M S t * rate G M S t, ⟨fun p => ⟨uni_keeps a0 d1 _ _ p, ?_⟩, fun p => ?_⟩, fun B hB => ?_⟩
  · rw [cartanL_of_trace_free (by rw [T]; exact uni_spin_trace _ _ p), T]
  · refine (torsion_is_fluid a0 d1 d2 hc G _ w p).2 fun k j => ?_
    rw [E, full0]
    simp only [Friedmann.perfectFluid, Matrix.of_apply, V3, ← hS]
  · funext i p
    refine conn_unique (uni_det a0 p) (hB.1 p).1 (uni_keeps a0 d1 _ _ p) ?_ i
    refine (cartan_second (by norm_num) _).unique (hB.1 p).2 ?_
    rw [cartanL_of_trace_free (by rw [T]; exact uni_spin_trace _ _ p), T]

/-- **Spin ½, all in one direction**: `n` particles of mass `m` have `|w| = n/2`, so `S = 8πG n²/16` and the cell is `3/(16 m²)`, twice that of `cell_spinFluid`. -/
theorem aligned_half {m n : ℝ} (hG : 0 < G) (hm : 0 < m) (hn : 0 < n) : 2 * π * G * sq3 ![0, 0, n / 2] = 8 * π * G * n ^ 2 / 16 ∧ cell G (m * n) (2 * π * G * sq3 ![0, 0, n / 2]) = 3 / (16 * m ^ 2) := by
  have := pi_pos
  have e : 2 * π * G * sq3 ![0, 0, n / 2] = 8 * π * G * n ^ 2 / 16 := by simp [sq3]; ring
  refine ⟨e, ?_⟩
  rw [e]; unfold cell; field_simp

omit M S in
/-- **Popławski's coefficient** is a mean square of `n²/8`. -/
theorem poplawski {n q : ℝ} (hG : 0 < G) : 2 * π * G * q = 8 * π * G * n ^ 2 / 32 ↔ q = n ^ 2 / 8 := by
  have := pi_pos
  constructor
  · intro h; field_simp at h ⊢; linarith
  · rintro rfl; ring

end RH.TorsionForms
