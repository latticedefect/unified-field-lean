import Vendor.Whole.Dec23.CubeGlue.ColourCube
import Vendor.Whole.Dec23.CubeGlue.FluxSum

/-!
# The 4D `SU(N)` partition function is a sum over lines of colour

* `line U (p, true)` is the trace of the holonomy of the face `p`, one line of colour through it; `line U (p, false)` is the trace of the inverse, one line the
  other way, of anticolour.
* **`colour_sum`**: for every real `β`, every `N ≥ 1` and every `L`, the partition function of the 4D Wilson action is, up to the constant `e^{−β}` for each
  face, the absolutely convergent sum over all numbers `k` of lines of colour and of anticolour through each face, with weight
  `∏ (β/2N)^{k}/k!` times `colourAmp k`, the integral of the product of the lines over all links.
* **`colour_conserved`**: a choice of lines contributes only if, at every link, the net colour of the faces that turn round it is a multiple of `N`:
  for `SU(3)` colour is conserved modulo three.

Why it is here: it is the flux sum of `RH.CubeGlue.flux_sum` for the colour group, with the direction of the flux. The lines of colour through a face are its
powers of the defining representation, not its irreducible fluxes, which `RH.ColourGlue.cube_colour` glues.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourGlue

open MeasureTheory StatementsV3 RH.CubeGlue

variable {N L : ℕ} [NeZero L]

/-- A line of colour (`true`) or of anticolour (`false`) through a face. -/
def line (U : LatticeConfig N L) (q : Face L × Bool) : ℂ :=
  if q.2 then ((hol U q.1 : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace else (((hol U q.1)⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace

/-- The integral over all links of `k q` lines of each kind through each face. -/
def colourAmp (N : ℕ) (k : Face L × Bool → ℕ) : ℂ := ∫ U : LatticeConfig N L, ∏ q, line U q ^ k q ∂latticeHaar N L

omit [NeZero L] in
theorem continuous_trace_coe {X : Type*} [TopologicalSpace X] {f : X → SUN N} (hf : Continuous f) :
    Continuous fun x => ((f x : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace := (continuous_subtype_val.comp hf).matrix_trace

omit [NeZero L] in
theorem continuous_line (q : Face L × Bool) : Continuous fun U : LatticeConfig N L => line U q := by
  unfold line
  split_ifs
  · exact continuous_trace_coe (continuous_face q.1)
  · exact continuous_trace_coe (continuous_face q.1).inv

omit [NeZero L] in
theorem trace_inv (U : SUN N) : ((U⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace = star (U : Matrix (Fin N) (Fin N) ℂ).trace := by
  have h : ((U⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) = star (U : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [h, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

omit [NeZero L] in
theorem norm_trace_le (U : SUN N) : ‖(U : Matrix (Fin N) (Fin N) ℂ).trace‖ ≤ N := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(U : Matrix (Fin N) (Fin N) ℂ).diag i‖ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary U.2.1 i i
    _ = N := by simp

omit [NeZero L] in
theorem norm_line_le (U : LatticeConfig N L) (q : Face L × Bool) : ‖line U q‖ ≤ N := by
  unfold line
  split_ifs <;> exact norm_trace_le _

/-- The Wilson weight, line by line. -/
theorem wilson_lines (β : ℝ) (U : LatticeConfig N L) :
    ((Real.exp (-wilsonAction N L β U) : ℝ) : ℂ) = (Real.exp (-β) : ℂ) ^ Fintype.card (Face L) * ∏ q, Complex.exp ((β / (2 * N) : ℂ) * line U q) := by
  have h1 : ∑ x : LatticeSite L, localWilsonDensity N L U x
      = ∑ p : Face L, (1 - ((hol U p : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace.re / (N : ℝ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) (p := fun p => p.1 < p.2) (by simp)
      fun p => 1 - ((plaquetteHolonomy U x p.1 p.2 : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace.re / (N : ℝ)
    rw [Finset.sum_filter, Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    simp only [localWilsonDensity, Finset.sum_filter]
  have h3 : ∀ p : Face L, (β / (2 * N) : ℂ) * line U (p, true) + (β / (2 * N) : ℂ) * line U (p, false)
      = ((β * (((hol U p : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace.re / (N : ℝ)) : ℝ) : ℂ) := fun p => by
    simp only [line, if_true, Bool.false_eq_true, if_false, trace_inv]
    rw [← mul_add, Complex.star_def, Complex.add_conj]
    push_cast
    by_cases hN : (N : ℂ) = 0
    · simp [hN]
    · field_simp
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, ← Complex.exp_add, h3]
  rw [← Complex.exp_sum, wilsonAction, h1, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [← Finset.mul_sum]
  ring

/-- **The 4D `SU(N)` partition function is a sum over lines of colour and anticolour through its faces.** -/
theorem colour_sum (N : ℕ) (β : ℝ) :
    HasSum (fun k : Face L × Bool → ℕ => (∏ q, (β / (2 * N) : ℂ) ^ k q / ((k q).factorial : ℂ)) * colourAmp N k)
      ((wilsonPartitionFunction N L β / Real.exp (-β) ^ Fintype.card (Face L) : ℝ) : ℂ) := by
  set b : ℂ := β / (2 * N) with hb
  have hc : ∀ k : Face L × Bool → ℕ, Continuous fun U : LatticeConfig N L => ∏ q, (b * line U q) ^ k q / ((k q).factorial : ℂ) := fun k =>
    continuous_finsetProd _ fun q _ => ((continuous_const.mul (continuous_line q)).pow _).div_const _
  have hr : ∀ (U : LatticeConfig N L) (q : Face L × Bool) (n : ℕ), ‖(b * line U q) ^ n / (n.factorial : ℂ)‖ ≤ (‖b‖ * N) ^ n / (n.factorial : ℝ) :=
    fun U q n => by
      rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
      gcongr
      exact norm_line_le U q
  have hsum := Real.summable_pow_div_factorial (‖b‖ * N)
  have hs := (prodSeries (𝕜 := ℝ) (Face L × Bool) (fun _ n => (‖b‖ * N) ^ n / (n.factorial : ℝ)) fun _ => hsum.congr fun n => by
    rw [Real.norm_of_nonneg (by positivity)]).1
  have hbd : ∀ (k : Face L × Bool → ℕ) (U : LatticeConfig N L),
      ‖∏ q, (b * line U q) ^ k q / ((k q).factorial : ℂ)‖ ≤ ∏ q : Face L × Bool, ‖(‖b‖ * N) ^ k q / ((k q).factorial : ℝ)‖ := fun k U => by
    rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ (‖b‖ * N) ^ k q / ((k q).factorial : ℝ) by positivity)]
    exact hr U q (k q)
  have h := hasSum_integral_of_summable_integral_norm (μ := latticeHaar N L)
    (F := fun (k : Face L × Bool → ℕ) (U : LatticeConfig N L) => ∏ q, (b * line U q) ^ k q / ((k q).factorial : ℂ))
    (fun k => (hc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Summable.of_nonneg_of_le (fun k => integral_nonneg fun U => norm_nonneg _) (fun k => by
      have h1 := norm_integral_le_of_norm_le_const (μ := latticeHaar N L)
        (f := fun U : LatticeConfig N L => ‖∏ q, (b * line U q) ^ k q / ((k q).factorial : ℂ)‖) (ae_of_all _ fun U => by rw [norm_norm]; exact hbd k U)
      rw [probReal_univ, mul_one] at h1
      exact (le_abs_self _).trans h1) hs)
  have e1 : ∀ U : LatticeConfig N L, ∑' k : Face L × Bool → ℕ, ∏ q, (b * line U q) ^ k q / ((k q).factorial : ℂ) = ∏ q, Complex.exp (b * line U q) := fun U => by
    rw [(prodSeries (𝕜 := ℂ) (Face L × Bool) (fun q n => (b * line U q) ^ n / (n.factorial : ℂ)) fun q =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hr U q n) hsum).2.tsum_eq]
    exact Finset.prod_congr rfl fun q _ => by rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp only [e1] at h
  have hne : (Real.exp (-β) : ℂ) ^ Fintype.card (Face L) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  have hZ : ((wilsonPartitionFunction N L β / Real.exp (-β) ^ Fintype.card (Face L) : ℝ) : ℂ)
      = ∫ U : LatticeConfig N L, ∏ q, Complex.exp (b * line U q) ∂latticeHaar N L := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, wilsonPartitionFunction, ← integral_complex_ofReal, div_eq_iff hne, mul_comm, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => wilson_lines β U)
  rw [hZ]
  refine h.congr_fun fun k => ?_
  rw [colourAmp, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => by rw [mul_pow]; ring

/-! ## Colour at a link -/

/-- How the face `p` turns round the link `l`: the times it runs along it, less the times it runs against it. -/
def turn (p : Face L) (l : Link L) : ℤ :=
  (if (p.1, p.2.1.1) = l then 1 else 0) + (if (latticeShift p.1 p.2.1.1, p.2.1.2) = l then 1 else 0)
    - (if (latticeShift p.1 p.2.1.2, p.2.1.1) = l then 1 else 0) - if (p.1, p.2.1.2) = l then 1 else 0

variable [NeZero N]

omit [NeZero L] in
theorem centre_zpow_comm (U : SUN N) (n : ℤ) : U * centre N ^ n = centre N ^ n * U := by
  have h : Commute U (centre N) := (centre_comm U).symm
  exact (h.zpow_right n).eq

omit [NeZero L] in
theorem trace_centre_pow (n : ℕ) (U : SUN N) : ((centre N ^ n * U : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace
    = root N ^ n * (U : Matrix (Fin N) (Fin N) ℂ).trace := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := char_centre (N := N) nality_quark (centre N ^ n * U)
    rw [char_quark, char_quark, pow_one, ih] at h
    rw [pow_succ', mul_assoc, h, pow_succ']; ring

omit [NeZero L] in
/-- A power of the centre multiplies the trace by the same power of `e^{2πi/N}`. -/
theorem trace_centre_zpow (n : ℤ) (U : SUN N) : ((centre N ^ n * U : SUN N) : Matrix (Fin N) (Fin N) ℂ).trace
    = root N ^ n * (U : Matrix (Fin N) (Fin N) ℂ).trace := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa only [zpow_natCast] using trace_centre_pow m U
  · have h := trace_centre_pow m (centre N ^ (-(m : ℤ)) * U)
    rw [← mul_assoc, ← zpow_natCast (centre N), ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at h
    rw [h, ← mul_assoc, ← zpow_natCast (root N), ← zpow_add₀ root_ne_zero, neg_add_cancel, zpow_zero, one_mul]

omit [NeZero L] in
/-- Turning a link by the centre turns the faces that run round it. -/
theorem hol_turn (U : LatticeConfig N L) (l : Link L) (p : Face L) : hol (setLink U l (centre N * U l.1 l.2)) p = centre N ^ turn p l * hol U p := by
  have h : ∀ y ν, setLink U l (centre N * U l.1 l.2) y ν = centre N ^ (if (y, ν) = l then (1 : ℤ) else 0) * U y ν := fun y ν => by
    by_cases hl : (y, ν) = l
    · subst hl; simp [setLink]
    · simp [setLink, hl]
  simp only [hol, plaquetteHolonomy, h, turn]
  generalize (if (p.1, p.2.1.1) = l then (1 : ℤ) else 0) = a
  generalize (if (latticeShift p.1 p.2.1.1, p.2.1.2) = l then (1 : ℤ) else 0) = b
  generalize (if (latticeShift p.1 p.2.1.2, p.2.1.1) = l then (1 : ℤ) else 0) = c
  generalize (if (p.1, p.2.1.2) = l then (1 : ℤ) else 0) = d
  generalize U p.1 p.2.1.1 = A
  generalize U (latticeShift p.1 p.2.1.1) p.2.1.2 = B
  generalize U (latticeShift p.1 p.2.1.2) p.2.1.1 = C
  generalize U p.1 p.2.1.2 = D
  calc centre N ^ a * A * (centre N ^ b * B) * (centre N ^ c * C)⁻¹ * (centre N ^ d * D)⁻¹
      = centre N ^ a * (A * centre N ^ b) * B * (C⁻¹ * centre N ^ (-c)) * (D⁻¹ * centre N ^ (-d)) := by group
    _ = centre N ^ a * centre N ^ b * (A * B * C⁻¹ * centre N ^ (-c)) * (D⁻¹ * centre N ^ (-d)) := by rw [centre_zpow_comm A b]; group
    _ = centre N ^ a * centre N ^ b * centre N ^ (-c) * (A * B * C⁻¹ * D⁻¹ * centre N ^ (-d)) := by rw [centre_zpow_comm (A * B * C⁻¹) (-c)]; group
    _ = _ := by rw [centre_zpow_comm (A * B * C⁻¹ * D⁻¹) (-d)]; group

omit [NeZero L] in
theorem line_turn (U : LatticeConfig N L) (l : Link L) (q : Face L × Bool) :
    line (setLink U l (centre N * U l.1 l.2)) q = root N ^ (if q.2 then turn q.1 l else -turn q.1 l) * line U q := by
  unfold line
  rw [hol_turn]
  split_ifs
  · exact trace_centre_zpow _ _
  · rw [mul_inv_rev, ← zpow_neg, centre_zpow_comm]; exact trace_centre_zpow _ _

theorem prod_zpow_sum {J : Type*} (s : Finset J) {x : ℂ} (hx : x ≠ 0) (f : J → ℤ) : ∏ j ∈ s, x ^ f j = x ^ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hx]

/-- The net colour through a face: lines of colour less lines of anticolour. -/
def charge (k : Face L × Bool → ℕ) (p : Face L) : ℤ := k (p, true) - k (p, false)

/-- **Colour is conserved modulo `N` at every link**: a choice of lines contributes only if the net colour of the faces that turn round each link is a
multiple of `N`. -/
theorem colour_conserved {k : Face L × Bool → ℕ} (h : colourAmp N k ≠ 0) (l : Link L) : (N : ℤ) ∣ ∑ p, turn p l * charge k p := by
  have hc : Continuous fun U : LatticeConfig N L => ∏ q, line U q ^ k q := continuous_finsetProd _ fun q _ => (continuous_line q).pow _
  have h1 := integral_mulLink l hc (centre N)
  have h2 : ∀ U : LatticeConfig N L, ∏ q, line (setLink U l (centre N * U l.1 l.2)) q ^ k q
      = root N ^ (∑ p, turn p l * charge k p) * ∏ q, line U q ^ k q := fun U => by
    simp only [line_turn, mul_pow, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, if_true, Bool.false_eq_true, if_false, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ root_ne_zero]
    rw [prod_zpow_sum _ root_ne_zero]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [charge]; ring
  simp only [h2, integral_const_mul] at h1
  have h3 : root N ^ (∑ p, turn p l * charge k p) * colourAmp N k = 1 * colourAmp N k := by rw [one_mul]; exact h1
  exact ((root_primitive (N := N)).zpow_eq_one_iff_dvd _).1 (mul_right_cancel₀ h h3)

end RH.ColourGlue
