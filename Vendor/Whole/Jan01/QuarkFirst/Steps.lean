import Vendor.Whole.Jan01.QuarkFirst.Averages

/-!
# A quark joined to a colour: the three neighbours and their weights

`trace_step`, `trace_conj_step`: for a continuous class function `c` on `SU(3)`, `∫ c · tr g · Fn p q` and `∫ c · conj (tr g) · Fn p q` in terms of the averages
`L c` at the neighbours of `(p, q)`, with the weights `w1`, `w2`, `w3` of `Walk.lean`. From three derivatives of average zero (`average_zero`), unitarity and `det g = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.QuarkFirst

open MeasureTheory StatementsV3 RH.TransferOperator
open scoped ComplexConjugate Matrix

/-- The derivative of the minor. -/
def dmi (M N : Tab) : ℂ := N 0 0 * M 1 1 + M 0 0 * N 1 1 - (N 0 1 * M 1 0 + M 0 1 * N 1 0)

/-- The derivative of `Fm`. -/
def dFm (p q : ℕ) (M N : Tab) : ℂ := (p * M 0 0 ^ (p - 1) * N 0 0) * mi M ^ q + M 0 0 ^ p * (q * mi M ^ (q - 1) * dmi M N)

theorem dif_entry (p q : ℕ) (i j : Fin 3) : Dif (fun M => M i j * Fm p q M) (fun M N => N i j * Fm p q M + M i j * dFm p q M N) where
  cont := by unfold Fm mi; fun_prop
  contD := by unfold Fm dFm dmi mi; fun_prop
  lin M N N' a b := by unfold dFm dmi; ring
  der M M' t h := by
    have h1 : HasDerivAt (fun s => mi (M s)) (dmi (M t) M') t := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
    have h2 : HasDerivAt (fun s => Fm p q (M s)) (dFm p q (M t) M') t := ((h 0 0).fun_pow p).mul (h1.fun_pow q)
    exact (h i j).mul h2

theorem pp (p : ℕ) (x : ℂ) : (p : ℂ) * x ^ (p - 1) * x = p * x ^ p := by
  rcases p with _ | p
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

theorem cont_entry {c : Su → ℂ} (hc : Cl c) (i j : Fin 3) (p q : ℕ) : Continuous fun g => c g * (en g i j * Fn p q g) := hc.cont.mul ((continuous_en i j).mul (continuous_Fn p q))

theorem cont_L {c : Su → ℂ} (hc : Cl c) (p q : ℕ) : Continuous fun g => c g * Fn p q g := hc.cont.mul (continuous_Fn p q)

theorem int_sub {f g : Su → ℂ} (hf : Continuous f) (hg : Continuous g) : ∫ x, (f x - g x) ∂sunHaar 3 = (∫ x, f x ∂sunHaar 3) - ∫ x, g x ∂sunHaar 3 := integral_sub (ic hf) (ic hg)

theorem int_add {f g : Su → ℂ} (hf : Continuous f) (hg : Continuous g) : ∫ x, (f x + g x) ∂sunHaar 3 = (∫ x, f x ∂sunHaar 3) + ∫ x, g x ∂sunHaar 3 := integral_add (ic hf) (ic hg)

theorem int_three {f g h : Su → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (a b : ℂ) :
    ∫ x, (a * f x - g x - b * h x) ∂sunHaar 3 = a * (∫ x, f x ∂sunHaar 3) - (∫ x, g x ∂sunHaar 3) - b * ∫ x, h x ∂sunHaar 3 := by
  have h1 : Continuous fun x => a * f x - g x := (continuous_const.mul hf).sub hg
  have h2 : Continuous fun x => a * f x := continuous_const.mul hf
  have h3 : Continuous fun x => b * h x := continuous_const.mul hh
  rw [int_sub h1 h3, int_sub h2 hg, integral_const_mul, integral_const_mul]

theorem int_five {f g h k l : Su → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) (hl : Continuous l) (a b d : ℂ) :
    ∫ x, (a * f x - g x - h x - b * k x - d * l x) ∂sunHaar 3 =
      a * (∫ x, f x ∂sunHaar 3) - (∫ x, g x ∂sunHaar 3) - (∫ x, h x ∂sunHaar 3) - b * (∫ x, k x ∂sunHaar 3) - d * ∫ x, l x ∂sunHaar 3 := by
  have h1 : Continuous fun x => a * f x - g x - h x - b * k x := (((continuous_const.mul hf).sub hg).sub hh).sub (continuous_const.mul hk)
  have h2 : Continuous fun x => a * f x - g x - h x := ((continuous_const.mul hf).sub hg).sub hh
  have h3 : Continuous fun x => a * f x - g x := (continuous_const.mul hf).sub hg
  have h4 : Continuous fun x => a * f x := continuous_const.mul hf
  have h5 : Continuous fun x => b * k x := continuous_const.mul hk
  have h6 : Continuous fun x => d * l x := continuous_const.mul hl
  rw [int_sub h1 h6, int_sub h2 h5, int_sub h3 hh, int_sub h4 hg, integral_const_mul, integral_const_mul, integral_const_mul]

/-- The average with the entry `g₁₁`. -/
theorem entry_11 {c : Su → ℂ} (hc : Cl c) (p q : ℕ) : ((p : ℂ) + 1) * ∫ g, c g * (en g 1 1 * Fn p q g) ∂sunHaar 3 = L c (p + 1) q + p * L c (p - 1) (q + 1) := by
  have h := average_zero hc (dif_entry p q 0 1) (i := 0) (j := 1) (by decide)
  have e : ∀ g, c g * (eb 0 1 (en g) 0 1 * Fm p q (en g) + en g 0 1 * dFm p q (en g) (eb 0 1 (en g))) =
      ((p : ℂ) + 1) * (c g * (en g 1 1 * Fn p q g)) - c g * Fn (p + 1) q g - p * (c g * Fn (p - 1) (q + 1) g) := fun g => by
    have hp := pp p (en g 0 0)
    have h2 : (p : ℂ) * en g 0 0 ^ (p - 1) * (en g 0 1 * en g 1 0) = p * en g 0 0 ^ p * en g 1 1 - p * en g 0 0 ^ (p - 1) * mi (en g) := by
      unfold mi; linear_combination (en g 1 1) * hp
    have h3 : dmi (en g) (eb 0 1 (en g)) = 0 := by unfold dmi eb; simp; ring
    unfold dFm Fn Fm
    rw [h3]
    simp only [eb, if_true, if_false, Fin.isValue, show ¬ ((0 : Fin 3) = 1) by decide, sub_zero, mul_zero, add_zero]
    have h4 : en g 0 1 * (p * en g 0 0 ^ (p - 1) * en g 1 0 * mi (en g) ^ q) = ((p : ℂ) * en g 0 0 ^ (p - 1) * (en g 0 1 * en g 1 0)) * mi (en g) ^ q := by ring
    rw [h4, h2]; ring
  simp_rw [e] at h
  rw [int_three (cont_entry hc 1 1 p q) (cont_L hc (p + 1) q) (cont_L hc (p - 1) (q + 1))] at h
  unfold L
  linear_combination h

/-! ## The mirror -/

/-- The turn that exchanges the first and the last colour. -/
def jj : Su := ⟨!![0, 0, 1; 0, -1, 0; 1, 0, 0], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · rw [Matrix.det_fin_three]; simp⟩

theorem jj_en (g : Su) : en (jj * g * jj⁻¹) 0 0 = en g 2 2 ∧ en (jj * g * jj⁻¹) 2 2 = en g 0 0 ∧ en (jj * g * jj⁻¹) 1 1 = en g 1 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [en_mul, Fin.sum_univ_three, en_mul, en_mul, en_mul, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, en_inv, en_inv, en_inv]
    simp [en, jj]

theorem Cl.conj {c : Su → ℂ} (hc : Cl c) : Cl fun g => conj (c g) := ⟨Complex.continuous_conj.comp hc.cont, fun h g => by rw [hc.cls]⟩

/-- **The mirror**: the conjugate of an average is the average of the conjugate at the mirrored colour. -/
theorem mirror {c : Su → ℂ} (hc : Cl c) (φ : ℂ → ℂ) (p q : ℕ) :
    conj (∫ g, c g * (conj (φ (en g 1 1)) * Fn p q g) ∂sunHaar 3) = ∫ g, conj (c g) * (φ (en g 1 1) * Fn q p g) ∂sunHaar 3 := by
  rw [← integral_conj, ← integral_conj_eq jj fun g => conj (c g) * (φ (en g 1 1) * Fn q p g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show conj (c g * (conj (φ (en g 1 1)) * Fn p q g)) = conj (c (jj * g * jj⁻¹)) * (φ (en (jj * g * jj⁻¹) 1 1) * Fn q p (jj * g * jj⁻¹))
  obtain ⟨h1, h2, h3⟩ := jj_en g
  rw [hc.cls, Fn_eq, Fn_eq, h1, h2, h3]
  simp only [map_mul, map_pow, Complex.conj_conj]; ring

theorem L_conj {c : Su → ℂ} (hc : Cl c) (p q : ℕ) : conj (L c p q) = L (fun g => conj (c g)) q p := by
  have h := mirror hc (fun _ => 1) p q
  simpa [L] using h

/-- The average with the conjugate of `g₁₁`. -/
theorem entry_11_conj {c : Su → ℂ} (hc : Cl c) (p q : ℕ) :
    ((q : ℂ) + 1) * ∫ g, c g * (conj (en g 1 1) * Fn p q g) ∂sunHaar 3 = L c p (q + 1) + q * L c (p + 1) (q - 1) := by
  have h := entry_11 hc.conj q p
  have h2 := mirror hc (fun z => z) p q
  rw [← h2, ← L_conj hc, ← L_conj hc] at h
  have h3 := congrArg conj h
  simpa only [map_mul, map_add, map_natCast, map_one, Complex.conj_conj] using h3

/-! ## The last entry -/

theorem entry_22 {c : Su → ℂ} (hc : Cl c) (p q : ℕ) : ((p : ℂ) + q + 2) * ∫ g, c g * (en g 2 2 * Fn p q g) ∂sunHaar 3 =
    (∫ g, c g * (en g 1 1 * Fn p q g) ∂sunHaar 3) + L c (p + 1) q + q * L c p (q - 1) + p * ∫ g, c g * (conj (en g 1 1) * Fn (p - 1) q g) ∂sunHaar 3 := by
  have h1 := average_zero hc (dif_entry p q 1 2) (i := 1) (j := 2) (by decide)
  have h2 := average_zero hc (dif_entry p q 0 2) (i := 0) (j := 2) (by decide)
  have j1 : Integrable (fun g => c g * (eb 1 2 (en g) 1 2 * Fm p q (en g) + en g 1 2 * dFm p q (en g) (eb 1 2 (en g)))) (sunHaar 3) := by
    refine ic (hc.cont.mul ((dif_entry p q 1 2).contD.comp (continuous_en'.prodMk ?_)))
    refine continuous_pi fun k => continuous_pi fun l => ?_
    unfold eb
    exact (by split_ifs <;> [exact continuous_en _ _; exact continuous_const]: Continuous fun g : Su => if k = 1 then en g 2 l else 0).sub
      (by split_ifs <;> [exact continuous_en _ _; exact continuous_const])
  have j2 : Integrable (fun g => c g * (eb 0 2 (en g) 0 2 * Fm p q (en g) + en g 0 2 * dFm p q (en g) (eb 0 2 (en g)))) (sunHaar 3) := by
    refine ic (hc.cont.mul ((dif_entry p q 0 2).contD.comp (continuous_en'.prodMk ?_)))
    refine continuous_pi fun k => continuous_pi fun l => ?_
    unfold eb
    exact (by split_ifs <;> [exact continuous_en _ _; exact continuous_const]: Continuous fun g : Su => if k = 0 then en g 2 l else 0).sub
      (by split_ifs <;> [exact continuous_en _ _; exact continuous_const])
  have h := (integral_add j1 j2).trans (by rw [h1, h2, add_zero] : _ = (0 : ℂ))
  have e : ∀ g, c g * (eb 1 2 (en g) 1 2 * Fm p q (en g) + en g 1 2 * dFm p q (en g) (eb 1 2 (en g))) +
      c g * (eb 0 2 (en g) 0 2 * Fm p q (en g) + en g 0 2 * dFm p q (en g) (eb 0 2 (en g))) =
      ((p : ℂ) + q + 2) * (c g * (en g 2 2 * Fn p q g)) - c g * (en g 1 1 * Fn p q g) - c g * Fn (p + 1) q g - q * (c g * Fn p (q - 1) g) -
        p * (c g * (conj (en g 1 1) * Fn (p - 1) q g)) := fun g => by
    have hp := pp p (en g 0 0)
    have hq := pp q (mi (en g))
    have hd := det_row g
    have d1 : dmi (en g) (eb 1 2 (en g)) = en g 0 0 * en g 2 1 - en g 0 1 * en g 2 0 := by unfold dmi eb; simp
    have d2 : dmi (en g) (eb 0 2 (en g)) = en g 2 0 * en g 1 1 - en g 2 1 * en g 1 0 := by unfold dmi eb; simp
    have v1 : eb 1 2 (en g) 1 2 = en g 2 2 - en g 1 1 := by simp [eb]
    have v2 : eb 1 2 (en g) 0 0 = 0 := by simp [eb]
    have v3 : eb 0 2 (en g) 0 2 = en g 2 2 - en g 0 0 := by simp [eb]
    have v4 : eb 0 2 (en g) 0 0 = en g 2 0 := by simp [eb]
    unfold dFm Fn Fm
    rw [d1, d2, v1, v2, v3, v4, conj_11]
    set a := en g 0 0
    set m := mi (en g)
    set P := a ^ (p - 1)
    set R := m ^ (q - 1)
    linear_combination (c g * a ^ p * (q : ℂ) * R) * hd * (-1) + (c g * a ^ p * en g 2 2) * hq + (c g * m ^ q * en g 2 2) * hp
  simp_rw [e] at h
  have c5 : Continuous fun g => c g * (conj (en g 1 1) * Fn (p - 1) q g) :=
    hc.cont.mul ((Complex.continuous_conj.comp (continuous_en 1 1)).mul (continuous_Fn (p - 1) q))
  rw [int_five (cont_entry hc 2 2 p q) (cont_entry hc 1 1 p q) (cont_L hc (p + 1) q) (cont_L hc p (q - 1)) c5] at h
  unfold L
  linear_combination h

/-- The trace. -/
def tr3 (g : Su) : ℂ := en g 0 0 + en g 1 1 + en g 2 2

/-- **A quark joined to the colour `(p, q)`.** -/
theorem trace_step {c : Su → ℂ} (hc : Cl c) (p q : ℕ) :
    L (fun g => tr3 g * c g) p q = w1 p q * L c (p + 1) q + w2 p q * L c (p - 1) (q + 1) + w3 p q * L c p (q - 1) := by
  have g1 := entry_11 hc p q
  have g2 := entry_22 hc p q
  have g3 := entry_11_conj hc (p - 1) q
  have g0 : ∫ g, c g * (en g 0 0 * Fn p q g) ∂sunHaar 3 = L c (p + 1) q :=
    integral_congr_ae (Filter.Eventually.of_forall fun g => by show c g * _ = c g * _; unfold Fn Fm; rw [pow_succ]; ring)
  have gs : L (fun g => tr3 g * c g) p q = (∫ g, c g * (en g 0 0 * Fn p q g) ∂sunHaar 3) + (∫ g, c g * (en g 1 1 * Fn p q g) ∂sunHaar 3) +
      ∫ g, c g * (en g 2 2 * Fn p q g) ∂sunHaar 3 := by
    have h1 : Continuous fun g => c g * (en g 0 0 * Fn p q g) + c g * (en g 1 1 * Fn p q g) := (cont_entry hc 0 0 p q).add (cont_entry hc 1 1 p q)
    rw [← int_add (cont_entry hc 0 0 p q) (cont_entry hc 1 1 p q), ← int_add h1 (cont_entry hc 2 2 p q)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by show tr3 g * c g * Fn p q g = _; unfold tr3; ring)
  have hpp : (p : ℂ) * L c (p - 1 + 1) (q - 1) = p * L c p (q - 1) := by
    rcases p with _ | p
    · simp
    · rfl
  have n1 : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have n2 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have n3 : (p : ℂ) + q + 2 ≠ 0 := by exact_mod_cast (by omega : p + q + 2 ≠ 0)
  rw [gs, g0]
  set A := ∫ g, c g * (en g 1 1 * Fn p q g) ∂sunHaar 3
  set B := ∫ g, c g * (en g 2 2 * Fn p q g) ∂sunHaar 3
  set K := ∫ g, c g * (conj (en g 1 1) * Fn (p - 1) q g) ∂sunHaar 3
  have hA : A = (L c (p + 1) q + p * L c (p - 1) (q + 1)) / (p + 1) := by rw [eq_div_iff n1, mul_comm]; exact g1
  have hK : p * K = (p * L c (p - 1) (q + 1) + q * (p * L c p (q - 1))) / (q + 1) := by
    rw [eq_div_iff n2, ← hpp]; linear_combination (p : ℂ) * g3
  have hB : B = (A + L c (p + 1) q + q * L c p (q - 1) + p * K) / (p + q + 2) := by rw [eq_div_iff n3, mul_comm]; exact g2
  rw [hB, hK, hA]
  unfold w1 w2 w3
  push_cast
  field_simp
  ring

/-- **An antiquark joined to the colour `(p, q)`.** -/
theorem trace_conj_step {c : Su → ℂ} (hc : Cl c) (p q : ℕ) :
    L (fun g => conj (tr3 g) * c g) p q = w1 q p * L c p (q + 1) + w2 q p * L c (p + 1) (q - 1) + w3 q p * L c (p - 1) q := by
  have tcl : Cl tr3 := ⟨((continuous_en 0 0).add (continuous_en 1 1)).add (continuous_en 2 2), fun h g => by
    have e : ∀ g : Su, tr3 g = Matrix.trace (g : Matrix (Fin 3) (Fin 3) ℂ) := fun g => by rw [Matrix.trace_fin_three]; rfl
    rw [e, e]; exact trace_conj_SUN h g⟩
  have h1 : Cl fun g => conj (tr3 g) * c g := ⟨(Complex.continuous_conj.comp tcl.cont).mul hc.cont, fun h g => by rw [tcl.cls, hc.cls]⟩
  have h2 := L_conj h1 p q
  have h3 := trace_step hc.conj q p
  have e : (fun g => conj (conj (tr3 g) * c g)) = fun g => tr3 g * conj (c g) := funext fun g => by rw [map_mul, Complex.conj_conj]
  rw [e, h3, ← L_conj hc, ← L_conj hc, ← L_conj hc] at h2
  have h4 := congrArg conj h2
  simpa only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal] using h4

end RH.QuarkFirst
