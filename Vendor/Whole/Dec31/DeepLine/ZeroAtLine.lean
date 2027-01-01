import Vendor.Whole.Dec31.DeepLine.DeepEquiv

/-!
# DeepLine.ZeroAtLine: the Euler log at a zero of the critical line

At a zero `ρ₀ = ½ + it` of `L(s, χ)` (primitive `χ ≠ 1`, multiplicity `m ≥ 1`) the zero's term of `J` has no oscillation:
`u^{ρ₀} · u^{−s−1} = u^{−1}`, so `zInt ρ₀ X Y = m (log log Y − log log X) + (m/ρ₀)(1/log X − 1/log Y)` (`zInt_at_zero`). The
other zeros keep `γ ≠ t` (GRH), and their part is bounded exactly as in `RH.DeepLine.IntegralConv.Jint_tendsto`: the versions
here (`zsumR_recip_dist_le'`, `norm_zInt_le'`, `norm_sum_zInt_erase_le`, `windows_glue'`) take the zero `ρ₀` out of the sum
instead of assuming `L(½ + it, χ) ≠ 0`. So `Re J(x) ≤ C − m log log x → −∞` (`re_Jint_tendsto_atBot`), and with Conrad's
condition the boundary term tends to `0`: `Re eulerLog χ t x → −∞` (`re_eulerLog_tendsto_atBot`), the Euler product tends to `0`.
-/

set_option autoImplicit false

namespace RH.DeepLine.ZeroAtLine

open Filter Topology RH.DeepLine.ZeroDist RH.DeepLine.IntegralConv RH.DeepLine.EulerLog GlobalTheory.Mem.An
  Formalism.BasicNotions Formalism.MainNotions

/-- **The zeros seen from the height `t`**, with no hypothesis on `L(½ + it, χ)`: the zero at `γ = t`, if there is one, has
weight `1/(|ρ| · 0) = 0`. (`RH.DeepLine.ZeroDist.zsumR_recip_dist_le`, whose proof does not use its `L ≠ 0`.) -/
theorem zsumR_recip_dist_le' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.DeepLine.GRHChi χ) (t : ℝ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ T : ℝ, 0 ≤ T → zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) ≤ Z := by
  classical
  obtain ⟨C, hC, hCb⟩ := RH.DeepLine.ZeroSq.zsumR_recip_sq_le
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hw0 : ∀ ρ : ℂ, 0 ≤ 1 / (‖ρ‖ * |ρ.im - t|) := fun ρ => by positivity
  have hR : 0 ≤ zsumR χ t 1 (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) := by
    rw [RH.DeepLine.zsumR_eq]
    exact Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (hw0 ρ)
  have hK : 0 ≤ 3 + |t| := by positivity
  refine ⟨(3 + |t|) * (C * (Real.log (3 * q) + 1)) + zsumR χ t 1 (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)), ?_,
    fun T hT => ?_⟩
  · have : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
    exact add_nonneg (mul_nonneg hK (mul_nonneg hC.le (by linarith))) hR
  · have hsq := hCb q χ hχ hG T hT
    rw [RH.DeepLine.zsumR_eq χ 0 T] at hsq
    rw [RH.DeepLine.zsumR_eq χ 0 T]
    set F := (RH.DeepLine.zfin χ 0 T).toFinset with hF
    have hpt : ∀ ρ ∈ F, (zmult χ ρ : ℝ) * (1 / (‖ρ‖ * |ρ.im - t|)) ≤
        (3 + |t|) * ((zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖))) +
          (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 / (‖ρ‖ * |ρ.im - t|) else 0) := by
      intro ρ hρ
      obtain ⟨h0, h1, -, hL⟩ := (RH.DeepLine.zfin χ 0 T).mem_toFinset.mp hρ
      have hm : (0 : ℝ) ≤ zmult χ ρ := Nat.cast_nonneg _
      by_cases hd : |ρ.im - t| ≤ 1
      · rw [if_pos ⟨h0, h1, hd, hL⟩]
        have : 0 ≤ (3 + |t|) * ((zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖))) := by positivity
        linarith
      · have hfar := recip_dist_le_far t ρ h0 h1 (not_le.mp hd).le
        have hite : 0 ≤ (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 / (‖ρ‖ * |ρ.im - t|) else 0) := by
          apply mul_nonneg hm
          split_ifs
          · exact hw0 ρ
          · exact le_rfl
        have := mul_le_mul_of_nonneg_left hfar hm
        nlinarith
    calc ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (1 / (‖ρ‖ * |ρ.im - t|))
        ≤ ∑ ρ ∈ F, ((3 + |t|) * ((zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖))) +
          (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 / (‖ρ‖ * |ρ.im - t|) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (3 + |t|) * ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖)) +
          ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 / (‖ρ‖ * |ρ.im - t|) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsq hK) (sum_ite_le_zsumR χ t 1 F _ hw0)


theorem norm_zInt_le' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.DeepLine.GRHChi χ) (t : ℝ)
    {T X A B : ℝ} (ρ : ℂ) (hne : ρ ≠ sPt t) (hρ : ρ ∈ zerosIn χ 0 T)
    (hX : 3 ≤ X) (hXA : X ≤ A) (hAB : A ≤ B) :
    ‖zInt χ t ρ A B‖ ≤ (zmult χ ρ : ℝ) * ((4 * ‖sPt t‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im - t|))) := by
  obtain ⟨h0, h1, _, hL⟩ := hρ
  have hre := hG ρ h0 h1 hL
  have hα : ρ.im - t ≠ 0 := by
    intro h
    apply hne
    apply Complex.ext
    · simp [sPt, hre]
    · simp [sPt]; linarith
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hA3 : 3 ≤ A := hX.trans hXA
  have hexp : ρ + (-(sPt t) - 1) = ((ρ.im - t : ℝ) : ℂ) * Complex.I - 1 := by
    apply Complex.ext
    · simp [sPt, hre]; norm_num
    · simp [sPt]; ring
  have hint : zInt χ t ρ A B = ((zmult χ ρ : ℂ) / ρ) * ∫ u in A..B,
      (u : ℂ) ^ (((ρ.im - t : ℝ) : ℂ) * Complex.I - 1) * (sPt t / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2) := by
    unfold zInt
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hAB] at hu
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    have hc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
    simp only [kw]
    rw [← hexp, Complex.cpow_add _ _ hc]
    ring
  have hD := dirichlet_integral_bound (ρ.im - t) hα (sPt t) hA3 hAB
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlXA : Real.log X ≤ Real.log A := Real.log_le_log (by linarith) hXA
  have hαpos : 0 < |ρ.im - t| := abs_pos.2 hα
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  have e : (zmult χ ρ : ℝ) * ((4 * ‖sPt t‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im - t|))) =
      (zmult χ ρ : ℝ) / ‖ρ‖ * ((4 * ‖sPt t‖ + 4) / (|ρ.im - t| * Real.log X)) := by
    field_simp
  rw [hint, norm_mul, norm_div, Complex.norm_natCast, e]
  refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
  gcongr


theorem windows_glue' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t K X : ℝ) (hX : 3 ≤ X)
    (hW : ∀ A B : ℝ, X ≤ A → A ≤ B → B ≤ 2 * A →
      ∃ e : ℂ, ‖e‖ ≤ 4 * K * (A ^ (-(1 / 8) : ℝ) - B ^ (-(1 / 8) : ℝ)) ∧
        ∫ u in A..B, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u =
          e - ∑ ρ ∈ (RH.DeepLine.zfin χ 0 A).toFinset, zInt χ t ρ A B) :
    ∀ m : ℕ, ∀ Y : ℝ, X ≤ Y → Y ≤ X * 2 ^ m → ∃ e : ℂ, ∃ T : ℝ, ∃ A : ℂ → ℝ,
      ‖e‖ ≤ 4 * K * (X ^ (-(1 / 8) : ℝ) - Y ^ (-(1 / 8) : ℝ)) ∧ X ≤ T ∧ T ≤ Y ∧ (∀ ρ, X ≤ A ρ ∧ A ρ ≤ Y) ∧
      (∀ ρ ∈ (RH.DeepLine.zfin χ 0 X).toFinset, A ρ = X) ∧
      ∫ u in X..Y, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u =
        e - ∑ ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset, zInt χ t ρ (A ρ) Y := by
  classical
  intro m
  induction m with
  | zero =>
    intro Y hXY hY
    have hYX : Y = X := le_antisymm (by simpa using hY) hXY
    subst hYX
    refine ⟨0, Y, fun _ => Y, by simp, le_rfl, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl, ?_⟩
    simp [zInt]
  | succ m ih =>
    intro Y hXY hY
    by_cases hYm : Y ≤ X * 2 ^ m
    · exact ih Y hXY hYm
    rw [not_le] at hYm
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hXY' : X ≤ X * 2 ^ m := le_mul_of_one_le_right (by linarith) h2m
    have hY2 : Y ≤ 2 * (X * 2 ^ m) := by rw [pow_succ] at hY; linarith
    obtain ⟨e, T, A, he, hT0, hTY, hA, hAX, hG⟩ := ih (X * 2 ^ m) hXY' le_rfl
    obtain ⟨e', he', hG'⟩ := hW (X * 2 ^ m) Y hXY' hYm.le hY2
    refine ⟨e + e', X * 2 ^ m, fun ρ => if ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset then A ρ
      else X * 2 ^ m, (norm_add_le _ _).trans (by linarith), hXY', hYm.le, ?_, ?_, ?_⟩
    · intro ρ
      dsimp only
      split_ifs
      · exact ⟨(hA ρ).1, (hA ρ).2.trans hYm.le⟩
      · exact ⟨hXY', hYm.le⟩
    · intro ρ hρ
      have hsubX : (RH.DeepLine.zfin χ 0 X).toFinset ⊆ (RH.DeepLine.zfin χ 0 T).toFinset :=
        Set.Finite.toFinset_subset_toFinset.2 fun ρ ⟨h0, h1, hT, hL⟩ => ⟨h0, h1, hT.trans hT0, hL⟩
      dsimp only
      rw [if_pos (hsubX hρ)]
      exact hAX ρ hρ
    · have hsub : (RH.DeepLine.zfin χ 0 T).toFinset ⊆
          (RH.DeepLine.zfin χ 0 (X * 2 ^ m)).toFinset :=
        Set.Finite.toFinset_subset_toFinset.2 fun ρ ⟨h0, h1, hT, hL⟩ => ⟨h0, h1, hT.trans hTY, hL⟩
      have h1 : (1 : ℝ) < X := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (psi0kw_intervalIntegrable χ t h1 (by linarith : (1 : ℝ) < X * 2 ^ m))
        (psi0kw_intervalIntegrable χ t (by linarith : (1 : ℝ) < X * 2 ^ m) (by linarith : (1 : ℝ) < Y)), hG, hG']
      have hpt : ∀ ρ ∈ (RH.DeepLine.zfin χ 0 (X * 2 ^ m)).toFinset,
          zInt χ t ρ (if ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset then A ρ else X * 2 ^ m) Y =
            (if ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset then zInt χ t ρ (A ρ) (X * 2 ^ m)
              else 0) + zInt χ t ρ (X * 2 ^ m) Y := by
        intro ρ _
        split_ifs
        · exact (zInt_add χ t ρ (by linarith [(hA ρ).1]) (by linarith) (by linarith)).symm
        · ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
      ring

/-- The zeros' part with the zero `ρ₀ = ½ + it` taken out. -/
theorem norm_sum_zInt_erase_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.DeepLine.GRHChi χ) (t : ℝ)
    {Z : ℝ} (hZ : ∀ T : ℝ, 0 ≤ T → zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) ≤ Z) {T X Y : ℝ} (hT : 0 ≤ T)
    (hX : 3 ≤ X) (A : ℂ → ℝ) (hA : ∀ ρ, X ≤ A ρ ∧ A ρ ≤ Y) :
    ‖∑ ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset.erase (sPt t), zInt χ t ρ (A ρ) Y‖ ≤
      (4 * ‖sPt t‖ + 4) / Real.log X * Z := by
  have hc : 0 ≤ (4 * ‖sPt t‖ + 4) / Real.log X := div_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hw : ∀ ρ : ℂ, 0 ≤ (zmult χ ρ : ℝ) * ((4 * ‖sPt t‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im - t|))) :=
    fun ρ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc (by positivity))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset.erase (sPt t), ‖zInt χ t ρ (A ρ) Y‖
      ≤ ∑ ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset.erase (sPt t),
          (zmult χ ρ : ℝ) * ((4 * ‖sPt t‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im - t|))) :=
        Finset.sum_le_sum fun ρ hρ => norm_zInt_le' χ hG t ρ (Finset.ne_of_mem_erase hρ)
          ((RH.DeepLine.zfin χ 0 T).mem_toFinset.1 (Finset.mem_of_mem_erase hρ)) hX (hA ρ).1 (hA ρ).2
    _ ≤ ∑ ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset,
          (zmult χ ρ : ℝ) * ((4 * ‖sPt t‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im - t|))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun ρ _ _ => hw ρ
    _ = (4 * ‖sPt t‖ + 4) / Real.log X * zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) := by
        rw [RH.DeepLine.zsumR_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hZ T hT) hc

/-- **The zero's own term**: at `ρ₀ = ½ + it`, `u^{ρ₀} k(u) = (1/u)(s/log u + 1/log² u)` with `s = ρ₀`, so
`zInt ρ₀ A B = m (log log B − log log A) + (m/ρ₀)(1/log A − 1/log B)`. -/
theorem zInt_at_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    zInt χ t (sPt t) A B = (zmult χ (sPt t) : ℂ) * ((Real.log (Real.log B) - Real.log (Real.log A) : ℝ) : ℂ) +
      (zmult χ (sPt t) : ℂ) / sPt t * (((Real.log A)⁻¹ - (Real.log B)⁻¹ : ℝ) : ℂ) := by
  set m : ℂ := (zmult χ (sPt t) : ℂ)
  have hs0 : sPt t ≠ 0 := by intro h; have := congrArg Complex.re h; simp [sPt] at this
  have hsub : ∀ x ∈ Set.uIcc A B, 1 < x := fun x hx => by rw [Set.uIcc_of_le hAB] at hx; linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc A B, HasDerivAt
      (fun y : ℝ => m * ((Real.log (Real.log y) : ℝ) : ℂ) - m / sPt t * (((Real.log y)⁻¹ : ℝ) : ℂ))
      (m * ((x : ℂ) ^ (sPt t) / sPt t) * kw t x) x := by
    intro x hx
    have hx1 := hsub x hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos hx1
    have h1 := ((Real.hasDerivAt_log hx0.ne').log hl.ne').ofReal_comp
    have h2 := ((Real.hasDerivAt_log hx0.ne').inv hl.ne').ofReal_comp
    refine ((h1.const_mul m).sub (h2.const_mul (m / sPt t))).congr_deriv ?_
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    have hlc : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    have hc : (x : ℂ) ^ (sPt t) * (x : ℂ) ^ (-(sPt t) - 1) = (x : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hxc, show sPt t + (-(sPt t) - 1) = -1 by ring, Complex.cpow_neg_one]
    unfold kw
    have e : m * ((x : ℂ) ^ (sPt t) / sPt t) *
        ((x : ℂ) ^ (-(sPt t) - 1) * (sPt t / (Real.log x : ℂ) + 1 / (Real.log x : ℂ) ^ 2)) =
        m / sPt t * ((x : ℂ) ^ (sPt t) * (x : ℂ) ^ (-(sPt t) - 1)) *
          (sPt t / (Real.log x : ℂ) + 1 / (Real.log x : ℂ) ^ 2) := by ring
    rw [e, hc]
    push_cast
    field_simp
    ring
  unfold zInt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (zterm_intervalIntegrable χ t (sPt t) hA (by linarith))]
  push_cast
  ring

/-- **At a zero of the line, `Re J(x) → −∞`**: for a primitive `χ ≠ 1` with `L(½ + it, χ) = 0`,
`Re J(x) ≤ C − m log log x`. -/
theorem re_Jint_tendsto_atBot {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) = 0) :
    Tendsto (fun x : ℝ => (Jint χ t x).re) atTop atBot := by
  have hG := RH.DeepLine.grhChi χ hχ
  obtain ⟨K, hK0, hKW⟩ := window_step RH.DeepLine.explicitFormulaQuarter χ hχ t
  obtain ⟨Z, -, hZ⟩ := zsumR_recip_dist_le' χ hχ hG t
  set X : ℝ := max (max (q : ℝ) 3) |t| with hXdef
  have hXq : max (q : ℝ) 3 ≤ X := le_max_left _ _
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hXq
  have hρ₀ : sPt t ∈ (RH.DeepLine.zfin χ 0 X).toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨by simp [sPt], by simp [sPt]; norm_num, by simp [sPt]; exact le_max_right _ _, hz⟩
  set m : ℝ := (zmult χ (sPt t) : ℝ) with hmdef
  have hm : 1 ≤ m := by
    have := RH.PrimesInAP.one_le_order_of (RH.PrimesInAP.entireOne_L χ hχ1) hz
    rw [hmdef]; exact_mod_cast this
  set M : ℝ := 4 * K * X ^ (-(1 / 8) : ℝ) + (4 * ‖sPt t‖ + 4) / Real.log X * Z +
    ‖(zmult χ (sPt t) : ℂ) / sPt t‖ with hMdef
  have key : ∀ Y : ℝ, X ≤ Y → (∫ u in X..Y, GlobalTheoryTheory.psi0 χ u * kw t u).re ≤
      M - m * (Real.log (Real.log Y) - Real.log (Real.log X)) := by
    intro Y hXY
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y / X) (by norm_num : (1 : ℝ) < 2)
    have hYm : Y ≤ X * 2 ^ n := by rw [div_lt_iff₀ (by linarith)] at hn; linarith
    obtain ⟨e, T, A, he, hXT, -, hA, hAX, hEq⟩ := windows_glue' χ t K X hX3
      (fun A B hA hAB hB => hKW A B (hXq.trans hA) hAB hB) n Y hXY hYm
    have hsubX : (RH.DeepLine.zfin χ 0 X).toFinset ⊆ (RH.DeepLine.zfin χ 0 T).toFinset :=
      Set.Finite.toFinset_subset_toFinset.2 fun ρ ⟨h0, h1, hT, hL⟩ => ⟨h0, h1, hT.trans hXT, hL⟩
    have hmem := hsubX hρ₀
    have hs := norm_sum_zInt_erase_le χ hG t hZ (by linarith : 0 ≤ T) hX3 A hA
    rw [hEq, ← Finset.add_sum_erase _ _ hmem, hAX _ hρ₀, zInt_at_zero χ t (by linarith) hXY]
    have he' : ‖e‖ ≤ 4 * K * X ^ (-(1 / 8) : ℝ) := by
      have : 0 ≤ Y ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg (by linarith) _
      nlinarith [mul_nonneg hK0 this]
    generalize (∑ ρ ∈ (RH.DeepLine.zfin χ 0 T).toFinset.erase (sPt t), zInt χ t ρ (A ρ) Y) = S at hs ⊢
    have hlX : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hlY : 1 ≤ Real.log Y := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hr : |(Real.log X)⁻¹ - (Real.log Y)⁻¹| ≤ 1 := by
      have h1 : (Real.log X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlX
      have h2 : (Real.log Y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlY
      have h3 : 0 ≤ (Real.log X)⁻¹ := by positivity
      have h4 : 0 ≤ (Real.log Y)⁻¹ := by positivity
      rw [abs_le]; constructor <;> linarith
    generalize (zmult χ (sPt t) : ℂ) / sPt t = w at hMdef ⊢
    generalize (Real.log X)⁻¹ - (Real.log Y)⁻¹ = r at hr ⊢
    have hwr : -‖w‖ ≤ (w * (r : ℂ)).re := by
      have h1 := Complex.abs_re_le_norm (w * (r : ℂ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 : ‖w‖ * |r| ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg _) hr
      have h3 := neg_abs_le (w * (r : ℂ)).re
      linarith
    have hSre : -((4 * ‖sPt t‖ + 4) / Real.log X * Z) ≤ S.re := by
      have h1 := Complex.abs_re_le_norm S
      have h2 := neg_abs_le S.re
      linarith
    have here : e.re ≤ 4 * K * X ^ (-(1 / 8) : ℝ) := (Complex.re_le_norm e).trans he'
    have hre : ((zmult χ (sPt t) : ℂ) * ((Real.log (Real.log Y) - Real.log (Real.log X) : ℝ) : ℂ)).re =
        m * (Real.log (Real.log Y) - Real.log (Real.log X)) := by
      rw [hmdef]; simp
    simp only [Complex.sub_re, Complex.add_re]
    rw [hre]
    linarith
  have hJ : ∀ Y : ℝ, X ≤ Y →
      (Jint χ t Y).re ≤ (Jint χ t X).re + M + m * Real.log (Real.log X) - m * Real.log (Real.log Y) := by
    intro Y hXY
    have e : Jint χ t Y = Jint χ t X + ∫ u in X..Y, GlobalTheoryTheory.psi0 χ u * kw t u := by
      unfold Jint
      rw [intervalIntegral.integral_add_adjacent_intervals
        (psi0kw_intervalIntegrable χ t (by norm_num) (by linarith))
        (psi0kw_intervalIntegrable χ t (by linarith) (by linarith))]
    rw [e, Complex.add_re]
    have := key Y hXY
    linarith
  have hll : Tendsto (fun Y : ℝ => Real.log (Real.log Y)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hB : Tendsto (fun Y : ℝ => (Jint χ t X).re + M + m * Real.log (Real.log X) - m * Real.log (Real.log Y))
      atTop atBot := by
    have h := hll.const_mul_atTop (by linarith : (0 : ℝ) < m)
    refine Tendsto.congr (fun Y => ?_) (tendsto_atBot_add_const_left _
      ((Jint χ t X).re + M + m * Real.log (Real.log X)) (tendsto_neg_atTop_atBot.comp h))
    simp only [Function.comp]
    ring
  exact tendsto_atBot_mono' atTop (by filter_upwards [eventually_ge_atTop X] with Y hY using hJ Y hY) hB

/-- **At a zero of the line, with Conrad's condition, `Re eulerLog χ t x → −∞`.** -/
theorem re_eulerLog_tendsto_atBot {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (hψ : RH.DeepLine.PsiLittleO χ) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) = 0) :
    Tendsto (fun x : ℝ => (eulerLog χ t x).re) atTop atBot := by
  have hB := (RH.DeepLine.DeepEquiv.tendsto_boundary_iff χ t).2 hψ
  have hBre : Tendsto (fun x : ℝ => (GlobalTheoryTheory.psi0 χ x * Gw t x).re) atTop (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp hB
    rw [Complex.zero_re] at this
    exact this
  refine (hBre.add_atBot (re_Jint_tendsto_atBot χ hχ hχ1 t hz)).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [eulerLog_eq χ t x hx, if_neg hχ1]
  simp

end RH.DeepLine.ZeroAtLine
