import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisFourierExpansion

/-!
# The continuation of `ξ(4u) E(z, u)` to `Re u > 0`, `u ≠ ¼, ½`

`eisFourier : EisFourier`, piece 5 of Shimura's integral: if the coefficients `ζ(4u) Z(n, u)` continue to `Re u > 0`,
`u ≠ ½`, polynomially bounded in `n` on compacts (`EisArith`), then `ξ(4u) E(z, u)` continues to `Omega`, continuous in
`z`, with `|·| ≤ C (y^A + y^{−A})` uniformly on compacts of `Omega` (`EisContinuation`). The continuation is
`ξ(4u) y^u + Γ_ℝ(4u) y^{½−u} ∑_n Zc(n, u) v♯(ny, u) e(nx)` (`esF`), with `v♯ = vS` the Whittaker integral continued by
integration by parts. The sum is bounded by `C₀ + D y^{−(k+1)} ∑ n^{−2}` (`term_bound`), `k` chosen after the exponent of the
coefficient bound; nothing is used at the other cusps, and no functional equation.

**Used by name.** `fourierExpansion` (`EisFourierExpansion.lean`), `vS`, `vS_eq`, `vS_bound`, `vS_differentiableOn`,
`vS_zero_differentiableOn`, `vS_continuousOn` (`EisFourierWhit.lean`); Mathlib's `differentiableOn_tsum_of_summable_norm`,
`continuousOn_tsum`, `riemannZeta_def_of_ne_zero`, `differentiableAt_completedZeta`. **New**: the assembly.
`EisArith` is a hypothesis of `EisFourier` by its definition; it is not proved here. The assembly uses of the coefficients
only what `EisArith` says of them.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura.EisF

open Complex MeasureTheory Filter Topology Set RH.BilliardBound

noncomputable section

theorem isOpen_Omega : IsOpen Omega :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne.inter isOpen_ne)

theorem rpow_le_two {y : ℝ} (hy : 0 < y) {e A : ℝ} (h : |e| ≤ A) : y ^ e ≤ y ^ A + y ^ (-A) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have p1 : 0 < y ^ A := Real.rpow_pos_of_pos hy _
  have p2 : 0 < y ^ (-A) := Real.rpow_pos_of_pos hy _
  rcases le_total 1 y with h' | h'
  · linarith [Real.rpow_le_rpow_of_exponent_le h' h2]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hy h' h1]

theorem differentiableAt_gammaR {u : ℂ} (hu : 0 < u.re) : DifferentiableAt ℂ (fun u => Gammaℝ (4 * u)) u := by
  have h4 : 0 < (4 * u).re := by simp; linarith
  have h1 : DifferentiableAt ℂ Gammaℝ (4 * u) := by
    have := (differentiable_Gammaℝ_inv (4 * u)).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h4))
    simpa [Pi.inv_def] using this
  exact DifferentiableAt.comp u h1 (by fun_prop)

theorem differentiableAt_xi {u : ℂ} (hu : u ∈ Omega) :
    DifferentiableAt ℂ (fun u => completedRiemannZeta (4 * u)) u := by
  have h0 : 4 * u ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hu.1.ne' this
  have h1 : 4 * u ≠ 1 := fun h => hu.2.1 (by linear_combination (1 / 4 : ℂ) * h)
  exact DifferentiableAt.comp u (differentiableAt_completedZeta h0 h1) (by fun_prop)

/-- The `n`-th term of the continued expansion. -/
def tF (Zc : ℤ → ℂ → ℂ) (z u : ℂ) (n : ℤ) : ℂ :=
  Zc n u * vS (n * z.im) u * cexp (2 * Real.pi * I * (((n : ℝ) * z.re : ℝ) : ℂ))

/-- The continuation of `ξ(4u) E(z, u)`. -/
def esF (Zc : ℤ → ℂ → ℂ) (z u : ℂ) : ℂ :=
  completedRiemannZeta (4 * u) * ((z.im : ℝ) : ℂ) ^ u +
    Gammaℝ (4 * u) * ((z.im : ℝ) : ℂ) ^ (1 / 2 - u) * ∑' n : ℤ, tF Zc z u n

/-- The majorant of the terms. -/
def gF (C₀ E : ℝ) (n : ℤ) : ℝ := (if n = 0 then C₀ else 0) + E * (|(n : ℝ)| ^ 2)⁻¹

theorem hasSum_gF (C₀ E : ℝ) : HasSum (gF C₀ E) (C₀ + E * ∑' n : ℤ, (|(n : ℝ)| ^ 2)⁻¹) :=
  (hasSum_ite_eq (0 : ℤ) C₀).add (summable_int_inv_sq.hasSum.mul_left E)

theorem term_bound {Zc : ℤ → ℂ → ℂ}
    (hb : ∀ K ⊆ {u : ℂ | 0 < u.re ∧ u ≠ 1 / 2}, IsCompact K →
      ∃ C B : ℝ, ∀ (n : ℤ), ∀ u ∈ K, ‖Zc n u‖ ≤ C * (1 + |(n : ℝ)|) ^ B)
    {K : Set ℂ} (hK : K ⊆ Omega) (hKc : IsCompact K) :
    ∃ (C₀ D : ℝ) (k : ℕ), 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ u ∈ K, ∀ z : ℂ, 0 < z.im → ∀ n : ℤ,
      ‖tF Zc z u n‖ ≤ gF C₀ (D * (z.im ^ k)⁻¹) n := by
  obtain ⟨C, B, hCB⟩ := hb K (fun u hu => ⟨(hK hu).1, (hK hu).2.2⟩) hKc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (f := fun u : ℂ => u) continuousOn_id
  obtain ⟨V, hV⟩ := hKc.exists_bound_of_continuousOn (f := vS 0)
    (vS_zero_differentiableOn.continuousOn.mono fun u hu => ⟨(hK hu).1, (hK hu).2.1⟩)
  obtain ⟨m, hm⟩ := exists_nat_ge B
  obtain ⟨W, hW0, hW⟩ := vS_bound (m + 1) M
  refine ⟨|C| * |V|, |C| * 2 ^ m * W, m + 2, by positivity, by positivity, fun u hu z hz n => ?_⟩
  unfold tF gF
  rw [norm_mul, norm_e, mul_one, norm_mul]
  have hZ := hCB n u hu
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, mul_one, zero_mul, if_true] at hZ ⊢
    refine (mul_le_mul (hZ.trans (le_abs_self C)) ((hV u hu).trans (le_abs_self V)) (norm_nonneg _)
      (abs_nonneg _)).trans (le_of_eq ?_)
    simp
  · have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hnp : 0 < |(n : ℝ)| := by linarith
    have hZ' : ‖Zc n u‖ ≤ |C| * (2 * |(n : ℝ)|) ^ m := by
      refine hZ.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg _))
      calc (1 + |(n : ℝ)|) ^ B ≤ (1 + |(n : ℝ)|) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hm
        _ = (1 + |(n : ℝ)|) ^ m := Real.rpow_natCast _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) m
    have hv := hW (n * z.im) u (mul_ne_zero hn0 hz.ne') (hK hu).1 (hM u hu)
    refine (mul_le_mul hZ' hv (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [if_neg hn, zero_add, abs_mul, abs_of_pos hz]
    field_simp
    ring

theorem summable_tF {Zc : ℤ → ℂ → ℂ} {z u : ℂ} {C₀ E : ℝ} (h : ∀ n, ‖tF Zc z u n‖ ≤ gF C₀ E n) :
    Summable (tF Zc z u) :=
  Summable.of_norm_bounded (hasSum_gF C₀ E).summable h

/-- **Piece 5 of Shimura's integral.** `EisArith → EisContinuation`: the continued coefficients give the continuation of
`ξ(4u) E(z, u)` to `Re u > 0`, `u ≠ ¼, ½`, of moderate growth. -/
theorem eisFourier_aux : EisArith → EisContinuation := by
  rintro ⟨Zc, hZd, hZe, hZb⟩
  refine ⟨esF Zc, fun z hz u₀ hu₀ => ?_, fun u hu z₀ hz₀ => ?_, fun K hK hKc => ?_, fun z hz u hu => ?_⟩
  · -- holomorphy in `u`
    have hyC : ((z.im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
    obtain ⟨K, hKc, hKi, hK⟩ := exists_compact_subset isOpen_Omega hu₀
    obtain ⟨C₀, D, k, _, _, hb⟩ := term_bound hZb hK hKc
    have hsum : DifferentiableOn ℂ (fun u => ∑' n : ℤ, tF Zc z u n) (interior K) := by
      refine differentiableOn_tsum_of_summable_norm (hasSum_gF C₀ (D * (z.im ^ k)⁻¹)).summable (fun n => ?_)
        isOpen_interior fun n u hu => hb u (interior_subset hu) z hz n
      have hsub : interior K ⊆ Omega := interior_subset.trans hK
      refine DifferentiableOn.mul_const (DifferentiableOn.mul
        ((hZd n).mono fun u hu => ⟨(hsub hu).1, (hsub hu).2.2⟩) ?_) _
      by_cases hn : n = 0
      · subst hn
        simp only [Int.cast_zero, zero_mul]
        exact vS_zero_differentiableOn.mono fun u hu => ⟨(hsub hu).1, (hsub hu).2.1⟩
      · exact (vS_differentiableOn (mul_ne_zero (Int.cast_ne_zero.2 hn) hz.ne')).mono fun u hu => (hsub hu).1
    have hs' := hsum.differentiableAt (isOpen_interior.mem_nhds hKi)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((differentiableAt_xi hu₀).mul (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hyC))).add
      (((differentiableAt_gammaR hu₀.1).mul (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hyC))).mul hs')
  · -- continuity in `z`
    have hz₀' : 0 < z₀.im := hz₀
    obtain ⟨C₀, D, k, _, hD, hb⟩ := term_bound hZb (singleton_subset_iff.2 hu) isCompact_singleton
    have hVo : IsOpen {z : ℂ | z₀.im / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hzV : z₀ ∈ {z : ℂ | z₀.im / 2 < z.im} := by simp only [mem_setOf_eq]; linarith
    have hsum : ContinuousOn (fun z => ∑' n : ℤ, tF Zc z u n) {z : ℂ | z₀.im / 2 < z.im} := by
      refine continuousOn_tsum (u := gF C₀ (D * ((z₀.im / 2) ^ k)⁻¹)) (fun n => ?_) (hasSum_gF _ _).summable
        fun n z hz => ?_
      · refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) (by fun_prop)
        by_cases hn : n = 0
        · subst hn
          simp only [Int.cast_zero, zero_mul]
          exact continuousOn_const
        · refine (vS_continuousOn u hu.1).comp (by fun_prop) fun z (hz : z₀.im / 2 < z.im) => ?_
          exact mul_ne_zero (Int.cast_ne_zero.2 hn) (by linarith : 0 < z.im).ne'
      · have hz' : z₀.im / 2 < z.im := hz
        refine (hb u rfl z (by linarith) n).trans ?_
        unfold gF
        gcongr
    have hs' := hsum.continuousAt (hVo.mem_nhds hzV)
    have hp : ∀ w : ℂ, ContinuousAt (fun z : ℂ => ((z.im : ℝ) : ℂ) ^ w) z₀ := fun w =>
      ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by simpa using hz₀'))
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.mul (hp u)).add ((continuousAt_const.mul (hp (1 / 2 - u))).mul hs')
  · -- moderate growth
    obtain ⟨C₀, D, k, hC₀, hD, hb⟩ := term_bound hZb hK hKc
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (f := fun u : ℂ => u) continuousOn_id
    obtain ⟨X, hX⟩ := hKc.exists_bound_of_continuousOn (f := fun u : ℂ => completedRiemannZeta (4 * u))
      fun u hu => (differentiableAt_xi (hK hu)).continuousAt.continuousWithinAt
    obtain ⟨G, hG⟩ := hKc.exists_bound_of_continuousOn (f := fun u : ℂ => Gammaℝ (4 * u))
      fun u hu => (differentiableAt_gammaR (hK hu).1).continuousAt.continuousWithinAt
    set S : ℝ := ∑' n : ℤ, (|(n : ℝ)| ^ 2)⁻¹ with hS
    have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
    refine ⟨|X| + |G| * (C₀ + D * S), M + 1 / 2 + k, fun z hz u hu => ?_⟩
    set y := z.im with hy
    set P := y ^ (M + 1 / 2 + k) + y ^ (-(M + 1 / 2 + k)) with hP
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hre : |u.re| ≤ M := (Complex.abs_re_le_norm u).trans (hM u hu)
    obtain ⟨r1, r2⟩ := abs_le.1 hre
    have hT : ‖∑' n : ℤ, tF Zc z u n‖ ≤ C₀ + D * (y ^ k)⁻¹ * S :=
      tsum_of_norm_bounded (hasSum_gF _ _) (hb u hu z hz)
    have q1 : ‖((y : ℝ) : ℂ) ^ u‖ ≤ P := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz]
      exact rpow_le_two hz (by linarith)
    have q2 : ‖((y : ℝ) : ℂ) ^ (1 / 2 - u)‖ = y ^ (1 / 2 - u.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz]
      congr 1
      simp
    have q3 : y ^ (1 / 2 - u.re) ≤ P := rpow_le_two hz (abs_le.2 ⟨by linarith, by linarith⟩)
    have q4 : y ^ (1 / 2 - u.re) * (y ^ k)⁻¹ ≤ P := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hz.le, ← Real.rpow_add hz]
      exact rpow_le_two hz (abs_le.2 ⟨by linarith, by linarith⟩)
    have hP0 : 0 ≤ P := by positivity
    unfold esF
    calc _ ≤ ‖completedRiemannZeta (4 * u)‖ * ‖((y : ℝ) : ℂ) ^ u‖ +
          ‖Gammaℝ (4 * u)‖ * ‖((y : ℝ) : ℂ) ^ (1 / 2 - u)‖ * ‖∑' n : ℤ, tF Zc z u n‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, norm_mul]
      _ ≤ |X| * P + |G| * y ^ (1 / 2 - u.re) * (C₀ + D * (y ^ k)⁻¹ * S) := by
          rw [q2]
          have a1 := (hX u hu).trans (le_abs_self X)
          have a2 := (hG u hu).trans (le_abs_self G)
          gcongr
      _ = |X| * P + |G| * (C₀ * y ^ (1 / 2 - u.re) + D * S * (y ^ (1 / 2 - u.re) * (y ^ k)⁻¹)) := by ring
      _ ≤ |X| * P + |G| * (C₀ * P + D * S * P) := by gcongr
      _ = _ := by ring
  · -- agreement with `ξ(4u) E(z, u)` for `Re u > 1`
    have h4 : 4 * u ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hG : Gammaℝ (4 * u) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [fourierExpansion z hz u hu, mul_add]
    unfold esF
    congr 1
    have hxi : completedRiemannZeta (4 * u) = Gammaℝ (4 * u) * riemannZeta (4 * u) := by
      rw [riemannZeta_def_of_ne_zero h4, mul_div_cancel₀ _ hG]
    have ht : ∀ n : ℤ, tF Zc z u n = riemannZeta (4 * u) * (eisZ n u * whitInt (n * z.im) u *
        cexp (2 * Real.pi * I * (((n : ℝ) * z.re : ℝ) : ℂ))) := fun n => by
      unfold tF
      rw [hZe n u hu, vS_eq _ _ hu]
      ring
    rw [tsum_congr ht, tsum_mul_left, hxi]
    ring

end

end RH.GravityLaw.SymSqEntireProof.Shimura.EisF

namespace RH.GravityLaw.SymSqEntireProof.Shimura

/-- **Piece 5 of Shimura's integral**, the interface's `EisFourier`. -/
theorem eisFourier : EisFourier := EisF.eisFourier_aux

/-- The interface's `FourierExpansion`. -/
theorem eisFourierExpansion : FourierExpansion := EisF.fourierExpansion

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.eisFourier
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.eisFourierExpansion
