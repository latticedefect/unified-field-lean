import Vendor.Whole.Dec29.PatchWide.Moment

/-!
# The correlation of two spins in arbitrary fields, with the second order bounded as an operator

Tom, 2026-12-29: "Raise 2/5".

`RH.PatchGap.two_cor` bounds the correlation of two unit vectors with the coupling `b` in fields by `kapp b = b/4 + 0.35356 b² c(b)`, for `b ≤ 2/5` and fields `≤ 2`. The second term was the norm of the remainder `e^y − 1 − y` in the square mean, `√(1/8)`.

* **`second_order`**: `∫∫ |F| |K| ⟪X, Y⟫² ≤ ¼ ‖F‖ ‖K‖`. By one use of the inequality of Cauchy and Schwarz with the lengths `‖X‖`, `‖Y‖` as weights, from `var_len`. With no field this is the norm of the operator.
* **`two_cor`**, **`near_cor`**: so the constant is `kap2 b = b/4 + ¼ b² c(b)`, with the same `c(b)`, for `b ≤ 11/25` and fields `≤ 11/5`. The proofs are those of `RH.PatchGap`, with this in place of the fourth moment.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchWide

open MeasureTheory Filter Topology RH.SpectralWeight RH.PatchGap
open scoped InnerProductSpace

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The bound of the correlation at the coupling `b`. -/
def kap2 (b : ℝ) : ℝ := b / 4 + b ^ 2 * (1 / 2 + 9 / 4 * b / 6 + 5 * (9 / 4 * b) ^ 2 / 96) * (1 / 4)

theorem kap2_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ kap2 b := by unfold kap2; positivity

theorem kap2_mono {b c : ℝ} (hb : 0 ≤ b) (h : b ≤ c) : kap2 b ≤ kap2 c := by unfold kap2; gcongr

/-! ## The common centre -/

omit [CompleteSpace E] in
/-- The mean is Lipschitz in the field. -/
theorem mean_lip {h k : E} (hh : ‖h‖ ≤ 121 / 50) (hk : ‖k‖ ≤ 121 / 50) : ‖mn h - mn k‖ ≤ 2 / 5 * ‖h - k‖ := by
  set s := ‖h‖ ^ 2 / 4 with hs
  set t := ‖k‖ ^ 2 / 4 with ht
  have hs3 : s ∈ Set.Icc (0 : ℝ) 3 := ⟨sq4 h, (s_le hh).trans (by norm_num)⟩
  have ht3 : t ∈ Set.Icc (0 : ℝ) 3 := ⟨sq4 k, (s_le hk).trans (by norm_num)⟩
  have hd : |s - t| ≤ 121 / 100 * ‖h - k‖ := by
    have h1 := abs_norm_sub_norm_le h k
    have e : s - t = (‖h‖ - ‖k‖) * ((‖h‖ + ‖k‖) / 4) := by rw [hs, ht]; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖h‖ + ‖k‖) / 4)]
    calc _ ≤ ‖h - k‖ * (121 / 100) := mul_le_mul h1 (by linarith) (by positivity) (norm_nonneg _)
      _ = _ := by ring
  have hr : |rA s - rA t| ≤ |s - t| / 12 := by
    have m1 : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 3 → b ∈ Set.Icc (0 : ℝ) 3 → a ≤ b → |rA a - rA b| ≤ |a - b| / 12 := fun {a b} ha hb hab => by
      have h1 := rA_antitone ha hb hab
      have h2 := rA_mono' (Set.mem_Ici.2 ha.1) (Set.mem_Ici.2 hb.1) hab
      simp only at h2
      rw [abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
      linarith
    rcases le_total s t with h | h
    · exact m1 hs3 ht3 h
    · rw [abs_sub_comm, abs_sub_comm s t]; exact m1 ht3 hs3 h
  have ra := ratios (sq4 h)
  have e : mn h - mn k = (rA s / 2) • (h - k) + ((rA s - rA t) / 2) • k := by
    rw [mn, mn, ← hs, ← ht, smul_sub]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_two, abs_of_nonneg ra.a0]
  have h1 := mul_le_mul_of_nonneg_right ra.a_le (norm_nonneg (h - k))
  have h2 : |rA s - rA t| / 2 * ‖k‖ ≤ (121 / 100 * ‖h - k‖ / 12) / 2 * (121 / 50) := mul_le_mul (by linarith) hk (norm_nonneg _) (by positivity)
  have := norm_nonneg (h - k)
  linarith

/-- **The common centre**: each mean in the field that the other makes. -/
theorem centre {h k : E} (hh : ‖h‖ ≤ 11 / 5) (hk : ‖k‖ ≤ 11 / 5) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 11 / 25) :
    ∃ p q : E, p = mn (h + b • q) ∧ q = mn (k + b • p) ∧ ‖h + b • q‖ ≤ 121 / 50 ∧ ‖k + b • p‖ ≤ 121 / 50 := by
  have hf : ∀ {h x : E}, ‖h‖ ≤ 11 / 5 → ‖x‖ ≤ 1 / 2 → ‖h + b • x‖ ≤ 121 / 50 := fun {h x} hh hx => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    nlinarith [norm_nonneg x]
  set f : E → E := fun q => mn (k + b • mn (h + b • q)) with hfdef
  set s := Metric.closedBall (0 : E) (1 / 2) with hs
  have hmem : ∀ {x : E}, x ∈ s ↔ ‖x‖ ≤ 1 / 2 := fun {x} => mem_closedBall_zero_iff
  have h1 : ∀ {q : E}, q ∈ s → ‖mn (h + b • q)‖ ≤ 1 / 2 := fun hq => mean_le_half (hf hh (hmem.1 hq))
  have hmaps : Set.MapsTo f s s := fun q hq => hmem.2 (mean_le_half (hf hk (h1 hq)))
  have hlip : ∀ {h x y : E}, ‖h‖ ≤ 11 / 5 → ‖x‖ ≤ 1 / 2 → ‖y‖ ≤ 1 / 2 → ‖mn (h + b • x) - mn (h + b • y)‖ ≤ 1 / 2 * ‖x - y‖ := fun {h x y} hh hx hy => by
    refine (mean_lip (hf hh hx) (hf hh hy)).trans ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    nlinarith [norm_nonneg (x - y)]
  have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict f s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    show ‖f x - f y‖ ≤ _
    refine (hlip hk (h1 x.2) (h1 y.2)).trans ?_
    have := hlip hh (hmem.1 x.2) (hmem.1 y.2)
    have h3 := norm_nonneg ((x : E) - y)
    push_cast
    linarith
  obtain ⟨q, hq, hfix, -⟩ := hcon.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps (x := 0) (hmem.2 (by simp)) (edist_ne_top _ _)
  exact ⟨mn (h + b • q), q, rfl, hfix.symm, hf hh (hmem.1 hq), hf hk (h1 hq)⟩

/-! ## The second order, as an operator -/

variable {μ} {v v' : G → E} (H : IsSpin μ v) (H' : IsSpin μ v')

include H H'

omit [CompleteSpace E] in
/-- **The second order of the coupling.** -/
theorem second_order {h k : E} (hh : ‖h‖ ≤ 121 / 50) (hk : ‖k‖ ≤ 121 / 50) (F K : C(G, ℝ)) :
    ∫ p, |F p.1| * |K p.2| * ⟪v p.1 - mn h, v' p.2 - mn k⟫_ℝ ^ 2 * (Real.exp ⟪h, v p.1⟫_ℝ * Real.exp ⟪k, v' p.2⟫_ℝ) ∂(μ.prod μ) ≤
      1 / 4 * Real.sqrt ((∫ u, F u ^ 2 * Real.exp ⟪h, v u⟫_ℝ ∂μ) * (∫ w, K w ^ 2 * Real.exp ⟪k, v' w⟫_ℝ ∂μ) * (J 1 (‖h‖ ^ 2 / 4) * J 1 (‖k‖ ^ 2 / 4))) := by
  have cv := H.cont
  have cv' := H'.cont
  set α : G → ℝ := fun u => Real.exp ⟪h, v u⟫_ℝ with hα
  set γ : G → ℝ := fun w => Real.exp ⟪k, v' w⟫_ℝ with hγ
  set X : G → E := fun u => v u - mn h with hX
  set Y : G → E := fun w => v' w - mn k with hY
  have cα : Continuous α := by fun_prop
  have cγ : Continuous γ := by fun_prop
  have cX : Continuous X := by fun_prop
  have cY : Continuous Y := by fun_prop
  have pα : ∀ u, 0 < α u := fun _ => Real.exp_pos _
  have pγ : ∀ u, 0 < γ u := fun _ => Real.exp_pos _
  set Z1 := J 1 (‖h‖ ^ 2 / 4) with hZ1
  set Z2 := J 1 (‖k‖ ^ 2 / 4) with hZ2
  have z1 : 0 < Z1 := J_pos 1 (sq4 h)
  have z2 : 0 < Z2 := J_pos 1 (sq4 k)
  set A := ∫ u, F u ^ 2 * α u ∂μ with hA
  set B := ∫ w, K w ^ 2 * γ w ∂μ with hB
  have hA0 : 0 ≤ A := integral_nonneg fun u => mul_nonneg (sq_nonneg _) (pα u).le
  have hB0 : 0 ≤ B := integral_nonneg fun u => mul_nonneg (sq_nonneg _) (pγ u).le
  set I := ∫ p, |F p.1| * |K p.2| * ⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2) ∂(μ.prod μ) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun p => mul_nonneg (by positivity) (mul_pos (pα _) (pγ _)).le
  -- one side, for a weight regular at the centre
  have side : ∀ {v₁ v₂ : G → E} (_ : IsSpin μ v₁) (H₂ : IsSpin μ v₂) {h₁ h₂ : E} (_ : ‖h₂‖ ≤ 121 / 50) (L : C(G, ℝ)) {η : ℝ}, 0 < η →
      ∫ p, L p.1 ^ 2 * ((‖v₂ p.2 - mn h₂‖ ^ 2 + η) / (‖v₁ p.1 - mn h₁‖ ^ 2 + η)) * (⟪v₁ p.1 - mn h₁, v₂ p.2 - mn h₂⟫_ℝ ^ 2 * (Real.exp ⟪h₁, v₁ p.1⟫_ℝ * Real.exp ⟪h₂, v₂ p.2⟫_ℝ)) ∂(μ.prod μ) ≤
        (∫ u, L u ^ 2 * Real.exp ⟪h₁, v₁ u⟫_ℝ ∂μ) * ((1 + η) / 4 * J 1 (‖h₂‖ ^ 2 / 4)) := by
    intro v₁ v₂ H₁ H₂ h₁ h₂ hh₂ L η hη
    have c1 := H₁.cont
    have c2 := H₂.cont
    have hd : ∀ u, 0 < ‖v₁ u - mn h₁‖ ^ 2 + η := fun u => by positivity
    have cc : Continuous fun p : G × G => L p.1 ^ 2 * ((‖v₂ p.2 - mn h₂‖ ^ 2 + η) / (‖v₁ p.1 - mn h₁‖ ^ 2 + η)) * (⟪v₁ p.1 - mn h₁, v₂ p.2 - mn h₂⟫_ℝ ^ 2 * (Real.exp ⟪h₁, v₁ p.1⟫_ℝ * Real.exp ⟪h₂, v₂ p.2⟫_ℝ)) := by
      have h1 : Continuous fun p : G × G => (‖v₂ p.2 - mn h₂‖ ^ 2 + η) / (‖v₁ p.1 - mn h₁‖ ^ 2 + η) := Continuous.div (by fun_prop) (by fun_prop) fun p => (hd p.1).ne'
      exact ((by fun_prop : Continuous fun p : G × G => L p.1 ^ 2).mul h1).mul (by fun_prop)
    rw [fub cc, ← integral_mul_const]
    refine integral_mono (ig (μ.prod μ) cc).integral_prod_left (ig μ (by fun_prop)) fun u => ?_
    set x := v₁ u - mn h₁ with hx
    have e1 : ∀ w, L u ^ 2 * ((‖v₂ w - mn h₂‖ ^ 2 + η) / (‖x‖ ^ 2 + η)) * (⟪x, v₂ w - mn h₂⟫_ℝ ^ 2 * (Real.exp ⟪h₁, v₁ u⟫_ℝ * Real.exp ⟪h₂, v₂ w⟫_ℝ)) =
        L u ^ 2 * Real.exp ⟪h₁, v₁ u⟫_ℝ / (‖x‖ ^ 2 + η) * (⟪x, v₂ w - mn h₂⟫_ℝ ^ 2 * ‖v₂ w - mn h₂‖ ^ 2 * Real.exp ⟪h₂, v₂ w⟫_ℝ + η * (⟪x, v₂ w - mn h₂⟫_ℝ ^ 2 * Real.exp ⟪h₂, v₂ w⟫_ℝ)) := fun w => by
      have := (hd u).ne'
      field_simp
    show ∫ w, L u ^ 2 * ((‖v₂ w - mn h₂‖ ^ 2 + η) / (‖x‖ ^ 2 + η)) * (⟪x, v₂ w - mn h₂⟫_ℝ ^ 2 * (Real.exp ⟪h₁, v₁ u⟫_ℝ * Real.exp ⟪h₂, v₂ w⟫_ℝ)) ∂μ ≤ L u ^ 2 * Real.exp ⟪h₁, v₁ u⟫_ℝ * ((1 + η) / 4 * J 1 (‖h₂‖ ^ 2 / 4))
    simp only [e1]
    rw [integral_const_mul, integral_add (ig μ (by fun_prop)) (ig μ (by fun_prop)), integral_const_mul]
    have b1 := var_len H₂ x hh₂
    have b2 := mul_le_mul_of_nonneg_left (var_le H₂ x hh₂) hη.le
    have hj := J_pos 1 (sq4 h₂)
    have b3 : ‖x‖ ^ 2 / 4 * J 1 (‖h₂‖ ^ 2 / 4) + η * (‖x‖ ^ 2 / 4 * J 1 (‖h₂‖ ^ 2 / 4)) ≤ (‖x‖ ^ 2 + η) * ((1 + η) / 4 * J 1 (‖h₂‖ ^ 2 / 4)) := by
      have : 0 ≤ η * ((1 + η) / 4 * J 1 (‖h₂‖ ^ 2 / 4)) := by positivity
      linarith
    have hc : 0 ≤ L u ^ 2 * Real.exp ⟪h₁, v₁ u⟫_ℝ / (‖x‖ ^ 2 + η) := by positivity
    refine (mul_le_mul_of_nonneg_left ((add_le_add b1 b2).trans b3) hc).trans (le_of_eq ?_)
    have := (hd u).ne'
    field_simp
  -- the two sides together
  have both : ∀ η : ℝ, 0 < η → I ^ 2 ≤ ((1 + η) / 4) ^ 2 * (A * B * (Z1 * Z2)) := fun η hη => by
    have p1 : ∀ u, 0 < ‖X u‖ ^ 2 + η := fun u => by positivity
    have p2 : ∀ w, 0 < ‖Y w‖ ^ 2 + η := fun w => by positivity
    set f : G × G → ℝ := fun p => |F p.1| * Real.sqrt ((‖Y p.2‖ ^ 2 + η) / (‖X p.1‖ ^ 2 + η)) with hf
    set g : G × G → ℝ := fun p => |K p.2| * Real.sqrt ((‖X p.1‖ ^ 2 + η) / (‖Y p.2‖ ^ 2 + η)) with hg
    have cf : Continuous f := (by fun_prop : Continuous fun p : G × G => |F p.1|).mul (Real.continuous_sqrt.comp (Continuous.div (by fun_prop) (by fun_prop) fun p => (p1 p.1).ne'))
    have cg : Continuous g := (by fun_prop : Continuous fun p : G × G => |K p.2|).mul (Real.continuous_sqrt.comp (Continuous.div (by fun_prop) (by fun_prop) fun p => (p2 p.2).ne'))
    have h1 := csq (μ.prod μ) cf cg (ρ := fun p => ⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2)) (by fun_prop) fun p => mul_nonneg (sq_nonneg _) (mul_pos (pα _) (pγ _)).le
    have e1 : ∫ p, f p * g p * (⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2)) ∂(μ.prod μ) = I := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have e2 : Real.sqrt ((‖Y p.2‖ ^ 2 + η) / (‖X p.1‖ ^ 2 + η)) * Real.sqrt ((‖X p.1‖ ^ 2 + η) / (‖Y p.2‖ ^ 2 + η)) = 1 := by
        rw [← Real.sqrt_mul (div_pos (p2 p.2) (p1 p.1)).le, div_mul_div_cancel₀ (p1 p.1).ne', div_self (p2 p.2).ne', Real.sqrt_one]
      show |F p.1| * Real.sqrt _ * (|K p.2| * Real.sqrt _) * _ = _
      calc _ = |F p.1| * |K p.2| * (Real.sqrt ((‖Y p.2‖ ^ 2 + η) / (‖X p.1‖ ^ 2 + η)) * Real.sqrt ((‖X p.1‖ ^ 2 + η) / (‖Y p.2‖ ^ 2 + η))) * (⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2)) := by ring
        _ = _ := by rw [e2]; ring
    have e3 : ∫ p, f p ^ 2 * (⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2)) ∂(μ.prod μ) ≤ A * ((1 + η) / 4 * Z2) := by
      refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))) (side H H' (h₁ := h) hk F hη)
      show (|F p.1| * Real.sqrt _) ^ 2 * _ = _
      rw [mul_pow, sq_abs, Real.sq_sqrt (div_pos (p2 p.2) (p1 p.1)).le]
    have e4 : ∫ p, g p ^ 2 * (⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2)) ∂(μ.prod μ) ≤ B * ((1 + η) / 4 * Z1) := by
      refine le_trans (le_of_eq ?_) (side H' H (h₁ := k) hh K hη)
      rw [← swapI (μ := μ)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      show (|K p.1| * Real.sqrt _) ^ 2 * _ = _
      rw [mul_pow, sq_abs, Real.sq_sqrt (div_pos (p1 _) (p2 _)).le]
      simp only [Prod.fst_swap, Prod.snd_swap, hX, hY, hα, hγ]
      rw [real_inner_comm]; ring
    rw [e1] at h1
    refine h1.trans ((mul_le_mul e3 e4 (integral_nonneg fun p => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_pos (pα _) (pγ _)).le)) (by positivity)).trans (le_of_eq (by ring)))
  have lim : I ^ 2 ≤ (1 / 4) ^ 2 * (A * B * (Z1 * Z2)) := by
    have h1 : Tendsto (fun η : ℝ => ((1 + η) / 4) ^ 2 * (A * B * (Z1 * Z2))) (𝓝[>] 0) (𝓝 (((1 + 0) / 4) ^ 2 * (A * B * (Z1 * Z2)))) :=
      ((by fun_prop : Continuous fun η : ℝ => ((1 + η) / 4) ^ 2 * (A * B * (Z1 * Z2))).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun η hη => both η hη)
    rwa [add_zero] at h2
  have h3 : 0 ≤ A * B * (Z1 * Z2) := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt h3]
  exact lim

/-! ## The core estimate -/

/-- **About the common centre**: a function `F` of mean zero and any `K`. -/
theorem core {h k : E} (hh : ‖h‖ ≤ 121 / 50) (hk : ‖k‖ ≤ 121 / 50) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 11 / 25) (F K : C(G, ℝ))
    (hF : ∫ u, F u * Real.exp ⟪h, v u⟫_ℝ ∂μ = 0) :
    |∫ p, F p.1 * K p.2 * Real.exp (b * ⟪v p.1 - mn h, v' p.2 - mn k⟫_ℝ) * (Real.exp ⟪h, v p.1⟫_ℝ * Real.exp ⟪k, v' p.2⟫_ℝ) ∂(μ.prod μ)| ≤
      kap2 b * Real.sqrt ((∫ u, F u ^ 2 * Real.exp ⟪h, v u⟫_ℝ ∂μ) * (∫ w, K w ^ 2 * Real.exp ⟪k, v' w⟫_ℝ ∂μ) *
        (J 1 (‖h‖ ^ 2 / 4) * J 1 (‖k‖ ^ 2 / 4))) := by
  have cv := H.cont
  have cv' := H'.cont
  set α : G → ℝ := fun u => Real.exp ⟪h, v u⟫_ℝ with hα
  set γ : G → ℝ := fun w => Real.exp ⟪k, v' w⟫_ℝ with hγ
  set X : G → E := fun u => v u - mn h with hX
  set Y : G → E := fun w => v' w - mn k with hY
  have cα : Continuous α := by fun_prop
  have cγ : Continuous γ := by fun_prop
  have cX : Continuous X := by fun_prop
  have cY : Continuous Y := by fun_prop
  have pα : ∀ u, 0 < α u := fun _ => Real.exp_pos _
  have pγ : ∀ u, 0 < γ u := fun _ => Real.exp_pos _
  set Z1 := J 1 (‖h‖ ^ 2 / 4) with hZ1
  set Z2 := J 1 (‖k‖ ^ 2 / 4) with hZ2
  have z1 : 0 < Z1 := J_pos 1 (sq4 h)
  have z2 : 0 < Z2 := J_pos 1 (sq4 k)
  set A := ∫ u, F u ^ 2 * α u ∂μ with hA
  set B := ∫ w, K w ^ 2 * γ w ∂μ with hB
  have hA0 : 0 ≤ A := integral_nonneg fun u => mul_nonneg (sq_nonneg _) (pα u).le
  have hB0 : 0 ≤ B := integral_nonneg fun u => mul_nonneg (sq_nonneg _) (pγ u).le
  set D := Real.sqrt (A * B * (Z1 * Z2)) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = A * B * (Z1 * Z2) := Real.sq_sqrt (by positivity)
  -- the splitting
  have esplit : ∀ p : G × G, F p.1 * K p.2 * Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) * (α p.1 * γ p.2) =
      F p.1 * α p.1 * (K p.2 * γ p.2) + b * (F p.1 * α p.1 * (K p.2 * γ p.2 * ⟪X p.1, Y p.2⟫_ℝ)) +
        F p.1 * K p.2 * (Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) - 1 - b * ⟪X p.1, Y p.2⟫_ℝ) * (α p.1 * γ p.2) := fun p => by ring
  have t1 : ∫ p, F p.1 * α p.1 * (K p.2 * γ p.2) ∂(μ.prod μ) = 0 := by
    rw [integral_prod_mul (fun u => F u * α u) (fun w => K w * γ w), hF, zero_mul]
  -- the first order
  have t2 : |∫ p, F p.1 * α p.1 * (K p.2 * γ p.2 * ⟪X p.1, Y p.2⟫_ℝ) ∂(μ.prod μ)| ≤ 1 / 4 * D := by
    set Q : E := ∫ w, (K w * γ w) • Y w ∂μ with hQ
    have iQ : Integrable (fun w => (K w * γ w) • Y w) μ :=
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    have eQ : ∀ x : E, ∫ w, K w * γ w * ⟪x, Y w⟫_ℝ ∂μ = ⟪x, Q⟫_ℝ := fun x => by
      rw [hQ, ← integral_inner iQ]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [real_inner_smul_right]
    have hQn : ‖Q‖ ^ 2 ≤ B * Z2 / 4 := by
      have e1 : ‖Q‖ ^ 2 = ∫ w, K w * ⟪Q, Y w⟫_ℝ * γ w ∂μ := by
        rw [← real_inner_self_eq_norm_sq, ← eQ]
        exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
      have h1 := csq μ (f := fun w => K w) (g := fun w => ⟪Q, Y w⟫_ℝ) (ρ := γ) (by fun_prop) (by fun_prop) cγ fun w => (pγ w).le
      rw [← e1] at h1
      have h2 : ∫ w, ⟪Q, Y w⟫_ℝ ^ 2 * γ w ∂μ ≤ ‖Q‖ ^ 2 / 4 * Z2 := var_le H' Q hk
      have h3 : (‖Q‖ ^ 2) ^ 2 ≤ B * (‖Q‖ ^ 2 / 4 * Z2) := h1.trans (mul_le_mul_of_nonneg_left h2 hB0)
      rcases (sq_nonneg ‖Q‖).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · exact le_of_mul_le_mul_left (by linarith) h0
    have e2 : ∫ p, F p.1 * α p.1 * (K p.2 * γ p.2 * ⟪X p.1, Y p.2⟫_ℝ) ∂(μ.prod μ) = ∫ u, F u * ⟪Q, X u⟫_ℝ * α u ∂μ := by
      rw [fub (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only
      rw [integral_const_mul, eQ, real_inner_comm]; ring
    rw [e2]
    have h1 := csq μ (f := fun w => F w) (g := fun w => ⟪Q, X w⟫_ℝ) (ρ := α) (by fun_prop) (by fun_prop) cα fun w => (pα w).le
    have h2 : ∫ w, ⟪Q, X w⟫_ℝ ^ 2 * α w ∂μ ≤ ‖Q‖ ^ 2 / 4 * Z1 := var_le H Q hh
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hD2]
    calc _ ≤ A * (‖Q‖ ^ 2 / 4 * Z1) := h1.trans (mul_le_mul_of_nonneg_left h2 hA0)
      _ ≤ A * (B * Z2 / 4 / 4 * Z1) := by gcongr
      _ = _ := by ring
  -- the rest
  set c := 1 / 2 + 9 / 4 * b / 6 + 5 * (9 / 4 * b) ^ 2 / 96 with hc
  have hc0 : 0 ≤ c := by positivity
  have t3 : |∫ p, F p.1 * K p.2 * (Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) - 1 - b * ⟪X p.1, Y p.2⟫_ℝ) * (α p.1 * γ p.2) ∂(μ.prod μ)| ≤ b ^ 2 * c * (1 / 4 * D) := by
    have hs : ∀ p : G × G, |⟪X p.1, Y p.2⟫_ℝ| ≤ 9 / 4 := fun p =>
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_dev_le H hh p.1) (norm_dev_le H' hk p.2) (norm_nonneg _) (by norm_num)).trans (by norm_num))
    have h1 : ∀ p : G × G, |F p.1 * K p.2 * (Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) - 1 - b * ⟪X p.1, Y p.2⟫_ℝ) * (α p.1 * γ p.2)| ≤ b ^ 2 * c * (|F p.1| * |K p.2| * ⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2)) := fun p => by
      have h4 : |b * ⟪X p.1, Y p.2⟫_ℝ| ≤ 9 / 4 * b := by
        rw [abs_mul, abs_of_nonneg hb]; nlinarith [hs p]
      have h5 := exp_rem h4 (by linarith)
      rw [← hc] at h5
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos (pα p.1) (pγ p.2))]
      calc _ ≤ |F p.1| * |K p.2| * (c * (b * ⟪X p.1, Y p.2⟫_ℝ) ^ 2) * (α p.1 * γ p.2) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) (mul_pos (pα p.1) (pγ p.2)).le
        _ = _ := by ring
    calc _ ≤ ∫ p, |F p.1 * K p.2 * (Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) - 1 - b * ⟪X p.1, Y p.2⟫_ℝ) * (α p.1 * γ p.2)| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ p, b ^ 2 * c * (|F p.1| * |K p.2| * ⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2)) ∂(μ.prod μ) := integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) h1
      _ = b ^ 2 * c * ∫ p, |F p.1| * |K p.2| * ⟪X p.1, Y p.2⟫_ℝ ^ 2 * (α p.1 * γ p.2) ∂(μ.prod μ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (second_order H H' hh hk F K) (by positivity)
  refine (le_of_eq (congrArg abs (integral_congr_ae (Eventually.of_forall esplit)))).trans ?_
  rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), t1, zero_add, integral_const_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hb]
  have := mul_le_mul_of_nonneg_left t2 hb
  have ek : kap2 b = b / 4 + b ^ 2 * c * (1 / 4) := by unfold kap2; rw [hc]
  rw [ek]
  linarith

/-! ## Any two functions -/

/-- **The correlation of two spins in arbitrary fields**, one of the functions of mean zero. -/
theorem two_cor {h k : E} (hh : ‖h‖ ≤ 11 / 5) (hk : ‖k‖ ≤ 11 / 5) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 11 / 25) (F K : C(G, ℝ))
    (hK : ∫ p, K p.2 * twoW v v' h k b p ∂(μ.prod μ) = 0) :
    |∫ p, F p.1 * K p.2 * twoW v v' h k b p ∂(μ.prod μ)| ≤
      kap2 b * Real.sqrt ((∫ p, F p.1 ^ 2 * twoW v v' h k b p ∂(μ.prod μ)) * ∫ p, K p.2 ^ 2 * twoW v v' h k b p ∂(μ.prod μ)) := by
  have cv := H.cont
  have cv' := H'.cont
  obtain ⟨p₀, q₀, hp, hq, hp1, hq1⟩ := centre hh hk hb hb'
  set h' := h + b • q₀ with hh'
  set k' := k + b • p₀ with hk'
  set C := Real.exp (-(b * ⟪p₀, q₀⟫_ℝ)) with hC
  have hC0 : 0 < C := Real.exp_pos _
  set W : G × G → ℝ := fun p => Real.exp (b * ⟪v p.1 - mn h', v' p.2 - mn k'⟫_ℝ) * (Real.exp ⟪h', v p.1⟫_ℝ * Real.exp ⟪k', v' p.2⟫_ℝ) with hW
  have cW : Continuous W := by rw [hW]; fun_prop
  have eW : ∀ p, twoW v v' h k b p = C * W p := fun p => by
    rw [hW, hC]
    simp only
    rw [← hp, ← hq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, twoW]
    congr 1
    rw [hh', hk', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm q₀ (v p.1)]
    ring
  set Z1 := J 1 (‖h'‖ ^ 2 / 4)
  set Z2 := J 1 (‖k'‖ ^ 2 / 4)
  have z1 : 0 < Z1 := J_pos 1 (sq4 h')
  have z2 : 0 < Z2 := J_pos 1 (sq4 k')
  -- the functions about their product means
  set s := (∫ u, F u * Real.exp ⟪h', v u⟫_ℝ ∂μ) / Z1 with hs
  set F' : C(G, ℝ) := F - ContinuousMap.const _ s with hF'
  have eF : ∀ u, F' u = F u - s := fun _ => rfl
  have i0 : ∫ u, F u * Real.exp ⟪h', v u⟫_ℝ ∂μ = s * Z1 := (div_mul_cancel₀ _ z1.ne').symm
  have hF0 : ∫ u, F' u * Real.exp ⟪h', v u⟫_ℝ ∂μ = 0 := by
    simp only [eF, sub_mul]
    rw [integral_sub (ig μ (by fun_prop)) (ig μ (by fun_prop)), integral_const_mul, H.mgf, i0, sub_self]
  have hFsq : ∫ u, F' u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ ≤ ∫ u, F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ := by
    have e : ∀ u, F' u ^ 2 * Real.exp ⟪h', v u⟫_ℝ = F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ + -(2 * s) * (F u * Real.exp ⟪h', v u⟫_ℝ) +
        s ^ 2 * Real.exp ⟪h', v u⟫_ℝ := fun u => by rw [eF]; ring
    simp only [e]
    rw [integral_add (ig μ (by fun_prop)) (ig μ (by fun_prop)), integral_add (ig μ (by fun_prop)) (ig μ (by fun_prop)), integral_const_mul,
      integral_const_mul, H.mgf, i0]
    nlinarith [mul_nonneg (sq_nonneg s) z1.le]
  have hK' : ∫ p, K p.2 * W p ∂(μ.prod μ) = 0 := by
    have : ∫ p, K p.2 * twoW v v' h k b p ∂(μ.prod μ) = C * ∫ p, K p.2 * W p ∂(μ.prod μ) := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only [eW]; ring)
    rw [this] at hK
    exact (mul_eq_zero.1 hK).resolve_left hC0.ne'
  have e1 : ∫ p, F p.1 * K p.2 * twoW v v' h k b p ∂(μ.prod μ) = C * ∫ p, F' p.1 * K p.2 * W p ∂(μ.prod μ) := by
    have e2 : ∀ p : G × G, F p.1 * K p.2 * twoW v v' h k b p = C * (F' p.1 * K p.2 * W p) + C * s * (K p.2 * W p) := fun p => by
      rw [eW, eF]; ring
    simp only [e2]
    rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_const_mul, integral_const_mul, hK', mul_zero, add_zero]
  have hcore := core H H' hp1 hq1 hb hb' F' K hF0
  -- the norms
  have n1 : ∫ p, F p.1 ^ 2 * twoW v v' h k b p ∂(μ.prod μ) = C * ∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only [eW]; ring)
  have n2 : ∫ p, K p.2 ^ 2 * twoW v v' h k b p ∂(μ.prod μ) = C * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only [eW]; ring)
  have m1 : (∫ u, F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ) * Z2 ≤ ∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ) := marg_ge H H' b F
  have m2 : (∫ u, K u ^ 2 * Real.exp ⟪k', v' u⟫_ℝ ∂μ) * Z1 ≤ ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ) := by
    refine (marg_ge H' H (h := k') (k := h') b K).trans (le_of_eq ?_)
    rw [← swapI (μ := μ) fun p => K p.2 ^ 2 * W p]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hW, Prod.fst_swap, Prod.snd_swap]
    rw [real_inner_comm]; ring
  have a0 : 0 ≤ ∫ u, F' u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ := integral_nonneg fun u => by positivity
  have a1 : 0 ≤ ∫ u, K u ^ 2 * Real.exp ⟪k', v' u⟫_ℝ ∂μ := integral_nonneg fun u => by positivity
  rw [e1, abs_mul, abs_of_pos hC0, n1, n2]
  have e3 : ∫ p, F' p.1 * K p.2 * W p ∂(μ.prod μ) = ∫ p, F' p.1 * K p.2 * Real.exp (b * ⟪v p.1 - mn h', v' p.2 - mn k'⟫_ℝ) *
      (Real.exp ⟪h', v p.1⟫_ℝ * Real.exp ⟪k', v' p.2⟫_ℝ) ∂(μ.prod μ) :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only [hW]; ring)
  rw [← e3] at hcore
  have e4 : Real.sqrt (C * (∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ)) * (C * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ))) =
      C * Real.sqrt ((∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ)) * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ)) := by
    rw [show C * (∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ)) * (C * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ)) =
      C ^ 2 * ((∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ)) * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ)) by ring, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0.le]
  rw [e4, mul_left_comm (kap2 b)]
  refine mul_le_mul_of_nonneg_left (hcore.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (kap2_nonneg hb))) hC0.le
  calc _ ≤ (∫ u, F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ) * (∫ u, K u ^ 2 * Real.exp ⟪k', v' u⟫_ℝ ∂μ) * (Z1 * Z2) := by gcongr
    _ = ((∫ u, F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ) * Z2) * ((∫ u, K u ^ 2 * Real.exp ⟪k', v' u⟫_ℝ ∂μ) * Z1) := by ring
    _ ≤ _ := mul_le_mul m1 m2 (by positivity) (integral_nonneg fun p => mul_nonneg (sq_nonneg _) (by simp only [hW]; positivity))

/-- **A weight near that of two coupled spins.** -/
theorem near_cor {h k : E} (hh : ‖h‖ ≤ 11 / 5) (hk : ‖k‖ ≤ 11 / 5) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 11 / 25) {R : G × G → ℝ} (cR : Continuous R)
    {C θ κ : ℝ} (hC : 0 < C) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (h1 : ∀ p, C * (1 - θ) * twoW v v' h k b p ≤ R p) (h2 : ∀ p, R p ≤ C * twoW v v' h k b p)
    (hκ : kap2 b + θ / 2 ≤ κ * (1 - θ)) : Cor2 μ R κ := by
  intro F K hF
  set P := μ.prod μ
  set W := twoW v v' h k b with hW
  have cW : Continuous W := continuous_twoW H H' h k b
  have pW : ∀ p, 0 < W p := fun _ => Real.exp_pos _
  have pR : ∀ p, 0 < R p := fun p => (mul_pos (mul_pos hC (by linarith)) (pW p)).trans_le (h1 p)
  have hZ : 0 < ∫ p, W p ∂P := int_pos P cW pW
  set t := (∫ p, K p.2 * W p ∂P) / ∫ p, W p ∂P with ht
  set K' : C(G, ℝ) := K - ContinuousMap.const _ t with hK'
  have eK : ∀ u, K' u = K u - t := fun _ => rfl
  have i0 : ∫ p, K p.2 * W p ∂P = t * ∫ p, W p ∂P := (div_mul_cancel₀ _ hZ.ne').symm
  have k0 : ∫ p, K' p.2 * W p ∂P = 0 := by
    simp only [eK, sub_mul]
    rw [integral_sub (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_const_mul, i0, sub_self]
  have ksq : ∫ p, K' p.2 ^ 2 * W p ∂P ≤ ∫ p, K p.2 ^ 2 * W p ∂P := by
    have e : ∀ p : G × G, K' p.2 ^ 2 * W p = K p.2 ^ 2 * W p + -(2 * t) * (K p.2 * W p) + t ^ 2 * W p := fun p => by rw [eK]; ring
    simp only [e]
    rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_const_mul,
      integral_const_mul, i0]
    nlinarith [mul_nonneg (sq_nonneg t) hZ.le]
  set NF := ∫ p, F p.1 ^ 2 * W p ∂P with hNF
  set NK := ∫ p, K p.2 ^ 2 * W p ∂P with hNK
  set NK' := ∫ p, K' p.2 ^ 2 * W p ∂P with hNK'
  have nF : 0 ≤ NF := integral_nonneg fun p => mul_nonneg (sq_nonneg _) (pW p).le
  have nK : 0 ≤ NK := integral_nonneg fun p => mul_nonneg (sq_nonneg _) (pW p).le
  have nK' : 0 ≤ NK' := integral_nonneg fun p => mul_nonneg (sq_nonneg _) (pW p).le
  have e1 : ∫ p, F p.1 * K p.2 * R p ∂P = C * (1 - θ / 2) * ∫ p, F p.1 * K' p.2 * W p ∂P +
      ∫ p, F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p) ∂P := by
    have e2 : ∀ p : G × G, F p.1 * K p.2 * R p = C * (1 - θ / 2) * (F p.1 * K' p.2 * W p) +
        F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p) + t * (F p.1 * R p) := fun p => by rw [eK]; ring
    simp only [e2]
    rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_const_mul,
      integral_const_mul, hF, mul_zero, add_zero]
  have b1 := two_cor H H' hh hk hb hb' F K' k0
  have b2 : |∫ p, F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p) ∂P| ≤ C * (θ / 2) * Real.sqrt (NF * NK') := by
    have h3 : ∀ p : G × G, |F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p)| ≤ C * (θ / 2) * (|F p.1| * |K' p.2| * W p) := fun p => by
      have h4 : |R p - C * (1 - θ / 2) * W p| ≤ C * (θ / 2) * W p := by
        rw [abs_le]; constructor <;> linarith [h1 p, h2 p]
      rw [abs_mul, abs_mul]
      calc _ ≤ |F p.1| * |K' p.2| * (C * (θ / 2) * W p) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have h5 : ∫ p, |F p.1| * |K' p.2| * W p ∂P ≤ Real.sqrt (NF * NK') := by
      refine Real.le_sqrt_of_sq_le ?_
      have := csq P (f := fun p => |F p.1|) (g := fun p => |K' p.2|) (ρ := W) (by fun_prop) (by fun_prop) cW fun p => (pW p).le
      simpa only [sq_abs] using this
    calc _ ≤ ∫ p, |F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ p, C * (θ / 2) * (|F p.1| * |K' p.2| * W p) ∂P := integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) h3
      _ = C * (θ / 2) * ∫ p, |F p.1| * |K' p.2| * W p ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have hS : Real.sqrt (NF * NK') ≤ Real.sqrt (NF * NK) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ksq nF)
  set S := Real.sqrt (NF * NK) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have b3 : |∫ p, F p.1 * K p.2 * R p ∂P| ≤ C * (kap2 b + θ / 2) * S := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg hC.le (by linarith) : 0 ≤ C * (1 - θ / 2))]
    have c1 : C * (1 - θ / 2) * |∫ p, F p.1 * K' p.2 * W p ∂P| ≤ C * (kap2 b * S) := by
      have c2 : |∫ p, F p.1 * K' p.2 * W p ∂P| ≤ kap2 b * S := b1.trans (mul_le_mul_of_nonneg_left hS (kap2_nonneg hb))
      calc _ ≤ C * 1 * |∫ p, F p.1 * K' p.2 * W p ∂P| := by gcongr; linarith
        _ ≤ C * 1 * (kap2 b * S) := by gcongr
        _ = _ := by ring
    have c3 : C * (θ / 2) * Real.sqrt (NF * NK') ≤ C * (θ / 2) * S := mul_le_mul_of_nonneg_left hS (by positivity)
    linarith
  -- the norms in `R`
  have r1 : C * (1 - θ) * NF ≤ ∫ p, F p.1 ^ 2 * R p ∂P := by
    rw [hNF, ← integral_const_mul]
    exact integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) fun p => by
      have := mul_le_mul_of_nonneg_left (h1 p) (sq_nonneg (F p.1)); simp only; linarith
  have r2 : C * (1 - θ) * NK ≤ ∫ p, K p.2 ^ 2 * R p ∂P := by
    rw [hNK, ← integral_const_mul]
    exact integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) fun p => by
      have := mul_le_mul_of_nonneg_left (h1 p) (sq_nonneg (K p.2)); simp only; linarith
  have hc0 : 0 ≤ C * (1 - θ) := mul_nonneg hC.le (by linarith)
  have hκ0 : 0 ≤ κ := by
    by_contra hneg
    push Not at hneg
    nlinarith [kap2_nonneg hb]
  have r3 : C * (1 - θ) * S ≤ Real.sqrt ((∫ p, F p.1 ^ 2 * R p ∂P) * ∫ p, K p.2 ^ 2 * R p ∂P) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hSdef, Real.sq_sqrt (mul_nonneg nF nK)]
    calc _ = (C * (1 - θ) * NF) * (C * (1 - θ) * NK) := by ring
      _ ≤ _ := mul_le_mul r1 r2 (mul_nonneg hc0 nK) ((mul_nonneg hc0 nF).trans r1)
  calc _ ≤ C * (kap2 b + θ / 2) * S := b3
    _ ≤ C * (κ * (1 - θ)) * S := by gcongr
    _ = κ * (C * (1 - θ) * S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left r3 hκ0

end RH.PatchWide

end

#print axioms RH.PatchWide.second_order
#print axioms RH.PatchWide.two_cor
#print axioms RH.PatchWide.near_cor
