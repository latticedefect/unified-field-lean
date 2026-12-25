import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.SymSq

/-!
# `SymSqEntire` is the vanishing of the Rankin–Selberg integral at the zeros of `ξ`

`HeckeWave.symSqΛ C₁ w = 2R(w)/(|C₁|² ξ(w))` (`Vendor/Whole/Dec22/HartnollAdelic/SymSqCompleted.lean:136`), with `R` the
continued Rankin–Selberg integral `HeckeWave.rsR` (`Vendor/Whole/Dec22/HartnollAdelic/RankinTheta.lean:483`: half the
completed `L`-function of the weak functional-equation pair `(F, F)`, `F(t) = ∫_tile |ψ|² θ_lattice(z, t)`).

* `RankinDivisible`: at every zero `ρ ≠ 0, 1` of `ξ`, the order of vanishing of `R` of every Hecke wave is at least the order
  of `ξ` (Mathlib's `meromorphicOrderAt`).
* `symSqEntire_iff_rankinDivisible : SymSqEntire ↔ RankinDivisible`. The reduction is exact: neither side is weakened.
* `rsR_eq_zero_of_symSqEntire`: under `SymSqEntire`, `R(ρ) = 0` at every zero `ρ ≠ 0, 1` of `ξ`, i.e. the continued
  integral `∫_tile |ψ|² E*(z, ρ)` vanishes there.
* `exists_entire_of_order_nonneg`: a function meromorphic on `ℂ` with order `≥ 0` everywhere agrees, wherever it is analytic,
  with an entire function (Mathlib's `toMeromorphicNFOn`).
* `symSqEntire_of_order_nonneg`: `SymSqEntire` follows once every `symSqΛ C₁` has order `≥ 0` at every zero of `ξ`; the
  points `0`, `1` (by `symSq_extend`) and the points where `ξ ≠ 0` are done here.

Used by name: `RH.GravityLaw.WaveRamanujan.SymSqEntire`, `symSq_extend`
(`Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/SymSq.lean:29, 102`); `HeckeWave.symSqΛ`, `HeckeWave.rsR`,
`HeckeWave.rsPair`, `HeckeWave.differentiableAt_rsR` (files above); Mathlib's `completedRiemannZeta_eq`,
`differentiable_completedZeta₀`, `WeakFEPair.differentiable_Λ₀`, the meromorphic order and normal form
(`Mathlib/Analysis/Meromorphic/Order.lean`, `NormalForm.lean`, `RCLike.lean`).
New: that `R` and `ξ` are meromorphic on `ℂ` with `ξ` of finite order everywhere, the order computation at every point, and
the two directions of the equivalence.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof

open RH.BilliardBound RH.GravityLaw.WaveRamanujan Complex Filter Topology Set

/-! ## Generalities -/

/-- A function meromorphic on `ℂ` with order `≥ 0` at every point agrees with an entire function wherever it is
analytic. -/
theorem exists_entire_of_order_nonneg {f : ℂ → ℂ} (hf : Meromorphic f) (h0 : ∀ x, 0 ≤ meromorphicOrderAt f x) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x, AnalyticAt ℂ f x → F x = f x := by
  have hfU : MeromorphicOn f univ := fun x _ => hf x
  refine ⟨toMeromorphicNFOn f univ, fun x => ?_, fun x hx => ?_⟩
  · have ha : AnalyticAt ℂ (toMeromorphicNFAt f x) x :=
      ((hf x).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt).1 (h0 x)
    exact (ha.congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hfU (mem_univ x)).symm).differentiableAt
  · rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hfU (mem_univ x), toMeromorphicNFAt_eq_self.2 hx.meromorphicNFAt]

theorem order_eq_zero_of_analyticAt {g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x) (hx : g x ≠ 0) :
    meromorphicOrderAt g x = 0 :=
  hg.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hx

theorem sub_nonneg_withTop {a b : WithTop ℤ} (hb : b ≠ ⊤) (h : b ≤ a) : 0 ≤ a - b := by
  induction b using WithTop.recTopCoe with
  | top => exact absurd rfl hb
  | coe n =>
    induction a using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      have hnm : n ≤ m := by exact_mod_cast h
      have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((m - n : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.2 (sub_nonneg.2 hnm)
      rwa [WithTop.LinearOrderedAddCommGroup.coe_sub] at h2

/-! ## `ξ` and `R` are meromorphic -/

theorem meromorphic_xi : Meromorphic completedRiemannZeta := by
  intro x
  have he : completedRiemannZeta = fun s => completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) :=
    funext completedRiemannZeta_eq
  rw [he]
  have h0 : MeromorphicAt completedRiemannZeta₀ x :=
    (differentiable_completedZeta₀.analyticAt x).meromorphicAt
  fun_prop

theorem xi_ne_zero_of_one_lt {σ : ℝ} (hσ : 1 < σ) : completedRiemannZeta σ ≠ 0 := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hζ := riemannZeta_ne_zero_of_one_lt_re (s := (σ : ℂ)) (by simpa using hσ)
  have hσc0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
  rw [riemannZeta_def_of_ne_zero hσc0] at hζ
  exact fun h0 => hζ (by rw [h0, zero_div])

theorem analyticAt_xi {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : AnalyticAt ℂ completedRiemannZeta x :=
  (meromorphic_xi x).analyticAt (differentiableAt_completedZeta hx0 hx1).continuousAt

/-- `ξ` has finite order at every point. -/
theorem xi_order_ne_top (x : ℂ) : meromorphicOrderAt completedRiemannZeta x ≠ ⊤ := by
  refine (meromorphic_xi.exists_meromorphicOrderAt_ne_top_iff_forall).1 ⟨2, ?_⟩ x
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have hne : completedRiemannZeta 2 ≠ 0 := by
    have := xi_ne_zero_of_one_lt (σ := 2) (by norm_num)
    rwa [h2] at this
  rw [order_eq_zero_of_analyticAt (analyticAt_xi (by norm_num) (by norm_num)) hne]
  exact WithTop.coe_ne_top

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

theorem meromorphic_rsR (h : HeckeWave ψ s lam) : Meromorphic h.rsR := by
  intro x
  have he : h.rsR = fun w => (h.rsPair.Λ₀ w - (1 / w) • h.rsPair.f₀ - (h.rsPair.ε / (h.rsPair.k - w)) • h.rsPair.g₀) / 2 := by
    funext w; rfl
  rw [he]
  have h0 : MeromorphicAt h.rsPair.Λ₀ x := (h.rsPair.differentiable_Λ₀.analyticAt x).meromorphicAt
  simp only [smul_eq_mul]
  fun_prop

theorem meromorphic_symSqΛ (h : HeckeWave ψ s lam) (C₁ : ℂ) : Meromorphic (h.symSqΛ C₁) := by
  intro x
  have h1 := meromorphic_rsR h x
  have h2 := meromorphic_xi x
  unfold HeckeWave.symSqΛ
  fun_prop

/-- `symSqΛ C₁ = (|C₀|²/|C₁|²) symSqΛ C₀` for `C₁ ≠ 0`. -/
theorem symSqΛ_scale (h : HeckeWave ψ s lam) {C₀ C₁ : ℂ} (hC0 : C₀ ≠ 0) (hC1 : C₁ ≠ 0) (w : ℂ) :
    h.symSqΛ C₁ w = (((‖C₀‖ ^ 2 : ℝ) : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ)) * h.symSqΛ C₀ w := by
  have h0 : ((‖C₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC0)
  have h1 : ((‖C₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC1)
  unfold HeckeWave.symSqΛ
  by_cases hξ : completedRiemannZeta w = 0
  · simp [hξ]
  · field_simp

theorem analyticAt_symSqΛ (h : HeckeWave ψ s lam) {C₁ : ℂ} (hC1 : C₁ ≠ 0) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hξ : completedRiemannZeta w ≠ 0) : AnalyticAt ℂ (h.symSqΛ C₁) w := by
  have hc0 : ((‖C₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC1)
  have hd : DifferentiableAt ℂ (h.symSqΛ C₁) w :=
    ((differentiableAt_const _).mul (h.differentiableAt_rsR hw0 hw1)).div
      ((differentiableAt_const _).mul (differentiableAt_completedZeta hw0 hw1)) (mul_ne_zero hc0 hξ)
  exact (meromorphic_symSqΛ h C₁ w).analyticAt hd.continuousAt

/-- At `0` and `1` the order of `symSqΛ C₁` is `≥ 0`: `symSq_extend` gives it a limit there. -/
theorem order_nonneg_zero_one (h : HeckeWave ψ s lam) {C₁ : ℂ} (hC1 : C₁ ≠ 0) {x : ℂ} (hx : x = 0 ∨ x = 1) :
    0 ≤ meromorphicOrderAt (h.symSqΛ C₁) x := by
  obtain ⟨C₀, b, F, hC0, -, -, hval, -, -, -, hd⟩ := symSq_extend h
  set k : ℂ := ((‖C₀‖ ^ 2 : ℝ) : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ)
  have hFc : Tendsto F (𝓝[≠] x) (𝓝 (F x)) :=
    (hd x (by rcases hx with hx | hx <;> simp [hx])).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ w in 𝓝[≠] x, F w = h.symSqΛ C₀ w := by
    rcases hx with rfl | rfl
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (zero_ne_one' ℂ))]
        with w hw0 hw1
      exact hval w hw0 hw1
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero' ℂ))]
        with w hw1 hw0
      exact hval w hw0 hw1
  have hT : Tendsto (h.symSqΛ C₁) (𝓝[≠] x) (𝓝 (k * F x)) := by
    refine (hFc.const_mul k).congr' ?_
    filter_upwards [hev] with w hw
    rw [hw, symSqΛ_scale h hC0 hC1]
  exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg (meromorphic_symSqΛ h C₁ x)).1 ⟨_, hT⟩

/-- `SymSqEntire` follows once, for every wave and `C₁ ≠ 0`, `symSqΛ C₁` has order `≥ 0` at the zeros `ρ ≠ 0, 1` of `ξ`. -/
theorem symSqEntire_of_order_nonneg
    (H : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (h : HeckeWave ψ s lam) (C₁ : ℂ), C₁ ≠ 0 → ∀ ρ : ℂ, ρ ≠ 0 → ρ ≠ 1 →
      completedRiemannZeta ρ = 0 → 0 ≤ meromorphicOrderAt (h.symSqΛ C₁) ρ) :
    SymSqEntire := by
  intro ψ s lam h C₁ hC1
  have h0 : ∀ x, 0 ≤ meromorphicOrderAt (h.symSqΛ C₁) x := by
    intro x
    by_cases hx0 : x = 0
    · exact order_nonneg_zero_one h hC1 (Or.inl hx0)
    by_cases hx1 : x = 1
    · exact order_nonneg_zero_one h hC1 (Or.inr hx1)
    by_cases hξ : completedRiemannZeta x = 0
    · exact H ψ s lam h C₁ hC1 x hx0 hx1 hξ
    · exact (analyticAt_symSqΛ h hC1 hx0 hx1 hξ).meromorphicOrderAt_nonneg
  obtain ⟨F, hF, hFv⟩ := exists_entire_of_order_nonneg (meromorphic_symSqΛ h C₁) h0
  exact ⟨F, hF, fun w hw0 hw1 hξ => hFv w (analyticAt_symSqΛ h hC1 hw0 hw1 hξ)⟩

/-! ## The equivalence -/

/-- At every zero `ρ ≠ 0, 1` of `ξ`, the continued Rankin–Selberg integral `R` of every odd Hecke wave vanishes to at
least the order of `ξ`. -/
def RankinDivisible : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (h : HeckeWave ψ s lam) (ρ : ℂ), ρ ≠ 0 → ρ ≠ 1 →
    completedRiemannZeta ρ = 0 → meromorphicOrderAt completedRiemannZeta ρ ≤ meromorphicOrderAt h.rsR ρ

/-- The order of `symSqΛ C₁` at `ρ` is that of `R` minus that of `ξ`. -/
theorem order_symSqΛ (h : HeckeWave ψ s lam) {C₁ : ℂ} (hC1 : C₁ ≠ 0) (ρ : ℂ) :
    meromorphicOrderAt (h.symSqΛ C₁) ρ =
      meromorphicOrderAt h.rsR ρ - meromorphicOrderAt completedRiemannZeta ρ := by
  have hc0 : ((‖C₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC1)
  have hR := meromorphic_rsR h ρ
  have hX := meromorphic_xi ρ
  have e1 : meromorphicOrderAt (fun w => 2 * h.rsR w) ρ = meromorphicOrderAt h.rsR ρ :=
    meromorphicOrderAt_mul_of_ne_zero (g := fun _ => (2 : ℂ)) analyticAt_const two_ne_zero
  have e2 : meromorphicOrderAt (fun w => ((‖C₁‖ ^ 2 : ℝ) : ℂ) * completedRiemannZeta w) ρ =
      meromorphicOrderAt completedRiemannZeta ρ :=
    meromorphicOrderAt_mul_of_ne_zero (g := fun _ => ((‖C₁‖ ^ 2 : ℝ) : ℂ)) analyticAt_const hc0
  have hd := meromorphicOrderAt_div (x := ρ) (f := fun w => 2 * h.rsR w)
    (g := fun w => ((‖C₁‖ ^ 2 : ℝ) : ℂ) * completedRiemannZeta w) (by fun_prop) (by fun_prop)
  rw [e1, e2] at hd
  exact hd

theorem symSqEntire_of_rankinDivisible (hD : RankinDivisible) : SymSqEntire := by
  refine symSqEntire_of_order_nonneg fun ψ s lam h C₁ hC1 ρ hρ0 hρ1 hξ => ?_
  rw [order_symSqΛ h hC1]
  exact sub_nonneg_withTop (xi_order_ne_top ρ) (hD ψ s lam h ρ hρ0 hρ1 hξ)

/-- Near a zero `ρ ≠ 0, 1` of `ξ`, an entire `G` equal to `symSqΛ 1` off the bad points gives `R = ξ G / 2` on a
punctured neighbourhood of `ρ`. -/
theorem rsR_eventually_eq (h : HeckeWave ψ s lam) {G : ℂ → ℂ}
    (hG : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → completedRiemannZeta w ≠ 0 → G w = h.symSqΛ 1 w) {ρ : ℂ} (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ 1) : ∀ᶠ w in 𝓝[≠] ρ, h.rsR w = completedRiemannZeta w * G w / 2 := by
  have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (meromorphic_xi ρ)).1 (xi_order_ne_top ρ)
  filter_upwards [hne, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ0), nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ1)]
    with w hξ hw0 hw1
  rw [hG w hw0 hw1 hξ, HeckeWave.symSqΛ]
  simp only [norm_one, one_pow, Complex.ofReal_one, one_mul]
  field_simp

theorem rankinDivisible_of_symSqEntire (hE : SymSqEntire) : RankinDivisible := by
  intro ψ s lam h ρ hρ0 hρ1 _
  obtain ⟨G, hGd, hG⟩ := hE ψ s lam h 1 one_ne_zero
  have hev := rsR_eventually_eq h hG hρ0 hρ1
  have hGa : AnalyticAt ℂ G ρ := hGd.analyticAt ρ
  rw [meromorphicOrderAt_congr hev]
  have e1 : meromorphicOrderAt (fun w => completedRiemannZeta w * G w / 2) ρ =
      meromorphicOrderAt (fun w => completedRiemannZeta w * G w) ρ := by
    have := meromorphicOrderAt_mul_of_ne_zero (x := ρ) (f := fun w => completedRiemannZeta w * G w)
      (g := fun _ => (1 / 2 : ℂ)) analyticAt_const (by norm_num)
    rw [← this]
    congr 1
    funext w
    simp only [Pi.mul_apply]
    ring
  rw [e1, show (fun w => completedRiemannZeta w * G w) = completedRiemannZeta * G from rfl,
    meromorphicOrderAt_mul (meromorphic_xi ρ) hGa.meromorphicAt]
  exact le_add_of_nonneg_right hGa.meromorphicOrderAt_nonneg

/-- **`SymSqEntire` is exactly `RankinDivisible`.** -/
theorem symSqEntire_iff_rankinDivisible : SymSqEntire ↔ RankinDivisible :=
  ⟨rankinDivisible_of_symSqEntire, symSqEntire_of_rankinDivisible⟩

/-- **Under `SymSqEntire`, `R(ρ) = 0` at every zero `ρ ≠ 0, 1` of `ξ`**: the continued Rankin–Selberg integral of every
odd Hecke wave vanishes at the zeros of `ξ`. -/
theorem rsR_eq_zero_of_symSqEntire (hE : SymSqEntire) (h : HeckeWave ψ s lam) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hξ : completedRiemannZeta ρ = 0) : h.rsR ρ = 0 := by
  obtain ⟨G, hGd, hG⟩ := hE ψ s lam h 1 one_ne_zero
  have hev := rsR_eventually_eq h hG hρ0 hρ1
  have hRc : ContinuousAt h.rsR ρ := (h.differentiableAt_rsR hρ0 hρ1).continuousAt
  have hT : Tendsto (fun w => completedRiemannZeta w * G w / 2) (𝓝[≠] ρ) (𝓝 (completedRiemannZeta ρ * G ρ / 2)) :=
    ((((analyticAt_xi hρ0 hρ1).continuousAt.mul (hGd ρ).continuousAt).div_const 2).tendsto).mono_left
      nhdsWithin_le_nhds
  have hT' : Tendsto h.rsR (𝓝[≠] ρ) (𝓝 (h.rsR ρ)) := hRc.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hT' (hT.congr' (hev.mono fun w hw => hw.symm))
  rw [this, hξ, zero_mul, zero_div]

end RH.GravityLaw.SymSqEntireProof

#print axioms RH.GravityLaw.SymSqEntireProof.symSqEntire_iff_rankinDivisible
#print axioms RH.GravityLaw.SymSqEntireProof.rsR_eq_zero_of_symSqEntire
#print axioms RH.GravityLaw.SymSqEntireProof.symSqEntire_of_order_nonneg
#print axioms RH.GravityLaw.SymSqEntireProof.exists_entire_of_order_nonneg
