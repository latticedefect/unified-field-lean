import Vendor.Whole.Dec26.DiracTwistor.SlowPair
import Vendor.Whole.Dec26.DiracTwistor.LinearPair

/-!
# Two coupled equations with opposite frequencies

* `slow_both`: `slow_one_side` on both sides of the start.
* **`slow_two`**: for `f' = iλ(A₁ f + A₂ g) + b₁ f`, `g' = iλ(A₃ f − A₁ g) + b₂ g` with `A₁² + A₂ A₃ = q²`, `q ≠ 0` real: the solution that starts in the direction of the frequency `q` is `e^{iλθ}` times a pair that is bounded and has bounded
  derivatives, by one number for all `λ ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Filter Topology

theorem slow_both {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set ℝ} (hU : IsOpen U) {c δ : ℝ} (hδ : 0 < δ) (hI : Icc (c - δ) (c + δ) ⊆ U) {P B : ℝ → E →L[ℝ] E} {q : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P U)
    (hB : ContDiffOn ℝ 1 B U) (hq : ContDiffOn ℝ 1 q U) (hq0 : ∀ r ∈ U, q r ≠ 0) (hPP : ∀ r ∈ U, ∀ v, P r (P r v) = P r v) (hPc : ∀ r (z : ℂ) v, P r (z • v) = z • P r v)
    (hBc : ∀ r (z : ℂ) v, B r (z • v) = z • B r v) {x : E} (hx : P c x = x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ (θ : ℝ → ℝ) (R R' : ℝ → E), θ c = 0 → R c = x → (∀ r ∈ Icc (c - δ) (c + δ), HasDerivAt θ (q r) r) → (∀ r ∈ Icc (c - δ) (c + δ), HasDerivAt R (R' r) r) →
      (∀ r ∈ Icc (c - δ) (c + δ), R' r = (Complex.I * lam * q r) • ((2 : ℂ) • P r (R r) - R r) + B r (R r)) → ∀ r ∈ Icc (c - δ) (c + δ), ‖R r‖ ≤ C ∧ ‖R' r - (Complex.I * lam * q r) • R r‖ ≤ C := by
  have hr : Icc c (c + δ) ⊆ Icc (c - δ) (c + δ) := fun r hr => ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨C₁, c₁, h₁⟩ := slow_one_side hU hδ (hr.trans hI) hP hB hq hq0 hPP hPc hBc hx
  -- the other side, reflected
  have hrf : ContDiff ℝ 2 fun s : ℝ => 2 * c - s := by fun_prop
  have hU' : IsOpen ((fun s : ℝ => 2 * c - s) ⁻¹' U) := hU.preimage hrf.continuous
  have hm : MapsTo (fun s : ℝ => 2 * c - s) ((fun s : ℝ => 2 * c - s) ⁻¹' U) U := fun _ h => h
  have hl : ∀ s ∈ Icc c (c + δ), 2 * c - s ∈ Icc (c - δ) (c + δ) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨C₂, c₂, h₂⟩ := slow_one_side (c := c) hU' hδ (fun s hs => hI (hl s hs)) (P := fun s => P (2 * c - s)) (B := fun s => -B (2 * c - s)) (q := fun s => -q (2 * c - s)) (hP.comp hrf.contDiffOn hm)
    (hB.comp (hrf.of_le (by norm_num)).contDiffOn hm).neg (hq.comp (hrf.of_le (by norm_num)).contDiffOn hm).neg (fun r hr => neg_ne_zero.2 (hq0 _ hr)) (fun r hr => hPP _ hr) (fun r => hPc _)
    (fun r z v => by rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, hBc, smul_neg]) (x := x) (by rw [show 2 * c - c = c by ring]; exact hx)
  refine ⟨max C₁ C₂, c₁.trans (le_max_left _ _), fun lam hlam θ R R' hθ0 hR0 hθ hR hRe r hrI => ?_⟩
  rcases le_total c r with h | h
  · obtain ⟨a, b⟩ := h₁ lam hlam θ R R' hθ0 hR0 (fun s hs => hθ s (hr hs)) (fun s hs => hR s (hr hs)) (fun s hs => hRe s (hr hs)) r ⟨h, hrI.2⟩
    exact ⟨a.trans (le_max_left _ _), b.trans (le_max_left _ _)⟩
  · have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2 * c - s) (-1) s := fun s => by simpa using (hasDerivAt_id' s).const_sub (2 * c)
    obtain ⟨a, b⟩ := h₂ lam hlam (fun s => θ (2 * c - s)) (fun s => R (2 * c - s)) (fun s => -R' (2 * c - s)) (by rw [show 2 * c - c = c by ring]; exact hθ0) (by rw [show 2 * c - c = c by ring]; exact hR0)
      (fun s hs => ((hθ _ (hl s hs)).comp s (hd s)).congr_deriv (by ring)) (fun s hs => ((hR _ (hl s hs)).scomp s (hd s)).congr_deriv (by rw [neg_one_smul]))
      (fun s hs => by
        rw [hRe _ (hl s hs), ContinuousLinearMap.neg_apply]
        push_cast
        module) (2 * c - r) ⟨by linarith, by linarith [hrI.1]⟩
    rw [show 2 * c - (2 * c - r) = r by ring] at a b
    refine ⟨a.trans (le_max_right _ _), le_trans (le_of_eq ?_) (b.trans (le_max_right _ _))⟩
    rw [← norm_neg]
    congr 1
    push_cast
    module

/-- The matrix of four numbers as a real linear map of the four numbers. -/
def quadL : (Fin 4 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => (pairCLM (m 0) (m 1) (m 2) (m 3)).restrictScalars ℝ
      map_add' := fun m n => by
        ext v i
        have h1 := pairCLM_apply (m 0 + n 0) (m 1 + n 1) (m 2 + n 2) (m 3 + n 3) v
        have h2 := pairCLM_apply (m 0) (m 1) (m 2) (m 3) v
        have h3 := pairCLM_apply (n 0) (n 1) (n 2) (n 3) v
        fin_cases i
        · show pairCLM (m 0 + n 0) (m 1 + n 1) (m 2 + n 2) (m 3 + n 3) v 0 = pairCLM (m 0) (m 1) (m 2) (m 3) v 0 + pairCLM (n 0) (n 1) (n 2) (n 3) v 0
          rw [h1.1, h2.1, h3.1]; ring
        · show pairCLM (m 0 + n 0) (m 1 + n 1) (m 2 + n 2) (m 3 + n 3) v 1 = pairCLM (m 0) (m 1) (m 2) (m 3) v 1 + pairCLM (n 0) (n 1) (n 2) (n 3) v 1
          rw [h1.2, h2.2, h3.2]; ring
      map_smul' := fun s m => by
        ext v i
        have h1 := pairCLM_apply (s • m 0) (s • m 1) (s • m 2) (s • m 3) v
        have h2 := pairCLM_apply (m 0) (m 1) (m 2) (m 3) v
        simp only [Complex.real_smul] at h1
        fin_cases i
        · show pairCLM (s • m 0) (s • m 1) (s • m 2) (s • m 3) v 0 = (s : ℝ) • pairCLM (m 0) (m 1) (m 2) (m 3) v 0
          simp only [Complex.real_smul]
          rw [h1.1, h2.1]; ring
        · show pairCLM (s • m 0) (s • m 1) (s • m 2) (s • m 3) v 1 = (s : ℝ) • pairCLM (m 0) (m 1) (m 2) (m 3) v 1
          simp only [Complex.real_smul]
          rw [h1.2, h2.2]; ring }

theorem quadL_apply (m : Fin 4 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) : quadL m v 0 = m 0 * v 0 + m 1 * v 1 ∧ quadL m v 1 = m 2 * v 0 + m 3 * v 1 := pairCLM_apply (m 0) (m 1) (m 2) (m 3) v

theorem quadL_smul (m : Fin 4 → ℂ) (z : ℂ) (v : EuclideanSpace ℂ (Fin 2)) : quadL m (z • v) = z • quadL m v := (pairCLM (m 0) (m 1) (m 2) (m 3)).map_smul z v

theorem quadL_smooth {U : Set ℝ} {n : WithTop ℕ∞} {m₀ m₁ m₂ m₃ : ℝ → ℂ} (h₀ : ContDiffOn ℝ n m₀ U) (h₁ : ContDiffOn ℝ n m₁ U) (h₂ : ContDiffOn ℝ n m₂ U) (h₃ : ContDiffOn ℝ n m₃ U) :
    ContDiffOn ℝ n (fun r => quadL ![m₀ r, m₁ r, m₂ r, m₃ r]) U := by
  refine quadL.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i => ?_)
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

/-- **Two coupled equations with opposite frequencies**: started in the direction of one frequency, the solution is that oscillation times a pair that stays slow, on both sides of the start and for all `λ ≥ 1` at once. -/
theorem slow_two {U : Set ℝ} (hU : IsOpen U) {c δ : ℝ} (hδ : 0 < δ) (hI : Icc (c - δ) (c + δ) ⊆ U) {A₁ A₂ A₃ b₁ b₂ : ℝ → ℂ} {q : ℝ → ℝ} (h₁ : ContDiffOn ℝ 2 A₁ U) (h₂ : ContDiffOn ℝ 2 A₂ U) (h₃ : ContDiffOn ℝ 2 A₃ U)
    (hb₁ : ContDiffOn ℝ 1 b₁ U) (hb₂ : ContDiffOn ℝ 1 b₂ U) (hq : ContDiffOn ℝ 2 q U) (hq0 : ∀ r ∈ U, q r ≠ 0) (hsq : ∀ r ∈ U, A₁ r ^ 2 + A₂ r * A₃ r = (q r : ℂ) ^ 2) {x y : ℂ}
    (hx : A₁ c * x + A₂ c * y = q c * x) (hy : A₃ c * x - A₁ c * y = q c * y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ (θ : ℝ → ℝ) (f g : ℝ → ℂ), θ c = 0 → f c = x → g c = y → (∀ r ∈ Icc (c - δ) (c + δ), HasDerivAt θ (q r) r) →
      (∀ r ∈ Icc (c - δ) (c + δ), HasDerivAt f (Complex.I * lam * (A₁ r * f r + A₂ r * g r) + b₁ r * f r) r) → (∀ r ∈ Icc (c - δ) (c + δ), HasDerivAt g (Complex.I * lam * (A₃ r * f r - A₁ r * g r) + b₂ r * g r) r) →
        ∀ r ∈ Icc (c - δ) (c + δ), ‖f r‖ ≤ C ∧ ‖g r‖ ≤ C ∧ ‖Complex.I * lam * (A₁ r * f r + A₂ r * g r) + b₁ r * f r - Complex.I * lam * q r * f r‖ ≤ C ∧
          ‖Complex.I * lam * (A₃ r * f r - A₁ r * g r) + b₂ r * g r - Complex.I * lam * q r * g r‖ ≤ C := by
  have hcU : c ∈ U := hI ⟨by linarith, by linarith⟩
  have hqC : ContDiffOn ℝ 2 (fun r => ((q r : ℝ) : ℂ)) U := Complex.ofRealCLM.contDiff.comp_contDiffOn hq
  have hqC0 : ∀ r ∈ U, ((q r : ℝ) : ℂ) ≠ 0 := fun r hr => by exact_mod_cast hq0 r hr
  have hinv : ContDiffOn ℝ 2 (fun r => (2 * ((q r : ℝ) : ℂ))⁻¹) U := (contDiffOn_const.mul hqC).inv fun r hr => mul_ne_zero two_ne_zero (hqC0 r hr)
  let P : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) := fun r =>
    quadL ![1 / 2 + A₁ r * (2 * ((q r : ℝ) : ℂ))⁻¹, A₂ r * (2 * ((q r : ℝ) : ℂ))⁻¹, A₃ r * (2 * ((q r : ℝ) : ℂ))⁻¹, 1 / 2 - A₁ r * (2 * ((q r : ℝ) : ℂ))⁻¹]
  let B : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) := fun r => quadL ![b₁ r, 0, 0, b₂ r]
  have hP : ContDiffOn ℝ 2 P U := quadL_smooth (contDiffOn_const.add (h₁.mul hinv)) (h₂.mul hinv) (h₃.mul hinv) (contDiffOn_const.sub (h₁.mul hinv))
  have hB : ContDiffOn ℝ 1 B U := quadL_smooth hb₁ contDiffOn_const contDiffOn_const hb₂
  have Pa : ∀ r v, P r v 0 = (1 / 2 + A₁ r * (2 * ((q r : ℝ) : ℂ))⁻¹) * v 0 + A₂ r * (2 * ((q r : ℝ) : ℂ))⁻¹ * v 1 ∧ P r v 1 = A₃ r * (2 * ((q r : ℝ) : ℂ))⁻¹ * v 0 + (1 / 2 - A₁ r * (2 * ((q r : ℝ) : ℂ))⁻¹) * v 1 := fun r v => quadL_apply _ v
  have Ba : ∀ r v, B r v 0 = b₁ r * v 0 ∧ B r v 1 = b₂ r * v 1 := fun r v => by
    obtain ⟨e1, e2⟩ := quadL_apply ![b₁ r, 0, 0, b₂ r] v
    exact ⟨e1.trans (by simp), e2.trans (by simp)⟩
  have hPP : ∀ r ∈ U, ∀ v, P r (P r v) = P r v := fun r hr v => by
    have h0 := hqC0 r hr
    have hs := hsq r hr
    have e : A₁ r * (2 * ((q r : ℝ) : ℂ))⁻¹ * (A₁ r * (2 * ((q r : ℝ) : ℂ))⁻¹) + A₂ r * (2 * ((q r : ℝ) : ℂ))⁻¹ * (A₃ r * (2 * ((q r : ℝ) : ℂ))⁻¹) = 1 / 4 := by
      field_simp
      linear_combination 4 * hs
    ext i
    fin_cases i
    · show P r (P r v) 0 = P r v 0
      rw [(Pa r (P r v)).1, (Pa r v).1, (Pa r v).2]
      linear_combination (v 0) * e
    · show P r (P r v) 1 = P r v 1
      rw [(Pa r (P r v)).2, (Pa r v).1, (Pa r v).2]
      linear_combination (v 1) * e
  have hPx : P c !₂[x, y] = !₂[x, y] := by
    have h0 := hqC0 c hcU
    ext i
    fin_cases i
    · show P c !₂[x, y] 0 = x
      rw [(Pa c _).1]
      show (1 / 2 + A₁ c * (2 * ((q c : ℝ) : ℂ))⁻¹) * x + A₂ c * (2 * ((q c : ℝ) : ℂ))⁻¹ * y = x
      field_simp
      linear_combination hx
    · show P c !₂[x, y] 1 = y
      rw [(Pa c _).2]
      show A₃ c * (2 * ((q c : ℝ) : ℂ))⁻¹ * x + (1 / 2 - A₁ c * (2 * ((q c : ℝ) : ℂ))⁻¹) * y = y
      field_simp
      linear_combination hy
  obtain ⟨C, hC, H⟩ := slow_both hU hδ hI hP hB (hq.of_le (by norm_num)) hq0 hPP (fun r z v => quadL_smul _ z v) (fun r z v => quadL_smul _ z v) hPx
  refine ⟨C, hC, fun lam hlam θ f g hθ0 hf0 hg0 hθ hf hg r hr => ?_⟩
  let R' : ℝ → EuclideanSpace ℂ (Fin 2) := fun r => !₂[Complex.I * lam * (A₁ r * f r + A₂ r * g r) + b₁ r * f r, Complex.I * lam * (A₃ r * f r - A₁ r * g r) + b₂ r * g r]
  have hR : ∀ r ∈ Icc (c - δ) (c + δ), HasDerivAt (fun r => (!₂[f r, g r] : EuclideanSpace ℂ (Fin 2))) (R' r) r := fun r hr => by
    have h : HasDerivAt (fun r => ![f r, g r]) ![Complex.I * lam * (A₁ r * f r + A₂ r * g r) + b₁ r * f r, Complex.I * lam * (A₃ r * f r - A₁ r * g r) + b₂ r * g r] r := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hf r hr
      · exact hg r hr
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r h)
  obtain ⟨n1, n2⟩ := H lam hlam θ (fun r => !₂[f r, g r]) R' hθ0 (by rw [hf0, hg0]) hθ hR (fun r hr => by
    have h0 := hqC0 r (hI hr)
    ext i
    fin_cases i
    · show Complex.I * lam * (A₁ r * f r + A₂ r * g r) + b₁ r * f r = (Complex.I * lam * q r) * (2 * P r !₂[f r, g r] 0 - f r) + B r !₂[f r, g r] 0
      rw [(Pa r _).1, (Ba r _).1]
      show _ = (Complex.I * lam * q r) * (2 * ((1 / 2 + A₁ r * (2 * ((q r : ℝ) : ℂ))⁻¹) * f r + A₂ r * (2 * ((q r : ℝ) : ℂ))⁻¹ * g r) - f r) + b₁ r * f r
      field_simp
      ring
    · show Complex.I * lam * (A₃ r * f r - A₁ r * g r) + b₂ r * g r = (Complex.I * lam * q r) * (2 * P r !₂[f r, g r] 1 - g r) + B r !₂[f r, g r] 1
      rw [(Pa r _).2, (Ba r _).2]
      show _ = (Complex.I * lam * q r) * (2 * (A₃ r * (2 * ((q r : ℝ) : ℂ))⁻¹ * f r + (1 / 2 - A₁ r * (2 * ((q r : ℝ) : ℂ))⁻¹) * g r) - g r) + b₂ r * g r
      field_simp
      ring) r hr
  have co : ∀ (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2), ‖v i‖ ≤ ‖v‖ := fun v i => PiLp.norm_apply_le v i
  exact ⟨(co _ 0).trans n1, (co _ 1).trans n1, (co _ 0).trans n2, (co _ 1).trans n2⟩

end RH.DiracTwistor
