import Vendor.Whole.Dec31.MixConverse.Avg
import Vendor.Whole.Dec30.EinsteinLimit.VacMom

/-!
# Cut and move, move and cut

Third file of the converse for mixtures.

* `cc_bound`: in the units of the classical lattice the commutator of `Cut.lean`, on slow curves, is at most `C (κ + errQ/κ)`, where the error `errQ` contains the part `e` of the state that is where the gradient of the cut-off lives.
* **`cut_move`**: so `V t σ (G x)` is near `G (V t σ x)`.
* `cut_energy`: the piece `G F` has bounded energy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MixConverse

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

/-- A continuous function with values in `[0, 1]`, as a factor. -/
def bcf {N : ℕ} (f : (Fin N → ℍ) → ℝ) (hf : Continuous f) (h : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : (Fin N → ℍ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => ((f z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hf) 1 fun z => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h z).1]; exact (h z).2

section
variable {N : ℕ} {f : (Fin N → ℍ) → ℝ} {hf : Continuous f} {h : ∀ z, 0 ≤ f z ∧ f z ≤ 1}
theorem bcf_le (z : Fin N → ℍ) : ‖bcf f hf h z‖ ≤ 1 := by
  show ‖((f z : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (h z).1]; exact (h z).2
theorem bcf_conj (z : Fin N → ℍ) : conj (bcf f hf h z) = bcf f hf h z := Complex.conj_ofReal _
theorem bcf_ae (x : HN N) : (mulOp (bcf f hf h) x : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((f z : ℝ) : ℂ) * x z := mulOp_ae _ _
end

namespace CutD
variable {N : ℕ} {G : (Fin N → ℂ) → ℝ} {ϑ : (Fin N → ℍ) → ℝ} {K p : ℝ}
/-- The factor as an operator. -/
def W (h : CutD G ϑ K p) : (Fin N → ℍ) →ᵇ ℂ := bcf (fun z => G (cz z)) (cont_G h.fac) h.mem
/-- Its square. -/
def W2 (h : CutD G ϑ K p) : (Fin N → ℍ) →ᵇ ℂ := bcf (fun z => G (cz z) ^ 2) ((cont_G h.fac).pow 2) fun z => ⟨sq_nonneg _, pow_le_one₀ (h.mem z).1 (h.mem z).2⟩
/-- The cut-off where the gradient lives. -/
def Θ (h : CutD G ϑ K p) : (Fin N → ℍ) →ᵇ ℂ := bcf ϑ h.cont fun z => ⟨h.nonneg z, h.le_one z⟩
theorem inner_W2 (h : CutD G ϑ K p) (x : HN N) : ⟪x, mulOp h.W2 x⟫_ℂ = ((‖mulOp h.W x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : mulOp h.W2 x = mulOp h.W (mulOp h.W x) := by
    refine Lp.ext ?_
    filter_upwards [mulOp_ae h.W2 x, mulOp_ae h.W (mulOp h.W x), mulOp_ae h.W x] with z a b c
    rw [a, b, c, ← mul_assoc]
    congr 1
    show (((G (cz z)) ^ 2 : ℝ) : ℂ) = ((G (cz z) : ℝ) : ℂ) * ((G (cz z) : ℝ) : ℂ)
    push_cast; ring
  rw [h1, mul_side (w := h.W) (fun z => bcf_conj z), inner_self_eq_norm_sq_to_K]; push_cast; rfl
end CutD

theorem dens_eq {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (n : ℕ) (t : ℝ) : rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ * dens₀ L n := by rw [gRen_rate n (by simpa using hħ) hL, dens₀]; ring

set_option maxHeartbeats 1600000 in
/-- **The commutator on slow curves.** -/
theorem cc_bound {L σ τ E P : ℝ} (hL : 0 < L) (hE : 0 ≤ E) (hP : 0 ≤ P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ₀ : Type*} {T : WaveSystem κ₀} {ħ κ μ μ' K : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {x y : HN (n + 1)} {A A' B B' : ℝ → Core (n + 1)}
    {G₀ : (Fin (n + 1) → ℂ) → ℝ} {ϑ : (Fin (n + 1) → ℍ) → ℝ} (h₀ : CutD G₀ ϑ K (P / ((n + 1 : ℕ) : ℝ))) {G : (Fin (n + 1) → ℂ) → ℝ} {K' : ℝ}, Fac G K' → (∀ k z, |Fac.gc G k z| ≤ P / ((n + 1 : ℕ) : ℝ) * ϑ z) → 0 < ħ → ħ * ((n : ℝ) + 1) ^ 2 ≤ 1 →
      0 < κ → κ ≤ 1 → 1 ≤ μ' → Slow T L ħ n σ τ V y (κ ^ 4) μ (slowS L ħ n σ τ) ħ E A A' → Slow T L ħ n σ τ V x (κ ^ 4) μ' (slowS L ħ n σ τ) ħ E B B' → ∀ t ∈ Icc σ τ, ∀ e : ℝ, e ≤ 1 →
        ‖mulOp h₀.Θ (V t σ x)‖ ≤ e → rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * (‖CC G (A t) (B t)‖ + ‖CC G (B t) (A t)‖) ≤ C * (κ + errQ ħ n (κ ^ 4) μ' (κ ^ 2) e / κ) := by
  obtain ⟨C', hC'⟩ : ∃ C', C' = 5 + 3 * (Real.exp (-σ) * √(8 * (τ - σ)) / L) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  refine ⟨P / (2 * √L) * (2 * C' + 4 * P ^ 2 / L + 1 + (1 + (E + 1))), by positivity, fun {κ₀ T ħ κ μ μ' K n V x y A A' B B' G₀ ϑ} h₀ {G K'} hG hgG hħ hm hκ hκ1 hμ' hA hB t ht e he1 he => ?_⟩
  obtain ⟨wΘ, hwΘ⟩ : ∃ wΘ, wΘ = h₀.Θ := ⟨_, rfl⟩
  have wΘ1 : ∀ z, ‖wΘ z‖ ≤ 1 := fun z => by rw [hwΘ]; exact bcf_le z
  have wΘa : ∀ z, wΘ z = ((ϑ z : ℝ) : ℂ) := fun z => by rw [hwΘ]; rfl
  rw [← hwΘ] at he
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hmd]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have hcast : ((n + 1 : ℕ) : ℝ) = m := by rw [hmd]; push_cast; rfl
  have hħ1 : ħ ≤ 1 := by rw [← hmd] at hm; nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hm1) hħ.le]
  obtain ⟨d, hd⟩ : ∃ d, d = dens₀ L n := ⟨_, rfl⟩
  have hdm : d = m / (2 * L) := by rw [hd, hmd, dens₀]
  have hd0 : 0 < d := by rw [hdm]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = errQ ħ n (κ ^ 4) μ' (κ ^ 2) e := ⟨_, rfl⟩
  obtain ⟨q0, q1, -, q3, -, -, -, q7⟩ := errQ_bounds (σ := σ) (τ := τ) (k := κ ^ 4) (μ := μ') (ρ := κ ^ 2) hL hħ hm (by positivity) (pow_le_one₀ hκ.le hκ1) hμ' (by positivity) (pow_le_one₀ hκ.le hκ1) he0 he1
  rw [← hq] at q0 q1 q3 q7 ⊢
  rw [← hC'] at q7
  have sA := hA.snap hL hħ ht (fun _ => 0) 1 (e := ‖V t σ y‖) (norm_ind_le _ _)
  have sB := hB.snap hL hħ ht (fun _ => 0) 1 (e := ‖V t σ x‖) (norm_ind_le _ _)
  have kA := sA.kin
  have kB := sB.ham
  have nA := sA.unit
  have nB := sB.unit
  rw [← hd] at kA kB
  obtain ⟨S, hS⟩ : ∃ S, S = √(κ ^ 4 * μ') + slowS L ħ n σ τ + ħ := ⟨_, rfl⟩
  rw [← hS] at kB q7
  obtain ⟨f, hf⟩ : ∃ f, f = e + (√(κ ^ 4 / μ') + ħ) := ⟨_, rfl⟩
  rw [← hf] at q3 q7
  have hS0 : 0 ≤ S := le_trans (by positivity) kB
  have hf0 : 0 ≤ f := by rw [hf]; positivity
  -- the part of `B` where the gradient lives
  have mB : ‖mulOp wΘ (cv none (B t))‖ ≤ f := by
    have e1 : mulOp wΘ (cv none (B t)) = mulOp wΘ (V t σ x) + mulOp wΘ (cv none (B t) - V t σ x) := by rw [← map_add]; congr 1; abel
    rw [e1, hf]
    exact (norm_add_le _ _).trans (add_le_add he ((mul_le_one wΘ1 _).trans (hB.near t ht)))
  have mB1 : ‖mulOp wΘ (cv none (B t))‖ ≤ 1 := (mul_le_one wΘ1 _).trans nB
  have aΘ : (mulOp wΘ (cv none (B t)) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => ((ϑ z : ℝ) : ℂ) * (B t).1 (cz z) := by
    filter_upwards [mulOp_ae wΘ (cv none (B t)), cv_ae none (B t)] with z a b; rw [a, b, wΘa]; rfl
  obtain ⟨iB, jB⟩ := norm_sq_int aΘ
  have eB : ∀ z, ‖((ϑ z : ℝ) : ℂ) * (B t).1 (cz z)‖ ^ 2 = ϑ z ^ 2 * ‖(B t).1 (cz z)‖ ^ 2 := fun z => by rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [eB] at iB jB
  -- its kinetic energy
  obtain ⟨T₁, hT, hT2, hTg⟩ := h₀.facT
  have iX : ∀ i, Integrable (fun z => ϑ z ^ 2 * grad2 (B t) i z) (muN (n + 1)) := fun i => by simpa only [hT2] using hT.integrable_mul (Fac.integrable_grad2 (B t) i)
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ∫ z, ϑ z ^ 2 * grad2 (B t) i z ∂muN (n + 1) := ⟨_, rfl⟩
  have aM : (mulOp wΘ (mulOp wΘ (cv none (B t))) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => (T₁ (cz z) : ℂ) * (B t).1 (cz z) := by
    filter_upwards [mulOp_ae wΘ (mulOp wΘ (cv none (B t))), aΘ] with z a b
    rw [a, b, hT2, ← mul_assoc]; congr 1
    rw [wΘa]; push_cast; ring
  have hfe := far_en hT (show 0 ≤ Real.exp (-2 * t) / ħ ^ 2 by positivity) hT2 hTg (B t) aM
  rw [← hX, hcast] at hfe
  have hXb : ħ ^ 2 * d * X ≤ (2 * C' + 4 * P ^ 2 / L) * q := by
    have h1 : ‖mulOp wΘ (mulOp wΘ (cv none (B t)))‖ ≤ f := (mul_le_one wΘ1 _).trans mB
    have h2 : ħ ^ 2 * d * (‖mulOp wΘ (mulOp wΘ (cv none (B t)))‖ * ‖hamF (Real.exp (-2 * t) / ħ ^ 2) (B t)‖) ≤ C' * q := by
      calc _ = ‖mulOp wΘ (mulOp wΘ (cv none (B t)))‖ * (ħ ^ 2 * d * ‖hamF (Real.exp (-2 * t) / ħ ^ 2) (B t)‖) := by ring
        _ ≤ f * S := mul_le_mul h1 kB (by positivity) hf0
        _ ≤ _ := q7
    have h3 : ħ ^ 2 * d * (m * (4 * (P / m) ^ 2 * ‖cv none (B t)‖ ^ 2)) ≤ 2 * P ^ 2 / L * q := by
      have e1 : ħ ^ 2 * d * (m * (4 * (P / m) ^ 2 * ‖cv none (B t)‖ ^ 2)) = 2 * P ^ 2 / L * (ħ * ħ * ‖cv none (B t)‖ ^ 2) := by rw [hdm]; field_simp; ring
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h4 : ‖cv none (B t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nB
      nlinarith [mul_le_mul hħ1 h4 (by positivity) zero_le_one]
    have h5 := mul_le_mul_of_nonneg_left hfe (show 0 ≤ ħ ^ 2 * d by positivity)
    have e2 : 4 * P ^ 2 / L = 2 * (2 * P ^ 2 / L) := by ring
    rw [e2]; nlinarith
  -- the two products
  have hsd : 0 < √d := Real.sqrt_pos.2 hd0
  have hsd2 : √d ^ 2 = d := Real.sq_sqrt hd0.le
  have hsL : 0 < √L := Real.sqrt_pos.2 hL
  have hsL2 : √L ^ 2 = L := Real.sq_sqrt hL.le
  have hpre : ħ * d * (P / m * √(2 * m) / 2) = ħ * √d * (P / (2 * √L)) := by
    have e1 : √(2 * m) = 2 * (√L * √d) := by
      rw [show 2 * m = (2 * (√L * √d)) ^ 2 by rw [mul_pow, mul_pow, hsL2, hsd2, hdm]; field_simp]
      exact Real.sqrt_sq (by positivity)
    have e2 : m = 2 * L * d := by rw [hdm]; field_simp
    rw [e1, e2]; field_simp
    rw [hsL2]
  have hrt := dens_eq hL hħ n t
  rw [← hd] at hrt
  have sqS : ∀ (F : Core (n + 1)) (z : Fin (n + 1) → ℍ), √(∑ i, grad2 F i z) ^ 2 = ∑ i, grad2 F i z := fun F z => Real.sq_sqrt (Finset.sum_nonneg fun i _ => g2_nonneg F i z)
  have am : ∀ {a b l : ℝ}, 0 < l → 2 * (a * b) ≤ l * a ^ 2 + b ^ 2 / l := fun {a b l} hl => by
    have h1 : l * a ^ 2 + b ^ 2 / l - 2 * (a * b) = (l * a - b) ^ 2 / l := by field_simp; ring
    have h2 : 0 ≤ (l * a - b) ^ 2 / l := by positivity
    linarith
  have c1 := C_le hG (lam := κ / (ħ * √d)) (show 0 ≤ P / ((n + 1 : ℕ) : ℝ) by positivity) (by positivity) h₀.nonneg hgG (A t) (B t) (int_F (A t)) (b := fun z => ϑ z ^ 2 * ∑ i, grad2 (B t) i z)
    (by simp only [Finset.mul_sum]; exact integrable_finsetSum _ fun i _ => iX i) (fun z => by
      have := am (a := ‖(A t).1 (cz z)‖) (b := ϑ z * √(∑ i, grad2 (B t) i z)) (l := κ / (ħ * √d)) (by positivity)
      rw [mul_pow, sqS] at this
      rw [mul_assoc]; exact this)
  have c2 := C_le hG (lam := 1 / (κ * (ħ * √d))) (show 0 ≤ P / ((n + 1 : ℕ) : ℝ) by positivity) (by positivity) h₀.nonneg hgG (B t) (A t) jB (b := fun z => ∑ i, grad2 (A t) i z)
    (integrable_finsetSum _ fun i _ => int_grad2 (A t) i) (fun z => by
      have := am (a := ϑ z * ‖(B t).1 (cz z)‖) (b := √(∑ i, grad2 (A t) i z)) (l := 1 / (κ * (ħ * √d))) (by positivity)
      rw [mul_pow, sqS] at this
      rw [mul_comm ‖(B t).1 (cz z)‖]; exact this)
  have eX : ∫ z, ϑ z ^ 2 * ∑ i, grad2 (B t) i z ∂muN (n + 1) = X := by rw [hX, ← integral_finsetSum _ fun i _ => iX i]; simp only [Finset.mul_sum]
  have eS : ∫ z, ∑ i, grad2 (A t) i z ∂muN (n + 1) = ∑ i, ∫ z, grad2 (A t) i z ∂muN (n + 1) := integral_finsetSum _ fun i _ => int_grad2 (A t) i
  rw [← norm_F_sq, eX, hcast] at c1
  rw [← iB, eS, hcast] at c2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ i, ∫ z, grad2 (A t) i z ∂muN (n + 1) := ⟨_, rfl⟩
  rw [← hY] at c2 kA
  have hc0 : 0 ≤ P / (2 * √L) := by positivity
  have r0 : 0 ≤ ħ * d := by positivity
  have f1 : ħ * d * ‖CC G (A t) (B t)‖ ≤ P / (2 * √L) * (κ * 1 + (2 * C' + 4 * P ^ 2 / L) * q / κ) := by
    refine (mul_le_mul_of_nonneg_left c1 r0).trans ?_
    have e1 : ħ * d * (P / m * √(2 * m) / 2 * (κ / (ħ * √d) * ‖cv none (A t)‖ ^ 2 + X / (κ / (ħ * √d)))) = P / (2 * √L) * (κ * ‖cv none (A t)‖ ^ 2 + ħ ^ 2 * d * X / κ) := by
      rw [← mul_assoc, hpre]; nth_rewrite 4 [← hsd2]; field_simp
    rw [e1]
    have h4 : ‖cv none (A t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nA
    gcongr
  have f2 : ħ * d * ‖CC G (B t) (A t)‖ ≤ P / (2 * √L) * (q / κ + κ * (E + 1)) := by
    refine (mul_le_mul_of_nonneg_left c2 r0).trans ?_
    have e1 : ħ * d * (P / m * √(2 * m) / 2 * (1 / (κ * (ħ * √d)) * ‖mulOp wΘ (cv none (B t))‖ ^ 2 + Y / (1 / (κ * (ħ * √d))))) = P / (2 * √L) * (‖mulOp wΘ (cv none (B t))‖ ^ 2 / κ + κ * (ħ ^ 2 * d * Y)) := by
      rw [← mul_assoc, hpre]; nth_rewrite 4 [← hsd2]; field_simp
    rw [e1]
    have h4 : ‖mulOp wΘ (cv none (B t))‖ ^ 2 ≤ q := by nlinarith [norm_nonneg (mulOp wΘ (cv none (B t)))]
    have h5 : ħ ^ 2 * d * Y ≤ E + 1 := by linarith
    gcongr
  rw [hrt, mul_add]
  refine (add_le_add f1 f2).trans ?_
  have hqk : 0 ≤ q / κ := by positivity
  have e3 : P / (2 * √L) * (κ * 1 + (2 * C' + 4 * P ^ 2 / L) * q / κ) + P / (2 * √L) * (q / κ + κ * (E + 1)) = P / (2 * √L) * ((1 + (E + 1)) * κ + (2 * C' + 4 * P ^ 2 / L + 1) * (q / κ)) := by ring
  rw [e3, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have h6 : 0 ≤ (2 * C' + 4 * P ^ 2 / L + 1) * κ := by positivity
  have h7 : 0 ≤ (1 + (E + 1)) * (q / κ) := by positivity
  nlinarith

/-- **Cut and move, or move and cut.** -/
theorem cut_move {L σ τ E P : ℝ} (hL : 0 < L) (hE : 0 ≤ E) (hP : 0 ≤ P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ₀ : Type*} {T : WaveSystem κ₀} {ħ κ μ μ' K : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {x : HN (n + 1)} {A A' B B' : ℝ → Core (n + 1)}
    {G : (Fin (n + 1) → ℂ) → ℝ} {ϑ : (Fin (n + 1) → ℍ) → ℝ} (h₀ : CutD G ϑ K (P / ((n + 1 : ℕ) : ℝ))), 0 < ħ → ħ * ((n : ℝ) + 1) ^ 2 ≤ 1 → 0 < κ → κ ≤ 1 → 1 ≤ μ → 1 ≤ μ' → ‖x‖ ≤ 1 → V σ σ = 1 →
      Slow T L ħ n σ τ V (mulOp h₀.W x) (κ ^ 4) μ (slowS L ħ n σ τ) ħ E A A' → Slow T L ħ n σ τ V x (κ ^ 4) μ' (slowS L ħ n σ τ) ħ E B B' → ∀ e : ℝ → ℝ, ContinuousOn e (Icc σ τ) → (∀ t ∈ Icc σ τ, e t ≤ 1) → (∀ t ∈ Icc σ τ, ‖mulOp h₀.Θ (V t σ x)‖ ≤ e t) →
        ∀ t ∈ Icc σ τ, ‖V t σ (mulOp h₀.W x) - mulOp h₀.W (V t σ x)‖ ≤ 2 * (κ ^ 2 + ħ) + √(8 * (κ ^ 2 + ħ) + 3 * ∫ u in σ..τ, (C * (κ + errQ ħ n (κ ^ 4) μ' (κ ^ 2) (e u) / κ) + 2 * ħ)) := by
  obtain ⟨C, hC, hcc⟩ := cc_bound (σ := σ) (τ := τ) hL hE hP
  refine ⟨C, hC, fun {κ₀ T ħ κ μ μ' K n V x A A' B B' G ϑ} h₀ hħ hm hκ hκ1 hμ hμ' hx hV hA hB e hec he1 he t ht => ?_⟩
  have hστ : σ ≤ τ := ht.1.trans ht.2
  have hσm : σ ∈ Icc σ τ := left_mem_Icc.2 hστ
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = κ ^ 2 + ħ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have dl : ∀ {ν : ℝ}, 1 ≤ ν → √(κ ^ 4 / ν) + ħ ≤ δ := fun {ν} hν => by
    have : √(κ ^ 4 / ν) ≤ κ ^ 2 := by
      rw [show κ ^ 2 = √(κ ^ 4) by rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring]; exact (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (div_le_self (by positivity) hν)
    rw [hδ]; linarith
  have nA := fun u hu => (hA.near u hu).trans (dl hμ)
  have nB := fun u hu => (hB.near u hu).trans (dl hμ')
  have hr : ∀ t, 0 ≤ rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t := fun t => by rw [dens_eq hL hħ]; exact mul_nonneg hħ.le (dens₀_pos hL n).le
  obtain ⟨bd, hbd⟩ : ∃ bd : ℝ → ℝ, bd = fun u => C * (κ + errQ ħ n (κ ^ 4) μ' (κ ^ 2) (e u) / κ) := ⟨_, rfl⟩
  have hbc : ContinuousOn bd (Icc σ τ) := by
    rw [hbd]; unfold errQ
    exact continuousOn_const.mul (continuousOn_const.add ((continuousOn_const.add (continuousOn_const.mul (hec.add continuousOn_const))).div_const _))
  have hbn : ∀ u ∈ Icc σ τ, 0 ≤ bd u + 2 * ħ := fun u hu => by
    have h1 := hcc h₀ h₀.fac h₀.grad hħ hm hκ hκ1 hμ' hA hB u hu (e u) (he1 u hu) (he u hu)
    have h2 := mul_nonneg (hr u) (add_nonneg (norm_nonneg (CC G (A u) (B u))) (norm_nonneg (CC G (B u) (A u))))
    rw [hbd]; simp only; linarith
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ u in σ..τ, (bd u + 2 * ħ) := ⟨_, rfl⟩
  have hII : IntervalIntegrable (fun u => bd u + 2 * ħ) volume σ τ := ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hστ]; exact hbc.add continuousOn_const)
  have hIt : ∫ u in σ..t, (bd u + 2 * ħ) ≤ I := by
    rw [hI]
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => hbn u (Ioc_subset_Icc_self hu))) hII
  have p1 := (slow_pair hA hB hr h₀.fac (w := h₀.W) (fun _ => rfl) bcf_le hbc (fun u hu => by rw [hbd]; exact hcc h₀ h₀.fac h₀.grad hħ hm hκ hκ1 hμ' hA hB u hu (e u) (he1 u hu) (he u hu)) ht).trans hIt
  have p2 := (slow_pair hB hB hr h₀.facSq (w := h₀.W2) (fun _ => rfl) bcf_le hbc (fun u hu => by rw [hbd]; exact hcc h₀ h₀.facSq h₀.gradSq hħ hm hκ hκ1 hμ' hB hB u hu (e u) (he1 u hu) (he u hu)) ht).trans hIt
  obtain ⟨y, hy⟩ : ∃ y, y = mulOp h₀.W x := ⟨_, rfl⟩
  have hy1 : ‖y‖ ≤ 1 := hy ▸ (mul_le_one bcf_le _).trans hx
  have aσ := nA σ hσm
  have bσ := nB σ hσm
  rw [hV] at aσ bσ
  rw [show (1 : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (mulOp h₀.W x) = y from hy.symm] at aσ
  rw [show (1 : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) x = x from rfl] at bσ
  have uA := hA.unit
  have uB := hB.unit
  have wbσ : ‖mulOp h₀.W (cv none (B σ)) - y‖ ≤ δ := by rw [hy, ← map_sub]; exact (mul_le_one bcf_le _).trans bσ
  have i1 : ‖y‖ ^ 2 - 2 * δ ≤ (⟪cv none (A σ), mulOp h₀.W (cv none (B σ))⟫_ℂ).re := by
    have e1 : ⟪cv none (A σ), mulOp h₀.W (cv none (B σ))⟫_ℂ = ⟪y, y⟫_ℂ + (⟪cv none (A σ) - y, mulOp h₀.W (cv none (B σ))⟫_ℂ + ⟪y, mulOp h₀.W (cv none (B σ)) - y⟫_ℂ) := by rw [inner_sub_left, inner_sub_right]; ring
    have e2 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    have h1 := (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm (𝕜 := ℂ) (cv none (A σ) - y) (mulOp h₀.W (cv none (B σ)))).trans (mul_le_mul aσ ((mul_le_one bcf_le _).trans (uB σ hσm)) (norm_nonneg _) hδ0))
      ((norm_inner_le_norm (𝕜 := ℂ) y (mulOp h₀.W (cv none (B σ)) - y)).trans (mul_le_mul hy1 wbσ (norm_nonneg _) zero_le_one))))
    rw [e1, Complex.add_re, e2]
    linarith [(abs_le.1 h1).1]
  have i2 : ‖mulOp h₀.W (cv none (B σ))‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * δ := by
    have h1 := norm_le_norm_add_norm_sub' (mulOp h₀.W (cv none (B σ))) y
    have h2 := (mul_le_one (w := h₀.W) bcf_le (cv none (B σ))).trans (uB σ hσm)
    nlinarith [norm_nonneg y, norm_nonneg (mulOp h₀.W (cv none (B σ)))]
  have i3 : ‖cv none (A t)‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * δ := by
    have h1 := norm_le_norm_add_norm_sub' (cv none (A t)) (V t σ y)
    have h2 := nA t ht
    rw [← hy] at h2
    rw [LinearIsometryEquiv.norm_map] at h1
    nlinarith [norm_nonneg y, norm_nonneg (cv none (A t)), uA t ht]
  have i4 : ‖mulOp h₀.W (cv none (B t))‖ ^ 2 ≤ ‖mulOp h₀.W (cv none (B σ))‖ ^ 2 + I := by
    rw [h₀.inner_W2, h₀.inner_W2, ← Complex.ofReal_sub, Complex.norm_real] at p2
    linarith [(abs_le.1 p2).2]
  have i5 : (⟪cv none (A σ), mulOp h₀.W (cv none (B σ))⟫_ℂ).re - I ≤ (⟪cv none (A t), mulOp h₀.W (cv none (B t))⟫_ℂ).re := by
    have := (Complex.abs_re_le_norm _).trans p1
    rw [Complex.sub_re] at this
    linarith [(abs_le.1 this).1]
  have i6 : ‖cv none (A t) - mulOp h₀.W (cv none (B t))‖ ^ 2 ≤ 8 * δ + 3 * I := by
    have := @norm_sub_sq ℂ _ _ _ _ (cv none (A t)) (mulOp h₀.W (cv none (B t)))
    rw [RCLike.re_to_complex] at this
    linarith
  have i7 := Real.le_sqrt_of_sq_le i6
  have e5 : V t σ (mulOp h₀.W x) - mulOp h₀.W (V t σ x) = -(cv none (A t) - V t σ (mulOp h₀.W x)) + (cv none (A t) - mulOp h₀.W (cv none (B t))) + mulOp h₀.W (cv none (B t) - V t σ x) := by rw [map_sub]; abel
  rw [hbd] at hI
  rw [e5, ← hδ, ← hI]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_neg]
  linarith [nA t ht, (mul_le_one (w := h₀.W) bcf_le (cv none (B t) - V t σ x)).trans (nB t ht)]

end RH.GravityLaw.MixConverse

#print axioms RH.GravityLaw.MixConverse.cut_move
