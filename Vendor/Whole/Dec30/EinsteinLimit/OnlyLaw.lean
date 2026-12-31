import Vendor.Whole.Dec30.EinsteinLimit.OnlyStep
import Vendor.Whole.Dec30.EinsteinLimit.OnlyCurrentKin

/-!
# The law of the current along a slow curve

`ħ Im⟨F, 𝒳 F⟩` is the current of the motion `z ↦ α + β z`, weighted with a test function `h` on the circle. **`current_law`**: along a slow curve near the path its derivative in the time is `−e^{−2t} ∫ h' ⟨k(w), w_θ⟩`, up to a constant times `errQ`:
the distance to the path, `√k`, one over the number of points, `ħ m²/ρ²`, and the part of the state that is far from the path times `1 + √(k μ)`. The constant does not depend on `ħ`, on the number of points or on the curve.

`law_algebra` is the Schrödinger equation; `XF_kinetic` and `Snap.far_energy` bound the cost of the walls, `XF_bonds` and `Snap.flux` give the main term, `XF_norm_le` the rest of the equation.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-! ## Step 4: the law of the current -/

/-- The size of the errors at one time. -/
def errQ (ħ : ℝ) (n : ℕ) (k μ ρ e : ℝ) : ℝ := ρ + √k + 1 / ((n : ℝ) + 1) + ħ * ((n : ℝ) + 1) ^ 2 / ρ ^ 2 + (1 + √(k * μ)) * (e + ħ)

/-- The number `s` of `exists_slow`. -/
def slowS (L ħ : ℝ) (n : ℕ) (σ τ : ℝ) : ℝ := ħ * ((n : ℝ) + 1) ^ 2 / L * (Real.exp (-σ) * √(8 * (τ - σ)))

/-- The elementary inequalities between the errors. -/
theorem errQ_bounds {L ħ k μ ρ e σ τ : ℝ} {n : ℕ} (hL : 0 < L) (hħ : 0 < ħ) (hx : ħ * ((n : ℝ) + 1) ^ 2 ≤ 1) (hk : 0 < k) (hk1 : k ≤ 1) (hμ : 1 ≤ μ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 1) :
    0 ≤ errQ ħ n k μ ρ e ∧ ħ ≤ errQ ħ n k μ ρ e ∧ √(k / μ) + ħ ≤ errQ ħ n k μ ρ e ∧ e + (√(k / μ) + ħ) ≤ errQ ħ n k μ ρ e ∧ ρ + 1 / ((n : ℝ) + 1) ≤ errQ ħ n k μ ρ e ∧ ħ * ((n : ℝ) + 1) ^ 2 ≤ errQ ħ n k μ ρ e ∧
      ħ * ((n : ℝ) + 1) ^ 2 / ρ ^ 2 ≤ errQ ħ n k μ ρ e ∧
      (e + (√(k / μ) + ħ)) * (√(k * μ) + slowS L ħ n σ τ + ħ) ≤ (5 + 3 * (Real.exp (-σ) * √(8 * (τ - σ)) / L)) * errQ ħ n k μ ρ e := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = ħ * m ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = √(k / μ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = √(k * μ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-σ) * √(8 * (τ - σ)) / L := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by linarith
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hsk : 0 ≤ √k := Real.sqrt_nonneg _
  have hak : a ≤ √k := by rw [ha]; exact Real.sqrt_le_sqrt (div_le_self hk.le hμ)
  have hsk1 : √k ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hk1
  have hkk : k ≤ √k := by
    have := Real.mul_self_sqrt hk.le
    nlinarith
  have hab : a * b = k := by
    rw [ha, hb, ← Real.sqrt_mul (by positivity), show k / μ * (k * μ) = k * k by field_simp, Real.sqrt_mul_self hk.le]
  have hħx : ħ ≤ x := by rw [hxd]; exact le_mul_of_one_le_right hħ.le (one_le_pow₀ hm1)
  have hx0 : 0 < x := hħ.trans_le hħx
  have hx1 : x ≤ 1 := by rw [hxd, hm]; exact hx
  have hxρ : x ≤ x / ρ ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact mul_le_of_le_one_right hx0.le (pow_le_one₀ hρ.le hρ1)
  have hs : slowS L ħ n σ τ = x * c := by rw [slowS, hxd, hc, hm]; ring
  have hQ : errQ ħ n k μ ρ e = ρ + √k + 1 / m + x / ρ ^ 2 + (1 + b) * (e + ħ) := by rw [errQ, hxd, hm, hb]
  have h1m : 0 ≤ 1 / m := by positivity
  have hbe : e + ħ ≤ (1 + b) * (e + ħ) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hbe0 : b * (e + ħ) ≤ (1 + b) * (e + ħ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [hs, hQ, ← hm, ← ha, ← hb, ← hxd, ← hc]
  refine ⟨by positivity, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = ρ + √k + 1 / m + x / ρ ^ 2 + (1 + b) * (e + ħ) := ⟨_, rfl⟩
  rw [← hQd]
  have q1 : b * (e + ħ) ≤ Q := by linarith
  have q2 : k ≤ Q := by linarith
  have q3 : x ≤ Q := by linarith
  have q4 : (e + (a + ħ)) * (x * c + ħ) ≤ 3 * (c + 1) * x := by
    have a1 : e + (a + ħ) ≤ 3 := by linarith
    have a2 : x * c + ħ ≤ (c + 1) * x := by linarith
    calc _ ≤ 3 * ((c + 1) * x) := mul_le_mul a1 a2 (by positivity) (by norm_num)
      _ = _ := by ring
  calc _ = b * (e + ħ) + a * b + (e + (a + ħ)) * (x * c + ħ) := by ring
    _ ≤ Q + Q + 3 * (c + 1) * Q := by
      have := mul_le_mul_of_nonneg_left q3 (show 0 ≤ 3 * (c + 1) by positivity)
      rw [hab]; linarith
    _ = _ := by ring

/-- The derivative of the current, written with the Hamiltonian. -/
theorem law_algebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a e A B u v : H} {ħ r ε l : ℝ} (he : e = a + (Complex.I * (r : ℂ)) • ((A + (ε : ℂ) • B) - (l : ℂ) • u)) (h0 : (⟪u, v⟫_ℂ).re = 0) :
    2 * ħ * (⟪a, v⟫_ℂ).im = ħ * r * (2 * (⟪A, v⟫_ℂ).re) + ħ * r * ε * (2 * (⟪B, v⟫_ℂ).re) + 2 * ħ * (⟪e, v⟫_ℂ).im := by
  have ha : a = e - (Complex.I * (r : ℂ)) • ((A + (ε : ℂ) • B) - (l : ℂ) • u) := by rw [he]; abel
  have h1 : ⟪a, v⟫_ℂ = ⟪e, v⟫_ℂ + Complex.I * (r : ℂ) * (⟪A, v⟫_ℂ + (ε : ℂ) * ⟪B, v⟫_ℂ - (l : ℂ) * ⟪u, v⟫_ℂ) := by
    rw [ha, inner_sub_left, inner_smul_left, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h1]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, h0]
  ring

set_option maxHeartbeats 2000000 in
/-- **The law of the current**: along a slow curve near the path its derivative is `−e^{−2t} ∫ h' ⟨k(w), w_θ⟩`, up to the error `errQ`. -/
theorem current_law {L σ τ E ρ₁ : ℝ} (hL : 0 < L) (hστ : σ ≤ τ) (hE : 0 ≤ E) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hρ₁ : 0 < ρ₁)
    (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U) (α β : ℝ) (h : Test L) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ {κ : Type*} {T : WaveSystem κ} {ħ k μ ρ t e : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {F F' : ℝ → Core (n + 1)}, t ∈ Icc σ τ → 1 ≤ n → 0 < ħ →
      ħ * ((n : ℝ) + 1) ^ 2 ≤ 1 → 0 < k → k ≤ 1 → 1 ≤ μ → 0 < ρ → ρ ≤ ρ₀ → Slow T L ħ n σ τ V y k μ (slowS L ħ n σ τ) ħ E F F' → ‖y‖ = 1 →
        ‖indV (measurableSet_far (ρ / 2) (smp' L n w t)) (V t σ y)‖ ≤ e → e ≤ 1 →
          |2 * ħ * (⟪cv none (F' t), XF hχ α β (wts L n h) (F t)⟫_ℂ).im + Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤ C * errQ ħ n k μ ρ e := by
  obtain ⟨H, hH0, hH⟩ := test_bound hL h
  obtain ⟨A₀, hA₀, hA⟩ := slab_bound (L := L) (f := fun t θ => (w (t, θ)).im) (Complex.continuous_im.comp_continuousOn hw.cont)
  obtain ⟨C₆, ρ₂, hC₆, hρ₂, h6⟩ := Snap.flux hL hστ hw hχ (fun t ht θ => hU t ht θ _ (by simp [hρ₁.le])) α β h
  obtain ⟨C₅, hC₅, h5⟩ := Snap.far_energy (A := A₀ + 1) (by linarith) hL
  obtain ⟨C₄, hC₄, h4⟩ := XF_kinetic hχ α β
  obtain ⟨C₃, hC₃, h3⟩ := XF_norm_le hχ α β
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-σ) * √(8 * (τ - σ)) / L := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = 2 * (5 + 3 * c) + C₅ := ⟨_, rfl⟩
  have hCe0 : 0 ≤ Ce := by rw [hCe]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = √(2 * L * (E + 1)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ Real.sqrt_nonneg _
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-2 * σ) := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ Real.exp_pos _
  refine ⟨C₄ * H * (Ce + 1 / (2 * L)) + X * (C₆ * ((1 + (E + 1)) + 1 + Ce + 2)) + 2 * C₃ * H * (R + 1), min 1 (min ρ₁ ρ₂), by positivity, by positivity,
    fun {κ T ħ k μ ρ t e n V y F F'} ht hn hħ hx hk hk1 hμ hρ hρρ hS hy he he1 => ?_⟩
  have hρ1 : ρ ≤ 1 := hρρ.trans (min_le_left _ _)
  have hρ₁' : ρ ≤ ρ₁ := hρρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₂' : ρ ≤ ρ₂ := hρρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = errQ ħ n k μ ρ e := ⟨_, rfl⟩
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := errQ_bounds (L := L) (σ := σ) (τ := τ) hL hħ hx hk hk1 hμ hρ hρ1 he0 he1
  rw [← hQ] at q0 q1 q2 q3 q4 q5 q6 q7 ⊢
  rw [← hm] at q4 q5 q6 hx
  rw [← hc] at q7
  have hħ1 : ħ ≤ 1 := by
    have : ħ ≤ ħ * m ^ 2 := le_mul_of_one_le_right hħ.le (one_le_pow₀ hm1)
    linarith
  have hsnap := Slow.snap hL hħ hS ht (smp' L n w t) ρ he
  have hd := dens₀_pos hL n
  have hdm : dens₀ L n = m / (2 * L) := by rw [dens₀, hm]
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = e + (√(k / μ) + ħ) := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by rw [hf]; positivity
  rw [← hf] at hsnap q3 q7
  have hqA : ∀ j, |(smp' L n w t j).im| ≤ A₀ + 1 := fun j => (hA t ht _ (site_mem hL j)).trans (by linarith)
  -- the energies far from the path
  have hfar := h5 hsnap hħ hρ hρ1 hf0 hqA
  obtain ⟨Kf, hKf⟩ : ∃ v : ℝ, v = ħ ^ 2 * dens₀ L n * ∑ j, ∫ z in far ρ (smp' L n w t), grad2 (F t) j z ∂muN (n + 1) := ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ : ∃ v : ℝ, v = dens₀ L n * Real.exp (-2 * t) * ∫ z in far ρ (smp' L n w t), coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := ⟨_, rfl⟩
  rw [← hKf, ← hPf, ← hm] at hfar
  have hFm := measurableSet_far ρ (smp' L n w t)
  have hKf0 : 0 ≤ Kf := hKf ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => setIntegral_nonneg hFm fun z _ => g2_nonneg _ j z)
  have hPf0 : 0 ≤ Pf := hPf ▸ mul_nonneg (by positivity) (setIntegral_nonneg hFm fun z _ => VF_nonneg _ z)
  have hEn : Kf + Pf ≤ Ce * Q := by
    have a1 : ħ ^ 2 * m ^ 2 / ρ ^ 2 ≤ Q := by
      refine le_trans ?_ q6
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ħ ^ 2 * m ^ 2 = ħ * (ħ * m ^ 2) := by ring
        _ ≤ 1 * (ħ * m ^ 2) := mul_le_mul_of_nonneg_right hħ1 (by positivity)
        _ = _ := one_mul _
    have a2 := mul_le_mul_of_nonneg_left a1 hC₅
    rw [hCe]; linarith
  -- the derivative
  obtain ⟨ev, hev⟩ : ∃ ev : HN (n + 1), ev = cv none (F' t) + (Complex.I * (rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℂ)) • (hamF (eps (gRen (fun _ _ => 1) ħ) n t) (F t) - (lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) : ℂ) • cv none (F t)) := ⟨_, rfl⟩
  have hevn : ‖ev‖ ≤ ħ := hev ▸ hS.eqn t ht
  obtain ⟨v, hv⟩ : ∃ v : HN (n + 1), v = XF hχ α β (wts L n h) (F t) := ⟨_, rfl⟩
  have hre : (⟪cv none (F t), v⟫_ℂ).re = 0 := by
    have a1 := congrArg Complex.re (XF_anti hχ α β (wts L n h) (F t) (F t))
    rw [← hv, Complex.neg_re, ← inner_conj_symm (𝕜 := ℂ) v, Complex.conj_re] at a1
    linarith
  have halg := law_algebra (ħ := ħ) hev hre
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ ^ 2 * dens₀ L n := by rw [gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  have hrε : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * eps (gRen (fun _ _ => 1) ħ) n t = dens₀ L n * Real.exp (-2 * t) := by rw [hr, hε]; field_simp
  rw [hrε, hr] at halg
  have hbonds := XF_bonds hχ α β (wts L n h) (F t)
  rw [← hv] at hbonds
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ)) := ⟨_, rfl⟩
  have hbt : dens₀ L n * (2 * (⟪∑ j, RootIILimit.bv (F t) j, v⟫_ℂ).re) = -∫ z, bt L n χ α β h z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := by
    rw [hbonds, mul_neg, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [bt]; ring)
  have hflux := h6 ht hsnap hn hρ hρ₂' (show 0 ≤ E + ħ by positivity)
  rw [← hI, ← hPf, ← hm] at hflux
  have hHw : ∀ j, |wts L n h j| ≤ H := fun j => hH _
  -- the kinetic part
  have hkin : |ħ ^ 2 * dens₀ L n * (2 * (⟪∑ i, lv i (F t), v⟫_ℂ).re)| ≤ C₄ * H * (Ce + 1 / (2 * L)) * Q := by
    have a1 := h4 T (n + 1) (wts L n h) H hHw (F t) (hS.mem_span t)
    rw [← hv, e0] at a1
    have a2 : ∑ j, ∫ z in {z : Fin (n + 1) → ℍ | (z j : ℂ) ∉ U}, grad2 (F t) j z ∂muN (n + 1) ≤ ∑ j, ∫ z in far ρ (smp' L n w t), grad2 (F t) j z ∂muN (n + 1) := by
      refine Finset.sum_le_sum fun j _ => setIntegral_mono_set (int_grad2 _ j).integrableOn (ae_of_all _ fun z => g2_nonneg _ j z) (LE.le.eventuallyLE fun z hz => ⟨j, ?_⟩)
      by_contra hcon
      exact hz (hU t ht _ _ ((not_le.1 hcon).le.trans hρ₁'))
    have a3 : ‖cv none (F t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hsnap.unit
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ħ ^ 2 * dens₀ L n by positivity)]
    calc _ ≤ ħ ^ 2 * dens₀ L n * (C₄ * H * (∑ j, ∫ z in far ρ (smp' L n w t), grad2 (F t) j z ∂muN (n + 1) + m * 1)) := by
          refine mul_le_mul_of_nonneg_left (a1.trans ?_) (by positivity)
          gcongr
      _ = C₄ * H * (Kf + ħ * (ħ * m ^ 2) / (2 * L)) := by rw [hKf, hdm]; ring
      _ ≤ C₄ * H * (Ce * Q + 1 * Q / (2 * L)) := by
          have : Kf ≤ Ce * Q := by linarith
          gcongr
      _ = _ := by ring
  -- the rest of the equation
  have hrest : |2 * ħ * (⟪ev, v⟫_ℂ).im| ≤ 2 * C₃ * H * (R + 1) * Q := by
    have a1 := h3 (n + 1) (wts L n h) H hHw (F t)
    rw [← hv, e0] at a1
    obtain ⟨sg, hsg⟩ : ∃ s : ℝ, s = ∑ j, ∫ z, grad2 (F t) j z ∂muN (n + 1) := ⟨_, rfl⟩
    rw [← hsg] at a1
    have a2 : ħ * √sg ≤ R := by
      have b1 := hsnap.kin
      rw [← hsg, hdm] at b1
      have hs0 : 0 ≤ sg := hsg ▸ sum_grad2_nonneg _
      rw [hR, ← Real.sqrt_sq hħ.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have b2 : ħ ^ 2 * sg ≤ ħ ^ 2 * sg * m := le_mul_of_one_le_right (by positivity) hm1
      have b3 : ħ ^ 2 * (m / (2 * L)) * sg = ħ ^ 2 * sg * m / (2 * L) := by ring
      rw [b3, div_le_iff₀ (by positivity)] at b1
      nlinarith
    have a3 : |(⟪ev, v⟫_ℂ).im| ≤ ħ * (C₃ * H * m * (√sg + 1)) := (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul hevn (a1.trans (by gcongr; exact hsnap.unit)) (norm_nonneg _) hħ.le))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * ħ by positivity)]
    calc _ ≤ 2 * ħ * (ħ * (C₃ * H * m * (√sg + 1))) := mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = 2 * C₃ * H * (ħ * √sg + ħ) * (ħ * m) := by ring
      _ ≤ 2 * C₃ * H * (R + 1) * (ħ * m ^ 2) := by gcongr; exact le_self_pow₀ hm1 two_ne_zero
      _ ≤ _ := mul_le_mul_of_nonneg_left q5 (by positivity)
  -- the bonds
  have hbond : |Real.exp (-2 * t) * (∫ z, bt L n χ α β h z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) - I)| ≤ X * (C₆ * ((1 + (E + 1)) + 1 + Ce + 2)) * Q := by
    have a1 : 1 - ‖cv none (F t)‖ ^ 2 ≤ 2 * Q := by
      have b1 := hS.near t ht
      have b2 : ‖V t σ y‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hy]
      have b3 := norm_sub_norm_le (V t σ y) (cv none (F t))
      rw [norm_sub_rev, b2] at b3
      have b4 := hsnap.unit
      nlinarith [norm_nonneg (cv none (F t))]
    have a2 : (ρ + 1 / m) * (1 + (E + ħ)) ≤ (1 + (E + 1)) * Q := by
      calc _ ≤ Q * (1 + (E + 1)) := by gcongr
        _ = _ := mul_comm _ _
    have a3 : (ρ + 1 / m) * (1 + (E + ħ)) + f + Pf + (1 - ‖cv none (F t)‖ ^ 2) ≤ ((1 + (E + 1)) + 1 + Ce + 2) * Q := by linarith
    have a4 : Real.exp (-2 * t) ≤ X := hX ▸ Real.exp_le_exp.2 (by linarith [ht.1])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ X * (C₆ * (((1 + (E + 1)) + 1 + Ce + 2) * Q)) := mul_le_mul a4 (hflux.trans (mul_le_mul_of_nonneg_left a3 hC₆)) (abs_nonneg _) hX0.le
      _ = _ := by ring
  rw [← hv, ← hI, halg]
  have e1 : ħ ^ 2 * dens₀ L n * (2 * (⟪∑ i, lv i (F t), v⟫_ℂ).re) + dens₀ L n * Real.exp (-2 * t) * (2 * (⟪∑ j, RootIILimit.bv (F t) j, v⟫_ℂ).re) + 2 * ħ * (⟪ev, v⟫_ℂ).im + Real.exp (-2 * t) * I =
      ħ ^ 2 * dens₀ L n * (2 * (⟪∑ i, lv i (F t), v⟫_ℂ).re) - Real.exp (-2 * t) * (∫ z, bt L n χ α β h z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) - I) + 2 * ħ * (⟪ev, v⟫_ℂ).im := by
    linear_combination Real.exp (-2 * t) * hbt
  rw [e1]
  calc _ ≤ |ħ ^ 2 * dens₀ L n * (2 * (⟪∑ i, lv i (F t), v⟫_ℂ).re)| + |Real.exp (-2 * t) * (∫ z, bt L n χ α β h z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) - I)| + |2 * ħ * (⟪ev, v⟫_ℂ).im| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.errQ_bounds
#print axioms RH.GravityLaw.EinsteinLimit.current_law
