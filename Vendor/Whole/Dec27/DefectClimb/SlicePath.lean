import Vendor.Whole.Dec27.DefectClimb.AxisField
import Vendor.Whole.Dec23.OneBox.FluxThree

/-!
# A path of slices, and the kernel of many steps along it

Tom, 2026-12-27: "now use typical configurations to get the exponent down".

`SU(2)`, slices with sites `S` and shifts `sh`. `Near r p u`: every link of `u` is within `r` of that of `p`.

* `sAct_near`, `tAct_near`, `tAct_near_left`: the actions of slices near given ones.
* **`kernel_near`**: the transfer kernel between slices near `p` and near `p'` is at least `v^{|S|} exp (−β (sAct p + sAct p' + D(p, p') + 96 |S| r²))`, `v` the volume of the ball `r` and `D` the sum of the squared link distances.
* `kernel_square`: near `q` the kernel to `z` is at least `e^{−27 β |S| r²}` times the square of the kernel from `q` to `z`.
* **`tube`**: so the kernel of `m + 1` steps is at least the product along a path of slices.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SlicePath

open MeasureTheory StatementsV3 RH.TransferOperator RH.OneBox RH.FixedBox
open Real

/-! ### 1. The tube -/

section Tube

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : C(X × X, ℝ)}

/-- **The kernel of `m + 1` steps along a tube of sets.** -/
theorem tube (hK0 : ∀ p, 0 < K p) {k₀ k₁ V : ℝ} (h0 : 0 ≤ k₀) (h1 : 0 ≤ k₁) (hV : 0 ≤ V) (z : X) (m : ℕ) : ∀ B : ℕ → Set X, (∀ s, MeasurableSet (B s)) → (∀ s, V ≤ μ.real (B s)) →
    (∀ s, s < m → ∀ u ∈ B s, ∀ v ∈ B (s + 1), k₀ ≤ K (u, v)) → (∀ u ∈ B m, k₁ ≤ K (u, z)) → ∀ u ∈ B 0, (k₀ * V) ^ m * k₁ ≤ iter μ K m (u, z) := by
  induction m with
  | zero => intro B _ _ _ h u hu; rw [pow_zero, one_mul]; exact h u hu
  | succ m ih =>
    intro B hB hVB hstep hend u hu
    have ih' := ih (fun s => B (s + 1)) (fun s => hB _) (fun s => hVB _) (fun s hs => hstep (s + 1) (by omega)) hend
    have hc : Continuous fun v => K (u, v) * iter μ K m (v, z) := (K.continuous.comp (Continuous.prodMk_right u)).mul ((iter μ K m).continuous.comp (Continuous.prodMk_left z))
    have hi := cint μ hc
    have hn : ∀ v, 0 ≤ K (u, v) * iter μ K m (v, z) := fun v => mul_nonneg (hK0 _).le (iter_pos hK0 m _).le
    show _ ≤ ∫ v, K (u, v) * iter μ K m (v, z) ∂μ
    have hQ : 0 ≤ (k₀ * V) ^ m * k₁ := by positivity
    calc (k₀ * V) ^ (m + 1) * k₁ = V * (k₀ * ((k₀ * V) ^ m * k₁)) := by rw [pow_succ]; ring
      _ ≤ μ.real (B 1) * (k₀ * ((k₀ * V) ^ m * k₁)) := mul_le_mul_of_nonneg_right (hVB 1) (mul_nonneg h0 hQ)
      _ = ∫ _v in B 1, k₀ * ((k₀ * V) ^ m * k₁) ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ v in B 1, K (u, v) * iter μ K m (v, z) ∂μ := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn (hB 1) fun v hv =>
          mul_le_mul (hstep 0 (by omega) u hu v hv) (ih' v hv) hQ (hK0 _).le
      _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall hn)

theorem sq_integral_le {f : X → ℝ} (hf : Continuous f) : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set m := ∫ x, f x ∂μ with hm
  have i1 := cint μ (hf.pow 2)
  have i2 : Integrable (fun x => 2 * m * f x) μ := (cint μ hf).const_mul _
  have e : ∫ x, (f x - m) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - m ^ 2 := by
    have e1 : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
    have q1 := integral_add (μ := μ) (f := fun x => f x ^ 2 - 2 * m * f x) (g := fun _ => m ^ 2) (i1.sub i2) (integrable_const _)
    have q2 := integral_sub (μ := μ) (f := fun x => f x ^ 2) (g := fun x => 2 * m * f x) i1 i2
    simp only [e1]
    rw [q1, q2, integral_const_mul, ← hm]
    simp; ring
  have : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  linarith

end Tube

/-! ### 2. Slices near a slice -/

section Slices

variable {S : Type} [Fintype S] (sh : Fin 3 → S → S)

/-- Every link of `u` is within `r` of that of `p`. -/
def Near (r : ℝ) (p u : Links 2 S) : Prop := ∀ x i, sz ((p x i)⁻¹ * u x i) ≤ r

theorem plaq_eq (g : SUN 2) : plaq 2 g = sz g ^ 2 / 2 := by rw [sz_sq]; ring

variable {r : ℝ} {p p' u v : Links 2 S}

theorem split (g h : SUN 2) : h = g * (g⁻¹ * h) := by group

/-- **Four links moved by at most `r` each** move the holonomy of their plaquette by at most `4r`. -/
theorem four_near (P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ : SUN 2) (a : sz (P₁⁻¹ * Q₁) ≤ r) (b : sz (P₂⁻¹ * Q₂) ≤ r) (c : sz (P₃⁻¹ * Q₃) ≤ r) (d : sz (P₄⁻¹ * Q₄) ≤ r) :
    sz (Q₁ * Q₂ * Q₃⁻¹ * Q₄⁻¹) ≤ sz (P₁ * P₂ * P₃⁻¹ * P₄⁻¹) + 4 * r := by
  rw [split P₁ Q₁, split P₂ Q₂, split P₃ Q₃, split P₄ Q₄]
  generalize P₁⁻¹ * Q₁ = w₁ at *
  generalize P₂⁻¹ * Q₂ = w₂ at *
  generalize P₃⁻¹ * Q₃ = w₃ at *
  generalize P₄⁻¹ * Q₄ = w₄ at *
  have s1 := sz_mid_le P₁ w₁ (P₂ * w₂ * (P₃ * w₃)⁻¹ * (P₄ * w₄)⁻¹)
  have s2 := sz_mid_le (P₁ * P₂) w₂ ((P₃ * w₃)⁻¹ * (P₄ * w₄)⁻¹)
  have s3 := sz_mid_le (P₁ * P₂) w₃⁻¹ (P₃⁻¹ * (P₄ * w₄)⁻¹)
  have s4 := sz_mid_le (P₁ * P₂ * P₃⁻¹) w₄⁻¹ P₄⁻¹
  rw [sz_inv] at s3 s4
  have e1 : P₁ * w₁ * (P₂ * w₂) * (P₃ * w₃)⁻¹ * (P₄ * w₄)⁻¹ = P₁ * w₁ * (P₂ * w₂ * (P₃ * w₃)⁻¹ * (P₄ * w₄)⁻¹) := by group
  have e2 : P₁ * (P₂ * w₂ * (P₃ * w₃)⁻¹ * (P₄ * w₄)⁻¹) = P₁ * P₂ * w₂ * ((P₃ * w₃)⁻¹ * (P₄ * w₄)⁻¹) := by group
  have e3 : P₁ * P₂ * ((P₃ * w₃)⁻¹ * (P₄ * w₄)⁻¹) = P₁ * P₂ * w₃⁻¹ * (P₃⁻¹ * (P₄ * w₄)⁻¹) := by group
  have e4 : P₁ * P₂ * (P₃⁻¹ * (P₄ * w₄)⁻¹) = P₁ * P₂ * P₃⁻¹ * w₄⁻¹ * P₄⁻¹ := by group
  rw [e1]; rw [e2] at s1; rw [e3] at s2; rw [e4] at s3
  linarith

theorem sPlaq_near (h : Near r p u) (x : S) (i j : Fin 3) : sz (sPlaq sh u x i j) ≤ sz (sPlaq sh p x i j) + 4 * r :=
  four_near _ _ _ _ _ _ _ _ (h x i) (h (sh i x) j) (h (sh j x) i) (h x j)

theorem sAct_le_of (c : ℝ) (h : ∀ x i j, i < j → sz (sPlaq sh u x i j) ≤ sz (sPlaq sh p x i j) + c) (hc : 0 ≤ c) : sAct sh u ≤ 2 * sAct sh p + 3 * Fintype.card S * c ^ 2 := by
  have h1 : ∀ x i j, i < j → plaq 2 (sPlaq sh u x i j) ≤ 2 * plaq 2 (sPlaq sh p x i j) + c ^ 2 := fun x i j hij => by
    have h2 := pow_le_pow_left₀ (sz_nonneg _) (h x i j hij) 2
    rw [plaq_eq, plaq_eq]; nlinarith [sq_nonneg (sz (sPlaq sh p x i j) - c)]
  unfold sAct
  calc _ ≤ ∑ x : S, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (2 * plaq 2 (sPlaq sh p x i j) + c ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => h1 x i j (Finset.mem_filter.1 hj).2
    _ = _ := by
        have e : ∀ x : S, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (2 * plaq 2 (sPlaq sh p x i j) + c ^ 2) =
            2 * (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), plaq 2 (sPlaq sh p x i j)) + 3 * c ^ 2 := fun x => by
          simp only [Finset.sum_filter, Fin.sum_univ_three]
          norm_num [Fin.lt_def]
          ring
        rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem sAct_near (hr : 0 ≤ r) (h : Near r p u) : sAct sh u ≤ 2 * sAct sh p + 48 * Fintype.card S * r ^ 2 := by
  have := sAct_le_of sh (p := p) (u := u) (4 * r) (fun x i j _ => sPlaq_near sh h x i j) (by linarith)
  linarith [show 3 * (Fintype.card S : ℝ) * (4 * r) ^ 2 = 48 * Fintype.card S * r ^ 2 by ring]

/-- The sum of the squared distances of the links. -/
def dist2 (p p' : Links 2 S) : ℝ := ∑ x : S, ∑ i : Fin 3, sz (p' x i * (p x i)⁻¹) ^ 2

theorem tAct_near (hr : 0 ≤ r) (h : Near r p u) (h' : Near r p' v) {W : Rungs 2 S} (hW : ∀ x, sz (W x) ≤ r) : tAct sh u W v ≤ dist2 p p' + 48 * Fintype.card S * r ^ 2 := by
  have h1 : ∀ x i, plaq 2 (tPlaq sh u W v x i) ≤ sz (p' x i * (p x i)⁻¹) ^ 2 + 16 * r ^ 2 := fun x i => by
    have a := h x i
    have b := h' x i
    have c := hW x
    have d := hW (sh i x)
    have key : sz (tPlaq sh u W v x i) ≤ sz (p' x i * (p x i)⁻¹) + 4 * r := by
      unfold tPlaq
      rw [split (p x i) (u x i), split (p' x i) (v x i)]
      generalize (p x i)⁻¹ * u x i = w₁ at *
      generalize (p' x i)⁻¹ * v x i = w₂ at *
      generalize p x i = P
      generalize p' x i = P'
      generalize W x = g at *
      generalize W (sh i x) = g' at *
      have s1 := sz_mid_le 1 g (P' * w₂ * g'⁻¹ * (P * w₁)⁻¹)
      have s2 := sz_mid_le P' w₂ (g'⁻¹ * (P * w₁)⁻¹)
      have s3 := sz_mid_le P' g'⁻¹ (P * w₁)⁻¹
      have s4 := sz_mid_le P' w₁⁻¹ P⁻¹
      rw [sz_inv] at s3 s4
      have e1 : g * (P' * w₂) * g'⁻¹ * (P * w₁)⁻¹ = 1 * g * (P' * w₂ * g'⁻¹ * (P * w₁)⁻¹) := by group
      have e2 : 1 * (P' * w₂ * g'⁻¹ * (P * w₁)⁻¹) = P' * w₂ * (g'⁻¹ * (P * w₁)⁻¹) := by group
      have e3 : P' * (g'⁻¹ * (P * w₁)⁻¹) = P' * g'⁻¹ * (P * w₁)⁻¹ := by group
      have e4 : P' * (P * w₁)⁻¹ = P' * w₁⁻¹ * P⁻¹ := by group
      rw [e1]; rw [e2] at s1; rw [e3] at s2; rw [e4] at s3
      linarith
    have h2 := pow_le_pow_left₀ (sz_nonneg _) key 2
    rw [plaq_eq]; nlinarith [sq_nonneg (sz (p' x i * (p x i)⁻¹) - 4 * r)]
  unfold tAct dist2
  calc _ ≤ ∑ x : S, ∑ i : Fin 3, (sz (p' x i * (p x i)⁻¹) ^ 2 + 16 * r ^ 2) := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => h1 x i
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

theorem tAct_near_left (h : Near r p u) (W : Rungs 2 S) (z : Links 2 S) : tAct sh u W z ≤ 2 * tAct sh p W z + 3 * Fintype.card S * r ^ 2 := by
  have h1 : ∀ x i, plaq 2 (tPlaq sh u W z x i) ≤ 2 * plaq 2 (tPlaq sh p W z x i) + r ^ 2 := fun x i => by
    have a := h x i
    have key : sz (tPlaq sh u W z x i) ≤ sz (tPlaq sh p W z x i) + r := by
      unfold tPlaq
      rw [split (p x i) (u x i)]
      generalize (p x i)⁻¹ * u x i = w at *
      have s := sz_mid_le (W x * z x i * (W (sh i x))⁻¹) w⁻¹ (p x i)⁻¹
      rw [sz_inv] at s
      rw [show W x * z x i * (W (sh i x))⁻¹ * (p x i * w)⁻¹ = W x * z x i * (W (sh i x))⁻¹ * w⁻¹ * (p x i)⁻¹ by group]
      linarith
    have h2 := pow_le_pow_left₀ (sz_nonneg _) key 2
    rw [plaq_eq, plaq_eq]; nlinarith [sq_nonneg (sz (tPlaq sh p W z x i) - r)]
  unfold tAct
  calc _ ≤ ∑ x : S, ∑ i : Fin 3, (2 * plaq 2 (tPlaq sh p W z x i) + r ^ 2) := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => h1 x i
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ### 3. The kernel -/

theorem card_nonneg' : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _

theorem integrable_step (β : ℝ) (u v : Links 2 S) : Integrable (fun W => exp (-(β * tAct sh u W v))) (rungHaar 2 S) :=
  ((continuous_stepIntegrand sh β).comp (Continuous.prodMk_right (u, v))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The kernel between slices near `p` and near `p'`.** -/
theorem kernel_near {β : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (h : Near r p u) (h' : Near r p' v) :
    (sunHaar 2).real (ball r) ^ Fintype.card S * exp (-(β * (sAct sh p + sAct sh p' + dist2 p p' + 96 * Fintype.card S * r ^ 2))) ≤ siteKernel 2 sh β (u, v) := by
  set A := dist2 p p' + 48 * Fintype.card S * r ^ 2 with hA
  have hstep : (sunHaar 2).real (ball r) ^ Fintype.card S * exp (-(β * A)) ≤ stepKernel sh β u v := by
    set B : Set (Rungs 2 S) := Set.univ.pi fun _ => ball r with hB
    have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => (isClosed_ball r).measurableSet
    have hBv : (rungHaar 2 S).real B = (sunHaar 2).real (ball r) ^ Fintype.card S := by
      rw [measureReal_def, hB, rungHaar, Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow, measureReal_def]
    calc _ = ∫ _W in B, exp (-(β * A)) ∂rungHaar 2 S := by rw [setIntegral_const, smul_eq_mul, hBv]
      _ ≤ ∫ W in B, exp (-(β * tAct sh u W v)) ∂rungHaar 2 S := setIntegral_mono_on (integrable_const _).integrableOn (integrable_step sh β u v).integrableOn hBm fun W hW =>
          exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (tAct_near sh hr h h' fun x => hW x (Set.mem_univ x)) hβ))
      _ ≤ _ := setIntegral_le_integral (integrable_step sh β u v) (Filter.Eventually.of_forall fun W => (exp_pos _).le)
  have e1 := mul_le_mul_of_nonneg_left (sAct_near sh hr h) hβ
  have e2 := mul_le_mul_of_nonneg_left (sAct_near sh hr h') hβ
  rw [siteKernel_apply]
  have hv0 : 0 ≤ (sunHaar 2).real (ball r) ^ Fintype.card S := by positivity
  calc _ ≤ exp (-(β / 2 * sAct sh u)) * ((sunHaar 2).real (ball r) ^ Fintype.card S * exp (-(β * A))) * exp (-(β / 2 * sAct sh v)) := by
        rw [show exp (-(β / 2 * sAct sh u)) * ((sunHaar 2).real (ball r) ^ Fintype.card S * exp (-(β * A))) * exp (-(β / 2 * sAct sh v)) =
          (sunHaar 2).real (ball r) ^ Fintype.card S * (exp (-(β / 2 * sAct sh u)) * exp (-(β * A)) * exp (-(β / 2 * sAct sh v))) by ring, ← exp_add, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hv0
        rw [hA]; nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (exp_pos _).le) (exp_pos _).le

theorem step_square {β : ℝ} (hβ : 0 ≤ β) {q z : Links 2 S} (h : Near r q u) :
    exp (-(3 * (β * (Fintype.card S * r ^ 2)))) * stepKernel sh β q z ^ 2 ≤ stepKernel sh β u z := by
  have hcont : Continuous fun W : Rungs 2 S => exp (-(β * tAct sh q W z)) :=
    (continuous_stepIntegrand (N := 2) sh β).comp (f := fun W : Rungs 2 S => ((q, z), W)) (continuous_const.prodMk continuous_id)
  have hsq : stepKernel sh β q z ^ 2 ≤ ∫ W, exp (-(β * tAct sh q W z)) ^ 2 ∂rungHaar 2 S := sq_integral_le (μ := rungHaar 2 S) hcont
  have hi : Integrable (fun W : Rungs 2 S => exp (-(3 * (β * (Fintype.card S * r ^ 2)))) * exp (-(β * tAct sh q W z)) ^ 2) (rungHaar 2 S) :=
    ((hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have hpt : ∀ W : Rungs 2 S, exp (-(3 * (β * (Fintype.card S * r ^ 2)))) * exp (-(β * tAct sh q W z)) ^ 2 ≤ exp (-(β * tAct sh u W z)) := fun W => by
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    have := mul_le_mul_of_nonneg_left (tAct_near_left sh h W z) hβ
    push_cast; nlinarith
  have hm := integral_mono hi (integrable_step sh β u z) hpt
  rw [integral_const_mul] at hm
  exact (mul_le_mul_of_nonneg_left hsq (exp_pos _).le).trans hm

/-- **Near `q` the kernel to `z` is at least the square of that from `q`**, up to `e^{−27 β |S| r²}`. -/
theorem kernel_square {β : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) {q z : Links 2 S} (h : Near r q u) :
    exp (-(27 * (β * (Fintype.card S * r ^ 2)))) * siteKernel 2 sh β (q, z) ^ 2 ≤ siteKernel 2 sh β (u, z) := by
  have h1 := step_square sh hβ (z := z) h
  have e1 := mul_le_mul_of_nonneg_left (sAct_near sh hr h) hβ
  have hz : exp (-(β / 2 * sAct sh z)) ^ 2 ≤ exp (-(β / 2 * sAct sh z)) := by
    have hle : exp (-(β / 2 * sAct sh z)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sAct_nonneg sh z)))
    have := exp_pos (-(β / 2 * sAct sh z)); nlinarith
  have hu : exp (-(24 * (β * (Fintype.card S * r ^ 2)))) * exp (-(β / 2 * sAct sh q)) ^ 2 ≤ exp (-(β / 2 * sAct sh u)) := by
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]; push_cast; nlinarith
  rw [siteKernel_apply, siteKernel_apply]
  have hs0 : 0 ≤ stepKernel sh β q z ^ 2 := sq_nonneg _
  calc _ = (exp (-(24 * (β * (Fintype.card S * r ^ 2)))) * exp (-(β / 2 * sAct sh q)) ^ 2) * (exp (-(3 * (β * (Fintype.card S * r ^ 2)))) * stepKernel sh β q z ^ 2) * exp (-(β / 2 * sAct sh z)) ^ 2 := by
        rw [show -(27 * (β * (Fintype.card S * r ^ 2))) = -(24 * (β * (Fintype.card S * r ^ 2))) + -(3 * (β * (Fintype.card S * r ^ 2))) by ring, exp_add]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul hu h1 (by positivity) (exp_pos _).le) hz (by positivity) (mul_nonneg (exp_pos _).le (stepKernel_pos β u z).le)

/-- The set of slices near `p` is measurable, with the volume of a product of balls. -/
theorem near_volume (r : ℝ) (p : Links 2 S) : MeasurableSet {u : Links 2 S | Near r p u} ∧ (linkHaar 2 S).real {u : Links 2 S | Near r p u} = (sunHaar 2).real (ball r) ^ (3 * Fintype.card S) := by
  have e : {u : Links 2 S | Near r p u} = Set.univ.pi fun x => Set.univ.pi fun i => (fun g => (p x i)⁻¹ * g) ⁻¹' ball r := by
    ext u; simp [Near, ball, Set.mem_pi]
  have hm : MeasurableSet (ball r) := (isClosed_ball r).measurableSet
  rw [e]
  refine ⟨MeasurableSet.univ_pi fun x => MeasurableSet.univ_pi fun i => hm.preimage (measurable_const_mul _), ?_⟩
  rw [measureReal_def, linkHaar, Measure.pi_pi]
  simp only [Measure.pi_pi, (measurePreserving_mul_left (sunHaar 2) _).measure_preimage hm.nullMeasurableSet, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ENNReal.toReal_pow, measureReal_def]

theorem near_self (hr : 0 ≤ r) (p : Links 2 S) : Near r p p := fun x i => by rw [inv_mul_cancel, sz_one]; exact hr

end Slices

end RH.SlicePath

end
