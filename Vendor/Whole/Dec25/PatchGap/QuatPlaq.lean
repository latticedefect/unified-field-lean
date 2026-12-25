import Vendor.Whole.Dec25.PatchGap.TwoSpin
import Vendor.Whole.Dec23.RotorLeeYang.SU2Haar

/-!
# The plaquette of `SU(2)` in unit quaternions, with one or two links averaged

`qu : SU(2) → ℍ` is the unit quaternion: multiplicative, `½ Re tr U = Re (qu U)`, and a spin (`IsSpin`) for the Haar measure.

* `Tq x = Re (x₀ x₁ x₂* x₃*)`, `Mq i x` the vector with `Tq x = ⟪x i, Mq i x⟫`. `spin_Mq`: with the two other slots at unit vectors, the slot `j`
  enters `Mq i` through a spin.
* `w4 β H u = exp (∑ ⟪H k, qu (u k)⟫ + β Tq)`: four links of a plaquette in fields.
* `field_avg`: averaging a link over its field `H` multiplies the coupling `c` by at most `9/20`, up to a factor in `[1 - c²/24, 1]`.
* **`cor_held`**, **`cor_one`**, **`cor_two`**: for `β ≤ 2/5` and fields of length at most `2`, two links of the plaquette have correlation at most
  `0.1395`, `0.0555`, `0.026` with the other two held, one held and one averaged, both averaged.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- an import makes the classical instances global; the four slots are compared by the instance of `Fin 4`
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.PatchGap

open MeasureTheory Filter Topology StatementsV3 Function
open RH.RotorLeeYang (Rotor toSU suMat4 suMat4_mul toSU_surjective halfReTr_toSU_one comp_sq)
open YMCentre.Compactified (halfReTr)
open scoped InnerProductSpace Quaternion

/-! ## The unit quaternion -/

/-- The unit quaternion of an element of `SU(2)`. -/
def qu (U : SUN 2) : ℍ[ℝ] :=
  ⟨((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re, -((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im, ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re,
    -((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im⟩

abbrev cmp (i : Fin 4) (s : Rotor 2) : ℝ := RH.RotorLeeYang.comp (m := 2) i s

theorem qu_toSU (s : Rotor 2) : qu (toSU s) = ⟨cmp 0 s, -cmp 1 s, -cmp 2 s, -cmp 3 s⟩ := by
  unfold qu toSU suMat4
  ext <;> simp

theorem qu_re (U : SUN 2) : (qu U).re = halfReTr U := by
  obtain ⟨s, rfl⟩ := toSU_surjective U
  rw [qu_toSU, halfReTr_toSU_one]

theorem qu_mul (U V : SUN 2) : qu (U * V) = qu U * qu V := by
  obtain ⟨a, rfl⟩ := toSU_surjective U
  obtain ⟨b, rfl⟩ := toSU_surjective V
  have h : ((toSU a * toSU b : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = suMat4 (fun i => cmp i a) * suMat4 fun i => cmp i b := rfl
  have ha := qu_toSU a
  have hb := qu_toSU b
  have a0 := congrArg (fun q : ℍ[ℝ] => q.re) ha; have a1 := congrArg (fun q : ℍ[ℝ] => q.imI) ha
  have a2 := congrArg (fun q : ℍ[ℝ] => q.imJ) ha; have a3 := congrArg (fun q : ℍ[ℝ] => q.imK) ha
  have b0 := congrArg (fun q : ℍ[ℝ] => q.re) hb; have b1 := congrArg (fun q : ℍ[ℝ] => q.imI) hb
  have b2 := congrArg (fun q : ℍ[ℝ] => q.imJ) hb; have b3 := congrArg (fun q : ℍ[ℝ] => q.imK) hb
  simp only at a0 a1 a2 a3 b0 b1 b2 b3
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
  · rw [Quaternion.re_mul, a0, a1, a2, a3, b0, b1, b2, b3]
    unfold qu; rw [h, suMat4_mul]; simp [suMat4]; try ring
  · rw [Quaternion.imI_mul, a0, a1, a2, a3, b0, b1, b2, b3]
    unfold qu; rw [h, suMat4_mul]; simp [suMat4]; try ring
  · rw [Quaternion.imJ_mul, a0, a1, a2, a3, b0, b1, b2, b3]
    unfold qu; rw [h, suMat4_mul]; simp [suMat4]; try ring
  · rw [Quaternion.imK_mul, a0, a1, a2, a3, b0, b1, b2, b3]
    unfold qu; rw [h, suMat4_mul]; simp [suMat4]; try ring

theorem qu_one : qu 1 = 1 := by unfold qu; ext <;> simp

theorem norm_qu (U : SUN 2) : ‖qu U‖ = 1 := by
  obtain ⟨s, rfl⟩ := toSU_surjective U
  have h := comp_sq s
  rw [Fin.sum_univ_four] at h
  have h1 : ‖qu (toSU s)‖ * ‖qu (toSU s)‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', qu_toSU]
    simp only
    linarith
  nlinarith [norm_nonneg (qu (toSU s))]

theorem qu_inv (U : SUN 2) : qu U⁻¹ = star (qu U) := by
  have h1 : qu U⁻¹ * qu U = 1 := by rw [← qu_mul, inv_mul_cancel, qu_one]
  have h2 : qu U * star (qu U) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_qu]; simp
  calc qu U⁻¹ = qu U⁻¹ * (qu U * star (qu U)) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def qK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

theorem qI_c : qI.re = 0 ∧ qI.imI = 1 ∧ qI.imJ = 0 ∧ qI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
theorem qJ_c : qJ.re = 0 ∧ qJ.imI = 0 ∧ qJ.imJ = 1 ∧ qJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
theorem qK_c : qK.re = 0 ∧ qK.imI = 0 ∧ qK.imJ = 0 ∧ qK.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩

theorem qu_sum (U : SUN 2) : qu U = (((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) • (1 : ℍ[ℝ]) + (-((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im) • qI +
    ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re • qJ + (-((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im) • qK := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [qu, qI_c, qJ_c, qK_c]

theorem continuous_qu : Continuous qu := by
  have h : ∀ i j, Continuous fun U : SUN 2 => (U : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => continuous_subtype_val.matrix_elem _ _
  rw [show qu = _ from funext qu_sum]
  exact ((((Complex.continuous_re.comp (h 0 0)).smul continuous_const).add ((Complex.continuous_im.comp (h 1 0)).neg.smul continuous_const)).add
    ((Complex.continuous_re.comp (h 1 0)).smul continuous_const)).add ((Complex.continuous_im.comp (h 0 0)).neg.smul continuous_const)

theorem qu_surj {n : ℍ[ℝ]} (hn : ‖n‖ = 1) : ∃ U, qu U = n := by
  have h1 : n.re ^ 2 + n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![n.re, -n.imI, -n.imJ, -n.imK]
  have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [x]; linarith
  refine ⟨toSU ⟨x, hx⟩, ?_⟩
  rw [qu_toSU]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [RH.RotorLeeYang.comp, x]

theorem inner_qu (U V : SUN 2) : ⟪qu U, qu V⟫_ℝ = halfReTr (U * V⁻¹) := by
  rw [Quaternion.inner_def, ← qu_inv, ← qu_mul, qu_re]

/-- **The unit quaternion is a spin.** -/
theorem spin_qu : IsSpin (sunHaar 2) qu where
  cont := continuous_qu
  one := norm_qu
  mgf h := by
    rcases dir h with rfl | ⟨n, hn, hx⟩
    · simp [J_one_zero]
    · obtain ⟨g, rfl⟩ := qu_surj hn
      have e : ∀ U, ⟪h, qu U⟫_ℝ = ‖h‖ * halfReTr (U * g⁻¹) := fun U => by
        conv_lhs => rw [hx, real_inner_smul_left, real_inner_comm, inner_qu]
      simp only [e]
      rw [integral_mul_right_eq_self (μ := sunHaar 2) (fun U => Real.exp (‖h‖ * halfReTr U)) g⁻¹, haar_exp]

/-! ## The four slots -/

def Tq (x : Fin 4 → ℍ[ℝ]) : ℝ := (x 0 * x 1 * star (x 2) * star (x 3)).re

def Mq (i : Fin 4) (x : Fin 4 → ℍ[ℝ]) : ℍ[ℝ] :=
  ![x 3 * x 2 * star (x 1), star (x 0) * x 3 * x 2, star (x 3) * x 0 * x 1, x 0 * x 1 * star (x 2)] i

theorem re_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by rw [Quaternion.re_mul, Quaternion.re_mul]; ring

theorem re_star (a : ℍ[ℝ]) : (star a).re = a.re := by simp

theorem cyc0 (a b c d : ℍ[ℝ]) : (a * b * star c * star d).re = (a * star (d * c * star b)).re := by
  simp only [star_mul, star_star, mul_assoc]

theorem cyc1 (a b c d : ℍ[ℝ]) : (a * b * star c * star d).re = (b * star (star a * d * c)).re := by
  rw [show a * b * star c * star d = a * (b * star c * star d) by simp only [mul_assoc], re_comm]
  simp only [star_mul, star_star, mul_assoc]

theorem cyc3 (a b c d : ℍ[ℝ]) : (a * b * star c * star d).re = (d * star (a * b * star c)).re := by
  rw [← re_star]
  simp only [star_mul, star_star, mul_assoc]

theorem cyc2 (a b c d : ℍ[ℝ]) : (a * b * star c * star d).re = (c * star (star d * a * b)).re := by
  rw [cyc3, re_comm]
  simp only [star_mul, star_star]
  rw [show c * (star b * star a) * d = c * (star b * star a * d) by simp only [mul_assoc]]
  simp only [mul_assoc]

theorem Tq_eq (i : Fin 4) (x : Fin 4 → ℍ[ℝ]) : Tq x = ⟪x i, Mq i x⟫_ℝ := by
  rw [Quaternion.inner_def]
  fin_cases i
  · exact cyc0 _ _ _ _
  · exact cyc1 _ _ _ _
  · exact cyc2 _ _ _ _
  · exact cyc3 _ _ _ _

theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

theorem Mq_self (i : Fin 4) (x : Fin 4 → ℍ[ℝ]) (a : ℍ[ℝ]) : Mq i (update x i a) = Mq i x := by
  unfold Mq; rcases four i with rfl | rfl | rfl | rfl <;> simp [update]

theorem Mq_add {i j : Fin 4} (hij : i ≠ j) (x : Fin 4 → ℍ[ℝ]) (a b : ℍ[ℝ]) :
    Mq i (update x j (a + b)) = Mq i (update x j a) + Mq i (update x j b) := by
  unfold Mq
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hij | simp [update, mul_add, add_mul]

theorem Mq_sub {i j : Fin 4} (hij : i ≠ j) (x : Fin 4 → ℍ[ℝ]) (a b : ℍ[ℝ]) :
    Mq i (update x j (a - b)) = Mq i (update x j a) - Mq i (update x j b) := by
  unfold Mq
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hij | simp [update, mul_sub, sub_mul]

/-- The slots other than `i`, `j` hold unit vectors. -/
def Unit2 (i j : Fin 4) (x : Fin 4 → ℍ[ℝ]) : Prop := ∀ k, k ≠ i → k ≠ j → ‖x k‖ = 1

theorem norm_Mq {i j : Fin 4} (hij : i ≠ j) {x : Fin 4 → ℍ[ℝ]} (hx : Unit2 i j x) (a : ℍ[ℝ]) : ‖Mq i (update x j a)‖ = ‖a‖ := by
  have s : ∀ q : ℍ[ℝ], ‖star q‖ = ‖q‖ := fun q => Quaternion.norm_star q
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  unfold Mq
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hij | (simp at h0 h1 h2 h3; simp [update, h0, h1, h2, h3])

theorem polar (a b : ℍ[ℝ]) : ⟪a, b⟫_ℝ = (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) / 4 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

theorem inner_Mq {i j : Fin 4} (hij : i ≠ j) {x : Fin 4 → ℍ[ℝ]} (hx : Unit2 i j x) (a b : ℍ[ℝ]) :
    ⟪Mq i (update x j a), Mq i (update x j b)⟫_ℝ = ⟪a, b⟫_ℝ := by
  rw [polar, polar a b,
    ← Mq_add hij, ← Mq_sub hij, norm_Mq hij hx, norm_Mq hij hx]

theorem inner_swap {i j : Fin 4} (hij : i ≠ j) (x : Fin 4 → ℍ[ℝ]) (a b : ℍ[ℝ]) :
    ⟪a, Mq i (update x j b)⟫_ℝ = ⟪b, Mq j (update x i a)⟫_ℝ := by
  have h1 : Tq (update (update x j b) i a) = ⟪a, Mq i (update x j b)⟫_ℝ := by rw [Tq_eq i, update_self, Mq_self]
  have h2 : Tq (update (update x i a) j b) = ⟪b, Mq j (update x i a)⟫_ℝ := by rw [Tq_eq j, update_self, Mq_self]
  rw [← h1, ← h2, update_comm hij]

theorem continuous_Mq (i j : Fin 4) (x : Fin 4 → ℍ[ℝ]) {X : Type*} [TopologicalSpace X] {f : X → ℍ[ℝ]} (hf : Continuous f) :
    Continuous fun y => Mq i (update x j (f y)) := by
  have hs : Continuous fun y => star (f y) := continuous_star.comp hf
  unfold Mq
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> simp [update] <;> fun_prop

/-- **A slot enters the vector of another slot through a spin.** -/
theorem spin_Mq {i j : Fin 4} (hij : i ≠ j) {x : Fin 4 → ℍ[ℝ]} (hx : Unit2 i j x) :
    IsSpin (sunHaar 2) fun y => Mq i (update x j (qu y)) where
  cont := continuous_Mq i j x continuous_qu
  one g := by rw [norm_Mq hij hx, norm_qu]
  mgf h := by
    have hx' : Unit2 j i x := fun k h1 h2 => hx k h2 h1
    have e : ∀ y, ⟪h, Mq i (update x j (qu y))⟫_ℝ = ⟪Mq j (update x i h), qu y⟫_ℝ := fun y => by
      rw [inner_swap hij, real_inner_comm]
    simp only [e]
    rw [spin_qu.mgf, norm_Mq hij.symm hx']

/-! ## Averaging a link over its field -/

/-- The coupling after the average, and the constant. -/
def bb (y c : ℝ) : ℝ := rA ((y ^ 2 + c ^ 2) / 4) * (c * y / 2)
def CC (y c : ℝ) : ℝ := J 1 ((y ^ 2 + c ^ 2) / 4)

theorem CC_pos (y c : ℝ) : 0 < CC y c := J_pos 1 (by positivity)

theorem bb_nonneg {y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) : 0 ≤ bb y c :=
  mul_nonneg (ratios (by positivity)).a0 (by positivity)

theorem bb_le {y c : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 2) (hc : 0 ≤ c) (hc2 : c ≤ 2 / 5) : bb y c ≤ 9 / 20 * c := by
  have h0 : (0 : ℝ) ≤ y ^ 2 / 4 := by positivity
  have h1 : rA ((y ^ 2 + c ^ 2) / 4) ≤ rA (y ^ 2 / 4) :=
    rA_antitone ⟨h0, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ (by nlinarith [sq_nonneg c])
  have h2 := (ratios h0).mean_le' (r := y / 2) (by positivity) (by linarith) (by ring)
  unfold bb
  calc _ ≤ rA (y ^ 2 / 4) * (c * y / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = c * (y / 2 * rA (y ^ 2 / 4)) := by ring
    _ ≤ c * (9 / 20) := mul_le_mul_of_nonneg_left h2 hc
    _ = _ := by ring

/-- **The average of a link over its field.** -/
theorem field_avg {F n m : ℍ[ℝ]} (hF : ‖F‖ ≤ 2) (hn : ‖n‖ = 1) (hFn : F = ‖F‖ • n) (hm : ‖m‖ = 1) {c : ℝ} (hc : 0 ≤ c) (hc2 : c ≤ 2 / 5) :
    CC ‖F‖ c * (1 - c ^ 2 / 24) * Real.exp (bb ‖F‖ c * ⟪n, m⟫_ℝ) ≤ ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * ⟪qu g, m⟫_ℝ) ∂(sunHaar 2) ∧
      ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * ⟪qu g, m⟫_ℝ) ∂(sunHaar 2) ≤ CC ‖F‖ c * Real.exp (bb ‖F‖ c * ⟪n, m⟫_ℝ) := by
  set y := ‖F‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg F
  set t := ⟪n, m⟫_ℝ with ht
  have ht1 : |t| ≤ 1 := by have := abs_real_inner_le_norm n m; rwa [hn, hm, one_mul] at this
  have e1 : ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * ⟪qu g, m⟫_ℝ) ∂(sunHaar 2) = J 1 ((y ^ 2 + c ^ 2) / 4 + c * y / 2 * t) := by
    have e2 : ∀ g, ⟪F, qu g⟫_ℝ + c * ⟪qu g, m⟫_ℝ = ⟪F + c • m, qu g⟫_ℝ := fun g => by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm m]
    simp only [e2]
    rw [spin_qu.mgf]
    congr 1
    have e3 : ⟪F, m⟫_ℝ = y * t := by conv_lhs => rw [hFn, real_inner_smul_left]
    rw [norm_add_sq_real, real_inner_smul_right, e3, norm_smul, hm, Real.norm_eq_abs, mul_one, sq_abs]; ring
  have hw : |c * y / 2 * t| ≤ c := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * y / 2)]
    calc _ ≤ c * y / 2 * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ ≤ c := by nlinarith
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have hlow : 0 ≤ (y ^ 2 + c ^ 2) / 4 + c * y / 2 * t := by
    have : -(c * y / 2) ≤ c * y / 2 * t := by
      have := (abs_le.1 ht1).1
      nlinarith [(by positivity : 0 ≤ c * y / 2)]
    nlinarith [sq_nonneg (y - c)]
  have hs : (y ^ 2 + c ^ 2) / 4 ∈ Set.Icc (0 : ℝ) 3 := ⟨by positivity, by nlinarith⟩
  have hs' : (y ^ 2 + c ^ 2) / 4 + c * y / 2 * t ∈ Set.Icc (0 : ℝ) 3 := ⟨hlow, by nlinarith⟩
  have eb : bb y c * t = rA ((y ^ 2 + c ^ 2) / 4) * (c * y / 2 * t) := by unfold bb; ring
  rw [e1, eb]
  refine ⟨?_, J_le_exp hs hs'⟩
  refine le_trans ?_ (J_ge_exp hs.1 hlow)
  have h1 : (c * y / 2 * t) ^ 2 ≤ c ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  unfold CC
  calc _ = J 1 ((y ^ 2 + c ^ 2) / 4) * Real.exp (rA ((y ^ 2 + c ^ 2) / 4) * (c * y / 2 * t)) * (1 - c ^ 2 / 24) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_pos (J_pos 1 hs.1) (Real.exp_pos _)).le

/-! ## Two links of the plaquette -/

theorem Tq_two {i j : Fin 4} (hij : i ≠ j) (Z : Fin 4 → ℍ[ℝ]) (a b : ℍ[ℝ]) :
    Tq (update (update Z i a) j b) = ⟪a, Mq i (update Z j b)⟫_ℝ := by
  rw [update_comm hij, Tq_eq i, update_self, Mq_self]

theorem sum_four : ∀ i j l m : Fin 4, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m → (Finset.univ : Finset (Fin 4)) = {i, j, l, m} := by
  decide +kernel

/-- Four links of a plaquette in fields. -/
def w4 (β : ℝ) (H : Fin 4 → ℍ[ℝ]) (u : Fin 4 → SUN 2) : ℝ :=
  Real.exp (∑ k, ⟪H k, qu (u k)⟫_ℝ + β * Tq fun k => qu (u k))

theorem continuous_w4 (β : ℝ) (H : Fin 4 → ℍ[ℝ]) : Continuous (w4 β H) := by
  have h : ∀ k : Fin 4, Continuous fun u : Fin 4 → SUN 2 => qu (u k) := fun k => continuous_qu.comp (continuous_apply k)
  have hs : ∀ k : Fin 4, Continuous fun u : Fin 4 → SUN 2 => star (qu (u k)) := fun k => continuous_star.comp (h k)
  unfold w4 Tq
  refine Real.continuous_exp.comp ((continuous_finsetSum _ fun k _ => continuous_const.inner (h k)).add (continuous_const.mul ?_))
  exact Quaternion.continuous_re.comp ((((h 0).mul (h 1)).mul (hs 2)).mul (hs 3))

theorem qu_update (u : Fin 4 → SUN 2) (i : Fin 4) (x : SUN 2) : (fun k => qu (update u i x k)) = update (fun k => qu (u k)) i (qu x) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

/-- **The average over a link `l`** of the coupling `c` to the vector that the other three slots make. -/
theorem avg_slot {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {Z : Fin 4 → ℍ[ℝ]} (hZ : ∀ k, k ≠ l → ‖Z k‖ = 1) {F n : ℍ[ℝ]}
    (hF : ‖F‖ ≤ 2) (hn : ‖n‖ = 1) (hFn : F = ‖F‖ • n) {c : ℝ} (hc : 0 ≤ c) (hc2 : c ≤ 2 / 5) {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    CC ‖F‖ c * (1 - c ^ 2 / 24) * Real.exp (bb ‖F‖ c * ⟪a, Mq i (update (update Z l n) j b)⟫_ℝ) ≤
        ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * Tq (update (update (update Z i a) j b) l (qu g))) ∂(sunHaar 2) ∧
      ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * Tq (update (update (update Z i a) j b) l (qu g))) ∂(sunHaar 2) ≤
        CC ‖F‖ c * Real.exp (bb ‖F‖ c * ⟪a, Mq i (update (update Z l n) j b)⟫_ℝ) := by
  have e1 : ∀ x : ℍ[ℝ], Tq (update (update (update Z i a) j b) l x) = ⟪x, Mq l (update (update Z i a) j b)⟫_ℝ := fun x => by
    rw [Tq_eq l, update_self, Mq_self]
  have e2 : ⟪n, Mq l (update (update Z i a) j b)⟫_ℝ = ⟪a, Mq i (update (update Z l n) j b)⟫_ℝ := by
    rw [← e1, ← Tq_two hij, update_comm hjl, update_comm hil]
  have hm : ‖Mq l (update (update Z i a) j b)‖ = 1 := by
    rw [norm_Mq hjl.symm (fun k h1 h2 => ?_), hb]
    by_cases h : k = i
    · subst h; simp [ha]
    · simp [h, hZ k h1]
  have h := field_avg hF hn hFn hm hc hc2
  rw [e2] at h
  simp only [e1]
  exact h

theorem unit_dir (F : ℍ[ℝ]) : ∃ n : ℍ[ℝ], ‖n‖ = 1 ∧ F = ‖F‖ • n := by
  rcases dir F with rfl | ⟨n, hn, h⟩
  · exact ⟨1, norm_one, by simp⟩
  · exact ⟨n, hn, h⟩

section cases

variable {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) {H : Fin 4 → ℍ[ℝ]} (hH : ∀ k, ‖H k‖ ≤ 2) (u : Fin 4 → SUN 2) {i j l m : Fin 4}
  (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m)

/-- The configuration with the links `i`, `j` at `p`. -/
def two (u : Fin 4 → SUN 2) (i j : Fin 4) (p : SUN 2 × SUN 2) : Fin 4 → SUN 2 := update (update u i p.1) j p.2

theorem continuous_two : Continuous (two u i j) := by
  have h1 : Continuous fun p : SUN 2 × SUN 2 => update u i p.1 := (RH.SpectralWeight.cont_update i u).comp continuous_fst
  exact Continuous.update (A := fun _ : Fin 4 => SUN 2) h1 j continuous_snd

theorem qu_two (p : SUN 2 × SUN 2) : (fun k => qu (two u i j p k)) = update (update (fun k => qu (u k)) i (qu p.1)) j (qu p.2) := by
  unfold two; rw [qu_update, qu_update]

include hij in
/-- The field of the link `j`, seen from the link `i`. -/
theorem twoW_eq {Z : Fin 4 → ℍ[ℝ]} (hZ : Unit2 i j Z) (h k : ℍ[ℝ]) (b : ℝ) (p : SUN 2 × SUN 2) :
    twoW qu (fun y => Mq i (update Z j (qu y))) h (Mq i (update Z j k)) b p =
      Real.exp (⟪h, qu p.1⟫_ℝ + ⟪k, qu p.2⟫_ℝ + b * ⟪qu p.1, Mq i (update Z j (qu p.2))⟫_ℝ) := by
  unfold twoW; rw [inner_Mq hij hZ]

include hβ hβ2 hH hij hil him hjl hjm hlm

/-- **Both other links held.** -/
theorem cor_held : Cor2 (sunHaar 2) (fun p => w4 β H (two u i j p)) (1395 / 10000) := by
  set Z : Fin 4 → ℍ[ℝ] := fun k => qu (u k) with hZdef
  have hZ : Unit2 i j Z := fun k _ _ => norm_qu _
  set C := Real.exp (⟪H l, Z l⟫_ℝ + ⟪H m, Z m⟫_ℝ) with hC
  have key : ∀ p, w4 β H (two u i j p) = C * twoW qu (fun y => Mq i (update Z j (qu y))) (H i) (Mq i (update Z j (H j))) β p := fun p => by
    rw [twoW_eq hij hZ, hC, ← Real.exp_add, w4, qu_two, Tq_two hij, sum_four i j l m hij hil him hjl hjm hlm,
      Finset.sum_insert (by simp [hij, hil, him]), Finset.sum_insert (by simp [hjl, hjm]), Finset.sum_insert (by simp [hlm]), Finset.sum_singleton]
    unfold two
    simp only [update_self, update_of_ne hij, update_of_ne hil.symm, update_of_ne hjl.symm, update_of_ne him.symm, update_of_ne hjm.symm]
    congr 1; ring
  refine near_cor spin_qu (spin_Mq hij hZ) (hH i) (by rw [norm_Mq hij hZ]; exact hH j) hβ hβ2 ((continuous_w4 β H).comp (continuous_two u))
    (Real.exp_pos _) le_rfl zero_lt_one (fun p => ?_) (fun p => (key p).le) ?_
  · rw [sub_zero, mul_one]; exact (key p).ge
  · have := kapp_mono hβ hβ2
    have h2 : kapp (2 / 5) ≤ 1395 / 10000 := by unfold kapp; norm_num
    linarith

/-- **One link held, one averaged.** -/
theorem cor_one : Cor2 (sunHaar 2) (fun p => ∫ g, w4 β H (update (two u i j p) l g) ∂(sunHaar 2)) (555 / 10000) := by
  obtain ⟨n, hn, hFn⟩ := unit_dir (H l)
  set Z : Fin 4 → ℍ[ℝ] := fun k => qu (u k) with hZdef
  have hZ1 : ∀ k, ‖Z k‖ = 1 := fun k => norm_qu _
  set Z' := update Z l n with hZ'
  have hZ : Unit2 i j Z' := fun k _ _ => by
    by_cases h : k = l
    · subst h; simp [hZ', hn]
    · simp [hZ', h, hZ1]
  set C := Real.exp ⟪H m, Z m⟫_ℝ with hC
  have hC0 : 0 < C := Real.exp_pos _
  have hy := norm_nonneg (H l)
  set b := bb ‖H l‖ β with hb
  have hb0 : 0 ≤ b := bb_nonneg hy hβ
  have hb1 : b ≤ 9 / 20 * β := bb_le hy (hH l) hβ hβ2
  have key : ∀ p, ∫ g, w4 β H (update (two u i j p) l g) ∂(sunHaar 2) = C * Real.exp (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ) *
      ∫ g, Real.exp (⟪H l, qu g⟫_ℝ + β * Tq (update (update (update Z i (qu p.1)) j (qu p.2)) l (qu g))) ∂(sunHaar 2) := fun p => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [hC, ← Real.exp_add, ← Real.exp_add, w4, qu_update, qu_two, sum_four i j l m hij hil him hjl hjm hlm,
      Finset.sum_insert (by simp [hij, hil, him]), Finset.sum_insert (by simp [hjl, hjm]), Finset.sum_insert (by simp [hlm]), Finset.sum_singleton]
    unfold two
    simp only [update_self, update_of_ne hij, update_of_ne hil, update_of_ne hjl, update_of_ne hlm.symm, update_of_ne him.symm, update_of_ne hjm.symm]
    congr 1; ring
  have hav := fun p : SUN 2 × SUN 2 => avg_slot hij hil hjl (Z := Z) (fun k _ => hZ1 k) (hH l) hn hFn hβ hβ2 (norm_qu p.1) (norm_qu p.2)
  have hCC := CC_pos ‖H l‖ β
  have cR : Continuous fun p => ∫ g, w4 β H (update (two u i j p) l g) ∂(sunHaar 2) :=
    (RH.SpectralWeight.cont_integral_update (sunHaar 2) l (continuous_w4 β H)).comp (continuous_two u)
  have hβsq : β ^ 2 ≤ 4 / 25 := by nlinarith
  refine near_cor spin_qu (spin_Mq hij hZ) (h := H i) (k := Mq i (update Z' j (H j))) (b := b) (θ := β ^ 2 / 24) (C := C * CC ‖H l‖ β) (hH i)
    (by rw [norm_Mq hij hZ]; exact hH j) hb0 (by linarith) cR (mul_pos hC0 hCC) (by positivity) (by linarith) (fun p => ?_) (fun p => ?_) ?_
  · rw [key p, twoW_eq hij hZ, Real.exp_add (_ + _)]
    have := mul_le_mul_of_nonneg_left (hav p).1 (mul_pos hC0 (Real.exp_pos (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ))).le
    linarith
  · rw [key p, twoW_eq hij hZ, Real.exp_add (_ + _)]
    have := mul_le_mul_of_nonneg_left (hav p).2 (mul_pos hC0 (Real.exp_pos (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ))).le
    linarith
  · have h1 := kapp_mono hb0 (by linarith : b ≤ 9 / 50)
    have h2 : kapp (9 / 50) ≤ 516 / 10000 := by unfold kapp; norm_num
    linarith

/-- **Both other links averaged.** -/
theorem cor_two : Cor2 (sunHaar 2) (fun p => ∫ g, ∫ g', w4 β H (update (update (two u i j p) l g) m g') ∂(sunHaar 2) ∂(sunHaar 2)) (26 / 1000) := by
  obtain ⟨n, hn, hFn⟩ := unit_dir (H l)
  obtain ⟨n', hn', hFn'⟩ := unit_dir (H m)
  set Z : Fin 4 → ℍ[ℝ] := fun k => qu (u k) with hZdef
  have hZ1 : ∀ k, ‖Z k‖ = 1 := fun k => norm_qu _
  set Zm := update Z m n' with hZm
  have hZm1 : ∀ k, ‖Zm k‖ = 1 := fun k => by
    by_cases h : k = m
    · subst h; simp [hZm, hn']
    · simp [hZm, h, hZ1]
  set Z' := update Zm l n with hZ'
  have hZ : Unit2 i j Z' := fun k _ _ => by
    by_cases h : k = l
    · subst h; simp [hZ', hn]
    · simp [hZ', h, hZm1]
  have hy := norm_nonneg (H l)
  have hy' := norm_nonneg (H m)
  set b₁ := bb ‖H m‖ β with hb₁
  have b10 : 0 ≤ b₁ := bb_nonneg hy' hβ
  have b11 : b₁ ≤ 9 / 20 * β := bb_le hy' (hH m) hβ hβ2
  set b := bb ‖H l‖ b₁ with hb
  have hb0 : 0 ≤ b := bb_nonneg hy b10
  have hb1 : b ≤ 9 / 20 * b₁ := bb_le hy (hH l) b10 (by linarith)
  have hC1 := CC_pos ‖H m‖ β
  have hC2 := CC_pos ‖H l‖ b₁
  have hβsq : β ^ 2 ≤ 4 / 25 := by nlinarith
  have hbsq : b₁ ^ 2 ≤ 81 / 2500 := by nlinarith
  -- the inner average
  have key : ∀ (p : SUN 2 × SUN 2) (g : SUN 2), ∫ g', w4 β H (update (update (two u i j p) l g) m g') ∂(sunHaar 2) = Real.exp (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ + ⟪H l, qu g⟫_ℝ) *
      ∫ g', Real.exp (⟪H m, qu g'⟫_ℝ + β * Tq (update (update (update (update Z i (qu p.1)) j (qu p.2)) l (qu g)) m (qu g'))) ∂(sunHaar 2) := fun p g => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g' => ?_)
    simp only
    rw [← Real.exp_add, w4, qu_update, qu_update, qu_two, sum_four i j l m hij hil him hjl hjm hlm,
      Finset.sum_insert (by simp [hij, hil, him]), Finset.sum_insert (by simp [hjl, hjm]), Finset.sum_insert (by simp [hlm]), Finset.sum_singleton]
    unfold two
    simp only [update_self, update_of_ne hij, update_of_ne hil, update_of_ne hjl, update_of_ne hlm, update_of_ne him, update_of_ne hjm]
    congr 1; ring
  have hin : ∀ (p : SUN 2 × SUN 2) (g : SUN 2), CC ‖H m‖ β * (1 - β ^ 2 / 24) * Real.exp (b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g))) ≤
        ∫ g', Real.exp (⟪H m, qu g'⟫_ℝ + β * Tq (update (update (update (update Z i (qu p.1)) j (qu p.2)) l (qu g)) m (qu g'))) ∂(sunHaar 2) ∧
      ∫ g', Real.exp (⟪H m, qu g'⟫_ℝ + β * Tq (update (update (update (update Z i (qu p.1)) j (qu p.2)) l (qu g)) m (qu g'))) ∂(sunHaar 2) ≤
        CC ‖H m‖ β * Real.exp (b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g))) := fun p g => by
    have h := avg_slot hjl hjm hlm (Z := update Z i (qu p.1)) (fun k _ => by
      by_cases h : k = i
      · subst h; simp [norm_qu]
      · simp [h, hZ1]) (hH m) hn' hFn' hβ hβ2 (norm_qu p.2) (norm_qu g)
    rw [← Tq_two hjl, update_comm him, ← hZm] at h
    exact h
  have hout := fun p : SUN 2 × SUN 2 => avg_slot hij hil hjl (Z := Zm) (fun k _ => hZm1 k) (hH l) hn hFn b10 (by linarith) (norm_qu p.1) (norm_qu p.2)
  have cin : Continuous fun z : Fin 4 → SUN 2 => ∫ g', w4 β H (update z m g') ∂(sunHaar 2) :=
    RH.SpectralWeight.cont_integral_update (sunHaar 2) m (continuous_w4 β H)
  have cR : Continuous fun p => ∫ g, ∫ g', w4 β H (update (update (two u i j p) l g) m g') ∂(sunHaar 2) ∂(sunHaar 2) :=
    (RH.SpectralWeight.cont_integral_update (sunHaar 2) l cin).comp (continuous_two u)
  have cq := fun p : SUN 2 × SUN 2 => fun x : Fin 4 => continuous_Mq x l (update (update Zm i (qu p.1)) j (qu p.2)) continuous_qu
  have cT : ∀ p : SUN 2 × SUN 2, Continuous fun g => Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g)) := fun p => by
    have e : ∀ g, Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g)) = ⟪qu g, Mq l (update (update Zm i (qu p.1)) j (qu p.2))⟫_ℝ := fun g => by
      rw [Tq_eq l, update_self, Mq_self]
    simp only [e]
    exact continuous_qu.inner continuous_const
  have cq1 := continuous_qu
  have iL : ∀ p, Integrable (fun g => ∫ g', w4 β H (update (update (two u i j p) l g) m g') ∂(sunHaar 2)) (sunHaar 2) := fun p =>
    RH.SpectralWeight.integrable_cont _ (cin.comp (RH.SpectralWeight.cont_update l _))
  have iR : ∀ p : SUN 2 × SUN 2, ∀ c : ℝ, Integrable (fun g => c * Real.exp (⟪H l, qu g⟫_ℝ + b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g))))
      (sunHaar 2) := fun p c => RH.SpectralWeight.integrable_cont _ (by have := cT p; fun_prop)
  have hθ1 : (0 : ℝ) ≤ 1 - β ^ 2 / 24 := by linarith
  refine near_cor spin_qu (spin_Mq hij hZ) (h := H i) (k := Mq i (update Z' j (H j))) (b := b) (θ := β ^ 2 / 24 + b₁ ^ 2 / 24)
    (C := CC ‖H m‖ β * CC ‖H l‖ b₁) (hH i) (by rw [norm_Mq hij hZ]; exact hH j) hb0 (by linarith) cR (mul_pos hC1 hC2) (by positivity) (by linarith)
    (fun p => ?_) (fun p => ?_) ?_
  · rw [twoW_eq hij hZ, Real.exp_add (_ + _)]
    set e₀ := Real.exp (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ) with he₀
    have he0 : 0 < e₀ := Real.exp_pos _
    set t := Real.exp (b * ⟪qu p.1, Mq i (update Z' j (qu p.2))⟫_ℝ) with ht
    have ht0 : 0 < t := Real.exp_pos _
    calc _ ≤ e₀ * (CC ‖H m‖ β * (1 - β ^ 2 / 24)) * (CC ‖H l‖ b₁ * (1 - b₁ ^ 2 / 24) * t) := by
          have h1 : 1 - (β ^ 2 / 24 + b₁ ^ 2 / 24) ≤ (1 - β ^ 2 / 24) * (1 - b₁ ^ 2 / 24) := by nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg b₁)]
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ CC ‖H m‖ β * CC ‖H l‖ b₁ * (e₀ * t))
          linarith
      _ ≤ e₀ * (CC ‖H m‖ β * (1 - β ^ 2 / 24)) * ∫ g, Real.exp (⟪H l, qu g⟫_ℝ + b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g)))
            ∂(sunHaar 2) := mul_le_mul_of_nonneg_left (hout p).1 (by positivity)
      _ ≤ _ := by
          rw [← integral_const_mul]
          refine integral_mono (iR p _) (iL p) fun g => ?_
          simp only
          rw [key, Real.exp_add (_ + _), ← he₀, Real.exp_add]
          have := mul_le_mul_of_nonneg_left (hin p g).1 (mul_pos he0 (Real.exp_pos ⟪H l, qu g⟫_ℝ)).le
          linarith
  · rw [twoW_eq hij hZ, Real.exp_add (_ + _)]
    set e₀ := Real.exp (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ) with he₀
    have he0 : 0 < e₀ := Real.exp_pos _
    calc _ ≤ e₀ * CC ‖H m‖ β * ∫ g, Real.exp (⟪H l, qu g⟫_ℝ + b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g))) ∂(sunHaar 2) := by
          rw [← integral_const_mul]
          refine integral_mono (iL p) (iR p _) fun g => ?_
          simp only
          rw [key, Real.exp_add (_ + _), ← he₀, Real.exp_add]
          have := mul_le_mul_of_nonneg_left (hin p g).2 (mul_pos he0 (Real.exp_pos ⟪H l, qu g⟫_ℝ)).le
          linarith
      _ ≤ e₀ * CC ‖H m‖ β * (CC ‖H l‖ b₁ * Real.exp (b * ⟪qu p.1, Mq i (update Z' j (qu p.2))⟫_ℝ)) := mul_le_mul_of_nonneg_left (hout p).2 (by positivity)
      _ = _ := by ring
  · have h1 := kapp_mono hb0 (by linarith : b ≤ 81 / 1000)
    have h2 : kapp (81 / 1000) ≤ 215 / 10000 := by unfold kapp; norm_num
    linarith

end cases

end RH.PatchGap

#print axioms RH.PatchGap.spin_Mq
#print axioms RH.PatchGap.field_avg
#print axioms RH.PatchGap.cor_held
#print axioms RH.PatchGap.cor_one
#print axioms RH.PatchGap.cor_two
