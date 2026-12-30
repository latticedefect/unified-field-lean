import Mathlib

/-!
# Moving a field one step: the cheapest field is smooth

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

Fields with values in the quaternions, on any finite commutative group `A` with four steps `e`. `curl e U μ ν x` is the difference of the two ways round one face, so for a unit field half its square is what the face costs.

* `curl_gauge`, `curl_mix`: a change of frame turns the curl; the curl of a mixture is the mixture of the curls, less the curl of the difference.
* `near`: the field one step on, brought back along the links of that step. It is a change of frame of the moved field, so it costs the same.
* **`mid_le`**: the field half way between a field and its neighbour costs less than the field by a quarter of the square of the difference of their curls, up to third powers of the curl.
* **`least_smooth`**: so where a field costs no more than its own half-way fields, the change of its curl at one step is bounded by third powers of the curl.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Quaternion

/-- The quaternions. -/
abbrev Q := Quaternion ℝ

section curl

variable {A ι : Type*} [AddCommGroup A] (e : ι → A)

/-- The difference of the two ways round one face. -/
def curl (U : A → ι → Q) (μ ν : ι) (x : A) : Q := U x μ * U (x + e μ) ν - U x ν * U (x + e ν) μ

/-- A change of frame. -/
def gauge (g : A → Q) (U : A → ι → Q) : A → ι → Q := fun x μ => g x * U x μ * (g (x + e μ))⁻¹

lemma curl_gauge {g : A → Q} (hg : ∀ x, g x ≠ 0) (U : A → ι → Q) (μ ν : ι) (x : A) : curl e (gauge e g U) μ ν x = g x * curl e U μ ν x * (g (x + e μ + e ν))⁻¹ := by
  have h1 : ∀ X Y : Q, ∀ y, X * (g y)⁻¹ * (g y * Y) = X * Y := fun X Y y => by rw [mul_assoc, inv_mul_cancel_left₀ (hg y)]
  unfold curl gauge
  rw [show x + e ν + e μ = x + e μ + e ν by abel]
  have h2 : g x * U x μ * (g (x + e μ))⁻¹ * (g (x + e μ) * U (x + e μ) ν * (g (x + e μ + e ν))⁻¹) = g x * (U x μ * U (x + e μ) ν) * (g (x + e μ + e ν))⁻¹ := by
    rw [← mul_assoc, h1]; simp only [mul_assoc]
  have h3 : g x * U x ν * (g (x + e ν))⁻¹ * (g (x + e ν) * U (x + e ν) μ * (g (x + e μ + e ν))⁻¹) = g x * (U x ν * U (x + e ν) μ) * (g (x + e μ + e ν))⁻¹ := by
    rw [← mul_assoc, h1]; simp only [mul_assoc]
  rw [h2, h3, mul_sub, sub_mul]

lemma curl_mix (U V : A → ι → Q) (s : ℝ) (μ ν : ι) (x : A) :
    curl e (fun x μ => (1 - s) • U x μ + s • V x μ) μ ν x = (1 - s) • curl e U μ ν x + s • curl e V μ ν x - (s * (1 - s)) • curl e (fun x μ => V x μ - U x μ) μ ν x := by
  unfold curl
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  module

lemma curl_le (U : A → ι → Q) (μ ν : ι) (x : A) : ‖curl e U μ ν x‖ ≤ ‖U x μ‖ * ‖U (x + e μ) ν‖ + ‖U x ν‖ * ‖U (x + e ν) μ‖ := by
  unfold curl
  exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])

lemma curl_swap (U : A → ι → Q) (μ ν : ι) (x : A) : curl e U ν μ x = -curl e U μ ν x := by unfold curl; abel

lemma curl_self (U : A → ι → Q) (μ : ι) (x : A) : curl e U μ μ x = 0 := sub_self _

/-- The field one step on, brought back. -/
def near (ρ : ι) (U : A → ι → Q) : A → ι → Q := gauge e (fun x => U x ρ) fun x => U (x + e ρ)

lemma ne_of_unit {q : Q} (h : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)

variable {U : A → ι → Q} (hU : ∀ x μ, ‖U x μ‖ = 1)
include hU

lemma near_unit (ρ : ι) (x : A) (μ : ι) : ‖near e ρ U x μ‖ = 1 := by
  unfold near gauge
  rw [norm_mul, norm_mul, norm_inv, hU, hU, hU]; norm_num

lemma curl_near (ρ μ ν : ι) (x : A) : curl e (near e ρ U) μ ν x = U x ρ * curl e U μ ν (x + e ρ) * (U (x + e μ + e ν) ρ)⁻¹ := by
  rw [near, curl_gauge e fun x => ne_of_unit (hU x ρ)]
  congr 2
  show U (x + e ρ) μ * U (x + e μ + e ρ) ν - U (x + e ρ) ν * U (x + e ν + e ρ) μ = _
  rw [show x + e μ + e ρ = x + e ρ + e μ by abel, show x + e ν + e ρ = x + e ρ + e ν by abel]; rfl

lemma norm_curl_near (ρ μ ν : ι) (x : A) : ‖curl e (near e ρ U) μ ν x‖ = ‖curl e U μ ν (x + e ρ)‖ := by
  rw [curl_near e hU, norm_mul, norm_mul, norm_inv, hU, hU]; norm_num

/-- The neighbour differs by the curl. -/
lemma near_sub (ρ : ι) (x : A) (μ : ι) : ‖near e ρ U x μ - U x μ‖ = ‖curl e U ρ μ x‖ := by
  have h : near e ρ U x μ - U x μ = curl e U ρ μ x * (U (x + e μ) ρ)⁻¹ := by
    unfold near gauge curl
    rw [sub_mul, mul_assoc (U x μ), mul_inv_cancel₀ (ne_of_unit (hU _ _)), mul_one]
  rw [h, norm_mul, norm_inv, hU]; norm_num

end curl

/-! ## Back to the unit sphere -/

/-- Put on the unit sphere. -/
def nrm (q : Q) : Q := ‖q‖⁻¹ • q

lemma norm_nrm {q : Q} (h : q ≠ 0) : ‖nrm q‖ = 1 := by
  unfold nrm
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma nrm_smul {q : Q} (h : q ≠ 0) : ‖q‖ • nrm q = q := by unfold nrm; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

lemma sphere {X Y : Q} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (a b : ℝ) : a * b * ‖X - Y‖ ^ 2 ≤ ‖a • X - b • Y‖ ^ 2 := by
  have h1 := @norm_sub_sq_real Q _ _ X Y
  have h2 := @norm_sub_sq_real Q _ _ (a • X) (b • Y)
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hX, hY] at h2
  rw [hX, hY] at h1
  rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  nlinarith [sq_nonneg (a - b)]

section back

variable {A ι : Type*} [AddCommGroup A] (e : ι → A)

/-- On the unit sphere the curl is not much more. -/
lemma curl_nrm {M : A → ι → Q} (hM : ∀ x μ, M x μ ≠ 0) (μ ν : ι) (x : A) :
    ‖M x μ‖ * ‖M (x + e μ) ν‖ * (‖M x ν‖ * ‖M (x + e ν) μ‖) * ‖curl e (fun x μ => nrm (M x μ)) μ ν x‖ ^ 2 ≤ ‖curl e M μ ν x‖ ^ 2 := by
  have h := sphere (X := nrm (M x μ) * nrm (M (x + e μ) ν)) (Y := nrm (M x ν) * nrm (M (x + e ν) μ))
    (by rw [norm_mul, norm_nrm (hM _ _), norm_nrm (hM _ _), one_mul]) (by rw [norm_mul, norm_nrm (hM _ _), norm_nrm (hM _ _), one_mul])
    (‖M x μ‖ * ‖M (x + e μ) ν‖) (‖M x ν‖ * ‖M (x + e ν) μ‖)
  refine h.trans_eq ?_
  unfold curl
  rw [← smul_mul_smul_comm, ← smul_mul_smul_comm, nrm_smul (hM _ _), nrm_smul (hM _ _), nrm_smul (hM _ _), nrm_smul (hM _ _)]

end back

/-! ## Arithmetic of one face -/

lemma face_a {m r : ℝ} (h0 : 0 ≤ m) (h1 : m ^ 2 = 1 - r ^ 2 / 4) : m ≤ 1 ∧ 1 - r ^ 2 / 4 ≤ m := by
  have h4 : m ≤ 1 := by nlinarith [sq_nonneg r]
  exact ⟨h4, by nlinarith⟩

lemma face_b {a b s t : ℝ} (h2 : a ≤ 1) (h3 : 0 ≤ b) (h4 : b ≤ 1) (h5 : 1 - s ≤ a) (h6 : 1 - t ≤ b) : 1 - s - t ≤ a * b := by nlinarith

lemma face_c {S p V H : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (h2 : 1 - S / 4 ≤ p) (h3 : p * V ^ 2 ≤ H ^ 2) : V ^ 2 ≤ H ^ 2 * (1 + S / 2) := by
  have h4 : (1 - S / 4) * V ^ 2 ≤ H ^ 2 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg V)).trans h3
  have h5 : 1 ≤ (1 - S / 4) * (1 + S / 2) := by nlinarith
  calc V ^ 2 = 1 * V ^ 2 := (one_mul _).symm
    _ ≤ (1 - S / 4) * (1 + S / 2) * V ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg V)
    _ = (1 - S / 4) * V ^ 2 * (1 + S / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by linarith)

lemma face_d {a P T H : ℝ} (hT : 0 ≤ T) (hP : 0 ≤ P) (hH : 0 ≤ H) (h1 : P ≤ a) (h2 : H ≤ P / 2 + T / 4) : H ^ 2 ≤ P ^ 2 / 4 + a * T / 4 + T ^ 2 / 16 := by
  have h3 : H ^ 2 ≤ (P / 2 + T / 4) ^ 2 := pow_le_pow_left₀ hH h2 2
  nlinarith [mul_le_mul_of_nonneg_right h1 hT]

lemma face_e {a T S r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hT0 : 0 ≤ T) (hS0 : 0 ≤ S) (h1 : T ≤ r ^ 2) (h2 : S ≤ r ^ 2) (h3 : T ≤ r) :
    a * T / 4 + T ^ 2 / 16 + (a / 2 + T / 4) * (S / 2) ≤ (a + r) ^ 3 := by
  have t1 : a * T ≤ a * r ^ 2 := mul_le_mul_of_nonneg_left h1 ha
  have t2 : T * T ≤ r ^ 2 * r := mul_le_mul h1 h3 hT0 (sq_nonneg r)
  have t3 : a * S ≤ a * r ^ 2 := mul_le_mul_of_nonneg_left h2 ha
  have t4 : T * S ≤ r * r ^ 2 := mul_le_mul h3 h2 hS0 hr
  have t5 : (a + r) ^ 3 = a ^ 3 + 3 * a ^ 2 * r + 3 * (a * r ^ 2) + r ^ 2 * r := by ring
  have t6 : 0 ≤ a ^ 3 + 3 * a ^ 2 * r := by positivity
  have t7 : 0 ≤ a * r ^ 2 := by positivity
  have t8 : 0 ≤ r ^ 2 * r := by positivity
  have t9 : r * r ^ 2 = r ^ 2 * r := mul_comm _ _
  linarith [sq T]

lemma face_f {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * b + c * d ≤ (a + b + c + d) ^ 2 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 := by
  have : (a + b + c + d) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * (a * b) + 2 * (c * d) + 2 * (a * c) + 2 * (a * d) + 2 * (b * c) + 2 * (b * d) := by ring
  have h1 := mul_nonneg ha hb; have h2 := mul_nonneg hc hd; have h3 := mul_nonneg ha hc
  have h4 := mul_nonneg ha hd; have h5 := mul_nonneg hb hc; have h6 := mul_nonneg hb hd
  constructor <;> linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

lemma face_g {r1 r2 r3 r4 m1 m2 m3 m4 : ℝ} (l1 : 0 ≤ m1) (l2 : 0 ≤ m2) (l3 : 0 ≤ m3) (l4 : 0 ≤ m4)
    (q1 : m1 ^ 2 = 1 - r1 ^ 2 / 4) (q2 : m2 ^ 2 = 1 - r2 ^ 2 / 4) (q3 : m3 ^ 2 = 1 - r3 ^ 2 / 4) (q4 : m4 ^ 2 = 1 - r4 ^ 2 / 4) :
    1 - (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) / 4 ≤ m1 * m2 * (m3 * m4) := by
  obtain ⟨u1, v1⟩ := face_a l1 q1
  obtain ⟨u2, v2⟩ := face_a l2 q2
  obtain ⟨u3, v3⟩ := face_a l3 q3
  obtain ⟨u4, v4⟩ := face_a l4 q4
  have k3 := face_b u1 l2 u2 v1 v2
  have k4 := face_b u3 l4 u4 v3 v4
  have k5 := face_b (s := r1 ^ 2 / 4 + r2 ^ 2 / 4) (t := r3 ^ 2 / 4 + r4 ^ 2 / 4) (mul_le_one₀ u1 l2 u2) (mul_nonneg l3 l4) (mul_le_one₀ u3 l4 u4) (by linarith only [k3]) (by linarith only [k4])
  linarith only [k5]

lemma face_h {a S T P D H V Z E r : ℝ} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) (hr0 : 0 ≤ r) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hT1 : T ≤ 1 / 2) (hPn : 0 ≤ P) (hHn : 0 ≤ H)
    (hV : V ^ 2 ≤ H ^ 2 * (1 + S / 2)) (k1 : T ≤ r ^ 2) (k2 : S ≤ r ^ 2) (k3 : T ≤ r) (hD : D ≤ T) (hP2 : P ^ 2 / 4 = E - Z)
    (hadd : P ≤ a) (hle : H ≤ 1 / 2 * P + 1 / 4 * D) : V ^ 2 ≤ E - Z + (a + r) ^ 3 := by
  have hd := face_d hT0 hPn hHn hadd (by linarith only [hle, hD])
  have he := face_e (a := a) (T := T) (S := S) (r := r) ha hr0 hT0 hS0 k1 k2 k3
  have hH2 : H ≤ a / 2 + T / 4 := by linarith only [hle, hD, hadd]
  have hH1 : H ≤ 1 := by linarith only [hH2, ha1, hT1]
  have hHH : H ^ 2 ≤ a / 2 + T / 4 := by nlinarith only [hH2, hH1, hHn]
  have hSH := mul_le_mul_of_nonneg_right hHH (show 0 ≤ S / 2 by linarith only [hS0])
  linarith only [hV, hSH, he, hd, hP2]

/-- The arithmetic of one face. -/
lemma face_arith {f g r1 r2 r3 r4 P D Z H V m1 m2 m3 m4 : ℝ} (n1 : 0 ≤ r1) (n2 : 0 ≤ r2) (n3 : 0 ≤ r3) (n4 : 0 ≤ r4) (n5 : 0 ≤ f) (n6 : 0 ≤ g)
    (b1 : r1 ≤ 1 / 2) (b2 : r2 ≤ 1 / 2) (b3 : r3 ≤ 1 / 2) (b4 : r4 ≤ 1 / 2) (hf : f ≤ 1 / 2) (hg : g ≤ 1 / 2)
    (l1 : 0 ≤ m1) (l2 : 0 ≤ m2) (l3 : 0 ≤ m3) (l4 : 0 ≤ m4) (hPn : 0 ≤ P) (hHn : 0 ≤ H)
    (q1 : m1 ^ 2 = 1 - r1 ^ 2 / 4) (q2 : m2 ^ 2 = 1 - r2 ^ 2 / 4) (q3 : m3 ^ 2 = 1 - r3 ^ 2 / 4) (q4 : m4 ^ 2 = 1 - r4 ^ 2 / 4)
    (hm : m1 * m2 * (m3 * m4) * V ^ 2 ≤ H ^ 2) (hD : D ≤ r1 * r2 + r3 * r4) (hP2 : P ^ 2 / 4 = f ^ 2 / 2 + g ^ 2 / 2 - Z ^ 2 / 4)
    (hadd : P ≤ f + g) (hle : H ≤ 1 / 2 * P + 1 / 4 * D) : V ^ 2 ≤ f ^ 2 / 2 + g ^ 2 / 2 - Z ^ 2 / 4 + (f + g + r1 + r2 + r3 + r4) ^ 3 := by
  obtain ⟨k1, k2⟩ := face_f n1 n2 n3 n4
  have sq4 : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → r ^ 2 ≤ 1 / 4 := fun r h0 h1 => by nlinarith only [h0, h1]
  have hV := face_c (S := r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) (by positivity) (by linarith only [sq4 r1 n1 b1, sq4 r2 n2 b2, sq4 r3 n3 b3, sq4 r4 n4 b4]) (face_g l1 l2 l3 l4 q1 q2 q3 q4) hm
  have t1 : r1 * r2 ≤ 1 / 2 * r2 := mul_le_mul_of_nonneg_right b1 n2
  have t2 : r3 * r4 ≤ 1 / 2 * r4 := mul_le_mul_of_nonneg_right b3 n4
  have h := face_h (r := r1 + r2 + r3 + r4) (by positivity) (by positivity) (by positivity) (add_nonneg n5 n6) (by linarith only [hf, hg]) (by linarith only [t1, t2, b2, b4]) hPn hHn hV k1 k2 (by linarith only [t1, t2, n1, n2, n3, n4]) hD hP2 hadd hle
  rwa [show f + g + r1 + r2 + r3 + r4 = f + g + (r1 + r2 + r3 + r4) by ring]

/-! ## Half way to the neighbour -/

section mid

variable {A : Type*} [AddCommGroup A] (e : Fin 4 → A)

/-- Half way between a field and its neighbour. -/
def half (ρ : Fin 4) (U : A → Fin 4 → Q) : A → Fin 4 → Q := fun x μ => (1 - (1 / 2 : ℝ)) • U x μ + (1 / 2 : ℝ) • near e ρ U x μ

/-- The same, put back on the unit sphere. -/
def mid (ρ : Fin 4) (U : A → Fin 4 → Q) : A → Fin 4 → Q := fun x μ => nrm (half e ρ U x μ)

variable {U : A → Fin 4 → Q} (hU : ∀ x μ, ‖U x μ‖ = 1) (hs : ∀ μ ν x, ‖curl e U μ ν x‖ ≤ 1 / 2)
include hU hs

lemma half_sq (ρ : Fin 4) (x : A) (μ : Fin 4) : ‖half e ρ U x μ‖ ^ 2 = 1 - ‖curl e U ρ μ x‖ ^ 2 / 4 := by
  have h1 := parallelogram_law_with_norm ℝ (U x μ) (near e ρ U x μ)
  have h2 : half e ρ U x μ = (1 / 2 : ℝ) • (U x μ + near e ρ U x μ) := by unfold half; module
  rw [← near_sub e hU, h2, norm_smul, norm_sub_rev]
  rw [hU, near_unit e hU] at h1
  rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  nlinarith

lemma half_ne (ρ : Fin 4) (x : A) (μ : Fin 4) : half e ρ U x μ ≠ 0 := fun h => by
  have h1 := half_sq e hU hs ρ x μ
  rw [h, norm_zero] at h1
  nlinarith [hs ρ μ x, norm_nonneg (curl e U ρ μ x)]

lemma mid_unit (ρ : Fin 4) (x : A) (μ : Fin 4) : ‖mid e ρ U x μ‖ = 1 := norm_nrm (half_ne e hU hs ρ x μ)

/-- **One face of the half-way field.** -/
theorem mid_face (ρ μ ν : Fin 4) (x : A) : ‖curl e (mid e ρ U) μ ν x‖ ^ 2 ≤
    ‖curl e U μ ν x‖ ^ 2 / 2 + ‖curl e U μ ν (x + e ρ)‖ ^ 2 / 2 - ‖curl e (near e ρ U) μ ν x - curl e U μ ν x‖ ^ 2 / 4 +
      (‖curl e U μ ν x‖ + ‖curl e U μ ν (x + e ρ)‖ + ‖curl e U ρ μ x‖ + ‖curl e U ρ ν (x + e μ)‖ + ‖curl e U ρ ν x‖ + ‖curl e U ρ μ (x + e ν)‖) ^ 3 := by
  have hn := norm_curl_near e hU ρ μ ν x
  have hm := curl_nrm e (half_ne e hU hs ρ) μ ν x
  have hD : ‖curl e (fun x μ => near e ρ U x μ - U x μ) μ ν x‖ ≤ ‖curl e U ρ μ x‖ * ‖curl e U ρ ν (x + e μ)‖ + ‖curl e U ρ ν x‖ * ‖curl e U ρ μ (x + e ν)‖ := by
    refine (curl_le e _ μ ν x).trans_eq ?_
    simp only [near_sub e hU]
  have hc : curl e (half e ρ U) μ ν x = (1 / 2 : ℝ) • (curl e U μ ν x + curl e (near e ρ U) μ ν x) - (1 / 4 : ℝ) • curl e (fun x μ => near e ρ U x μ - U x μ) μ ν x := by
    unfold half; rw [curl_mix]; module
  have hp := parallelogram_law_with_norm ℝ (curl e U μ ν x) (curl e (near e ρ U) μ ν x)
  rw [norm_sub_rev (curl e U μ ν x), hn] at hp
  have hadd : ‖curl e U μ ν x + curl e (near e ρ U) μ ν x‖ ≤ ‖curl e U μ ν x‖ + ‖curl e U μ ν (x + e ρ)‖ := (norm_add_le _ _).trans_eq (by rw [hn])
  have hle : ‖curl e (half e ρ U) μ ν x‖ ≤ 1 / 2 * ‖curl e U μ ν x + curl e (near e ρ U) μ ν x‖ + 1 / 4 * ‖curl e (fun x μ => near e ρ U x μ - U x μ) μ ν x‖ := by
    rw [hc]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul]; norm_num
  exact face_arith (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hs ρ μ x) (hs ρ ν (x + e μ)) (hs ρ ν x) (hs ρ μ (x + e ν)) (hs μ ν x) (hs μ ν (x + e ρ))
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (half_sq e hU hs ρ x μ) (half_sq e hU hs ρ (x + e μ) ν) (half_sq e hU hs ρ x ν) (half_sq e hU hs ρ (x + e ν) μ)
    hm hD (by linarith) hadd hle

end mid

/-! ## The whole field -/

section sum

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A)

/-- Four times what the field costs. -/
def en (U : A → Fin 4 → Q) : ℝ := ∑ x, ∑ μ, ∑ ν, ‖curl e U μ ν x‖ ^ 2

/-- The curl at a site, all six planes together. -/
def size (U : A → Fin 4 → Q) (x : A) : ℝ := √(∑ μ, ∑ ν, ‖curl e U μ ν x‖ ^ 2)

lemma size_sq (U : A → Fin 4 → Q) (x : A) : size e U x ^ 2 = ∑ μ, ∑ ν, ‖curl e U μ ν x‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma size_nonneg (U : A → Fin 4 → Q) (x : A) : 0 ≤ size e U x := Real.sqrt_nonneg _

lemma sum_size (U : A → Fin 4 → Q) : ∑ x, size e U x ^ 2 = en e U := sum_congr rfl fun x _ => size_sq e U x

lemma curl_le_size (U : A → Fin 4 → Q) (μ ν : Fin 4) (x : A) : ‖curl e U μ ν x‖ ≤ size e U x := by
  refine Real.le_sqrt_of_sq_le ?_
  exact (single_le_sum (f := fun ν => ‖curl e U μ ν x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ ν)).trans
    (single_le_sum (f := fun μ => ∑ ν, ‖curl e U μ ν x‖ ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ μ))

lemma cube_le (U : A → Fin 4 → Q) : ∑ x, ∑ μ, ∑ ν, ‖curl e U μ ν x‖ ^ 3 ≤ ∑ x, size e U x ^ 3 := by
  refine sum_le_sum fun x _ => ?_
  calc ∑ μ, ∑ ν, ‖curl e U μ ν x‖ ^ 3 ≤ ∑ μ, ∑ ν, size e U x * ‖curl e U μ ν x‖ ^ 2 := by
        refine sum_le_sum fun μ _ => sum_le_sum fun ν _ => ?_
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right (curl_le_size e U μ ν x) (sq_nonneg _)
    _ = size e U x ^ 3 := by simp only [← mul_sum]; rw [← size_sq]; ring

lemma shift_sum (f : A → ℝ) (a : A) : ∑ x, f (x + a) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight a) f

lemma six (a b c d f g : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (a + b + c + d + f + g) ^ 3 ≤ 36 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + f ^ 3 + g ^ 3) := by
  have h := pow_sum_div_card_le_sum_pow (s := (univ : Finset (Fin 6))) (f := ![a, b, c, d, f, g]) (fun i _ => by fin_cases i <;> simpa) 2
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, card_univ, Fintype.card_fin] at h
  norm_num at h
  linarith

variable {U : A → Fin 4 → Q} (hU : ∀ x μ, ‖U x μ‖ = 1) (hs : ∀ μ ν x, ‖curl e U μ ν x‖ ≤ 1 / 2)
include hU hs

/-- **The half-way field costs less**, up to third powers of the curl. -/
theorem mid_le (ρ : Fin 4) : en e (mid e ρ U) ≤ en e U - (∑ x, ∑ μ, ∑ ν, ‖curl e (near e ρ U) μ ν x - curl e U μ ν x‖ ^ 2) / 4 + 648 * ∑ x, size e U x ^ 3 := by
  set c : Fin 4 → Fin 4 → A → ℝ := fun μ ν x => ‖curl e U μ ν x‖ with hc
  have c0 : ∀ μ ν x, 0 ≤ c μ ν x := fun _ _ _ => norm_nonneg _
  set K := ∑ x, ∑ μ, ∑ ν, c μ ν x ^ 3 with hK
  have hKs : K ≤ ∑ x, size e U x ^ 3 := cube_le e U
  have sw : ∀ g : Fin 4 → Fin 4 → A → ℝ, ∑ x, ∑ μ, ∑ ν, g μ ν x = ∑ μ, ∑ ν, ∑ x, g μ ν x := fun g => by
    rw [sum_comm]; exact sum_congr rfl fun μ _ => sum_comm
  have hK' : K = ∑ μ, ∑ ν, ∑ x, c μ ν x ^ 3 := sw _
  have row : ∑ μ, ∑ x, c ρ μ x ^ 3 ≤ K := by
    rw [hK']
    exact single_le_sum (f := fun μ => ∑ ν, ∑ x, c μ ν x ^ 3) (fun μ _ => sum_nonneg fun ν _ => sum_nonneg fun x _ => pow_nonneg (c0 _ _ _) 3) (mem_univ ρ)
  have k2 : ∑ x, ∑ μ, ∑ ν, c μ ν (x + e ρ) ^ 3 = K := by
    rw [sw, hK']; exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => shift_sum (fun x => c μ ν x ^ 3) _
  have k3 : ∑ x, ∑ μ, ∑ _ν : Fin 4, c ρ μ x ^ 3 ≤ 4 * K := by
    rw [sw (fun μ _ x => c ρ μ x ^ 3)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    exact_mod_cast mul_le_mul_of_nonneg_left row (by norm_num : (0 : ℝ) ≤ 4)
  have k4 : ∑ x, ∑ μ, ∑ ν, c ρ ν (x + e μ) ^ 3 ≤ 4 * K := by
    rw [sw]
    simp only [fun μ ν => shift_sum (fun x => c ρ ν x ^ 3) (e μ), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast mul_le_mul_of_nonneg_left row (by norm_num : (0 : ℝ) ≤ 4)
  have k5 : ∑ x, ∑ _μ : Fin 4, ∑ ν, c ρ ν x ^ 3 ≤ 4 * K := by
    rw [sw (fun _ ν x => c ρ ν x ^ 3)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast mul_le_mul_of_nonneg_left row (by norm_num : (0 : ℝ) ≤ 4)
  have k6 : ∑ x, ∑ μ, ∑ ν, c ρ μ (x + e ν) ^ 3 ≤ 4 * K := by
    rw [sw]
    simp only [fun μ ν => shift_sum (fun x => c ρ μ x ^ 3) (e ν), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    exact_mod_cast mul_le_mul_of_nonneg_left row (by norm_num : (0 : ℝ) ≤ 4)
  have e1 : ∑ x, ∑ μ, ∑ ν, c μ ν (x + e ρ) ^ 2 = en e U := by
    rw [sw]; unfold en; rw [sw]; exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => shift_sum (fun x => c μ ν x ^ 2) _
  have main : en e (mid e ρ U) ≤ ∑ x, ∑ μ, ∑ ν, (c μ ν x ^ 2 / 2 + c μ ν (x + e ρ) ^ 2 / 2 - ‖curl e (near e ρ U) μ ν x - curl e U μ ν x‖ ^ 2 / 4 +
      36 * (c μ ν x ^ 3 + c μ ν (x + e ρ) ^ 3 + c ρ μ x ^ 3 + c ρ ν (x + e μ) ^ 3 + c ρ ν x ^ 3 + c ρ μ (x + e ν) ^ 3)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun μ _ => sum_le_sum fun ν _ => (mid_face e hU hs ρ μ ν x).trans (add_le_add_right ?_ _)
    exact six _ _ _ _ _ _ (c0 _ _ _) (c0 _ _ _) (c0 _ _ _) (c0 _ _ _) (c0 _ _ _) (c0 _ _ _)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div] at main
  rw [e1, k2] at main
  have e2 : ∑ x, ∑ μ, ∑ ν, c μ ν x ^ 2 = en e U := rfl
  rw [e2, ← hK] at main
  linarith

/-- **Where a field costs no more than its half-way fields, its curl changes little at one step.** -/
theorem least_smooth (ρ : Fin 4) (hl : en e U ≤ en e (mid e ρ U)) : ∑ x, (size e U (x + e ρ) - size e U x) ^ 2 ≤ 2592 * ∑ x, size e U x ^ 3 := by
  have h1 := mid_le e hU hs ρ
  have h2 : ∑ x, (size e U (x + e ρ) - size e U x) ^ 2 ≤ ∑ x, ∑ μ, ∑ ν, ‖curl e (near e ρ U) μ ν x - curl e U μ ν x‖ ^ 2 := by
    refine sum_le_sum fun x _ => ?_
    set v : PiLp 2 fun _ : Fin 4 × Fin 4 => Q := WithLp.toLp 2 fun p => curl e (near e ρ U) p.1 p.2 x with hv
    set w : PiLp 2 fun _ : Fin 4 × Fin 4 => Q := WithLp.toLp 2 fun p => curl e U p.1 p.2 x with hw
    have hw1 : size e U x = ‖w‖ := by
      rw [PiLp.norm_eq_of_L2, Fintype.sum_prod_type]; rfl
    have hv1 : size e U (x + e ρ) = ‖v‖ := by
      rw [PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
      unfold size
      congr 1
      exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by rw [← norm_curl_near e hU]
    have hvw : ∑ μ, ∑ ν, ‖curl e (near e ρ U) μ ν x - curl e U μ ν x‖ ^ 2 = ‖v - w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; rfl
    rw [hvw, hw1, hv1, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le v w) 2
  linarith

end sum

end RH.ClogLimit

end

#print axioms RH.ClogLimit.mid_le
#print axioms RH.ClogLimit.least_smooth
