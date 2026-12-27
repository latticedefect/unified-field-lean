import Vendor.Whole.Dec25.FixedBox.SmallBall
import Vendor.Whole.Dec25.WeakCoupling.SharedLink

/-!
# On a plane with small plaquettes there is a field of axes that the links nearly keep

Tom, 2026-12-27: "now use typical configurations to get the exponent down".

`SU(2)`. An axis is an element `q` with trace 0; `turnBy q θ = cos θ + sin θ · q` is the turn by `θ` about it, from `1` to `−1`. To flip a plane of links slowly one turns them about axes, and the plaquettes in the plane do not notice as far as the links of the
plane carry the axis at one site to the axis at the next.

* `comm_sq`: the size of a commutator, `sz (A B A⁻¹ B⁻¹)² = 4 (|a|²|b|² − (a·b)²)`, `a`, `b` the vector parts. **`common_axis`**: two elements with a commutator of size at most `δ` have a common axis up to `2√δ`.
* **`axis_field_nat`**: on the torus `b × c` with links `u₁`, `u₂` and every plaquette of size at most `η` there is a field of axes that every link keeps up to `2√(bcη) + 2bcη`, the links across the seams included. Proof: carry one axis along a comb; the links off the
  comb close ladders of plaquettes, and at the seams stand the two holonomies, whose commutator is a ladder of all the plaquettes.
* `turn_mismatch`, `turn_step`, `turn_zero`, `turn_pi`: what turning costs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AxisField

open StatementsV3 RH.FixedBox RH.SharedLink

/-! ### 1. Coordinates -/

theorem ext_c {g h : SUN 2} (h0 : c0 g = c0 h) (h1 : c1 g = c1 h) (h2 : c2 g = c2 h) (h3 : c3 g = c3 h) : g = h := by
  have e0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := Complex.ext h0 h1
  have e1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := Complex.ext h2 h3
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact e0
  · show (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [YMIRBasin.ConcreteHaar.entry_zero_one, YMIRBasin.ConcreteHaar.entry_zero_one, e1]
  · exact e1
  · show (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [YMIRBasin.ConcreteHaar.entry_one_one, YMIRBasin.ConcreteHaar.entry_one_one, e0]

theorem sz_sq_c (g : SUN 2) : sz g ^ 2 = 2 * (1 - c0 g) := by rw [sz_sq, plaq_two, halfReTr_eq]

/-- The square of the vector part, and the product of two. -/
def vv (A : SUN 2) : ℝ := c1 A ^ 2 + c2 A ^ 2 + c3 A ^ 2
def vw (A B : SUN 2) : ℝ := c1 A * c1 B + c2 A * c2 B + c3 A * c3 B

theorem vv_nonneg (A : SUN 2) : 0 ≤ vv A := by unfold vv; positivity

theorem vw_sq_le (A B : SUN 2) : vw A B ^ 2 ≤ vv A * vv B := by
  unfold vw vv
  nlinarith [sq_nonneg (c1 A * c2 B - c2 A * c1 B), sq_nonneg (c1 A * c3 B - c3 A * c1 B), sq_nonneg (c2 A * c3 B - c3 A * c2 B)]

theorem comm_sq (A B : SUN 2) : sz (A * B * A⁻¹ * B⁻¹) ^ 2 = 4 * (vv A * vv B - vw A B ^ 2) := by
  have h : c0 (A * B * A⁻¹ * B⁻¹) = (c0 A ^ 2 + c1 A ^ 2 + c2 A ^ 2 + c3 A ^ 2) * (c0 B ^ 2 + c1 B ^ 2 + c2 B ^ 2 + c3 B ^ 2) - 2 * (vv A * vv B - vw A B ^ 2) := by
    simp only [vv, vw, c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv]; ring
  rw [sz_sq_c, h, sum_sq, sum_sq]; ring

/-! ### 2. A common axis -/

/-- The axis along a nonzero vector part. -/
def axisOf (A : SUN 2) (h : 0 < vv A) : SUN 2 :=
  su2 0 (c1 A / √(vv A)) (c2 A / √(vv A)) (c3 A / √(vv A)) (by
    have hs : √(vv A) ^ 2 = vv A := Real.sq_sqrt h.le
    have hn : √(vv A) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    rw [div_pow, div_pow, div_pow, hs]
    have : c1 A ^ 2 + c2 A ^ 2 + c3 A ^ 2 = vv A := rfl
    field_simp; linarith)

theorem vv_of_axis {q : SUN 2} (hq : c0 q = 0) : vv q = 1 := by have := sum_sq q; rw [hq] at this; unfold vv; linarith

theorem axisOf_vw (A B : SUN 2) (h : 0 < vv A) : c0 (axisOf A h) = 0 ∧ vw (axisOf A h) B ^ 2 * vv A = vw A B ^ 2 := by
  refine ⟨c0_su2 _ _ _ _ _, ?_⟩
  have hs : √(vv A) ^ 2 = vv A := Real.sq_sqrt h.le
  have hn : √(vv A) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have e : vw (axisOf A h) B = vw A B / √(vv A) := by
    simp only [vw, axisOf, c1_su2, c2_su2, c3_su2]; field_simp
  rw [e, div_pow, hs]; field_simp

/-- **A common axis**, up to `2√δ`, of two elements with a commutator of size `δ`. -/
theorem common_axis (A B : SUN 2) {δ : ℝ} (hδ : 0 ≤ δ) (h : sz (A * B * A⁻¹ * B⁻¹) ≤ δ) :
    ∃ q : SUN 2, c0 q = 0 ∧ sz (q * A * q⁻¹ * A⁻¹) ≤ 2 * √δ ∧ sz (q * B * q⁻¹ * B⁻¹) ≤ 2 * √δ := by
  have hc : 4 * (vv A * vv B - vw A B ^ 2) ≤ δ ^ 2 := by rw [← comm_sq]; exact pow_le_pow_left₀ (sz_nonneg _) h 2
  have hsd : √δ ^ 2 = δ := Real.sq_sqrt hδ
  have hs0 := Real.sqrt_nonneg δ
  have key : ∀ {q X : SUN 2}, c0 q = 0 → 4 * (vv X - vw q X ^ 2) ≤ 4 * δ → sz (q * X * q⁻¹ * X⁻¹) ≤ 2 * √δ := fun {q X} hq hX => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [comm_sq, vv_of_axis hq, one_mul, mul_pow, hsd]; linarith
  rcases le_or_gt δ (vv A) with hA | hA
  · rcases hδ.eq_or_lt with h0 | h0
    · -- the commutator vanishes
      subst h0
      rcases (vv_nonneg A).eq_or_lt with hz | hz
      · rcases (vv_nonneg B).eq_or_lt with hzB | hzB
        · refine ⟨su2 0 1 0 0 (by norm_num), c0_su2 _ _ _ _ _, key (c0_su2 _ _ _ _ _) ?_, key (c0_su2 _ _ _ _ _) ?_⟩ <;> nlinarith [sq_nonneg (vw (su2 0 1 0 0 (by norm_num)) A), sq_nonneg (vw (su2 0 1 0 0 (by norm_num)) B)]
        · obtain ⟨a1, a2⟩ := axisOf_vw B B hzB
          have a3 := (axisOf_vw B A hzB).2
          refine ⟨axisOf B hzB, a1, key a1 (by nlinarith [sq_nonneg (vw (axisOf B hzB) A)]), key a1 ?_⟩
          have : vw B B = vv B := by unfold vw vv; ring
          rw [this] at a2
          have : vw (axisOf B hzB) B ^ 2 = vv B := by
            have := mul_right_cancel₀ hzB.ne' (a2.trans (sq (vv B))); exact this
          linarith
      · obtain ⟨a1, a2⟩ := axisOf_vw A A hz
        have a3 := (axisOf_vw A B hz).2
        have e : vw A A = vv A := by unfold vw vv; ring
        rw [e] at a2
        have e2 : vw (axisOf A hz) A ^ 2 = vv A := mul_right_cancel₀ hz.ne' (a2.trans (sq (vv A)))
        refine ⟨axisOf A hz, a1, key a1 (by linarith), key a1 ?_⟩
        have : vv A * (vv B - vw (axisOf A hz) B ^ 2) ≤ vv A * 0 := by nlinarith
        have := le_of_mul_le_mul_left this hz
        linarith
    · have hz : 0 < vv A := h0.trans_le hA
      obtain ⟨a1, a2⟩ := axisOf_vw A A hz
      have a3 := (axisOf_vw A B hz).2
      have e : vw A A = vv A := by unfold vw vv; ring
      rw [e] at a2
      have e2 : vw (axisOf A hz) A ^ 2 = vv A := mul_right_cancel₀ hz.ne' (a2.trans (sq (vv A)))
      refine ⟨axisOf A hz, a1, key a1 (by linarith), key a1 ?_⟩
      have h1 : vv A * (vv B - vw (axisOf A hz) B ^ 2) ≤ vv A * δ := by nlinarith [mul_le_mul_of_nonneg_right hA hδ]
      linarith [le_of_mul_le_mul_left h1 hz]
  · rcases (vv_nonneg B).eq_or_lt with hzB | hzB
    · refine ⟨su2 0 1 0 0 (by norm_num), c0_su2 _ _ _ _ _, key (c0_su2 _ _ _ _ _) ?_, key (c0_su2 _ _ _ _ _) ?_⟩ <;> nlinarith [sq_nonneg (vw (su2 0 1 0 0 (by norm_num)) A), sq_nonneg (vw (su2 0 1 0 0 (by norm_num)) B)]
    · obtain ⟨a1, a2⟩ := axisOf_vw B B hzB
      have e : vw B B = vv B := by unfold vw vv; ring
      rw [e] at a2
      have e2 : vw (axisOf B hzB) B ^ 2 = vv B := mul_right_cancel₀ hzB.ne' (a2.trans (sq (vv B)))
      exact ⟨axisOf B hzB, a1, key a1 (by nlinarith [sq_nonneg (vw (axisOf B hzB) A)]), key a1 (by linarith)⟩

/-! ### 3. Turning about an axis -/

/-- The turn by `θ` about the axis `q`. -/
def turnBy (q : SUN 2) (hq : c0 q = 0) (θ : ℝ) : SUN 2 :=
  su2 (Real.cos θ) (Real.sin θ * c1 q) (Real.sin θ * c2 q) (Real.sin θ * c3 q) (by
    have h := vv_of_axis hq
    unfold vv at h
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (Real.sin θ) ^ 2 * h + this)

theorem turn_zero (q : SUN 2) (hq : c0 q = 0) : turnBy q hq 0 = 1 := by
  have o0 : c0 (1 : SUN 2) = 1 := by simp [c0]
  have o1 : c1 (1 : SUN 2) = 0 := by simp [c1]
  have o2 : c2 (1 : SUN 2) = 0 := by simp [c2]
  have o3 : c3 (1 : SUN 2) = 0 := by simp [c3]
  apply ext_c <;> simp only [turnBy, c0_su2, c1_su2, c2_su2, c3_su2, Real.cos_zero, Real.sin_zero, zero_mul, o0, o1, o2, o3]

theorem turn_pi (q : SUN 2) (hq : c0 q = 0) : c0 (turnBy q hq Real.pi) = -1 ∧ c1 (turnBy q hq Real.pi) = 0 ∧ c2 (turnBy q hq Real.pi) = 0 ∧ c3 (turnBy q hq Real.pi) = 0 := by
  simp only [turnBy, c0_su2, c1_su2, c2_su2, c3_su2, Real.cos_pi, Real.sin_pi, zero_mul, and_self]

/-- **A step of the turn**: `sz (turn θ₂ · turn θ₁⁻¹) ≤ |θ₂ − θ₁|`. -/
theorem turn_step (q : SUN 2) (hq : c0 q = 0) (θ₁ θ₂ : ℝ) : sz (turnBy q hq θ₂ * (turnBy q hq θ₁)⁻¹) ≤ |θ₂ - θ₁| := by
  have h := vv_of_axis hq
  unfold vv at h
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  have e : c0 (turnBy q hq θ₂ * (turnBy q hq θ₁)⁻¹) = Real.cos (θ₂ - θ₁) := by
    rw [Real.cos_sub]
    simp only [turnBy, c0_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_su2, c1_su2, c2_su2, c3_su2]
    linear_combination (Real.sin θ₂ * Real.sin θ₁) * h
  rw [sz_sq_c, e, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ₂ - θ₁)]

/-- **What a link sees of the turn**: the mismatch of the turned axes is at most that of the axes. -/
theorem turn_mismatch (q q' : SUN 2) (hq : c0 q = 0) (hq' : c0 q' = 0) (u : SUN 2) (θ : ℝ) :
    sz (turnBy q hq θ * u * (turnBy q' hq' θ)⁻¹ * u⁻¹) ≤ sz (q * u * q'⁻¹ * u⁻¹) := by
  refine abs_le_of_sq_le_sq' ?_ (sz_nonneg _) |>.2
  have e : c0 (turnBy q hq θ * u * (turnBy q' hq' θ)⁻¹ * u⁻¹) = Real.cos θ ^ 2 * (c0 u ^ 2 + c1 u ^ 2 + c2 u ^ 2 + c3 u ^ 2) + Real.sin θ ^ 2 * c0 (q * u * q'⁻¹ * u⁻¹) := by
    simp only [turnBy, c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_su2, c1_su2, c2_su2, c3_su2, hq, hq']; ring
  have h2 := sq_nonneg (sz (q * u * q'⁻¹ * u⁻¹))
  rw [sz_sq_c, e, sum_sq]
  rw [sz_sq_c] at h2 ⊢
  have h3 := Real.sin_sq_add_cos_sq θ
  nlinarith [mul_nonneg (sq_nonneg (Real.cos θ)) h2]

/-! ### 4. The field of axes on a plane -/

section Plane

variable (f₁ f₂ : ℕ → ℕ → SUN 2)

/-- The plaquette of the plane. -/
def pq (i j : ℕ) : SUN 2 := f₁ i j * f₂ (i + 1) j * (f₁ i (j + 1))⁻¹ * (f₂ i j)⁻¹

/-- The comb: first along the first direction, then along the second. -/
def spine : ℕ → SUN 2
  | 0 => 1
  | i + 1 => spine i * f₁ i 0

def tooth (i : ℕ) : ℕ → SUN 2
  | 0 => 1
  | j + 1 => tooth i j * f₂ i j

variable {f₁ f₂} {η : ℝ}

theorem ladder (h : ∀ i j, sz (pq f₁ f₂ i j) ≤ η) (i j : ℕ) :
    sz (tooth f₂ i j * f₁ i j * (tooth f₂ (i + 1) j)⁻¹ * (f₁ i 0)⁻¹) ≤ j * η := by
  induction j with
  | zero => simp [tooth, sz_one]
  | succ j ih =>
    have e : tooth f₂ i (j + 1) * f₁ i (j + 1) * (tooth f₂ (i + 1) (j + 1))⁻¹ * (f₁ i 0)⁻¹ =
        tooth f₂ i j * (pq f₁ f₂ i j)⁻¹ * (f₁ i j * (tooth f₂ (i + 1) j)⁻¹ * (f₁ i 0)⁻¹) := by
      simp only [tooth, pq]; group
    have e2 : tooth f₂ i j * (f₁ i j * (tooth f₂ (i + 1) j)⁻¹ * (f₁ i 0)⁻¹) = tooth f₂ i j * f₁ i j * (tooth f₂ (i + 1) j)⁻¹ * (f₁ i 0)⁻¹ := by group
    rw [e]
    refine (sz_mid_le _ _ _).trans ?_
    rw [e2, sz_inv]
    push_cast; linarith [h i j]

/-- Moving the element that is compared with an axis. -/
theorem axis_shift (q B Y : SUN 2) : sz (q * Y * q⁻¹ * Y⁻¹) ≤ sz (q * B * q⁻¹ * B⁻¹) + 2 * sz (Y * B⁻¹) := by
  have e : q * Y * q⁻¹ * Y⁻¹ = q * (Y * B⁻¹) * (B * q⁻¹ * B⁻¹ * (Y * B⁻¹)⁻¹) := by group
  have e2 : q * (B * q⁻¹ * B⁻¹ * (Y * B⁻¹)⁻¹) = (q * B * q⁻¹ * B⁻¹) * (Y * B⁻¹)⁻¹ := by group
  rw [e]
  refine (sz_mid_le _ _ _).trans ?_
  rw [e2]
  have := sz_mul_le (q * B * q⁻¹ * B⁻¹) (Y * B⁻¹)⁻¹
  rw [sz_inv] at this
  linarith

theorem axis_shift_one (q Y : SUN 2) : sz (q * Y * q⁻¹ * Y⁻¹) ≤ 2 * sz Y := by
  have := axis_shift q 1 Y
  simpa [sz_one] using this

variable {b c : ℕ}

/-- **The field of axes** on the torus `b × c`, for periodic links with every plaquette of size at most `η`. -/
theorem axis_field_nat (hb : 0 < b) (hc : 0 < c) (hη : 0 ≤ η) (h : ∀ i j, sz (pq f₁ f₂ i j) ≤ η)
    (p₁ : ∀ i j, f₁ (i + b) j = f₁ i j ∧ f₁ i (j + c) = f₁ i j) (p₂ : ∀ i j, f₂ (i + b) j = f₂ i j ∧ f₂ i (j + c) = f₂ i j) :
    ∃ q : ℕ → ℕ → SUN 2, (∀ i j, c0 (q i j) = 0) ∧ ∀ i j, i < b → j < c →
      sz (q i j * f₁ i j * (q (if i + 1 = b then 0 else i + 1) j)⁻¹ * (f₁ i j)⁻¹) ≤ 2 * √(b * c * η) + 2 * (b * c * η) ∧
        sz (q i j * f₂ i j * (q i (if j + 1 = c then 0 else j + 1))⁻¹ * (f₂ i j)⁻¹) ≤ 2 * √(b * c * η) + 2 * (b * c * η) := by
  set T := spine f₁ with hT
  set V := tooth f₂ with hV
  have hV0 : ∀ j, V b j = V 0 j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => show V b j * f₂ b j = V 0 j * f₂ 0 j; rw [ih, ← (p₂ 0 j).1, zero_add]
  -- the second holonomy, carried along the spine
  have hB : ∀ i, sz (T i * V i c * (T i)⁻¹ * (V 0 c)⁻¹) ≤ i * (c * η) := fun i => by
    induction i with
    | zero => simp [hT, spine, sz_one]
    | succ i ih =>
      have h1 := ladder h i c
      rw [show f₁ i c = f₁ i 0 by have := (p₁ i 0).2; rwa [zero_add] at this] at h1
      have e : T (i + 1) * V (i + 1) c * (T (i + 1))⁻¹ * (V 0 c)⁻¹ =
          T i * (V i c * f₁ i 0 * (V (i + 1) c)⁻¹ * (f₁ i 0)⁻¹)⁻¹ * (V i c * (T i)⁻¹ * (V 0 c)⁻¹) := by
        show T i * f₁ i 0 * V (i + 1) c * (T i * f₁ i 0)⁻¹ * (V 0 c)⁻¹ = _
        group
      have e2 : T i * (V i c * (T i)⁻¹ * (V 0 c)⁻¹) = T i * V i c * (T i)⁻¹ * (V 0 c)⁻¹ := by group
      rw [e]
      refine (sz_mid_le _ _ _).trans ?_
      rw [e2, sz_inv]
      push_cast; linarith
  have hcomm : sz (T b * V 0 c * (T b)⁻¹ * (V 0 c)⁻¹) ≤ b * c * η := by
    have := hB b; rw [hV0] at this; linarith
  obtain ⟨q₀, hq₀, hA, hBB⟩ := common_axis (T b) (V 0 c) (by positivity) hcomm
  set δ := (b : ℝ) * c * η with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hs0 := Real.sqrt_nonneg δ
  let G : ℕ → ℕ → SUN 2 := fun i j => T i * V i j
  have pure_conj : ∀ g : SUN 2, c0 (g⁻¹ * q₀ * g) = 0 := fun g => by
    simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, hq₀]; ring
  -- a link that carries the comb at `y'` to the comb at `y`, up to `Y`
  have carry : ∀ g g' x Y : SUN 2, g * x = Y * g' → sz (g⁻¹ * q₀ * g * x * (g'⁻¹ * q₀ * g')⁻¹ * x⁻¹) = sz (q₀ * Y * q₀⁻¹ * Y⁻¹) := fun g g' x Y hY => by
    have hx : x = g⁻¹ * Y * g' := by rw [mul_assoc, ← hY]; group
    rw [← sz_conj g⁻¹ (q₀ * Y * q₀⁻¹ * Y⁻¹)]
    congr 1
    rw [hx]; group
  refine ⟨fun i j => (G i j)⁻¹ * q₀ * G i j, fun i j => pure_conj _, fun i j hi hj => ⟨?_, ?_⟩⟩
  · -- the first direction
    have h1 := ladder h i j
    have hjc : (j : ℝ) * η ≤ δ := by
      have a1 : (j : ℝ) ≤ c := by exact_mod_cast hj.le
      have a2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have a3 : (0 : ℝ) ≤ c * η := by positivity
      rw [hδ]; nlinarith [mul_le_mul_of_nonneg_right a1 hη]
    set w := T i * (V i j * f₁ i j * (V (i + 1) j)⁻¹ * (f₁ i 0)⁻¹) * (T i)⁻¹ with hw
    have hwz : sz w ≤ j * η := by rw [hw, sz_conj]; exact h1
    have hG : G i j * f₁ i j = w * G (i + 1) j := by
      show T i * V i j * f₁ i j = w * (T i * f₁ i 0 * V (i + 1) j)
      rw [hw]; group
    by_cases hib : i + 1 = b
    · rw [if_pos hib]
      have hG2 : G i j * f₁ i j = w * T b * G 0 j := by
        rw [hG, hib]
        show w * (T b * V b j) = w * T b * (1 * V 0 j)
        rw [hV0, one_mul, mul_assoc w]
      rw [carry _ _ _ _ hG2]
      have := axis_shift q₀ (T b) (w * T b)
      rw [mul_inv_cancel_right] at this
      linarith
    · rw [if_neg hib, carry _ _ _ _ hG]
      have := axis_shift_one q₀ w
      linarith
  · by_cases hjc : j + 1 = c
    · rw [if_pos hjc]
      have hG2 : G i j * f₂ i j = T i * V i c * (T i)⁻¹ * G i 0 := by
        show T i * V i j * f₂ i j = T i * V i c * (T i)⁻¹ * (T i * 1)
        rw [← hjc]; show T i * V i j * f₂ i j = T i * (V i j * f₂ i j) * (T i)⁻¹ * (T i * 1); group
      rw [carry _ _ _ _ hG2]
      have := axis_shift q₀ (V 0 c) (T i * V i c * (T i)⁻¹)
      have h2 := hB i
      have hib : (i : ℝ) * (c * η) ≤ δ := by
        have a1 : (i : ℝ) ≤ b := by exact_mod_cast hi.le
        rw [hδ, mul_assoc]; exact mul_le_mul_of_nonneg_right a1 (by positivity)
      linarith
    · rw [if_neg hjc]
      have hG2 : G i j * f₂ i j = 1 * G i (j + 1) := by
        show T i * V i j * f₂ i j = 1 * (T i * (V i j * f₂ i j)); group
      rw [carry _ _ _ _ hG2]
      simp only [mul_one, inv_one, mul_inv_cancel, sz_one]
      positivity

end Plane

end RH.AxisField

end
