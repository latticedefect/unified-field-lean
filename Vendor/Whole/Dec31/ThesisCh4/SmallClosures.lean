import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 4 (September text): small items closed — the braid centre, the dephased entropies, the exchange ratio,
the golden Frobenius pair

From `docs/thesis_ch4_substrate_september_2026-09-25.md`; items 96, 127, 138, 133 (and 19's quadratic) of the chapter 4
list. Fresh proofs: nothing in the tree states these (searched: `braid`, `PresentedGroup`, `dephased`, `binary entropy`,
`exchange time`, `X² + X + 2`).

* **Item 96, the braid group `B₃`** (`Braid3`, a presented group on `σ₁, σ₂` with `σ₁σ₂σ₁ = σ₂σ₁σ₂`):
  `(σ₁σ₂)³ = (σ₁σ₂σ₁)²` (`braid_full_twist`), this element is **central** (`full_twist_central`: it commutes with every
  element, by `PresentedGroup.generated_by`), and **nontrivial**: the representation `σ₁ ↦ [[1, 1], [0, 1]]`,
  `σ₂ ↦ [[1, 0], [−1, 1]]` into `SL₂(ℤ)` sends it to `−I` (`full_twist_to_SL2`, `full_twist_ne_one`). This is the central
  extension `1 → ℤ → B₃ → PSL₂(ℤ) → 1` seen at the generator of the centre; and `lcm(3, 143) = 429` (`lcm_429`).
* **Item 127, the dephased entropies**: for `p₀,₁ = (1 ± c)/2`, `−p₀ log p₀ − p₁ log p₁ = −½ log(p₀p₁) − (c/2) log(p₀/p₁)`
  (`binary_entropy_split`), so at `c = 1/√3` (the `[111]` state, odds `2 + √3`, product `1/6`)
  `S_[111] = ½ log 6 − (1/(2√3)) log(2 + √3)`, and at `c = 1/√5` (the golden direction, odds `φ²`, product `1/5`)
  `S_golden = ½ log 5 − (1/√5) log φ` (`entropy_111`, `entropy_golden`).
* **Item 138**: exchange times `t = π/(2|λ|)` on the two channels `λ = φ, −1/φ` have ratio `φ²` (`exchange_ratio`).
* **Items 133, 19**: the golden pair `λ = −φ, 1/φ` of `B₂(167)` has trace `−1` and product `−1`; its Frobenius (Ihara)
  quadratic `X² − (λ₁ + λ₂)X + 2 = X² + X + 2` has discriminant `−7`, its roots `(−1 ± √−7)/2` have norm 2, and the
  product of the two local factors is `(1 + φu + 2u²)(1 − u/φ + 2u²) = 1 + u + 3u² + 2u³ + 4u⁴` (`golden_frobenius`).
-/

set_option autoImplicit false

namespace RH.ThesisCh4.SmallClosures

/-! ## Item 96: the braid group on three strands -/

/-- The braid relation `σ₁σ₂σ₁ (σ₂σ₁σ₂)⁻¹`. -/
def braidRel : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹

/-- `B₃ = ⟨σ₁, σ₂ | σ₁σ₂σ₁ = σ₂σ₁σ₂⟩`. -/
abbrev Braid3 := PresentedGroup ({braidRel} : Set (FreeGroup (Fin 2)))

def σ₁ : Braid3 := PresentedGroup.of 0
def σ₂ : Braid3 := PresentedGroup.of 1

theorem braid : σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂ := by
  have h := PresentedGroup.one_of_mem (rels := ({braidRel} : Set (FreeGroup (Fin 2)))) (Set.mem_singleton _)
  simp only [braidRel] at h
  exact mul_inv_eq_one.mp h

/-- `Δ = σ₁σ₂σ₁` and the full twist `Δ²`. -/
def Δ : Braid3 := σ₁ * σ₂ * σ₁

theorem braid_full_twist : (σ₁ * σ₂) ^ 3 = Δ ^ 2 := by
  have hb := braid
  simp only [Δ, pow_succ, pow_zero, one_mul]
  calc σ₁ * σ₂ * (σ₁ * σ₂) * (σ₁ * σ₂) = σ₁ * σ₂ * σ₁ * (σ₂ * σ₁ * σ₂) := by group
    _ = σ₁ * σ₂ * σ₁ * (σ₁ * σ₂ * σ₁) := by rw [hb]

theorem Δ_σ₁ : Δ * σ₁ = σ₂ * Δ := by
  have hb := braid
  calc Δ * σ₁ = σ₁ * σ₂ * σ₁ * σ₁ := rfl
    _ = σ₂ * σ₁ * σ₂ * σ₁ := by rw [hb]
    _ = σ₂ * Δ := by simp only [Δ]; group

theorem Δ_σ₂ : Δ * σ₂ = σ₁ * Δ := by
  have hb := braid
  calc Δ * σ₂ = σ₁ * (σ₂ * σ₁ * σ₂) := by simp only [Δ]; group
    _ = σ₁ * (σ₁ * σ₂ * σ₁) := by rw [hb]
    _ = σ₁ * Δ := rfl

/-- **The full twist is central.** -/
theorem full_twist_central (g : Braid3) : Δ ^ 2 * g = g * Δ ^ 2 := by
  have h : g ∈ Subgroup.centralizer ({Δ ^ 2} : Set Braid3) := by
    refine PresentedGroup.generated_by _ _ (fun j => ?_) g
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    fin_cases j
    · show Δ ^ 2 * σ₁ = σ₁ * Δ ^ 2
      rw [pow_two, mul_assoc, Δ_σ₁, ← mul_assoc, Δ_σ₂, mul_assoc]
    · show Δ ^ 2 * σ₂ = σ₂ * Δ ^ 2
      rw [pow_two, mul_assoc, Δ_σ₂, ← mul_assoc, Δ_σ₁, mul_assoc]
  exact (Subgroup.mem_centralizer_iff.mp h (Δ ^ 2) rfl)

/-- The two generators in `SL₂(ℤ)`. -/
def S₁ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩
def S₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; -1, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩

theorem S₁_coe : (S₁ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl
theorem S₂_coe : (S₂ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := rfl

def gens : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ := ![S₁, S₂]

theorem gens_braid : ∀ r ∈ ({braidRel} : Set (FreeGroup (Fin 2))), FreeGroup.lift gens r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  subst hr
  simp only [braidRel, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
  ext i j
  simp only [gens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.SpecialLinearGroup.coe_mul, S₁_coe, S₂_coe]
  fin_cases i <;> fin_cases j <;> decide

/-- The representation `B₃ → SL₂(ℤ)`. -/
def rep : Braid3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ := PresentedGroup.toGroup gens_braid

/-- **The full twist goes to `−I`.** -/
theorem full_twist_to_SL2 : ((rep (Δ ^ 2) : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  simp only [Δ, σ₁, σ₂, rep, map_pow, map_mul, PresentedGroup.toGroup.of, Matrix.SpecialLinearGroup.coe_pow,
    Matrix.SpecialLinearGroup.coe_mul, gens, Matrix.cons_val_zero, Matrix.cons_val_one, S₁_coe, S₂_coe]
  decide

/-- **The full twist is not the identity.** -/
theorem full_twist_ne_one : Δ ^ 2 ≠ 1 := by
  intro h
  have h2 := full_twist_to_SL2
  rw [h, map_one] at h2
  have := congrFun (congrFun h2 0) 0
  simp at this

theorem lcm_429 : Nat.lcm 3 143 = 429 ∧ 429 = 3 * 143 := by norm_num

/-! ## Item 127: the dephased entropies -/

/-- **The binary entropy, split**: for `p₀,₁ = (1 ± c)/2` with `0 < c < 1`,
`−p₀ log p₀ − p₁ log p₁ = −½ log(p₀p₁) − (c/2) log(p₀/p₁)`. -/
theorem binary_entropy_split (c : ℝ) (h0 : 0 < c) (h1 : c < 1) :
    -((1 + c) / 2) * Real.log ((1 + c) / 2) - (1 - c) / 2 * Real.log ((1 - c) / 2) =
      -(1 / 2) * Real.log ((1 + c) / 2 * ((1 - c) / 2)) - c / 2 * Real.log (((1 + c) / 2) / ((1 - c) / 2)) := by
  have ha : (1 + c) / 2 ≠ 0 := by positivity
  have hb : (1 - c) / 2 ≠ 0 := by intro h; linarith
  rw [Real.log_mul ha hb, Real.log_div ha hb]
  ring

/-- **`S_[111] = ½ log 6 − (1/(2√3)) log(2 + √3)`** (the `[111]` state: `c = cos θ = 1/√3`). -/
theorem entropy_111 (c : ℝ) (hc : c = 1 / Real.sqrt 3) :
    -((1 + c) / 2) * Real.log ((1 + c) / 2) - (1 - c) / 2 * Real.log ((1 - c) / 2) =
      1 / 2 * Real.log 6 - 1 / (2 * Real.sqrt 3) * Real.log (2 + Real.sqrt 3) := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hgt : 1 < Real.sqrt 3 := by nlinarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by rw [hc, div_lt_one hpos]; exact hgt
  rw [binary_entropy_split c hc0 hc1]
  have e1 : (1 + c) / 2 * ((1 - c) / 2) = 6⁻¹ := by
    rw [hc]; field_simp; nlinarith
  have e2 : ((1 + c) / 2) / ((1 - c) / 2) = 2 + Real.sqrt 3 := by
    have : Real.sqrt 3 - 1 ≠ 0 := by linarith
    rw [hc]; field_simp; nlinarith
  rw [e1, e2, Real.log_inv, hc]
  ring

/-- **`S_golden = ½ log 5 − (1/√5) log φ`** (the golden direction: `c = cos θ = 1/√5`, odds `φ²`). -/
theorem entropy_golden (c : ℝ) (hc : c = 1 / Real.sqrt 5) :
    -((1 + c) / 2) * Real.log ((1 + c) / 2) - (1 - c) / 2 * Real.log ((1 - c) / 2) =
      1 / 2 * Real.log 5 - 1 / Real.sqrt 5 * Real.log Real.goldenRatio := by
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hgt : 1 < Real.sqrt 5 := by nlinarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by rw [hc, div_lt_one hpos]; exact hgt
  rw [binary_entropy_split c hc0 hc1]
  have e1 : (1 + c) / 2 * ((1 - c) / 2) = 5⁻¹ := by
    rw [hc]; field_simp; nlinarith
  have e2 : ((1 + c) / 2) / ((1 - c) / 2) = Real.goldenRatio ^ 2 := by
    have : Real.sqrt 5 - 1 ≠ 0 := by linarith
    rw [hc, Real.goldenRatio]; field_simp; nlinarith
  rw [e1, e2, Real.log_inv, Real.log_pow, hc]
  push_cast; ring

/-! ## Item 138: the exchange-time ratio -/

/-- **Exchange times on the channels `φ` and `−1/φ`** (`t = π/(2|λ|)`): ratio `φ²`. -/
theorem exchange_ratio :
    (Real.pi / (2 * |-(1 / Real.goldenRatio)|)) / (Real.pi / (2 * |Real.goldenRatio|)) = Real.goldenRatio ^ 2 := by
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [abs_neg, abs_of_pos (by positivity), abs_of_pos hφ]
  have hπ : 0 < Real.pi := Real.pi_pos
  field_simp

/-! ## Items 133, 19: the golden Frobenius pair -/

/-- **The golden pair's Frobenius quadratic**: `λ₁ = −φ`, `λ₂ = 1/φ` have sum and product `−1`; `X² + X + 2` has
discriminant `−7`; its roots `(−1 ± √−7)/2` have norm `2`; and the two Ihara factors multiply to
`1 + u + 3u² + 2u³ + 4u⁴`. -/
theorem golden_frobenius (u : ℝ) :
    -Real.goldenRatio + 1 / Real.goldenRatio = -1 ∧ -Real.goldenRatio * (1 / Real.goldenRatio) = -1 ∧
      (1 : ℤ) ^ 2 - 4 * 2 = -7 ∧ ((-1 : ℚ) / 2) ^ 2 + 7 * (1 / 2) ^ 2 = 2 ∧
      (1 + Real.goldenRatio * u + 2 * u ^ 2) * (1 - u / Real.goldenRatio + 2 * u ^ 2) =
        1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4 := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hinv : 1 / Real.goldenRatio = Real.goldenRatio - 1 := by
    rw [one_div, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · rw [hinv]; ring
  · field_simp
  · rw [div_eq_mul_one_div, hinv]; linear_combination (-u ^ 2) * hsq

end RH.ThesisCh4.SmallClosures

#print axioms RH.ThesisCh4.SmallClosures.braid_full_twist
#print axioms RH.ThesisCh4.SmallClosures.full_twist_central
#print axioms RH.ThesisCh4.SmallClosures.full_twist_ne_one
#print axioms RH.ThesisCh4.SmallClosures.lcm_429
#print axioms RH.ThesisCh4.SmallClosures.entropy_111
#print axioms RH.ThesisCh4.SmallClosures.entropy_golden
#print axioms RH.ThesisCh4.SmallClosures.exchange_ratio
#print axioms RH.ThesisCh4.SmallClosures.golden_frobenius
