import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh4.Network167b
import Vendor.Whole.Dec31.ThesisCh4.Signatures

/-!
# Thesis chapter 12 (September text), §12.1.3b, §12.1.5, §12.1.6, §12.4.1: the Krein sector, the occupation and the chiral plane

From the chapter's "The Krein signature `(8⁺, 7⁻)`", "The Krein sign is the occupation sign", the precision notes on the two
`Z`'s, "The seven negative modes have no positive-coupling pole", and the time-arrow proposal of §12.1.3b:

* **The resolvent and the product** (`res_minus_dim`, `logderiv_product`, level-free): for eigenvalues `λ_a`,
  `Σ 1/(1 − qλ_a) − H = Σ qλ_a/(1 − qλ_a)`, and `q · d/dq log Π (1 − qλ_a)⁻¹ = Σ qλ_a/(1 − qλ_a)`: the resolvent trace minus
  the dimension is the logarithmic derivative of the walk generating function, the total occupation.
* **Never condense** (`never_condense`): `λ < 0`, `q > 0` give `0 < 1/(1 − qλ) < 1`: no pole at positive coupling.
* **The first pole is the photon** (`first_pole`): at 167 every eigenvalue has `|λ| ≤ 3` (`RH.ThesisCh4.eigenvalue_bound`), so
  for `0 ≤ q < 1/3` every factor `1 − qλ` is positive, and `1 − 3q` vanishes at `q = 1/3`.
* **The occupation sign law** (`occupation_sign`, `occupation_sign_167`): for `0 < u`, `u|λ| < 1`, the Bose–Einstein
  occupation `uλ/(1 − uλ)` has the sign of `λ`; at 167 on the whole lepton domain `u < 1/3`.
* **The photon's share at `q = 1/137`** (`photon_share`): `1/(1 − 3/137) − 1 = 3/134`.
* **Krein products** (`krein_products`): `n₊n₋ = 56, 72, 132, 210` over 167, 197, 263, 349, sum `470 = 2·5·47`, with the
  tree's `RH.ThesisCh4.Signatures.krein_ladder`; Pontryagin index `min(8, 7) = 7`, `tr sign(S) = 8 − 7 = 1`, `Z_A = 8 + 4`.
* **The chiral plane** (`jg_sq`, `golden_commutator`, `golden_conj_swap`): `J_g² = −I`; `[diag(1/φ, −φ), J_g] = −√5·σ_x ≠ 0`, so
  the chiral rotation is not a symmetry of the static operator; `1/φ = (−1 + √5)/2` and `−φ = (−1 − √5)/2` are exchanged by
  `√5 ↦ −√5`.
* **Colour geometry** (`colour_cross`, `colour_balance`, `area_cycle`, `area_reflect`): for `u = (1, −1, 0)`, `v = (0, 1, −1)`,
  `(au + bv) × (cu + dv) = (ad − bc)(1, 1, 1)`; every colour vector is its mean on `[111]` plus a balanced part; the cross
  product commutes with the 3-cycle and changes sign under a colour reflection.
* **The shear square** (`shear_square`, `shear_kernel`, `equivariant_line`): `Σ_{i<j}(J_i − J_j)² = 3(|J|² − (ΣJ)²/3)`; its
  gradient vanishes exactly on the equal-spin line; every permutation-equivariant map sends that line into itself.
* **The `q = 7` channels are independent** (`channel_rank`): the two vectors of `RH.ThesisCh4.channel_stress`.
* **Address size beats Shannon** (`address_gt_shannon`): `log₂ 15 < 4 = σ₁`.

*Reading (chapter):* the seven negative modes are the ghost / frustration / stabilising sector; the occupation sign law is the
"Krein-signed cancellation" of the lepton correction; the arrow is the chiral spin locked to the compression line. Those are
identifications; the statements here are theorems.
-/

set_option autoImplicit false

namespace RH.ThesisCh12.KreinGas

open Real Finset

attribute [-instance] Classical.propDecidable Classical.decEq

/-! ## 1. Resolvent and product -/

/-- **The resolvent trace minus the dimension is the total occupation.** -/
theorem res_minus_dim {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (q : ℝ) (h : ∀ a ∈ s, 1 - q * lam a ≠ 0) :
    ∑ a ∈ s, 1 / (1 - q * lam a) - s.card = ∑ a ∈ s, q * lam a / (1 - q * lam a) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have := h a ha
  push_cast
  field_simp
  ring

/-- **`q · d/dq log Π(1 − qλ)⁻¹ = Σ qλ/(1 − qλ)`**: the logarithmic derivative of the walk generating function. -/
theorem logderiv_product {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (q : ℝ) (h : ∀ a ∈ s, 0 < 1 - q * lam a) :
    HasDerivAt (fun x => -∑ a ∈ s, Real.log (1 - x * lam a)) (∑ a ∈ s, lam a / (1 - q * lam a)) q ∧
      q * ∑ a ∈ s, lam a / (1 - q * lam a) = ∑ a ∈ s, q * lam a / (1 - q * lam a) := by
  constructor
  · have : HasDerivAt (fun x => ∑ a ∈ s, Real.log (1 - x * lam a)) (∑ a ∈ s, (-lam a) / (1 - q * lam a)) q := by
      apply HasDerivAt.fun_sum
      intro a ha
      have h1 : HasDerivAt (fun x => 1 - x * lam a) (-lam a) q := by
        simpa using ((hasDerivAt_id q).mul_const (lam a)).const_sub 1
      exact h1.log (h a ha).ne'
    refine this.neg.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    congr 1; funext a; ring
  · rw [Finset.mul_sum]; congr 1; funext a; ring

/-! ## 2. Condensation -/

/-- **The negative modes never condense**: `λ < 0`, `q > 0` give `0 < 1/(1 − qλ) < 1`. -/
theorem never_condense {lam q : ℝ} (hl : lam < 0) (hq : 0 < q) : 0 < 1 / (1 - q * lam) ∧ 1 / (1 - q * lam) < 1 := by
  have h : 1 < 1 - q * lam := by nlinarith
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr h⟩

/-- **The first pole is the photon** at 167: for `0 ≤ q < 1/3` every factor `1 − qλ` over the spectrum is positive, and the
photon factor `1 − 3q` vanishes at `q = 1/3`. -/
theorem first_pole :
    (∀ q : ℝ, 0 ≤ q → q < 1 / 3 → ∀ t ∈ RH.ThesisCh4.BR.charpoly.roots, 0 < 1 - q * t) ∧ (1 : ℝ) - 3 * (1 / 3) = 0 := by
  refine ⟨fun q hq0 hq t ht => ?_, by norm_num⟩
  have hb := (RH.ThesisCh4.eigenvalue_bound t ht).1
  have : q * t ≤ q * 3 := mul_le_mul_of_nonneg_left (le_of_abs_le hb) hq0
  linarith

/-- **The occupation has the sign of its eigenvalue**: `0 < u`, `u|λ| < 1` give `0 < 1 − uλ` and
`sign(uλ/(1 − uλ)) = sign λ`. -/
theorem occupation_sign {u lam : ℝ} (hu : 0 < u) (h : u * |lam| < 1) :
    0 < 1 - u * lam ∧ SignType.sign (u * lam / (1 - u * lam)) = SignType.sign lam := by
  have h1 : u * lam < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self lam) hu.le) h
  have hd : 0 < 1 - u * lam := by linarith
  refine ⟨hd, ?_⟩
  rcases lt_trichotomy lam 0 with hl | hl | hl
  · rw [_root_.sign_neg hl, _root_.sign_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu hl) hd)]
  · subst hl; simp
  · rw [_root_.sign_pos hl, _root_.sign_pos (div_pos (mul_pos hu hl) hd)]

/-- **The sign law at 167 on the lepton domain `0 < u < 1/3`.** -/
theorem occupation_sign_167 {u : ℝ} (hu : 0 < u) (hu3 : u < 1 / 3) :
    ∀ t ∈ RH.ThesisCh4.BR.charpoly.roots, 0 < 1 - u * t ∧ SignType.sign (u * t / (1 - u * t)) = SignType.sign t := by
  intro t ht
  apply occupation_sign hu
  have hb := (RH.ThesisCh4.eigenvalue_bound t ht).1
  have : u * |t| ≤ u * 3 := mul_le_mul_of_nonneg_left hb hu.le
  linarith

/-- **The photon's share at `q = 1/137`**: its occupation `1/(1 − 3/137) − 1 = 3/134`. -/
theorem photon_share : (1 / (1 - 3 / 137) - 1 : ℚ) = 3 / 134 := by norm_num

/-! ## 3. Krein counts -/

/-- **Krein products and index.** `n₊n₋ = 56, 72, 132, 210`, sum `470 = 2·5·47`; at 167 the Pontryagin index is `min 8 7 = 7`,
`tr sign(S) = 8 − 7 = 1`, and `Z_A = n₊ + σ₁ = 12`. With the tree's Krein ladder. -/
theorem krein_products :
    (8 * 7 = 56 ∧ 9 * 8 = 72 ∧ 11 * 12 = 132 ∧ 15 * 14 = 210) ∧ 56 + 72 + 132 + 210 = 470 ∧ 470 = 2 * 5 * 47 ∧
      min 8 7 = 7 ∧ (8 : ℤ) - 7 = 1 ∧ 8 + 4 = 12 ∧
      ((RH.ThesisCh4.BR.charpoly.roots.filter fun t => 0 < t).card,
        (RH.ThesisCh4.BR.charpoly.roots.filter fun t => t < 0).card) = (8, 7) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    (RH.ThesisCh4.Signatures.krein_ladder).2.2.2.1⟩

/-! ## 4. The chiral plane -/

/-- The oriented plane generator. -/
def Jg : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- **`J_g² = −I`.** -/
theorem jg_sq : Jg * Jg = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jg, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[diag(a, b), J_g] = (b − a)·σ_x`. -/
theorem diag_comm (a b : ℝ) :
    !![a, 0; 0, b] * Jg - Jg * !![a, 0; 0, b] = (b - a) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jg] <;> ring

/-- **`[diag(1/φ, −φ), J_g] = −√5·σ_x`**, not zero. -/
theorem golden_commutator :
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![goldenRatio⁻¹, 0; 0, -goldenRatio]
    D * Jg - Jg * D = (-Real.sqrt 5) • !![0, 1; 1, 0] ∧ D * Jg - Jg * D ≠ 0 := by
  intro D
  have key : -goldenRatio - goldenRatio⁻¹ = -Real.sqrt 5 := by
    rw [inv_goldenRatio, goldenConj, goldenRatio]; ring
  have e : D * Jg - Jg * D = (-Real.sqrt 5) • !![0, 1; 1, 0] := by
    simp only [D]; rw [diag_comm, key]
  refine ⟨e, ?_⟩
  rw [e]
  intro h
  have := congrFun (congrFun h 0) 1
  simp at this

/-- **Golden conjugation exchanges the pair**: `1/φ = (−1 + √5)/2` and `−φ = (−1 − √5)/2`. -/
theorem golden_conj_swap : goldenRatio⁻¹ = (-1 + Real.sqrt 5) / 2 ∧ -goldenRatio = (-1 - Real.sqrt 5) / 2 := by
  rw [inv_goldenRatio, goldenConj, goldenRatio]; constructor <;> ring

/-! ## 5. Colour geometry -/

/-- `u = (1, −1, 0)`. -/
def cu : Fin 3 → ℝ := ![1, -1, 0]
/-- `v = (0, 1, −1)`. -/
def cv : Fin 3 → ℝ := ![0, 1, -1]

/-- **`(au + bv) × (cu + dv) = (ad − bc)[111]`**: the oriented area of the imbalance plane points along `[111]`. -/
theorem colour_cross (a b c d : ℝ) :
    crossProduct (a • cu + b • cv) (c • cu + d • cv) = (a * d - b * c) • ![1, 1, 1] := by
  ext i; fin_cases i <;> simp [crossProduct, cu, cv] <;> ring

/-- **Colour balance**: `c = c̄·1 + c_⊥` with `Σ c_⊥ = 0`. -/
theorem colour_balance (c : Fin 3 → ℝ) :
    let cbar : ℝ := (c 0 + c 1 + c 2) / 3
    let cp : Fin 3 → ℝ := fun i => c i - cbar
    c = (fun _ => cbar) + cp ∧ cp 0 + cp 1 + cp 2 = 0 := by
  intro cbar cp
  refine ⟨by funext i; simp [cp], ?_⟩
  simp only [cp, cbar]; ring

/-- **The cross product commutes with the colour 3-cycle.** -/
theorem area_cycle (x y : Fin 3 → ℝ) :
    crossProduct (x ∘ finRotate 3) (y ∘ finRotate 3) = crossProduct x y ∘ finRotate 3 := by
  have h0 : (finRotate 3) 0 = 1 := by decide
  have h1 : (finRotate 3) 1 = 2 := by decide
  have h2 : (finRotate 3) 2 = 0 := by decide
  ext i; fin_cases i <;> simp [crossProduct, h0, h1, h2] <;> ring

/-- **The cross product changes sign under a colour reflection** (swap of two colours). -/
theorem area_reflect (x y : Fin 3 → ℝ) :
    crossProduct (x ∘ Equiv.swap 0 1) (y ∘ Equiv.swap 0 1) = -(crossProduct x y ∘ Equiv.swap 0 1) := by
  ext i; fin_cases i <;> simp [crossProduct, Equiv.swap_apply_of_ne_of_ne] <;> ring

/-- **The shear square**: `Σ_{i<j}(J_i − J_j)² = 3(|J|² − (ΣJ)²/3) = 3·Jᵀ(I − P₁₁₁)J`. -/
theorem shear_square (J : Fin 3 → ℝ) :
    (J 0 - J 1) ^ 2 + (J 0 - J 2) ^ 2 + (J 1 - J 2) ^ 2 =
      3 * ((J 0 ^ 2 + J 1 ^ 2 + J 2 ^ 2) - (J 0 + J 1 + J 2) ^ 2 / 3) := by ring

/-- **The Euler kernel**: the gradient of `Σ_{i<j}(J_i − J_j)²`, `2(2J_i − J_j − J_k)`, vanishes iff `J₁ = J₂ = J₃`. -/
theorem shear_kernel (J : Fin 3 → ℝ) :
    (2 * J 0 - J 1 - J 2 = 0 ∧ 2 * J 1 - J 0 - J 2 = 0 ∧ 2 * J 2 - J 0 - J 1 = 0) ↔ (J 0 = J 1 ∧ J 1 = J 2) := by
  constructor
  · rintro ⟨h0, h1, -⟩; constructor <;> linarith
  · rintro ⟨h0, h1⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Every permutation-equivariant map preserves the equal-spin line.** -/
theorem equivariant_line (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hf : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ), f (x ∘ σ) = f x ∘ σ) (t : ℝ) :
    ∀ i j, f (fun _ => t) i = f (fun _ => t) j := by
  intro i j
  have h := congrFun (hf (Equiv.swap i j) fun _ => t) i
  simp only [Function.comp_def, Equiv.swap_apply_left] at h
  exact h

/-! ## 6. The channels and the address -/

/-- **The two `q = 7` channel vectors are independent**, so the channel stress `(aaᵀ + bbᵀ)/9` has rank 2. -/
theorem channel_rank :
    ∀ x y : ℤ, x • RH.ThesisCh4.chA + y • RH.ThesisCh4.chB = 0 → x = 0 ∧ y = 0 := by
  intro x y h
  have h2 := congrFun h 2
  have h1 := congrFun h 1
  simp [RH.ThesisCh4.chA, RH.ThesisCh4.chB] at h1 h2
  exact ⟨h2, h1⟩

/-- **The fold address exceeds the uniform entropy**: `log₂ 15 < 4 = log₂ 16`. -/
theorem address_gt_shannon : Real.logb 2 15 < 4 := by
  rw [show (4 : ℝ) = Real.logb 2 16 by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end RH.ThesisCh12.KreinGas
