import Vendor.Whole.Dec21.BilliardBound.HeckeWave
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# Unterberger's Hecke-power scheme on Hartnoll–Yang's wave

A. Unterberger (arXiv:2001.10956v17 §6, §9; arXiv:2004.00284v12 §4, §6) writes the normalised Hecke operator as
`T = R + R⁻¹σ₁`, with `R = p^{−½ + iπℰ♮}` a boost and `R⁻¹σ₁` the averaged down-step, expands `T^k` (his Prop. 6.3), bounds
each term (his Theorem 8.4) and takes `k`-th roots (his Theorems 9.2, 9.5). Here the scheme is put on the functions of the
half plane that `RH.BilliardBound.heckeOp` acts on.

* `boostOp`: `(RF)(z) = p^{−½} F(pz)`, the boost of rapidity `η = ½ log p` (`RH.BoostRotation.rapidity`, `p^{−½} = e^{−η}`).
  `lowerOp`: `(UF)(z) = p^{−½} ∑_{j<p} F((z + j)/p)`. `heckeOp_eq_boost_add_lower`: `T_p = √p (R + U)`.
  `lowerOp_boostOp`: `U R = 1` on functions of period one.
* `bicyclic_pow`: in any ring with `u r = 1`, `(r + u)^k` is the sum over the `2^k` words, each equal to `r^j u^i` with
  `j + i ≤ k` (`nf_le`) and `j − i` = (number of `r`) − (number of `u`) (`nf_balance`): Unterberger's Prop. 6.3.
* `unterberger_door`: for a function of period one with `T_p F = λ F`, nonzero at `z₀`, if every `R^j U^i F (z₀)` is at
  most `C_δ δ^{j+i}` for each `δ > 1` (`Unterberger84`, the weak form of his Theorem 8.4 that his Theorem 9.5 uses), then
  `|λ| ≤ 2√p`.
* `lowerOp_pow_tower`: on such an eigenfunction `U^{i+1} F = c_{i+1} F − c_i R F` with `c_k = a_k/√p^k` and `a_k` Hecke's
  recursion `RH.BoostRotation.heckePow p λ k`. So `R^j U^i F` is the Hecke tower times the boosted wave: the boost direction
  `j` carries `F(p^j z)p^{−j/2}`, the direction `i` carries the tower, a rotation `χ_i(θ)` under Ramanujan
  (`RH.BoostRotation.heckePow_rotation`) and a boost `B_i(η)` above it (`heckePow_boost`).
* `unterberger84_iff`: if the wave decays along the boost at `z₀` (`BoostDecay`), the weak Theorem 8.4 at `z₀` holds
  exactly when `λ² ≤ 4p`.
* `wave_unterberger`: Hartnoll–Yang's wave (`exists_hecke_wave`) has `λ_p² ≤ 4p` at every prime where the weak Theorem 8.4
  holds at one point where the wave is nonzero, and at a point where it decays along the boost that hypothesis is equivalent
  to `λ_p² ≤ 4p`.

On the proof path: the finite places of `RH.Glue.wave_adelic` need `λ_p² < 4p`. Unterberger's scheme reduces it to a growth
bound on `R^j U^i ψ`; on the wave the boost direction of that bound is the wave's own decay toward the cusp, and the other
direction is the Hecke tower, so the bound is Ramanujan–Petersson at `p` itself.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open UpperHalfPlane hiding I
open RH.HeckeTau (up down coe_up coe_down)

/-! ## 1. Words in a boost and its left inverse -/

/-- The reduced form `(j, i)` of a word in `r` (`true`) and `u` (`false`) when `u r = 1`: the word is `r^j u^i`. -/
def nf : List Bool → ℕ × ℕ
  | [] => (0, 0)
  | true :: w => ((nf w).1 + 1, (nf w).2)
  | false :: w => if (nf w).1 = 0 then (0, (nf w).2 + 1) else ((nf w).1 - 1, (nf w).2)

/-- The reduced form is no longer than the word. -/
theorem nf_le : ∀ w : List Bool, (nf w).1 + (nf w).2 ≤ w.length
  | [] => by simp [nf]
  | true :: w => by
    have := nf_le w
    simp only [nf, List.length_cons]
    omega
  | false :: w => by
    have := nf_le w
    by_cases hj : (nf w).1 = 0
    · simp only [nf, hj, if_true, List.length_cons]
      omega
    · simp only [nf, hj, if_false, List.length_cons]
      omega

/-- **Unterberger's Prop. 6.3(ii)**: `j − i` is the number of `r` less the number of `u`. -/
theorem nf_balance : ∀ w : List Bool, (nf w).1 + w.count false = (nf w).2 + w.count true
  | [] => by simp [nf]
  | true :: w => by
    have := nf_balance w
    simp only [nf, List.count_cons]
    simp
    omega
  | false :: w => by
    have := nf_balance w
    by_cases hj : (nf w).1 = 0
    · simp only [nf, hj, if_true, List.count_cons]
      simp
      omega
    · simp only [nf, hj, if_false, List.count_cons]
      simp
      omega

section Bicyclic

variable {A : Type*} [Ring A] (r u : A)

/-- The product of a word. -/
def wordProd : List Bool → A
  | [] => 1
  | b :: w => (if b then r else u) * wordProd w

/-- A word is its reduced form when `u r = 1`. -/
theorem wordProd_nf (h : u * r = 1) : ∀ w : List Bool, wordProd r u w = r ^ (nf w).1 * u ^ (nf w).2
  | [] => by simp [wordProd, nf]
  | true :: w => by
    simp only [wordProd, if_true, wordProd_nf h w, nf, pow_succ', mul_assoc]
  | false :: w => by
    simp only [wordProd, Bool.false_eq_true, if_false, wordProd_nf h w]
    by_cases hj : (nf w).1 = 0
    · simp only [nf, hj, if_true, pow_zero, one_mul, pow_succ']
    · obtain ⟨j, hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have e : (nf (false :: w)) = (j, (nf w).2) := by
        simp [nf, hj']
      rw [e, hj', pow_succ', ← mul_assoc, ← mul_assoc, h, one_mul]

/-- `(r + u)^k` is the sum of its `2^k` words. -/
theorem add_pow_words (k : ℕ) : (r + u) ^ k = ∑ w : Fin k → Bool, wordProd r u (List.ofFn w) := by
  induction k with
  | zero => simp [wordProd]
  | succ k ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordProd, if_true,
      Bool.false_eq_true, if_false, add_mul, Finset.mul_sum]
    exact Finset.sum_add_distrib

/-- **Unterberger's Prop. 6.3**: when `u r = 1`, `(r + u)^k = ∑_w r^{j_w} u^{i_w}` over the `2^k` words `w`. -/
theorem bicyclic_pow (h : u * r = 1) (k : ℕ) :
    (r + u) ^ k = ∑ w : Fin k → Bool, r ^ (nf (List.ofFn w)).1 * u ^ (nf (List.ofFn w)).2 := by
  rw [add_pow_words]
  exact Finset.sum_congr rfl fun w _ => wordProd_nf r u h _

end Bicyclic

/-! ## 2. The boost and the down-step on the half plane -/

variable (p : ℕ) [Fact p.Prime]

/-- `√p` in `ℂ`. -/
noncomputable def sp : ℂ := ((√(p : ℝ) : ℝ) : ℂ)

theorem sp_ne_zero : sp p ≠ 0 := by
  have : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  simp only [sp, ne_eq, Complex.ofReal_eq_zero]
  exact this.ne'

omit [Fact p.Prime] in
theorem sp_sq : sp p * sp p = p := by
  rw [sp, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

/-- **Unterberger's boost** `R = p^{−½ + iπℰ♮}` on the half plane: `(RF)(z) = p^{−½} F(pz)`. -/
noncomputable def boostOp : Module.End ℂ (ℍ → ℂ) where
  toFun F z := (sp p)⁻¹ * F (up p z)
  map_add' F G := by
    funext z
    simp only [Pi.add_apply, mul_add]
  map_smul' c F := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Unterberger's `R⁻¹σ₁`** (Atkin's `U_p`): `(UF)(z) = p^{−½} ∑_{j<p} F((z + j)/p)`. -/
noncomputable def lowerOp : Module.End ℂ (ℍ → ℂ) where
  toFun F z := (sp p)⁻¹ * ∑ j ∈ Finset.range p, F (down p j z)
  map_add' F G := by
    funext z
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c F := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem boostOp_apply (F : ℍ → ℂ) (z : ℍ) : boostOp p F z = (sp p)⁻¹ * F (up p z) := rfl

theorem lowerOp_apply (F : ℍ → ℂ) (z : ℍ) :
    lowerOp p F z = (sp p)⁻¹ * ∑ j ∈ Finset.range p, F (down p j z) := rfl

/-- **`T_p = √p (R + U)`**: the Hecke operator of `RH.BilliardBound` is the boost plus the down-step. -/
theorem heckeOp_eq_boost_add_lower (F : ℍ → ℂ) (z : ℍ) :
    heckeOp p F z = sp p * (boostOp p F z + lowerOp p F z) := by
  rw [heckeOp, boostOp_apply, lowerOp_apply, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (sp_ne_zero p),
    one_mul, one_mul]

/-- `U R = 1` on functions of period one. -/
theorem lowerOp_boostOp {F : ℍ → ℂ} (hF : Per F) : lowerOp p (boostOp p F) = F := by
  funext z
  have hup : ∀ j : ℕ, up p (down p j z) = ((j : ℤ) : ℝ) +ᵥ z := fun j => by
    apply UpperHalfPlane.ext
    rw [coe_up, coe_down, coe_vadd]
    field_simp [RH.HeckeTau.p_ne_zero p]
    push_cast
    ring
  have h0 := sp_ne_zero p
  have e : ∀ j ∈ Finset.range p, boostOp p F (down p j z) = (sp p)⁻¹ * F z := fun j _ => by
    rw [boostOp_apply, hup, hF]
  rw [lowerOp_apply, Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← sp_sq p]
  field_simp

/-- Period one from the step `z ↦ z + 1`. -/
theorem per_of_add_one {F : ℍ → ℂ} (h : ∀ z, F ((1 : ℝ) +ᵥ z) = F z) : Per F := by
  intro n
  induction n using Int.induction_on with
  | zero => intro z; simp
  | succ n ih =>
    intro z
    have : (((n + 1 : ℤ)) : ℝ) +ᵥ z = (1 : ℝ) +ᵥ (((n : ℤ) : ℝ) +ᵥ z) := by
      rw [vadd_vadd]; push_cast; ring_nf
    rw [this, h, ih]
  | pred n ih =>
    intro z
    have : (((-(n : ℤ)) : ℤ) : ℝ) +ᵥ z = (1 : ℝ) +ᵥ ((((-(n : ℤ) - 1 : ℤ)) : ℝ) +ᵥ z) := by
      rw [vadd_vadd]; push_cast; ring_nf
    rw [← ih z, this, h]

theorem per_boostOp {F : ℍ → ℂ} (hF : Per F) : Per (boostOp p F) := by
  intro n z
  have : up p ((n : ℝ) +ᵥ z) = (((p : ℤ) * n : ℤ) : ℝ) +ᵥ up p z := by
    apply UpperHalfPlane.ext
    rw [coe_up, coe_vadd, coe_vadd, coe_up]
    push_cast
    ring
  rw [boostOp_apply, boostOp_apply, this, hF]

theorem per_lowerOp {F : ℍ → ℂ} (hF : Per F) : Per (lowerOp p F) := by
  apply per_of_add_one
  intro z
  have hup : up p ((1 : ℝ) +ᵥ z) = ((p : ℤ) : ℝ) +ᵥ up p z := by
    apply UpperHalfPlane.ext
    rw [coe_up, coe_vadd, coe_vadd, coe_up]
    push_cast
    ring
  have hT := heckeOp_add_one (p := p) hF z
  rw [heckeOp_eq_boost_add_lower, heckeOp_eq_boost_add_lower] at hT
  have hR : boostOp p F ((1 : ℝ) +ᵥ z) = boostOp p F z := by
    rw [boostOp_apply, boostOp_apply, hup, hF]
  have h0 := sp_ne_zero p
  have := mul_left_cancel₀ h0 hT
  rw [hR] at this
  exact add_left_cancel this

/-- The functions of period one. -/
def perSub : Submodule ℂ (ℍ → ℂ) where
  carrier := {F | Per F}
  add_mem' := fun {F G} hF hG n z => by simp only [Pi.add_apply, hF n z, hG n z]
  zero_mem' := fun n z => rfl
  smul_mem' := fun c F hF n z => by simp only [Pi.smul_apply, hF n z]

theorem mem_perSub {F : ℍ → ℂ} : F ∈ perSub ↔ Per F := Iff.rfl

/-- The boost on functions of period one. -/
noncomputable def bR : Module.End ℂ perSub := (boostOp p).restrict fun _ hF => mem_perSub.2 (per_boostOp p (mem_perSub.1 hF))

/-- The down-step on functions of period one. -/
noncomputable def bU : Module.End ℂ perSub := (lowerOp p).restrict fun _ hF => mem_perSub.2 (per_lowerOp p (mem_perSub.1 hF))

theorem bU_mul_bR : bU p * bR p = 1 :=
  LinearMap.ext fun F => Subtype.ext (lowerOp_boostOp p F.2)

theorem coe_bR_pow_bU_pow (j i : ℕ) (F : perSub) :
    ((bR p ^ j * bU p ^ i) F : ℍ → ℂ) = (boostOp p ^ j * lowerOp p ^ i) (F : ℍ → ℂ) := by
  rw [Module.End.mul_apply, bR, bU, Module.End.pow_restrict, Module.End.pow_restrict, LinearMap.restrict_apply,
    LinearMap.restrict_apply]
  rfl

theorem coe_bR_add_bU_pow (k : ℕ) (F : perSub) :
    (((bR p + bU p) ^ k) F : ℍ → ℂ) = ((boostOp p + lowerOp p) ^ k) (F : ℍ → ℂ) := by
  have e : bR p + bU p = (boostOp p + lowerOp p).restrict
      (fun _ hF => perSub.add_mem (mem_perSub.2 (per_boostOp p (mem_perSub.1 hF)))
        (mem_perSub.2 (per_lowerOp p (mem_perSub.1 hF))) : ∀ G ∈ perSub, _ ∈ perSub) :=
    LinearMap.ext fun G => Subtype.ext rfl
  rw [e, Module.End.pow_restrict, LinearMap.restrict_apply]

/-! ## 3. Unterberger's closing argument -/

/-- **The weak form of Unterberger's Theorem 8.4 at a point**: for every `δ > 1`, the reduced terms `R^j U^i F` at `z₀`
are at most `C_δ δ^{j+i}`. -/
def Unterberger84 (F : ℍ → ℂ) (z₀ : ℍ) : Prop :=
  ∀ δ : ℝ, 1 < δ → ∃ C : ℝ, ∀ j i : ℕ, ‖(boostOp p ^ j * lowerOp p ^ i) F z₀‖ ≤ C * δ ^ (j + i)

/-- If `x^k a ≤ C y^k` for every `k`, with `a, y > 0`, then `x ≤ y`. -/
theorem le_of_pow_mul_le {x y a C : ℝ} (hy : 0 < y) (ha : 0 < a) (h : ∀ k : ℕ, x ^ k * a ≤ C * y ^ k) : x ≤ y := by
  by_contra hxy
  push Not at hxy
  have h1 : 1 < x / y := (one_lt_div hy).2 hxy
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / a) h1
  have hyk : 0 < y ^ k := pow_pos hy k
  rw [div_pow, lt_div_iff₀ hyk] at hk
  have h2 : C * y ^ k < x ^ k * a := by
    have := mul_lt_mul_of_pos_right hk ha
    calc C * y ^ k = C / a * y ^ k * a := by field_simp
      _ < x ^ k * a := this
  linarith [h k]

/-- An eigenfunction of `R + U` is one of its powers. -/
theorem pow_apply_of_eigen {F : ℍ → ℂ} {μ : ℂ} (h : (boostOp p + lowerOp p) F = μ • F) (k : ℕ) :
    ((boostOp p + lowerOp p) ^ k) F = μ ^ k • F := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']

/-- **Unterberger's Theorems 9.2 and 9.5 on the half plane**: for `F` of period one with `T_p F = λ F` and `F(z₀) ≠ 0`, the
weak Theorem 8.4 at `z₀` gives `|λ| ≤ 2√p`. -/
theorem unterberger_door {F : ℍ → ℂ} (hF : Per F) {lam : ℂ} (hT : ∀ z, heckeOp p F z = lam * F z) {z₀ : ℍ}
    (h0 : F z₀ ≠ 0) (hB : Unterberger84 p F z₀) : ‖lam‖ ≤ 2 * √(p : ℝ) := by
  set μ : ℂ := lam / sp p with hμ
  have hs := sp_ne_zero p
  have hE : (boostOp p + lowerOp p) F = μ • F := by
    funext z
    have h := hT z
    rw [heckeOp_eq_boost_add_lower] at h
    simp only [LinearMap.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμ]
    field_simp
    linear_combination h
  -- the expansion at `z₀`
  have hexp : ∀ k : ℕ, μ ^ k * F z₀ =
      ∑ w : Fin k → Bool, (boostOp p ^ (nf (List.ofFn w)).1 * lowerOp p ^ (nf (List.ofFn w)).2) F z₀ := by
    intro k
    have h1 : (((bR p + bU p) ^ k) ⟨F, hF⟩ : ℍ → ℂ) z₀ =
        ((∑ w : Fin k → Bool, bR p ^ (nf (List.ofFn w)).1 * bU p ^ (nf (List.ofFn w)).2) ⟨F, hF⟩ : ℍ → ℂ) z₀ := by
      rw [bicyclic_pow (bR p) (bU p) (bU_mul_bR p) k]
    rw [coe_bR_add_bU_pow, pow_apply_of_eigen p hE, LinearMap.sum_apply, Submodule.coe_sum,
      Finset.sum_apply] at h1
    simp only [coe_bR_pow_bU_pow, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  have hμle : ∀ δ : ℝ, 1 < δ → ‖μ‖ ≤ 2 * δ := by
    intro δ hδ
    obtain ⟨C, hC⟩ := hB δ hδ
    have hF0 : 0 < ‖F z₀‖ := norm_pos_iff.2 h0
    refine le_of_pow_mul_le (by linarith) hF0 (C := C) fun k => ?_
    have hk := hexp k
    calc ‖μ‖ ^ k * ‖F z₀‖ = ‖μ ^ k * F z₀‖ := by rw [norm_mul, norm_pow]
      _ ≤ ∑ w : Fin k → Bool,
            ‖(boostOp p ^ (nf (List.ofFn w)).1 * lowerOp p ^ (nf (List.ofFn w)).2) F z₀‖ := by
          rw [hk]; exact norm_sum_le _ _
      _ ≤ ∑ _w : Fin k → Bool, C * δ ^ k := by
          refine Finset.sum_le_sum fun w _ => (hC _ _).trans ?_
          have hC0 : 0 ≤ C := by
            have := hC 0 0
            simp only [pow_zero, mul_one, Module.End.one_apply, add_zero] at this
            linarith [norm_nonneg (F z₀)]
          have hl := nf_le (List.ofFn w)
          rw [List.length_ofFn] at hl
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hδ.le hl) hC0
      _ = C * (2 * δ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, mul_pow]
          push_cast
          ring
  have hμ2 : ‖μ‖ ≤ 2 := by
    by_contra hc
    push Not at hc
    have := hμle ((‖μ‖ / 2 + 1) / 2) (by linarith)
    linarith
  have hlam : lam = μ * sp p := by rw [hμ]; field_simp
  have hsn : ‖sp p‖ = √(p : ℝ) := by
    rw [sp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hlam, norm_mul, hsn]
  exact mul_le_mul_of_nonneg_right hμ2 (Real.sqrt_nonneg _)

/-! ## 4. What the weak Theorem 8.4 is on an eigenfunction: the boost and the Hecke tower -/

/-- The normalised Hecke tower `c_k = a_k / √p^k`, `a_k = RH.BoostRotation.heckePow p λ k`. -/
noncomputable def towerC (lam : ℝ) (k : ℕ) : ℝ := RH.BoostRotation.heckePow p lam k / √(p : ℝ) ^ k

omit [Fact p.Prime] in
theorem towerC_zero (lam : ℝ) : towerC p lam 0 = 1 := by simp [towerC, RH.BoostRotation.heckePow]

omit [Fact p.Prime] in
theorem towerC_one (lam : ℝ) : towerC p lam 1 = lam / √(p : ℝ) := by
  simp [towerC, RH.BoostRotation.heckePow]

theorem towerC_succ_succ (lam : ℝ) (k : ℕ) :
    towerC p lam (k + 2) = lam / √(p : ℝ) * towerC p lam (k + 1) - towerC p lam k := by
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [towerC, RH.BoostRotation.heckePow]
  generalize RH.BoostRotation.heckePow (p : ℝ) lam (k + 1) = a
  generalize RH.BoostRotation.heckePow (p : ℝ) lam k = b
  generalize √(p : ℝ) = t at hs hss ⊢
  rw [← hss]
  field_simp
  ring

/-- **On an eigenfunction the down-steps are the Hecke tower**: `U^{i+1} F = c_{i+1} F − c_i R F`. -/
theorem lowerOp_pow_tower {F : ℍ → ℂ} (hF : Per F) {lam : ℝ} (hT : ∀ z, heckeOp p F z = lam * F z) (i : ℕ) :
    (lowerOp p ^ (i + 1)) F = (towerC p lam (i + 1) : ℂ) • F - (towerC p lam i : ℂ) • boostOp p F := by
  have hs := sp_ne_zero p
  have hU : lowerOp p F = ((lam / √(p : ℝ) : ℝ) : ℂ) • F - boostOp p F := by
    funext z
    have h := hT z
    rw [heckeOp_eq_boost_add_lower] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [show ((√(p : ℝ) : ℝ) : ℂ) = sp p from rfl]
    field_simp
    linear_combination h
  induction i with
  | zero =>
    rw [zero_add, pow_one, hU, towerC_one, towerC_zero]
    simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sub, map_smul, map_smul, hU, lowerOp_boostOp p hF,
      towerC_succ_succ]
    push_cast
    funext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Under Ramanujan the tower is a rotation**: with `λ = 2√p cos θ`, `U^{i+1} F = χ_{i+1}(θ) F − χ_i(θ) R F`, the
`SU(2)` characters of `RH.BoostRotation.su2Char`. -/
theorem towerC_rotation (θ : ℝ) (k : ℕ) :
    towerC p (2 * √(p : ℝ) * Real.cos θ) k = RH.BoostRotation.su2Char k θ := by
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have h := RH.BoostRotation.heckePow_rotation (q := (p : ℝ)) (Nat.cast_nonneg _) θ k
  rw [towerC, h]
  field_simp

/-- **Above Ramanujan the tower is a boost**: with `λ = 2√p cosh η`, `c_k = B_k(η)` of `RH.BoostRotation.boostChar`. -/
theorem towerC_boost (η : ℝ) (k : ℕ) :
    towerC p (2 * √(p : ℝ) * Real.cosh η) k = RH.BoostRotation.boostChar k η := by
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have h := RH.BoostRotation.heckePow_boost (q := (p : ℝ)) (Nat.cast_nonneg _) η k
  rw [towerC, h]
  field_simp

/-- **The wave decays along the boost at `z₀`**: `‖R^j F (z₀)‖ ≤ C_δ δ^j` for every `δ > 1`. -/
def BoostDecay (F : ℍ → ℂ) (z₀ : ℍ) : Prop :=
  ∀ δ : ℝ, 1 < δ → ∃ C : ℝ, ∀ j : ℕ, ‖(boostOp p ^ j) F z₀‖ ≤ C * δ ^ j

/-- A bounded function decays along the boost. -/
theorem boostDecay_of_bounded {F : ℍ → ℂ} {M : ℝ} (hM : ∀ z, ‖F z‖ ≤ M) (z₀ : ℍ) : BoostDecay p F z₀ := by
  intro δ hδ
  have hb : ∀ j : ℕ, ∀ z, ‖(boostOp p ^ j) F z‖ ≤ M := by
    intro j
    induction j with
    | zero => simpa using hM
    | succ j ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, boostOp_apply, norm_mul, norm_inv]
      have hs1 : 1 ≤ ‖sp p‖ := by
        rw [sp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.one_le_sqrt.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z)
      calc ‖sp p‖⁻¹ * ‖(boostOp p ^ j) F (up p z)‖ ≤ 1 * M :=
            mul_le_mul (inv_le_one_of_one_le₀ hs1) (ih _) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
  refine ⟨M, fun j => (hb j z₀).trans ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀)
  exact le_mul_of_one_le_right hM0 (one_le_pow₀ hδ.le)

/-- `n + 2 ≤ K δ^n` for every `n`, with `K = 1/(δ − 1) + 2`. -/
theorem nat_add_two_le_pow {δ : ℝ} (hδ : 1 < δ) (n : ℕ) : (n : ℝ) + 2 ≤ (1 / (δ - 1) + 2) * δ ^ n := by
  have hd : 0 < δ - 1 := by linarith
  have hb := one_add_mul_le_pow (a := δ - 1) (by linarith) n
  rw [show 1 + (δ - 1) = δ by ring] at hb
  have h1 : (n : ℝ) ≤ δ ^ n / (δ - 1) := by
    rw [le_div_iff₀ hd]
    linarith
  have h2 : (2 : ℝ) ≤ 2 * δ ^ n := by
    have := one_le_pow₀ (n := n) hδ.le
    linarith
  calc (n : ℝ) + 2 ≤ δ ^ n / (δ - 1) + 2 * δ ^ n := add_le_add h1 h2
    _ = (1 / (δ - 1) + 2) * δ ^ n := by ring

/-- **The weak Theorem 8.4 is Ramanujan at `p`**: for `F` of period one with `T_p F = λ F`, `F(z₀) ≠ 0`, decaying along the
boost at `z₀`, the bound on all `R^j U^i F (z₀)` holds exactly when `λ² ≤ 4p`. -/
theorem unterberger84_iff {F : ℍ → ℂ} (hF : Per F) {lam : ℝ} (hT : ∀ z, heckeOp p F z = lam * F z) {z₀ : ℍ}
    (h0 : F z₀ ≠ 0) (hD : BoostDecay p F z₀) : Unterberger84 p F z₀ ↔ lam ^ 2 ≤ 4 * p := by
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  constructor
  · intro hB
    have h := unterberger_door p hF (lam := (lam : ℂ)) hT h0 hB
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    have h2 : lam ^ 2 ≤ (2 * √(p : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith
  · intro hR δ hδ
    have hR' : |lam| ≤ 2 * √(p : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs, show 2 * √(p : ℝ) = √(4 * p) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hR
    obtain ⟨θ, hθ⟩ := RH.BoostRotation.angle_of_ramanujan (q := (p : ℝ)) (by exact_mod_cast (Fact.out : p.Prime).pos) hR'
    obtain ⟨C, hC⟩ := hD δ hδ
    have hC0 : 0 ≤ C := by
      have := hC 0
      simp only [pow_zero, Module.End.one_apply, mul_one] at this
      exact (norm_nonneg _).trans this
    set K : ℝ := 1 / (δ - 1) + 2 with hK
    have hK0 : 0 ≤ K := by
      have : 0 < δ - 1 := by linarith
      positivity
    have hc : ∀ k : ℕ, |towerC p lam k| ≤ (k : ℝ) + 1 := by
      intro k
      rw [hθ, towerC_rotation]
      exact RH.BoostRotation.abs_su2Char_le k θ
    refine ⟨2 * K * C * δ, fun j i => ?_⟩
    have hδ0 : 0 < δ := by linarith
    rcases i with _ | i
    · simp only [pow_zero, mul_one, add_zero]
      calc ‖(boostOp p ^ j) F z₀‖ ≤ C * δ ^ j := hC j
        _ ≤ 2 * K * C * δ * δ ^ j := by
          have hKδ : 1 ≤ 2 * K * δ := by
            have : 2 ≤ K := by
              have : 0 < 1 / (δ - 1) := by
                have : 0 < δ - 1 := by linarith
                positivity
              linarith
            nlinarith
          have hn0 : 0 ≤ C * δ ^ j := mul_nonneg hC0 (pow_nonneg hδ0.le j)
          calc C * δ ^ j = 1 * (C * δ ^ j) := (one_mul _).symm
            _ ≤ 2 * K * δ * (C * δ ^ j) := mul_le_mul_of_nonneg_right hKδ hn0
            _ = 2 * K * C * δ * δ ^ j := by ring
    · rw [Module.End.mul_apply, lowerOp_pow_tower p hF hT i, map_sub, map_smul, map_smul, ← Module.End.mul_apply,
        ← pow_succ]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have e1 : ‖((towerC p lam (i + 1) : ℝ) : ℂ) * (boostOp p ^ j) F z₀‖ ≤ ((i : ℝ) + 2) * (C * δ ^ j) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := hc (i + 1)
        push_cast at this
        exact mul_le_mul (by linarith) (hC j) (norm_nonneg _) (by positivity)
      have e2 : ‖((towerC p lam i : ℝ) : ℂ) * (boostOp p ^ (j + 1)) F z₀‖ ≤ ((i : ℝ) + 2) * (C * δ ^ (j + 1)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := hc i
        exact mul_le_mul (by linarith) (hC (j + 1)) (norm_nonneg _) (by positivity)
      have hn := nat_add_two_le_pow hδ i
      rw [← hK] at hn
      have hδj : 0 ≤ C * δ ^ j := mul_nonneg hC0 (pow_nonneg hδ0.le j)
      calc ‖((towerC p lam (i + 1) : ℝ) : ℂ) * (boostOp p ^ j) F z₀ -
            ((towerC p lam i : ℝ) : ℂ) * (boostOp p ^ (j + 1)) F z₀‖
          ≤ ((i : ℝ) + 2) * (C * δ ^ j) + ((i : ℝ) + 2) * (C * δ ^ (j + 1)) :=
            (norm_sub_le _ _).trans (add_le_add e1 e2)
        _ ≤ ((i : ℝ) + 2) * (C * δ ^ j) * (2 * δ) := by
            rw [pow_succ]
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 2) hδj]
        _ ≤ K * δ ^ i * (C * δ ^ j) * (2 * δ) := by
            have : 0 ≤ C * δ ^ j * (2 * δ) := by positivity
            nlinarith
        _ = 2 * K * C * δ * δ ^ (j + i) := by ring
        _ ≤ 2 * K * C * δ * δ ^ (j + (i + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hδ.le (by omega)) (by positivity)

/-! ## 5. On Hartnoll–Yang's wave -/

/-- **Unterberger's scheme on Hartnoll–Yang's wave**: the Hecke wave `ψ` of `exists_hecke_wave` has, at every prime `p`
and every point `z₀` with `ψ(z₀) ≠ 0`: the weak Theorem 8.4 at `z₀` gives `λ_p² ≤ 4p`, and if `ψ` decays along the
boost at `z₀`, the weak Theorem 8.4 at `z₀` is equivalent to `λ_p² ≤ 4p`. -/
theorem wave_unterberger : ∃ (ψ : ℂ → ℂ) (lam : ℕ → ℂ),
    (∀ p : ℕ, p.Prime → ∀ z : ℍ, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    ∀ (p : ℕ) [Fact p.Prime] (z₀ : ℍ), ψ z₀ ≠ 0 →
      (Unterberger84 p (fun z : ℍ => ψ z) z₀ → (lam p).re ^ 2 ≤ 4 * p) ∧
      (BoostDecay p (fun z : ℍ => ψ z) z₀ → (Unterberger84 p (fun z : ℍ => ψ z) z₀ ↔ (lam p).re ^ 2 ≤ 4 * p)) := by
  obtain ⟨ψ, s, lam, -, -, -, -, hinv, -, -, -, -, hp, -, hreal⟩ := exists_hecke_wave
  refine ⟨ψ, lam, hp, hreal, fun p _ z₀ h0 => ?_⟩
  have hper : Per (fun z : ℍ => ψ z) := by
    intro n z
    simp only
    rw [← UpperHalfPlane.modular_T_zpow_smul z n, hinv]
  have hT : ∀ z, heckeOp p (fun w : ℍ => ψ w) z = ((lam p).re : ℂ) * ψ z := by
    intro z
    have hl : ((lam p).re : ℂ) = lam p := Complex.ext rfl (by simp [hreal p Fact.out])
    rw [hl, ← hp p Fact.out z, heckeOp]
    simp only [coe_up, coe_down, Int.cast_natCast]
  have key := unterberger84_iff p hper hT h0
  refine ⟨fun hB => ?_, key⟩
  have h := unterberger_door p hper (lam := ((lam p).re : ℂ)) hT h0 hB
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have h2 : (lam p).re ^ 2 ≤ (2 * √(p : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

end RH.BilliardBound
