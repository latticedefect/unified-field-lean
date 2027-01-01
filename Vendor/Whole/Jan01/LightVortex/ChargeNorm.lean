import Vendor.Whole.Jan01.LightVortex.Masses

/-!
# The five shadows of a charge multiply to a whole number, and so a light shadow costs energy

Tom, 2027-01-01: "chase this please hard ther is foundationsal". The step of `E₈ ⊕ U` splits the ten dimensions into five planes: one of time and light, where it is the boost by `log λ`, and four that it turns. Every charge has a shadow on each.

* **`norm_form`**: the norm of a charge is the sum of its five parts, one for each plane.
* **`chargeNorm`**: a charge is a polynomial in the step, applied to one vertex, with whole coefficients; its norm number is the determinant of that polynomial of the step, a whole number, and it is not zero (`chargeNorm_ne_zero`).
* **`five_shadows`**: the product of the five parts is that whole number times one constant. So no charge can be small on all five planes: what it lacks on one it has on another. This is the product formula for a whole number of the field of Lehmer's number, read on the five planes.
* **`mass_costs_energy`**: for the light of the lattice and its shadow `(t, x, y, z)` on the space-time of any of the four turns, with the squared mass `M² = t² − x² − y² − z²`:
  `κ ≤ (t² − z²)² (M²/3)³`, with one `κ > 0` for all of the light. So `κ ≤ t⁴ (M²/3)³`: the smaller the mass of a shadow, the greater its energy, and **below any energy there is a least mass** (**`least_mass`**).

**What it teaches.** `light_casts_mass` had that no light of the ten is light in the four. This says how far from light it is: the cube of the mass times the square of the energy is bounded below. The bound is arithmetic: one is the least whole number.

**Triviality check.** The product formula for `ℚ(λ)` with the ten places all at infinity: the norm of an algebraic integer that is not zero is at least one. `mass_costs_energy` is that and the inequality of the means for the three turning planes that space-time does not have.

**Not here.** The value of `κ` in any unit; that there are shadows with masses as small as one likes, as the bound allows and as is expected; the mass of any particle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix RH.PlaneJoins RH.LehmerMahler
open scoped ComplexConjugate

/-! ## 1. A charge is a polynomial in the step -/

/-- The coefficients of a charge in the powers of the step. -/
def coef (n : Fin 10 → ℤ) : Fin 10 → ℤ := krylovInv *ᵥ n

/-- The polynomial of a charge at a number. -/
def gp (n : Fin 10 → ℤ) (μ : ℂ) : ℂ := ∑ k : Fin 10, (coef n k : ℂ) * μ ^ (k : ℕ)

/-- **The norm number of a charge**: the determinant of its polynomial at the step. -/
def chargeNorm (n : Fin 10 → ℤ) : ℤ := (∑ k : Fin 10, coef n k • coxStar ^ (k : ℕ)).det

/-- A charge among the complex vectors. -/
def cw (n : Fin 10 → ℤ) : Fin 10 → ℂ := fun i => (n i : ℂ)

/-- The first vertex. -/
def e0 : Fin 10 → ℤ := Pi.single 0 1

theorem stepM_pow (k : ℕ) : stepM ℂ ^ k = (coxStar ^ k).map (Int.cast : ℤ → ℂ) := by
  have := map_pow ((Int.castRingHom ℂ).mapMatrix (m := Fin 10)) coxStar k
  simpa [stepM] using this.symm

theorem cw_sum (n : Fin 10 → ℤ) : cw n = ∑ k : Fin 10, (coef n k : ℂ) • (stepM ℂ ^ (k : ℕ) *ᵥ cw e0) := by
  have h : n = krylov *ᵥ coef n := by rw [coef, mulVec_mulVec, mul_eq_one_comm.1 krylovInv_mul, one_mulVec]
  funext i
  have h1 := congrFun h i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, stepM_pow]
  have h2 : ∀ k : ℕ, ((coxStar ^ k).map (Int.cast : ℤ → ℂ) *ᵥ cw e0) i = (((coxStar ^ k) i 0 : ℤ) : ℂ) := fun k => by
    simp [mulVec, dotProduct, cw, e0, Pi.single_apply]
  simp only [h2]
  show ((n i : ℤ) : ℂ) = _
  rw [h1]
  simp only [mulVec, dotProduct, krylov, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- **The product of an eigenvector with a charge** is the polynomial of the charge at the inverse number, times one factor. -/
theorem pr_gp {μ : ℂ} (hμ : μ ≠ 0) {v : Fin 10 → ℂ} (he : stepM ℂ *ᵥ v = μ • v) (n : Fin 10 → ℤ) : pr v (cw n) = gp n μ⁻¹ * pr v (cw e0) := by
  have hG : ∀ w : Fin 10 → ℂ, pr v (stepM ℂ *ᵥ w) = μ⁻¹ * pr v w := fun w => by
    have h1 := pr_step v w
    rw [he, pr_smul_left] at h1
    rw [← h1, inv_mul_cancel_left₀ hμ]
  have hpow : ∀ (k : ℕ) (w : Fin 10 → ℂ), pr v (stepM ℂ ^ k *ᵥ w) = μ⁻¹ ^ k * pr v w := fun k => by
    induction k with
    | zero => intro w; simp
    | succ k ih => intro w; rw [pow_succ, ← mulVec_mulVec, ih, hG]; ring
  have hsum : ∀ (d : Fin 10 → ℂ) (V : Fin 10 → Fin 10 → ℂ), pr v (∑ j, d j • V j) = ∑ j, d j * pr v (V j) := fun d V => by
    simp only [pr, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  conv_lhs => rw [cw_sum n, hsum]
  simp only [hpow]
  rw [gp, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem pr_cw_ne {μ : ℂ} {a : ℝ} (hμ : Over μ a) (ha : T a = 0) {v : Fin 10 → ℂ} (hv : v ≠ 0) (he : stepM ℂ *ᵥ v = μ • v) {n : Fin 10 → ℤ} (hn : n ≠ 0) : pr v (cw n) ≠ 0 := fun h => by
  have h1 : starG *ᵥ n = 0 := eigen_free hμ ha hv he _ (by
    rw [← h, pr, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]; congr 1
    simp [mulVec, dotProduct, cw, formG])
  have := congrArg (starGInv *ᵥ ·) h1
  exact hn (by simpa [mulVec_mulVec, starG_unimodular.2] using this)

/-! ## 2. The five planes -/

/-- **Five planes**: for each of the five turns or scales two vectors that the step multiplies by `r` and `r⁻¹`. -/
structure Planes where
  r : Fin 5 → ℂ
  ov : ∀ i, Over (r i) (ys i)
  a : Fin 5 → Fin 10 → ℂ
  b : Fin 5 → Fin 10 → ℂ
  a0 : ∀ i, a i ≠ 0
  b0 : ∀ i, b i ≠ 0
  ha : ∀ i, stepM ℂ *ᵥ a i = r i • a i
  hb : ∀ i, stepM ℂ *ᵥ b i = (r i)⁻¹ • b i

namespace Planes

variable (P : Planes)

/-- The ten vectors. -/
def vec (z : Fin 5 × Bool) : Fin 10 → ℂ := if z.2 then P.a z.1 else P.b z.1

/-- Their numbers. -/
def num (z : Fin 5 × Bool) : ℂ := if z.2 then P.r z.1 else (P.r z.1)⁻¹

theorem num_over (z : Fin 5 × Bool) : Over (P.num z) (ys z.1) := by
  rcases z with ⟨i, _ | _⟩
  exacts [over_inv (P.ov i), P.ov i]

theorem vec_eigen (z : Fin 5 × Bool) : stepM ℂ *ᵥ P.vec z = P.num z • P.vec z := by
  rcases z with ⟨i, _ | _⟩
  exacts [P.hb i, P.ha i]

theorem vec_ne (z : Fin 5 × Bool) : P.vec z ≠ 0 := by
  rcases z with ⟨i, _ | _⟩
  exacts [P.b0 i, P.a0 i]

theorem num_inj : Function.Injective P.num := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have h1 := (P.num_over (i, s)).2
  rw [h, (P.num_over (j, t)).2] at h1
  obtain rfl : j = i := ys_inj (by exact_mod_cast h1)
  have hne : P.r j ≠ (P.r j)⁻¹ := fun e => by
    have h2 := (P.ov j).2
    have h3 : P.r j * P.r j = 1 := by nth_rewrite 2 [e]; exact mul_inv_cancel₀ (P.ov j).1
    rw [← e] at h2
    refine ys_sq j ?_
    have h4 : ((ys j : ℝ) : ℂ) ^ 2 = 4 := by rw [← h2]; linear_combination 4 * h3
    exact_mod_cast h4
  rcases s with _ | _ <;> rcases t with _ | _
  · rfl
  · exact absurd h.symm hne
  · exact absurd h hne
  · rfl

/-- The ten vectors are a basis. -/
def bas : Module.Basis (Fin 5 × Bool) ℂ (Fin 10 → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (b := P.vec) (Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (stepM ℂ)) P.num P.num_inj P.vec fun z => by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨by rw [Matrix.toLin'_apply]; exact P.vec_eigen z, P.vec_ne z⟩) (by simp)

theorem bas_apply (z : Fin 5 × Bool) : P.bas z = P.vec z := by simp [bas]

/-- **The whole number is the product over the ten numbers.** -/
theorem norm_prod (n : Fin 10 → ℤ) : (chargeNorm n : ℂ) = ∏ i, gp n (P.r i) * gp n (P.r i)⁻¹ := by
  let M : Matrix (Fin 10) (Fin 10) ℂ := ∑ k : Fin 10, (coef n k : ℂ) • stepM ℂ ^ (k : ℕ)
  have h1 : (chargeNorm n : ℂ) = M.det := by
    have h := (Int.castRingHom ℂ).map_det (∑ k : Fin 10, coef n k • coxStar ^ (k : ℕ))
    rw [chargeNorm]
    refine h.trans (congrArg Matrix.det ?_)
    ext i j
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, stepM_pow, smul_eq_mul, eq_intCast, Int.cast_sum, Int.cast_mul]
  have hpow : ∀ (z : Fin 5 × Bool) (k : ℕ), stepM ℂ ^ k *ᵥ P.vec z = P.num z ^ k • P.vec z := fun z k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, P.vec_eigen, smul_smul, pow_succ]
  have hM : ∀ z, M *ᵥ P.vec z = gp n (P.num z) • P.vec z := fun z => by
    simp only [M, Matrix.sum_mulVec, Matrix.smul_mulVec, hpow, smul_smul, gp, Finset.sum_smul]
  have h2 : LinearMap.toMatrix P.bas P.bas (Matrix.toLin' M) = Matrix.diagonal fun z => gp n (P.num z) := by
    ext z z'
    rw [LinearMap.toMatrix_apply, bas_apply, Matrix.toLin'_apply, hM, map_smul, ← bas_apply, Finsupp.smul_apply, Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases hz : z = z'
    · subst hz; simp
    · rw [if_neg hz, Finsupp.single_eq_of_ne hz, smul_zero]
  rw [h1, ← LinearMap.det_toLin', ← LinearMap.det_toMatrix P.bas, h2, Matrix.det_diagonal, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => by rw [Fintype.prod_bool]; rfl

theorem pair_zero {z z' : Fin 5 × Bool} (h : P.num z * P.num z' ≠ 1) : pr (P.vec z) (P.vec z') = 0 := pr_eigen (P.vec_eigen z) (P.vec_eigen z') h

theorem num_mul {z z' : Fin 5 × Bool} (h : P.num z * P.num z' = 1) : z' = (z.1, !z.2) := P.num_inj (by
  have h1 : P.num z' = (P.num z)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [h1]
  rcases z with ⟨i, _ | _⟩ <;> simp [num])

/-- The pairing of the two vectors of a plane. -/
theorem pair_ne (i : Fin 5) : pr (P.a i) (P.b i) ≠ 0 := fun h => by
  have hall : ∀ w : Fin 10 → ℂ, pr (P.a i) w = 0 := fun w => by
    rw [← P.bas.sum_repr w]
    have hsum : ∀ (d : Fin 5 × Bool → ℂ) (V : Fin 5 × Bool → Fin 10 → ℂ), pr (P.a i) (∑ j, d j • V j) = ∑ j, d j * pr (P.a i) (V j) := fun d V => by
      simp only [pr, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hsum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [bas_apply]
    by_cases hz : P.num (i, true) * P.num z = 1
    · rw [P.num_mul hz]; exact mul_eq_zero_of_right _ h
    · exact mul_eq_zero_of_right _ (P.pair_zero (z := (i, true)) hz)
  exact pr_cw_ne (P.ov i) (ys_root i) (P.a0 i) (P.ha i) (n := e0) (by decide) (hall _)

/-- **The part of a charge on a plane.** -/
def part (n : Fin 10 → ℤ) (i : Fin 5) : ℂ := 2 * pr (P.a i) (cw n) * pr (P.b i) (cw n) / pr (P.a i) (P.b i)

/-- **The norm of a charge is the sum of its five parts.** -/
theorem norm_form (n : Fin 10 → ℤ) : (prZ n n : ℂ) = ∑ i, P.part n i := by
  have h0 : pr (cw n) (cw n) = (prZ n n : ℂ) := by
    simp only [pr, prZ, formG, cw, dotProduct, mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  have hsum : ∀ (v : Fin 10 → ℂ) (d : Fin 5 × Bool → ℂ) (V : Fin 5 × Bool → Fin 10 → ℂ), pr v (∑ j, d j • V j) = ∑ j, d j * pr v (V j) := fun v d V => by
    simp only [pr, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  obtain ⟨x, hx⟩ : ∃ x : Fin 5 × Bool → ℂ, cw n = ∑ z, x z • P.vec z := ⟨P.bas.repr (cw n), by
    conv_lhs => rw [← P.bas.sum_repr (cw n)]
    exact Finset.sum_congr rfl fun z _ => by rw [bas_apply]⟩
  have hpair : ∀ z, pr (P.vec z) (cw n) = x (z.1, !z.2) * pr (P.vec z) (P.vec (z.1, !z.2)) := fun z => by
    rw [hx, hsum, Finset.sum_eq_single (z.1, !z.2)]
    · intro z' _ hz'
      exact mul_eq_zero_of_right _ (P.pair_zero fun h => hz' (P.num_mul h))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← h0]
  conv_lhs => rw [hx, hsum, ← hx]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, part]
  have ha := hpair (i, true)
  have hb := hpair (i, false)
  simp only [Bool.not_true, Bool.not_false] at ha hb
  have hab : pr (P.vec (i, false)) (P.vec (i, true)) = pr (P.a i) (P.b i) := pr_symm _ _
  have hab' : pr (P.vec (i, true)) (P.vec (i, false)) = pr (P.a i) (P.b i) := rfl
  rw [hab] at hb
  rw [hab'] at ha
  rw [pr_symm (cw n), pr_symm (cw n), ha, hb]
  have e1 : pr (P.a i) (cw n) = x (i, false) * pr (P.a i) (P.b i) := ha
  have e2 : pr (P.b i) (cw n) = x (i, true) * pr (P.a i) (P.b i) := hb
  rw [e1, e2]
  have := P.pair_ne i
  field_simp; ring

theorem part_gp (n : Fin 10 → ℤ) (i : Fin 5) : P.part n i = gp n (P.r i) * gp n (P.r i)⁻¹ * P.part e0 i := by
  have h0 := (P.ov i).1
  have h1 := pr_gp h0 (P.ha i) n
  have h2 := pr_gp (inv_ne_zero h0) (P.hb i) n
  rw [inv_inv] at h2
  rw [part, part, h1, h2]; ring

/-- **The five shadows of a charge multiply to a whole number**, times one constant. -/
theorem five_shadows (n : Fin 10 → ℤ) : ∏ i, P.part n i = chargeNorm n * ∏ i, P.part e0 i := by
  rw [P.norm_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => P.part_gp n i

theorem part_ne {n : Fin 10 → ℤ} (hn : n ≠ 0) (i : Fin 5) : P.part n i ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pr_cw_ne (P.ov i) (ys_root i) (P.a0 i) (P.ha i) hn)) (pr_cw_ne (over_inv (P.ov i)) (ys_root i) (P.b0 i) (P.hb i) hn)) (P.pair_ne i)

end Planes

/-! ## 3. The planes from the leaves -/

theorem turn_ys (j : Fin 4) : T (ys j.succ) = 0 ∧ ys j.succ ^ 2 < 4 := by
  refine ⟨ys_root _, ?_⟩
  fin_cases j
  exacts [y1_sq, y2_sq, y3_sq, y4_sq]

/-- What a leaf has: its metric and its step. -/
def IsLeaf (x : ℝ) (u w p q : Fin 10 → ℝ) : Prop := (∀ X, pr (wind u w p q X) (wind u w p q X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2)) ∧ ∀ X, stepM ℝ *ᵥ wind u w p q X = wind u w p q (lor (Real.log lehmerNumber) x X)

theorem up_cw (n : Fin 10 → ℤ) : up (whole n) = cw n := by funext i; simp [up, whole, cw]

section Leaf

variable {x : ℝ} {u w p q : Fin 10 → ℝ}

/-- The two rays of light of a leaf are multiplied by `λ` and `1/λ`. -/
theorem ray_step (h : IsLeaf x u w p q) : stepM ℝ *ᵥ wind u w p q ![1, 0, 0, 1] = lehmerNumber • wind u w p q ![1, 0, 0, 1] ∧ stepM ℝ *ᵥ wind u w p q ![1, 0, 0, -1] = lehmerNumber⁻¹ • wind u w p q ![1, 0, 0, -1] := by
  have ch := Real.cosh_add_sinh (Real.log lehmerNumber)
  have cs := Real.cosh_sub_sinh (Real.log lehmerNumber)
  rw [Real.exp_log lam_pos] at ch
  rw [Real.exp_neg, Real.exp_log lam_pos] at cs
  constructor
  · rw [h.2]; funext i; simp only [wind, lor, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * u i * ch
  · rw [h.2]; funext i; simp only [wind, lor, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * w i * cs

/-- The two directions across, as one complex vector, `s = ±1`. -/
def across (u w p q : Fin 10 → ℝ) (s : ℝ) : Fin 10 → ℂ := up (wind u w p q ![0, 1, 0, 0]) + (-(s * Complex.I)) • up (wind u w p q ![0, 0, 1, 0])

theorem across_step (h : IsLeaf x u w p q) {s : ℝ} (hs : s ^ 2 = 1) : stepM ℂ *ᵥ across u w p q s = (Complex.exp (s * x * Complex.I)) • across u w p q s := by
  have e : Complex.exp (s * x * Complex.I) = Real.cos x + s * Real.sin x * Complex.I := by
    rw [Complex.exp_mul_I]
    have h1 : s = 1 ∨ s = -1 := (mul_self_eq_one_iff (a := s)).1 (by rw [← sq]; exact hs)
    rcases h1 with rfl | rfl <;> simp
  rw [across, mulVec_add, mulVec_smul, up_step, up_step, h.2, h.2, e]
  funext i
  simp only [up, wind, lor, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  push_cast
  linear_combination (Complex.sin x * (q i : ℂ)) * hs' * (Complex.I ^ 2) + (Complex.sin x * q i) * Complex.I_sq

theorem pr_up_cw (v : Fin 10 → ℝ) (n : Fin 10 → ℤ) : pr (up v) (cw n) = ((pr v (whole n) : ℝ) : ℂ) := by rw [← up_cw, up_pr]

/-- The pairings of the two rays and of the two directions across. -/
theorem leaf_pairs (h : IsLeaf x u w p q) : pr (up (wind u w p q ![1, 0, 0, 1])) (up (wind u w p q ![1, 0, 0, -1])) = -2 ∧ pr (across u w p q 1) (across u w p q (-1)) = 2 := by
  constructor
  · rw [up_pr, pr_wind_wind h.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  · simp only [across, pr_add_left, pr_add_right, pr_smul_left, pr_smul_right, up_pr, pr_wind_wind h.1]
    simp
    ring

theorem ray_part (n : Fin 10 → ℤ) : pr (up (wind u w p q ![1, 0, 0, 1])) (cw n) * pr (up (wind u w p q ![1, 0, 0, -1])) (cw n) = ((shade u w p q (whole n) 0 ^ 2 - shade u w p q (whole n) 3 ^ 2 : ℝ) : ℂ) := by
  rw [pr_up_cw, pr_up_cw, pr_wind, pr_wind, ← Complex.ofReal_mul]
  congr 1; simp; ring

theorem across_part (n : Fin 10 → ℤ) : pr (across u w p q 1) (cw n) * pr (across u w p q (-1)) (cw n) = ((shade u w p q (whole n) 1 ^ 2 + shade u w p q (whole n) 2 ^ 2 : ℝ) : ℂ) := by
  simp only [across, pr_add_left, pr_smul_left, pr_up_cw, pr_wind]
  simp
  linear_combination (-(shade u w p q (whole n) 2 : ℂ) ^ 2) * Complex.I_sq

end Leaf

/-! ## 4. Mass costs energy -/

/-- The leaves of the four turns. -/
theorem leaves : ∃ (x : Fin 4 → ℝ) (u w p q : Fin 4 → Fin 10 → ℝ), ∀ k, 2 * Real.cos (x k) = ys k.succ ∧ IsLeaf (x k) (u k) (w k) (p k) (q k) := by
  have h := fun k => leaf (turn_ys k).1 (turn_ys k).2
  choose x u w p q h1 h2 h3 h4 h5 using h
  exact ⟨x, u, w, p, q, fun k => ⟨h1 k, h2 k, h3 k⟩⟩

/-- **The five planes of the step**, the first from the leaf `j`. -/
def planesOf {x : Fin 4 → ℝ} {u w p q : Fin 4 → Fin 10 → ℝ} (h : ∀ k, 2 * Real.cos (x k) = ys k.succ ∧ IsLeaf (x k) (u k) (w k) (p k) (q k)) (j : Fin 4) : Planes where
  r := Fin.cons (lehmerNumber : ℂ) fun k => Complex.exp (x k * Complex.I)
  ov := Fin.cases over_lam fun k => over_turn (h k).1
  a := Fin.cons (up (wind (u j) (w j) (p j) (q j) ![1, 0, 0, 1])) fun k => across (u k) (w k) (p k) (q k) 1
  b := Fin.cons (up (wind (u j) (w j) (p j) (q j) ![1, 0, 0, -1])) fun k => across (u k) (w k) (p k) (q k) (-1)
  a0 := Fin.cases (fun h0 => by
    have h1 := (leaf_pairs (h j).2).1
    rw [show up (wind (u j) (w j) (p j) (q j) ![1, 0, 0, 1]) = 0 from h0] at h1
    simp [pr] at h1) fun k h0 => by
    have h1 := (leaf_pairs (h k).2).2
    rw [show across (u k) (w k) (p k) (q k) 1 = 0 from h0] at h1
    simp [pr] at h1
  b0 := Fin.cases (fun h0 => by
    have h1 := (leaf_pairs (h j).2).1
    rw [show up (wind (u j) (w j) (p j) (q j) ![1, 0, 0, -1]) = 0 from h0] at h1
    simp [pr] at h1) fun k h0 => by
    have h1 := (leaf_pairs (h k).2).2
    rw [show across (u k) (w k) (p k) (q k) (-1) = 0 from h0] at h1
    simp [pr] at h1
  ha := Fin.cases (by
    show stepM ℂ *ᵥ up _ = (lehmerNumber : ℂ) • up _
    rw [up_step, (ray_step (h j).2).1]; funext i; simp [up]) fun k => by
    have := across_step (h k).2 (s := 1) (by norm_num)
    simpa using this
  hb := Fin.cases (by
    show stepM ℂ *ᵥ up _ = (lehmerNumber : ℂ)⁻¹ • up _
    rw [up_step, (ray_step (h j).2).2]; funext i; simp [up]) fun k => by
    have := across_step (h k).2 (s := -1) (by norm_num)
    simp only [Fin.cons_succ]
    rw [← Complex.exp_neg]
    simpa using this

theorem three_means {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (a - c)))]

theorem chargeNorm_ne_zero {n : Fin 10 → ℤ} (hn : n ≠ 0) : chargeNorm n ≠ 0 := fun h0 => by
  obtain ⟨x, u, w, p, q, h⟩ := leaves
  have h1 := (planesOf h 0).five_shadows n
  rw [h0, Int.cast_zero, zero_mul] at h1
  exact (Finset.prod_ne_zero_iff.2 fun i _ => (planesOf h 0).part_ne hn i) h1

/-- **Mass costs energy.** For each of the four turns there are space-time of four dimensions in the ten of `E₈ ⊕ U`, with its metric, on which the step is the return, and one number `κ > 0`, such that for every lattice point that is light in the ten, but zero, the shadow `(t, x, y, z)` has a positive squared mass `M² = t² − x² − y² − z²` with `κ ≤ (t² − z²)² (M²/3)³`. -/
theorem mass_costs_energy (j : Fin 4) : ∃ (x : ℝ) (u w p q : Fin 10 → ℝ) (κ : ℝ), 2 * Real.cos x = ys j.succ ∧ IsLeaf x u w p q ∧ 0 < κ ∧
    ∀ n : Fin 10 → ℤ, n ≠ 0 → prZ n n = 0 → 0 < interval (shade u w p q (whole n)) ∧
      κ ≤ (shade u w p q (whole n) 0 ^ 2 - shade u w p q (whole n) 3 ^ 2) ^ 2 * (interval (shade u w p q (whole n)) / 3) ^ 3 := by
  obtain ⟨x, u, w, p, q, h⟩ := leaves
  obtain ⟨P, hP⟩ : ∃ P, P = planesOf h j := ⟨_, rfl⟩
  have hc0 : ∏ i, P.part e0 i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => P.part_ne (by decide) i
  refine ⟨x j, u j, w j, p j, q j, ‖∏ i, P.part e0 i‖, (h j).1, (h j).2, norm_pos_iff.2 hc0, fun n hn h0 => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = shade (u j) (w j) (p j) (q j) (whole n) 0 ^ 2 - shade (u j) (w j) (p j) (q j) (whole n) 3 ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 4 → ℝ, ∀ k, B k = shade (u k) (w k) (p k) (q k) (whole n) 1 ^ 2 + shade (u k) (w k) (p k) (q k) (whole n) 2 ^ 2 := ⟨_, fun _ => rfl⟩
  have p0 : P.part n 0 = ((-A : ℝ) : ℂ) := by
    rw [hP, Planes.part]
    show 2 * pr (up _) (cw n) * pr (up _) (cw n) / pr (up _) (up _) = _
    rw [(leaf_pairs (h j).2).1, mul_assoc, ray_part, ← hA]; push_cast; ring
  have pk : ∀ k : Fin 4, P.part n k.succ = ((B k : ℝ) : ℂ) := fun k => by
    rw [hP, Planes.part]
    show 2 * pr (across _ _ _ _ 1) (cw n) * pr (across _ _ _ _ (-1)) (cw n) / pr (across _ _ _ _ 1) (across _ _ _ _ (-1)) = _
    rw [(leaf_pairs (h k).2).2, mul_assoc, across_part, ← hB]; ring
  have hsum : A = ∑ k, B k := by
    have h1 := P.norm_form n
    rw [h0, Fin.sum_univ_succ, p0] at h1
    simp only [pk] at h1
    have h2 : (0 : ℝ) = -A + ∑ k, B k := by exact_mod_cast h1
    linarith
  have hpos : ∀ k, 0 < B k := fun k => by
    refine lt_of_le_of_ne (by rw [hB]; positivity) fun h1 => P.part_ne hn k.succ ?_
    rw [pk, ← h1]; simp
  have hprod : ‖∏ i, P.part e0 i‖ ≤ A * ∏ k, B k := by
    have h1 := congrArg norm (P.five_shadows n)
    rw [Fin.prod_univ_succ, p0] at h1
    simp only [pk] at h1
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg] at h1
    have hA0 : 0 ≤ A := by rw [hsum]; exact Finset.sum_nonneg fun k _ => (hpos k).le
    rw [abs_of_nonneg (mul_nonneg hA0 (Finset.prod_nonneg fun k _ => (hpos k).le)), norm_mul] at h1
    rw [h1]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (chargeNorm_ne_zero hn)
  have hm : interval (shade (u j) (w j) (p j) (q j) (whole n)) = A - B j := by rw [interval, hA, hB]; ring
  rw [hm, ← hA]
  have fin : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → A = a + (b + c + d) → ‖∏ i, P.part e0 i‖ ≤ A * (a * (b * c * d)) → 0 < A - a ∧ ‖∏ i, P.part e0 i‖ ≤ A ^ 2 * ((A - a) / 3) ^ 3 := fun a b c d ha hb hc hd e1 e2 => by
    refine ⟨by linarith, e2.trans ?_⟩
    have h1 := three_means hb.le hc.le hd.le
    have h2 : (A - a) / 3 = (b + c + d) / 3 := by rw [e1]; ring
    have h3 : 0 < A := by rw [e1]; positivity
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul (show a ≤ A by linarith) h1 (by positivity) h3.le) h3.le
    rw [h2]
    calc _ ≤ _ := h4
      _ = _ := by ring
  rw [Fin.sum_univ_four] at hsum
  rw [Fin.prod_univ_four] at hprod
  fin_cases j
  · exact fin (B 0) (B 1) (B 2) (B 3) (hpos _) (hpos _) (hpos _) (hpos _) (by rw [hsum]; ring) (hprod.trans_eq (by ring))
  · exact fin (B 1) (B 0) (B 2) (B 3) (hpos _) (hpos _) (hpos _) (hpos _) (by rw [hsum]; ring) (hprod.trans_eq (by ring))
  · exact fin (B 2) (B 0) (B 1) (B 3) (hpos _) (hpos _) (hpos _) (hpos _) (by rw [hsum]; ring) (hprod.trans_eq (by ring))
  · exact fin (B 3) (B 0) (B 1) (B 2) (hpos _) (hpos _) (hpos _) (hpos _) (by rw [hsum]; ring) (hprod.trans_eq (by ring))

/-- **Below any energy there is a least mass.** In the same space-time: `κ ≤ t⁴ (M²/3)³`, and for every bound `E` on the energy there is `m > 0` below which no light of the lattice has the square of its mass. -/
theorem least_mass (j : Fin 4) : ∃ (x : ℝ) (u w p q : Fin 10 → ℝ) (κ : ℝ), 2 * Real.cos x = ys j.succ ∧ IsLeaf x u w p q ∧ 0 < κ ∧
    (∀ n : Fin 10 → ℤ, n ≠ 0 → prZ n n = 0 → κ ≤ shade u w p q (whole n) 0 ^ 4 * (interval (shade u w p q (whole n)) / 3) ^ 3) ∧
    ∀ E : ℝ, ∃ m : ℝ, 0 < m ∧ ∀ n : Fin 10 → ℤ, n ≠ 0 → prZ n n = 0 → |shade u w p q (whole n) 0| ≤ E → m ≤ interval (shade u w p q (whole n)) := by
  obtain ⟨x, u, w, p, q, κ, h1, h2, h3, h4⟩ := mass_costs_energy j
  have key : ∀ n : Fin 10 → ℤ, n ≠ 0 → prZ n n = 0 → κ ≤ shade u w p q (whole n) 0 ^ 4 * (interval (shade u w p q (whole n)) / 3) ^ 3 := fun n hn h0 => by
    obtain ⟨a, b⟩ := h4 n hn h0
    refine b.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hA : 0 ≤ shade u w p q (whole n) 0 ^ 2 - shade u w p q (whole n) 3 ^ 2 := by
      rw [interval] at a
      nlinarith [sq_nonneg (shade u w p q (whole n) 1), sq_nonneg (shade u w p q (whole n) 2)]
    calc _ ≤ (shade u w p q (whole n) 0 ^ 2) ^ 2 := pow_le_pow_left₀ hA (by linarith [sq_nonneg (shade u w p q (whole n) 3)]) 2
      _ = _ := by ring
  refine ⟨x, u, w, p, q, κ, h1, h2, h3, key, fun E => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F, F = max E 1 := ⟨_, rfl⟩
  have hF1 : 1 ≤ F := hF ▸ le_max_right _ _
  have hF0 : 0 < F ^ 4 := by positivity
  refine ⟨3 * min 1 (κ / F ^ 4), by positivity, fun n hn h0 hE => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, -⟩ := h4 n hn h0
  obtain ⟨s, hs⟩ : ∃ s, s = interval (shade u w p q (whole n)) / 3 := ⟨_, rfl⟩
  have hk := key n hn h0
  rw [← hs] at hk
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : s < min 1 (κ / F ^ 4) := by rw [hs]; linarith
  have s2 : s ≤ 1 := (s1.trans_le (min_le_left _ _)).le
  have s3 : s ^ 3 ≤ s := by nlinarith [sq_nonneg s, mul_nonneg s0.le (sub_nonneg.2 s2)]
  have s4 : s * F ^ 4 < κ := (lt_div_iff₀ hF0).1 (s1.trans_le (min_le_right _ _))
  have t1 : shade u w p q (whole n) 0 ^ 4 ≤ F ^ 4 := by
    have : |shade u w p q (whole n) 0| ≤ F := hE.trans (hF ▸ le_max_left _ _)
    calc _ = |shade u w p q (whole n) 0| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 4
  have := mul_le_mul t1 s3 (by positivity) hF0.le
  linarith

end RH.LightVortex

end

#print axioms RH.LightVortex.pr_gp
#print axioms RH.LightVortex.Planes.norm_prod
#print axioms RH.LightVortex.Planes.norm_form
#print axioms RH.LightVortex.Planes.five_shadows
#print axioms RH.LightVortex.chargeNorm_ne_zero
#print axioms RH.LightVortex.mass_costs_energy
#print axioms RH.LightVortex.least_mass
