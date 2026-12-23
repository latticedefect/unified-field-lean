import Vendor.Whole.Dec23.RotorLeeYang.LieBall
import Vendor.Whole.Dec23.RotorLeeYang.FlatTube
import Vendor.Whole.Dec23.RotorLeeYang.LorentzFrame

/-!
# The Laplacian of the sphere at a boundary zero

`lap F = X₀² ∑ⱼ ∂ⱼ²F - E²F - m E F`, `E = ∑ⱼ Xⱼ∂ⱼ`, is the Laplacian of the sphere `S^{m+1}` on polynomials `F(X₀, X)` homogeneous in
all `m + 3` variables. `pull F` is the polynomial `q ↦ F(conePt q)`.

`static_curve`: let `F` be homogeneous with no zero on the open Lie ball, `q` a zero in the closed ball where `d(pull F) ≠ 0`. Then
a curve in the closed ball leaves `q` with a velocity `w` such that `d(pull F)(q)[w] = (lap F)(conePt q)`.

Why it is here: to first order the zero moves under the heat flow backwards in time along this curve, so it stays in the closed
ball; this excludes a first zero.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MvPolynomial Filter Topology Complex

variable {m : ℕ}

/-- The Euler operator in `X₁, …, X_D`. -/
noncomputable def euler (F : MvPolynomial (Idx m) ℂ) : MvPolynomial (Idx m) ℂ := ∑ j, X (some j) * pderiv (some j) F

/-- The Laplacian of the sphere. -/
noncomputable def lap (F : MvPolynomial (Idx m) ℂ) : MvPolynomial (Idx m) ℂ :=
  X none ^ 2 * ∑ j, pderiv (some j) (pderiv (some j) F) - euler (euler F) - (m : ℂ) • euler F

/-- A vector of `ℂ^D` as a vector of `ℂ^{D+1}` with component `X₀ = 0`. -/
def emb : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Idx m → ℂ) where
  toFun z o := o.elim 0 z
  map_add' _ _ := by funext o; cases o <;> simp
  map_smul' _ _ := by funext o; cases o <;> simp

@[simp] theorem emb_none (z : Fin (m + 2) → ℂ) : emb z none = 0 := rfl
@[simp] theorem emb_some (z : Fin (m + 2) → ℂ) (j : Fin (m + 2)) : emb z (some j) = z j := rfl

/-- The unit vector of `X₀`. -/
def t0 : Idx m → ℂ := Pi.single none 1

@[simp] theorem t0_none : (t0 : Idx m → ℂ) none = 1 := by simp [t0]
@[simp] theorem t0_some (j : Fin (m + 2)) : (t0 : Idx m → ℂ) (some j) = 0 := by simp [t0]

/-- The spatial part. -/
def sp (Y : Idx m → ℂ) : Fin (m + 2) → ℂ := fun j => Y (some j)

theorem eval_euler (F : MvPolynomial (Idx m) ℂ) (Y : Idx m → ℂ) : eval Y (euler F) = jet1 F Y (emb (sp Y)) := by
  rw [jet1_apply, Fintype.sum_option]; simp [euler, sp]

theorem jet2_eq_sum {ι : Type*} [Fintype ι] (F : MvPolynomial ι ℂ) (Y h k : ι → ℂ) :
    jet2 F Y h k = ∑ i, h i * jet1 (pderiv i F) Y k := by
  simp only [jet2, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul]

theorem pderiv_euler (F : MvPolynomial (Idx m) ℂ) (i : Fin (m + 2)) :
    pderiv (some i) (euler F) = pderiv (some i) F + ∑ j, X (some j) * pderiv (some j) (pderiv (some i) F) := by
  classical
  have h : ∀ j : Fin (m + 2), pderiv (some i) (X (some j) * pderiv (some j) F)
      = (if j = i then pderiv (some i) F else 0) + X (some j) * pderiv (some j) (pderiv (some i) F) := by
    intro j
    rw [pderiv_mul, pderiv_comm' F (some i) (some j)]
    by_cases hj : j = i
    · subst hj; rw [pderiv_X_self, if_pos rfl, one_mul]
    · rw [pderiv_X_of_ne (fun h => hj (Option.some_injective _ h)), if_neg hj, zero_mul]
  rw [euler, map_sum, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
    if_pos (Finset.mem_univ i)]

theorem eval_euler_euler (F : MvPolynomial (Idx m) ℂ) (Y : Idx m → ℂ) :
    eval Y (euler (euler F)) = jet2 F Y (emb (sp Y)) (emb (sp Y)) + jet1 F Y (emb (sp Y)) := by
  have h1 : ∀ P : MvPolynomial (Idx m) ℂ, jet1 P Y (emb (sp Y)) = ∑ j, Y (some j) * eval Y (pderiv (some j) P) := by
    intro P
    rw [jet1_apply, Fintype.sum_option, emb_none, zero_mul, zero_add]; rfl
  have h2 : jet2 F Y (emb (sp Y)) (emb (sp Y)) = ∑ i, Y (some i) * jet1 (pderiv (some i) F) Y (emb (sp Y)) := by
    rw [jet2_eq_sum, Fintype.sum_option, emb_none, zero_mul, zero_add]; rfl
  rw [eval_euler, h1, h2, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_euler, map_add, map_sum, h1, mul_add, add_comm]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_X]

/-- The Laplacian in terms of the first and second derivatives. -/
theorem eval_lap (F : MvPolynomial (Idx m) ℂ) (Y : Idx m → ℂ) :
    eval Y (lap F) = Y none ^ 2 * ∑ j, jet2 F Y (emb (Pi.single j 1)) (emb (Pi.single j 1))
      - jet2 F Y (emb (sp Y)) (emb (sp Y)) - (m + 1) * jet1 F Y (emb (sp Y)) := by
  have h : ∀ j : Fin (m + 2), eval Y (pderiv (some j) (pderiv (some j) F))
      = jet2 F Y (emb (Pi.single j 1)) (emb (Pi.single j 1)) := by
    intro j
    have e : (emb (Pi.single j 1) : Idx m → ℂ) = Pi.single (some j) 1 := by
      funext o; cases o <;> simp [Pi.single_apply]
    rw [e, jet2_apply, Finset.sum_eq_single (some j)]
    · rw [Finset.sum_eq_single (some j)] <;> simp +contextual
    · intro i _ hi; simp [hi]
    · simp
  simp only [lap, map_sub, map_mul, map_pow, eval_X, map_sum, h, smul_eval]
  rw [eval_euler_euler, eval_euler]
  ring

/-! ## Homogeneous polynomials -/

theorem hom_eval_smul {ι : Type*} {F : MvPolynomial ι ℂ} {N : ℕ} (hF : F.IsHomogeneous N) (a : ℂ) (Y : ι → ℂ) :
    eval (a • Y) F = a ^ N * eval Y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i ∈ d.support, d i = N := by
    have := hF (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem hom_jet1_smul {ι : Type*} [Fintype ι] {F : MvPolynomial ι ℂ} {N : ℕ} (hF : F.IsHomogeneous N) (a : ℂ)
    (Y h : ι → ℂ) : jet1 F (a • Y) h = a ^ (N - 1) * jet1 F Y h := by
  simp only [jet1_apply, hom_eval_smul hF.pderiv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hom_jet1_self {ι : Type*} [Fintype ι] {F : MvPolynomial ι ℂ} {N : ℕ} (hF : F.IsHomogeneous N) (Y : ι → ℂ) :
    jet1 F Y Y = N * eval Y F := by
  have := congrArg (eval Y) hF.sum_X_mul_pderiv
  simpa [jet1_apply] using this

theorem hom_jet2_self {ι : Type*} [Fintype ι] {F : MvPolynomial ι ℂ} {N : ℕ} (hF : F.IsHomogeneous N) (Y h : ι → ℂ) :
    jet2 F Y h Y = ((N - 1 : ℕ) : ℂ) * jet1 F Y h := by
  rw [jet2]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul,
    hom_jet1_self hF.pderiv]
  rw [jet1_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem euler_hom {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) : (euler F).IsHomogeneous N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hF
    have : euler F = 0 := by rw [hF]; simp [euler]
    rw [this]; exact isHomogeneous_zero _ _ _
  · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    have := (isHomogeneous_X ℂ (some j)).mul (hF.pderiv (i := some j))
    rwa [show 1 + (N - 1) = N by omega] at this

theorem lap_hom {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) : (lap F).IsHomogeneous N := by
  have h1 : (X none ^ 2 * ∑ j, pderiv (some j) (pderiv (some j) F) : MvPolynomial (Idx m) ℂ).IsHomogeneous N := by
    rcases Nat.lt_or_ge N 2 with hN | hN
    · have : ∀ j : Fin (m + 2), pderiv (some j) (pderiv (some j) F) = 0 := by
        intro j
        have h := hF.pderiv (i := some j)
        rw [show N - 1 = 0 by omega, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
        rw [h, pderiv_C]
      simp only [this, Finset.sum_const_zero, mul_zero]; exact isHomogeneous_zero _ _ _
    · have h := ((isHomogeneous_X ℂ (none : Idx m)).pow 2).mul
        (IsHomogeneous.sum Finset.univ _ _ fun j _ => (hF.pderiv (i := some j)).pderiv (i := some j))
      rwa [show 1 * 2 + (N - 1 - 1) = N by omega] at h
  refine (h1.sub (euler_hom (euler_hom hF))).sub ?_
  rw [smul_eq_C_mul]
  have := (isHomogeneous_C (Idx m) (m : ℂ)).mul (euler_hom hF)
  rwa [zero_add] at this

/-! ## Pulling back to the chart `q` -/

/-- The polynomial `q ↦ F(conePt q)`. -/
noncomputable def pull : MvPolynomial (Idx m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
  aeval fun o : Idx m => o.elim (1 + ∑ i, X i ^ 2) (Fin.cons (1 - ∑ i, X i ^ 2) fun i => 2 * X i)

theorem eval_pull (F : MvPolynomial (Idx m) ℂ) (q : Fin (m + 1) → ℂ) : eval q (pull F) = eval (conePt q) F := by
  have : (eval q).comp (pull : MvPolynomial (Idx m) ℂ →ₐ[ℂ] _).toRingHom = eval (conePt q) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro o
      rcases o with _ | j
      · simp [pull, qq]
      · refine Fin.cases ?_ (fun i => ?_) j <;> simp [pull, qq]
  exact congrArg (fun f : MvPolynomial (Idx m) ℂ →+* ℂ => f F) this

/-- The velocity of `conePt` at `q`. -/
def dcone (q h : Fin (m + 1) → ℂ) : Idx m → ℂ :=
  fun o => o.elim (2 * (q ⬝ᵥ h)) (Fin.cons (-(2 * (q ⬝ᵥ h))) fun i => 2 * h i)

/-- Expansion of `F` along a quadratic curve. -/
theorem jets_of_curve {ι κ : Type*} [Fintype ι] [Fintype κ] {F : MvPolynomial ι ℂ} {G : MvPolynomial κ ℂ} {x h : κ → ℂ}
    {A B C : ι → ℂ} (hc : ∀ t : ℂ, eval (x + t • h) G = eval (A + t • (B + t • C)) F) :
    jet1 G x h = jet1 F A B ∧ jet2 G x h h = jet2 F A B B + 2 * jet1 F A C := by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_jet G
  obtain ⟨σ, hσ, k1, k2⟩ := exists_jet F
  have := jet_unique (a := eval x G) (b := jet1 G x h) (r := fun t => ρ (x, h, t)) (a' := eval A F) (b' := jet1 F A B)
    (r' := fun t => jet1 F A C + σ (A, B + t • C, t)) (Continuous.continuousAt (by fun_prop))
    (Continuous.continuousAt (by fun_prop)) (fun t => by
      rw [← h1, hc, k1, map_add, map_smul, smul_eq_mul]; ring)
  refine ⟨this.2.1, ?_⟩
  have h3 := this.2.2
  simp only [h2, zero_smul, add_zero, k2] at h3
  linear_combination 2 * h3

theorem jet1_pull (F : MvPolynomial (Idx m) ℂ) (q h : Fin (m + 1) → ℂ) : jet1 (pull F) q h = jet1 F (conePt q) (dcone q h) := by
  refine (jets_of_curve (C := fun o => o.elim (qq h) (Fin.cons (-qq h) fun _ => 0)) fun t => ?_).1
  rw [eval_pull]
  congr 1
  have e : qq (q + t • h) = qq q + t * (2 * (q ⬝ᵥ h)) + t ^ 2 * qq h := by
    simp only [qq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have : conePt (q + t • h) = conePt q + t • (dcone q h + t • fun o => o.elim (qq h) (Fin.cons (-qq h) fun _ => 0)) := by
    funext o
    rcases o with _ | j
    · simp [dcone, e]; ring
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [dcone, e]; ring
      · simp [dcone]; ring
  rw [this]

/-- The chain rule along a differentiable curve with real parameter. -/
theorem hasDerivAt_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) {c : ℝ → ι → ℂ} {w : ι → ℂ} {t : ℝ}
    (hc : HasDerivAt c w t) : HasDerivAt (fun s => eval (c s) P) (jet1 P (c t) w) t := by
  classical
  have hci := hasDerivAt_pi.1 hc
  induction P using MvPolynomial.induction_on with
  | C a => simpa [jet1_apply] using hasDerivAt_const t a
  | add P Q hP hQ =>
    have : jet1 (P + Q) (c t) w = jet1 P (c t) w + jet1 Q (c t) w := by
      simp only [jet1_apply, map_add, mul_add, Finset.sum_add_distrib]
    rw [this]; simpa using hP.fun_add hQ
  | mul_X P k hP =>
    have : jet1 (P * X k) (c t) w = jet1 P (c t) w * c t k + eval (c t) P * w k := by
      simp only [jet1_apply, pderiv_mul, pderiv_X, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single k]
        · simp; ring
        · intro i _ hi; simp [hi.symm]
        · simp
    rw [this]; simpa using hP.fun_mul (hci k)

/-! ## The stereographic chart at `σ` -/

section Chart

variable {σ : Fin (m + 2) → ℂ} {f : Fin (m + 1) → Fin (m + 2) → ℂ} (hf : Frame σ f)

/-- The vector `∑ v_a f_a`. -/
noncomputable def hat (f : Fin (m + 1) → Fin (m + 2) → ℂ) (v : Fin (m + 1) → ℂ) : Fin (m + 2) → ℂ := ∑ a, v a • f a

/-- The Lorentz product of coordinates. -/
noncomputable def lor (v w : Fin (m + 1) → ℂ) : ℂ := ∑ a, eta a * (v a * w a)

/-- The chart `v ↦ (1 + κ, (1 - κ) σ + ∑ v_a f_a)`, `κ = ¼⟨v, v⟩`. -/
noncomputable def chart (σ : Fin (m + 2) → ℂ) (f : Fin (m + 1) → Fin (m + 2) → ℂ) (v : Fin (m + 1) → ℂ) : Idx m → ℂ :=
  (1 + lor v v / 4) • t0 + emb ((1 - lor v v / 4) • σ + hat f v)

theorem hat_add (v w : Fin (m + 1) → ℂ) : hat f (v + w) = hat f v + hat f w := by
  simp [hat, add_smul, Finset.sum_add_distrib]

theorem hat_smul (t : ℂ) (v : Fin (m + 1) → ℂ) : hat f (t • v) = t • hat f v := by
  simp [hat, Finset.smul_sum, smul_smul]

theorem hat_single (a : Fin (m + 1)) : hat f (Pi.single a 1) = f a := by
  rw [hat, Finset.sum_eq_single a] <;> simp +contextual

theorem lor_comm (v w : Fin (m + 1) → ℂ) : lor v w = lor w v := Finset.sum_congr rfl fun a _ => by ring

theorem lor_add_smul (v h : Fin (m + 1) → ℂ) (t : ℂ) :
    lor (v + t • h) (v + t • h) = lor v v + 2 * t * lor v h + t ^ 2 * lor h h := by
  simp only [lor, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

include hf

theorem hat_dot (v w : Fin (m + 1) → ℂ) : hat f v ⬝ᵥ hat f w = lor v w := by
  simp only [hat, lor, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hf.ff, smul_eq_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem sig_dot_hat (v : Fin (m + 1) → ℂ) : σ ⬝ᵥ hat f v = 0 := by
  simp [hat, dotProduct_sum, dotProduct_smul, hf.sf]

theorem chart_curve (v h : Fin (m + 1) → ℂ) (t : ℂ) :
    chart σ f (v + t • h) = chart σ f v + t • (((lor v h / 2) • t0 + emb (-(lor v h / 2) • σ + hat f h))
      + t • ((lor h h / 4) • (t0 - emb σ))) := by
  rw [chart, chart, lor_add_smul, hat_add, hat_smul]
  funext o
  rcases o with _ | j
  · simp; ring
  · simp; ring

theorem chart_null (v : Fin (m + 1) → ℂ) :
    chart σ f v none ^ 2 = chart σ f v (some 0) ^ 2 + ∑ i : Fin (m + 1), chart σ f v (some i.succ) ^ 2 := by
  set k := lor v v / 4 with hk
  have h1 : ((1 - k) • σ + hat f v) ⬝ᵥ ((1 - k) • σ + hat f v) = (1 - k) ^ 2 + lor v v := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hf.ss, sig_dot_hat hf, hat_dot hf,
      dotProduct_comm (hat f v) σ, smul_eq_mul]; ring
  have h2 : chart σ f v (some 0) ^ 2 + ∑ i : Fin (m + 1), chart σ f v (some i.succ) ^ 2
      = ((1 - k) • σ + hat f v) ⬝ᵥ ((1 - k) • σ + hat f v) := by
    rw [dotProduct, Fin.sum_univ_succ (n := m + 1)]
    simp only [chart, Pi.add_apply, Pi.smul_apply, t0_some, emb_some, smul_eq_mul, mul_zero, zero_add, ← hk]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h1]
  simp only [chart, Pi.add_apply, Pi.smul_apply, t0_none, emb_none, smul_eq_mul, ← hk]
  rw [show lor v v = 4 * k by rw [hk]; ring]; ring

/-- A point of the chart is a multiple of a point of the cone wherever `Y₀ + Y₁ ≠ 0`. -/
theorem chart_eq_cone {v : Fin (m + 1) → ℂ} (h : chart σ f v none + chart σ f v (some 0) ≠ 0) :
    chart σ f v = ((chart σ f v none + chart σ f v (some 0)) / 2) •
      conePt fun i => chart σ f v (some i.succ) / (chart σ f v none + chart σ f v (some 0)) := by
  have hnull := chart_null hf v
  set Y := chart σ f v
  have hqq : qq (fun i => Y (some i.succ) / (Y none + Y (some 0))) = (Y none - Y (some 0)) / (Y none + Y (some 0)) := by
    have hsum : ∑ i : Fin (m + 1), Y (some i.succ) ^ 2 = (Y none + Y (some 0)) * (Y none - Y (some 0)) := by
      linear_combination -hnull
    simp only [qq, div_pow, ← Finset.sum_div, hsum]; field_simp
  funext o
  rcases o with _ | j
  · simp only [Pi.smul_apply, conePt_none, hqq, smul_eq_mul]; field_simp; ring
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Pi.smul_apply, conePt_zero, hqq, smul_eq_mul]; field_simp; ring
    · simp only [Pi.smul_apply, conePt_succ, smul_eq_mul]; field_simp

/-- Points of the flat tube go to multiples of points of the ball. -/
theorem chart_ball {v : Fin (m + 1) → ℂ} (hv : Tube v) :
    chart σ f v none + chart σ f v (some 0) ≠ 0 ∧
      Ball (fun i => chart σ f v (some i.succ) / (chart σ f v none + chart σ f v (some 0))) ∧
      chart σ f v = ((chart σ f v none + chart σ f v (some 0)) / 2) •
        conePt fun i => chart σ f v (some i.succ) / (chart σ f v none + chart σ f v (some 0)) := by
  have hnull := chart_null hf
  have hherm : ∀ v, Tube v → ∑ i : Fin (m + 1), ‖chart σ f v (some i.succ)‖ ^ 2
      < ‖chart σ f v none‖ ^ 2 + ‖chart σ f v (some 0)‖ ^ 2 := by
    intro v hv
    set k := lor v v / 4 with hk
    set z : Fin (m + 2) → ℂ := (1 - k) • σ + hat f v with hz
    set zc : Fin (m + 2) → ℂ := (1 - starRingEnd ℂ k) • σ + hat f fun a => starRingEnd ℂ (v a) with hzc
    have hconj : ∀ i, starRingEnd ℂ (z i) = eta i * zc i := by
      intro i
      simp only [hz, hzc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, map_one, hf.rs i, hat,
        Finset.sum_apply, map_sum, hf.rf _ i, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    have h1 : z ⬝ᵥ zc = (1 - k) * (1 - starRingEnd ℂ k) + lor v fun a => starRingEnd ℂ (v a) := by
      simp only [hz, hzc, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hf.ss, sig_dot_hat hf, hat_dot hf,
        dotProduct_comm (hat f v) σ, smul_eq_mul]; ring
    have h2 : ((∑ i : Fin (m + 1), ‖z i.succ‖ ^ 2 - ‖z 0‖ ^ 2 : ℝ) : ℂ) = z ⬝ᵥ zc := by
      rw [dotProduct, Fin.sum_univ_succ (n := m + 1)]
      have e : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := fun w => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sub, Complex.ofReal_sum, e, hconj 0]
      simp only [e, hconj, eta_zero, eta_succ, one_mul]; ring
    have h3 : (lor v fun a => starRingEnd ℂ (v a)).re = ∑ j : Fin m, ‖v j.succ‖ ^ 2 - ‖v 0‖ ^ 2 := by
      rw [lor, Fin.sum_univ_succ, Complex.add_re, Complex.re_sum]
      have e : ∀ w : ℂ, (w * starRingEnd ℂ w).re = ‖w‖ ^ 2 := fun w => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp only [eta_zero, eta_succ, one_mul, neg_mul, Complex.neg_re, e]; ring
    have h4 : (lor v v).re = ∑ j : Fin m, ((v j.succ).re ^ 2 - (v j.succ).im ^ 2) - ((v 0).re ^ 2 - (v 0).im ^ 2) := by
      rw [lor, Fin.sum_univ_succ, Complex.add_re, Complex.re_sum]
      simp only [eta_zero, eta_succ, one_mul, neg_mul, Complex.neg_re, Complex.mul_re]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h5 := congrArg Complex.re h2
    rw [Complex.ofReal_re, h1, Complex.add_re, h3] at h5
    have h6 : ((1 - k) * (1 - starRingEnd ℂ k)).re = ‖1 - k‖ ^ 2 := by
      rw [show 1 - starRingEnd ℂ k = starRingEnd ℂ (1 - k) by simp, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [h6] at h5
    have h7 : ‖1 + k‖ ^ 2 - ‖1 - k‖ ^ 2 = (lor v v).re := by
      have : (lor v v).re = 4 * k.re := by
        rw [show lor v v = ((4 : ℝ) : ℂ) * k by rw [hk]; push_cast; ring, Complex.re_ofReal_mul]
      rw [this, hn, hn]; simp; ring
    have h8 : ∑ j : Fin m, ‖v j.succ‖ ^ 2 = ∑ j : Fin m, ((v j.succ).re ^ 2 - (v j.succ).im ^ 2) + 2 * ∑ j : Fin m, (v j.succ).im ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hn]; ring
    have h9 := hv.2
    rw [h4] at h7
    rw [h8, hn (v 0)] at h5
    have e1 : chart σ f v none = 1 + k := by simp [chart, hk]
    have e2 : ∀ i, chart σ f v (some i) = z i := fun i => by simp [chart, hk, hz]
    simp only [e1, e2]
    linarith
  -- the sign of `Re (Y₁ conj Y₀)`, by connectedness of the tube
  have hsign : 0 < (chart σ f v (some 0) * starRingEnd ℂ (chart σ f v none)).re := by
    let φ : (Fin (m + 1) → ℂ) → ℝ := fun v => (chart σ f v (some 0) * starRingEnd ℂ (chart σ f v none)).re
    have hφ : Continuous φ := by
      simp only [φ, chart, lor, hat, Pi.add_apply, Pi.smul_apply, t0_some, t0_none, emb_some, emb_none, Finset.sum_apply,
        smul_eq_mul]
      fun_prop
    have hconv : IsPreconnected {v : Fin (m + 1) → ℂ | Tube v} := by
      refine Convex.isPreconnected ?_
      intro x hx y hy a b ha hb hab
      have him : ∀ i, ((a • x + b • y) i).im = a * (x i).im + b * (y i).im := fun i => by simp
      rcases eq_or_lt_of_le ha with rfl | ha
      · have : b = 1 := by linarith
        subst this; simpa using hy
      · refine ⟨by rw [him]; nlinarith [hx.1, hy.1], ?_⟩
        simp only [him]
        have h1 : ∑ j : Fin m, (b * (y j.succ).im) ^ 2 ≤ (b * (y 0).im) ^ 2 := by
          simp only [mul_pow, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hy.2.le (by positivity)
        have h2 : ∑ j : Fin m, (a * (x j.succ).im) ^ 2 < (a * (x 0).im) ^ 2 := by
          simp only [mul_pow, ← Finset.mul_sum]; exact mul_lt_mul_of_pos_left hx.2 (by positivity)
        have := cone_add (mul_nonneg hb hy.1.le) h1 (mul_pos ha hx.1) h2
        simpa only [add_comm] using this
    have hne : ∀ v, Tube v → φ v ≠ 0 := by
      intro v hv h0
      have h1 := hherm v hv
      have h2 := hnull v
      set Y := chart σ f v
      have hAB : ‖Y none + Y (some 0)‖ ^ 2 = ‖Y none - Y (some 0)‖ ^ 2 := by
        have : (Y (some 0) * starRingEnd ℂ (Y none)).re = 0 := h0
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at this
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; linarith
      have hpar := parallelogram_law_with_norm ℝ (Y none) (Y (some 0))
      have h3 : ‖(Y none + Y (some 0)) * (Y none - Y (some 0))‖ ≤ ∑ i : Fin (m + 1), ‖Y (some i.succ)‖ ^ 2 := by
        rw [show (Y none + Y (some 0)) * (Y none - Y (some 0)) = ∑ i : Fin (m + 1), Y (some i.succ) ^ 2 by
          linear_combination h2]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_pow])
      have h4 : ‖Y none + Y (some 0)‖ = ‖Y none - Y (some 0)‖ := by
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hAB
      rw [norm_mul, ← h4] at h3
      rw [← h4] at hpar
      nlinarith
    -- the base point `2 i e₀`
    have hbase : Tube ((2 : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) := by
      have := tube_smul (tube_I_e0 (m := m)) (show (0 : ℝ) < 2 by norm_num)
      simpa using this
    have hpos : 0 < φ ((2 : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) := by
      have hl : lor ((2 : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) ((2 : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) = 4 := by
        rw [lor, Fin.sum_univ_succ]; simp; linear_combination -4 * Complex.I_sq
      have hh : hat f ((2 : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) = (2 * Complex.I) • f 0 := by
        rw [hat_smul, hat_smul, e0, hat_single, smul_smul]
      have hfw := hf.fwd
      simp only [φ, chart, hl, hh, Pi.add_apply, Pi.smul_apply, t0_some, t0_none, emb_some, emb_none, smul_eq_mul]
      norm_num
      simp at hfw
      linarith
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hx0⟩ := hconv.intermediate_value (show v ∈ {v | Tube v} from hv) hbase hφ.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (φ v) _ from ⟨hcon, hpos.le⟩)
    exact hne x hx hx0
  obtain ⟨h1, h2, h3⟩ := exists_ball_of_cone (hnull v) (hherm v hv) hsign
  exact ⟨fun h => h1 (by rw [h, zero_div]), h2, h3⟩

/-- A bilinear form summed over a frame. -/
theorem sum_frame (B : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 2) → ℂ) →ₗ[ℂ] ℂ) :
    ∑ j, B (Pi.single j 1) (Pi.single j 1) = B σ σ + ∑ a, eta a * B (f a) (f a) := by
  classical
  have h : ∀ x y : Fin (m + 2) → ℂ, B x y = ∑ i, ∑ j, x i * y j * B (Pi.single i 1) (Pi.single j 1) := by
    intro x y
    have hx : ∀ x : Fin (m + 2) → ℂ, x = ∑ i, x i • (Pi.single i 1 : Fin (m + 2) → ℂ) := fun x => by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx x, hx y]
    rw [map_sum B, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul B, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; ring
  have e1 : B σ σ + ∑ a, eta a * B (f a) (f a)
      = ∑ i, ∑ j, (σ i * σ j + ∑ a, eta a * (f a i * f a j)) * B (Pi.single i 1) (Pi.single j 1) := by
    simp only [h σ σ, h (f _) (f _), add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e1]
  simp only [hf.complete, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The Laplacian of the sphere is the wave operator of the chart at a null point where `F` and `dG[v]` vanish.** -/
theorem box_eq_lap {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) {G : MvPolynomial (Fin (m + 1)) ℂ}
    (hG : ∀ v, eval v G = eval (chart σ f v) F) {v : Fin (m + 1) → ℂ} (hv : lor v v = 0) (h0 : eval v G = 0)
    (hd : jet1 G v v = 0) : box G v = eval (chart σ f v) (lap F) := by
  set Y := chart σ f v with hY
  set W : Idx m → ℂ := t0 - emb σ with hW
  set V : Idx m → ℂ := emb (hat f v) with hV
  have hYe : Y = t0 + emb σ + V := by
    rw [hY, chart, hv]; simp only [zero_div, add_zero, sub_zero, one_smul, map_add, hV]; ring
  have hY0 : Y none = 1 := by rw [hYe]; simp [hV]
  have hsp : emb (sp Y) = emb σ + V := by
    funext o; rcases o with _ | j
    · simp [hV]
    · simp [sp, hYe, hV]
  have hF0 : eval Y F = 0 := by rw [← hG]; exact h0
  -- the derivatives of `G`
  have hjets : ∀ h, jet1 G v h = jet1 F Y ((lor v h / 2) • W + emb (hat f h)) ∧
      jet2 G v h h = jet2 F Y ((lor v h / 2) • W + emb (hat f h)) ((lor v h / 2) • W + emb (hat f h))
        + 2 * jet1 F Y ((lor h h / 4) • W) := by
    intro h
    have e : (lor v h / 2) • t0 + emb (-(lor v h / 2) • σ + hat f h) = (lor v h / 2) • W + emb (hat f h) := by
      rw [hW, map_add, map_smul, smul_sub, neg_smul]; abel
    refine jets_of_curve fun t => ?_
    rw [hG, chart_curve hf, e]
  have hV1 : jet1 F Y V = 0 := by
    have := (hjets v).1
    rw [hd, hv] at this; simpa [hV] using this.symm
  have hE1 : jet1 F Y Y = 0 := by rw [hom_jet1_self hF, hF0, mul_zero]
  have hE2 : jet2 F Y V Y = 0 := by rw [hom_jet2_self hF, hV1, mul_zero]
  have hW1 : jet1 F Y W = -2 * jet1 F Y (emb σ) := by
    rw [hYe] at hE1
    simp only [map_add] at hE1
    rw [← hYe] at hE1
    rw [hW, map_sub]; linear_combination hE1 - hV1
  have hW2 : jet2 F Y V W = -2 * jet2 F Y V (emb σ) - jet2 F Y V V := by
    have : jet2 F Y V (t0 + emb σ + V) = 0 := by rw [← hYe]; exact hE2
    simp only [map_add] at this
    rw [hW, map_sub]; linear_combination this
  -- the sum over the frame
  have hbox : box G v = ∑ a, eta a * jet2 G v (Pi.single a 1) (Pi.single a 1) := by
    rw [box, Fin.sum_univ_succ]; simp [e0]
  have hlv : ∀ a, lor v (Pi.single a 1) = eta a * v a := by
    intro a; rw [lor, Finset.sum_eq_single a] <;> simp +contextual
  have hla : ∀ a : Fin (m + 1), lor (Pi.single a 1) (Pi.single a 1) = eta a := by
    intro a; rw [lor, Finset.sum_eq_single a] <;> simp +contextual
  have hterm : ∀ a, eta a * jet2 G v (Pi.single a 1) (Pi.single a 1)
      = eta a * jet2 F Y (emb (f a)) (emb (f a)) + v a * jet2 F Y (emb (f a)) W
        + (eta a * (v a * v a)) * (jet2 F Y W W / 4) + jet1 F Y W / 2 := by
    intro a
    have hs := jet2_symm F Y W (emb (f a))
    rw [(hjets _).2, hlv, hla, hat_single]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs]
    linear_combination (jet1 F Y W / 2 + v a * jet2 F Y (emb (f a)) W + eta a * v a * v a * (jet2 F Y W W / 4)) * eta_mul_self a
  have hsumV : ∑ a, v a * jet2 F Y (emb (f a)) W = jet2 F Y V W := by
    rw [hV, hat, map_sum, map_sum (jet2 F Y), LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, map_smul (jet2 F Y), LinearMap.smul_apply, smul_eq_mul]
  have hlor : ∑ a, eta a * (v a * v a) = 0 := hv
  rw [hbox, Finset.sum_congr rfl fun a _ => hterm a]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hlor, hsumV, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hfr := sum_frame hf ((jet2 F Y).compl₁₂ emb emb)
  simp only [LinearMap.compl₁₂_apply] at hfr
  rw [eval_lap, hY0, hsp, hfr]
  have hs := jet2_symm F Y (emb σ) V
  simp only [map_add, LinearMap.add_apply, hs, hV1, hW1, hW2, nsmul_eq_mul]
  push_cast; ring

end Chart

/-! ## The curve at a boundary zero -/

/-- `s = Y/Y₀` at a boundary point of the ball: `Re s₀ ≥ 0` and `(Re s₀)² = |Im s_⊥|²`. -/
theorem boundary_sphere {q : Fin (m + 1) → ℂ} (hq : CBall q) (hnb : ¬ Ball q) (h0 : 1 + qq q ≠ 0) :
    ∑ i, ((1 + qq q)⁻¹ * conePt q (some i)) ^ 2 = 1 ∧ 0 ≤ ((1 + qq q)⁻¹ * conePt q (some 0)).re ∧
      ∑ j : Fin (m + 1), ((1 + qq q)⁻¹ * conePt q (some j.succ)).im ^ 2 = ((1 + qq q)⁻¹ * conePt q (some 0)).re ^ 2 := by
  have hle := norm_qq_le q
  have heq : 2 * nsq q = 1 + ‖qq q‖ ^ 2 := by
    refine le_antisymm hq.2 (not_lt.1 fun h => ?_)
    have h1 : 1 ≤ nsq q := not_lt.1 fun h' => hnb ⟨h', h⟩
    have h2 : nsq q = 1 := le_antisymm hq.1 h1
    rw [h2] at h hle
    nlinarith [norm_nonneg (qq q)]
  have hQ2 : ‖qq q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (qq q), hq.1]
  set s : Fin (m + 2) → ℂ := fun i => (1 + qq q)⁻¹ * conePt q (some i) with hs
  have hN : 0 < ‖1 + qq q‖ ^ 2 := by positivity
  have hone : ∑ i, s i ^ 2 = 1 := by
    have : ∑ i : Fin (m + 2), conePt q (some i) ^ 2 = (1 + qq q) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [conePt_zero, conePt_succ, mul_pow, ← Finset.mul_sum]
      change (1 - qq q) ^ 2 + 2 ^ 2 * qq q = _
      ring
    simp only [hs, mul_pow, ← Finset.mul_sum, this]; field_simp
  refine ⟨hone, ?_, ?_⟩
  · rw [conePt_zero, mul_comm, ← div_eq_mul_inv, Complex.div_re, ← add_div]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    rw [Complex.sq_norm, Complex.normSq_apply] at hQ2
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  · have h1 := congrArg Complex.re hone
    rw [Fin.sum_univ_succ, Complex.add_re, Complex.re_sum, Complex.one_re] at h1
    have e1 : ∀ z : ℂ, (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := fun z => by rw [sq, Complex.mul_re]; ring
    have e2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [e1, Finset.sum_sub_distrib] at h1
    have h2 : ∑ j : Fin (m + 1), ‖s j.succ‖ ^ 2 = 1 + ‖s 0‖ ^ 2 := by
      have a1 : ∑ j : Fin (m + 1), ‖s j.succ‖ ^ 2 = 4 * nsq q / ‖1 + qq q‖ ^ 2 := by
        simp only [hs, conePt_succ, norm_mul, norm_inv, mul_pow, inv_pow, ← Finset.mul_sum, nsq]; norm_num; ring
      have a2 : 1 + ‖s 0‖ ^ 2 = 2 * (1 + ‖qq q‖ ^ 2) / ‖1 + qq q‖ ^ 2 := by
        have := parallelogram_law_with_norm ℝ (1 : ℂ) (qq q)
        simp only [hs, conePt_zero, norm_mul, norm_inv]; field_simp; rw [norm_one] at this; nlinarith
      rw [a1, a2, ← heq]; ring
    simp only [e2, Finset.sum_add_distrib] at h2
    change ∑ j : Fin (m + 1), (s j.succ).im ^ 2 = (s 0).re ^ 2
    linarith

/-- **A curve in the closed ball that follows the Laplacian at a boundary zero.** -/
theorem static_curve {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N)
    (hne : ∀ q, Ball q → eval (conePt q) F ≠ 0) {q : Fin (m + 1) → ℂ} (hq : CBall q) (h0 : eval (conePt q) F = 0)
    (hd : jet1 (pull F) q ≠ 0) : ∃ (c : ℝ → Fin (m + 1) → ℂ) (w : Fin (m + 1) → ℂ), c 0 = q ∧ HasDerivAt c w 0 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), CBall (c t)) ∧ jet1 (pull F) q w = eval (conePt q) (lap F) := by
  by_cases hX : 1 + qq q = 0
  · -- the points at infinity of the sphere: the Laplacian vanishes
    refine ⟨fun _ => q, 0, rfl, hasDerivAt_const _ _, Eventually.of_forall fun _ => hq, ?_⟩
    set Y := conePt q
    have hY0 : Y none = 0 := hX
    have hsp : emb (sp Y) = Y := by funext o; rcases o with _ | j <;> simp [sp, hY0]
    rw [map_zero, eval_lap, hsp, hY0, hom_jet2_self hF, hom_jet1_self hF, h0]; ring
  · obtain ⟨hs1, hs2, hs3⟩ := boundary_sphere hq (fun h => hne q h h0) hX
    obtain ⟨σ, f, y, hf, hy0, hy, hsy⟩ := exists_boundary_frame hs1 hs2 hs3
    set v : Fin (m + 1) → ℂ := Complex.I • cvec y with hv
    have hlv : lor v v = 0 := by
      have h : ((∑ j : Fin m, y j.succ ^ 2 : ℝ) : ℂ) = ((y 0 ^ 2 : ℝ) : ℂ) := by rw [hy]
      push_cast at h
      rw [lor, Fin.sum_univ_succ]
      simp only [hv, Pi.smul_apply, cvec_apply, smul_eq_mul, eta_zero, eta_succ, one_mul]
      have e : ∑ j : Fin m, Complex.I * (y j.succ : ℂ) * (Complex.I * (y j.succ : ℂ)) = -∑ j : Fin m, (y j.succ : ℂ) ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by linear_combination (y j.succ : ℂ) ^ 2 * Complex.I_sq
      rw [e, h]; linear_combination -(y 0 : ℂ) ^ 2 * Complex.I_sq
    have hhat : ∀ i, σ i + hat f v i = (1 + qq q)⁻¹ * conePt q (some i) := by
      intro i
      have := congrFun hsy i
      rw [this]; simp [hat, hv, Finset.sum_apply]
    have hYq : chart σ f v = (1 + qq q)⁻¹ • conePt q := by
      funext o; rcases o with _ | i
      · simp [chart, hlv]; field_simp
      · rw [Pi.smul_apply, smul_eq_mul, ← hhat]; simp [chart, hlv]
    -- the polynomial `G = F ∘ chart`
    let kp : MvPolynomial (Fin (m + 1)) ℂ := C (1 / 4) * ∑ a, C (eta a) * (X a * X a)
    let G : MvPolynomial (Fin (m + 1)) ℂ := aeval (fun o : Idx m =>
      o.elim (1 + kp) fun j => (1 - kp) * C (σ j) + ∑ a, X a * C (f a j)) F
    have hG : ∀ v, eval v G = eval (chart σ f v) F := by
      intro v
      have hk : eval v kp = lor v v / 4 := by
        simp only [kp, map_mul, eval_C, map_sum, eval_X, lor]; ring
      have : (eval v).comp (aeval (fun o : Idx m => o.elim (1 + kp) fun j => (1 - kp) * C (σ j) + ∑ a, X a * C (f a j)) :
          MvPolynomial (Idx m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ).toRingHom = eval (chart σ f v) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro o; rcases o with _ | j
          · simp [chart, hk]
          · simp [chart, hk, hat, Finset.sum_apply]
      exact congrArg (fun g : MvPolynomial (Idx m) ℂ →+* ℂ => g F) this
    have hGne : ∀ v, Tube v → eval v G ≠ 0 := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := chart_ball hf hv
      rw [hG, h3, hom_eval_smul hF]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero h1 two_ne_zero)) (hne _ h2)
    have hG0 : eval v G = 0 := by rw [hG, hYq, hom_eval_smul hF, h0, mul_zero]
    -- the derivative of `G` is not zero
    have hF0 : eval (chart σ f v) F = 0 := by rw [← hG]; exact hG0
    have hGd : jet1 G v ≠ 0 := by
      intro hzero
      apply hd
      refine LinearMap.ext fun h => ?_
      rw [jet1_pull, LinearMap.zero_apply]
      set Z := dcone q h
      -- `Z` is tangent to the cone
      have hZ : Z none = (σ + hat f v) ⬝ᵥ sp Z := by
        have e : (1 + qq q) * ((σ + hat f v) ⬝ᵥ sp Z) = (1 + qq q) * Z none := by
          rw [dotProduct, Finset.mul_sum]
          have : ∀ i, (1 + qq q) * ((σ + hat f v) i * sp Z i) = conePt q (some i) * sp Z i := by
            intro i; rw [Pi.add_apply, hhat]; field_simp
          rw [Finset.sum_congr rfl fun i _ => this i, Fin.sum_univ_succ]
          have e2 : ∑ i : Fin (m + 1), conePt q (some i.succ) * sp Z i.succ = 4 * (q ⬝ᵥ h) := by
            rw [dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp [sp, Z, dcone]; ring
          rw [e2]; simp [sp, Z, dcone]; ring
        exact (mul_left_cancel₀ hX e).symm
      -- coordinates of `Z` modulo `Y`
      have hexp := hf.expand (sp Z)
      set α := σ ⬝ᵥ sp Z
      set g : Fin (m + 1) → ℂ := fun a => eta a * (f a ⬝ᵥ sp Z) with hg
      have hexp' : sp Z = α • σ + hat f g := hexp
      have hZ0 : Z none = α + lor v g := by
        rw [hZ, add_dotProduct]; congr 1
        rw [hexp', dotProduct_add, dotProduct_smul, dotProduct_comm (hat f v) σ, sig_dot_hat hf, smul_zero, zero_add, hat_dot hf]
      set μ := α + lor v g / 2 with hμ
      have hlg : lor v (g + (-μ) • v) = lor v g := by
        have : lor v (g + (-μ) • v) = lor v g + (-μ) * lor v v := by
          simp only [lor, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [this, hlv, mul_zero, add_zero]
      have hZdec : Z = ((lor v (g + (-μ) • v) / 2) • t0 + emb (-(lor v (g + (-μ) • v) / 2) • σ + hat f (g + (-μ) • v)))
          + μ • chart σ f v := by
        rw [hlg]
        funext o; rcases o with _ | i
        · simp only [chart, hlv, hZ0, Pi.add_apply, Pi.smul_apply, t0_none, emb_none, smul_eq_mul, hμ]; ring
        · have := congrFun hexp' i
          change sp Z i = _
          rw [this]
          simp only [chart, hlv, hat_add, hat_smul, Pi.add_apply, Pi.smul_apply, t0_some, emb_some, smul_eq_mul, hμ]; ring
      have hj := (jets_of_curve (F := F) (G := G) (x := v) (h := g + (-μ) • v) fun t => by rw [hG, chart_curve hf]).1
      rw [hzero, LinearMap.zero_apply] at hj
      have hZ1 : jet1 F (chart σ f v) Z = 0 := by
        rw [hZdec, map_add, ← hj, map_smul, hom_jet1_self hF, hF0]; simp
      rw [hYq, hom_jet1_smul hF] at hZ1
      exact (mul_eq_zero.1 hZ1).resolve_left (pow_ne_zero _ (inv_ne_zero hX))
    obtain ⟨hA, hdy, hsign⟩ := flat_sign hGne hy0 hy hG0 hGd
    rw [← hv] at hA hdy hsign
    have hdv : jet1 G v v = 0 := by
      have : jet1 G v (Complex.I • cvec y) = 0 := by rw [map_smul, hdy, smul_zero]
      rwa [← hv] at this
    have hbox := box_eq_lap hf hF hG hlv hG0 hdv
    set ω := box G v / jet1 G v e0 with hω
    -- the curve
    let Yc : ℝ → Idx m → ℂ := fun t => chart σ f (v + (t : ℂ) • (ω • e0))
    let c : ℝ → Fin (m + 1) → ℂ := fun t i => Yc t (some i.succ) / (Yc t none + Yc t (some 0))
    have hYc0 : Yc 0 = (1 + qq q)⁻¹ • conePt q := by simp only [Yc]; rw [← hYq]; simp
    have hden : Yc 0 none + Yc 0 (some 0) = 2 * (1 + qq q)⁻¹ := by rw [hYc0]; simp; ring
    have hden0 : Yc 0 none + Yc 0 (some 0) ≠ 0 := by rw [hden]; exact mul_ne_zero two_ne_zero (inv_ne_zero hX)
    have hYd : ∀ o, DifferentiableAt ℝ (fun t => Yc t o) 0 := by
      intro o
      have e : (fun t : ℝ => Yc t o) = fun t : ℝ => (chart σ f v + (t : ℂ) • (((lor v (ω • e0) / 2) • t0
          + emb (-(lor v (ω • e0) / 2) • σ + hat f (ω • e0)))
          + (t : ℂ) • ((lor (ω • (e0 : Fin (m + 1) → ℂ)) (ω • e0) / 4) • (t0 - emb σ))) : Idx m → ℂ) o := by
        funext t; exact congrFun (chart_curve hf v (ω • e0) t) o
      rw [e]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)) 0 := Complex.ofRealCLM.differentiableAt
      fun_prop
    have hc0 : c 0 = q := by
      funext i
      simp only [c]
      rw [hden, hYc0]
      simp only [Pi.smul_apply, conePt_succ, smul_eq_mul]
      have := inv_ne_zero hX
      field_simp
    have hcd : HasDerivAt c (fun i => deriv (fun t => c t i) 0) 0 := by
      refine hasDerivAt_pi.2 fun i => DifferentiableAt.hasDerivAt ?_
      exact (hYd _).fun_div ((hYd _).fun_add (hYd _)) hden0
    refine ⟨c, _, hc0, hcd, ?_, ?_⟩
    · -- the curve is in the closed ball
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Yc t none + Yc t (some 0) ≠ 0 :=
        (((hYd none).continuousAt.add (hYd (some 0)).continuousAt).eventually_ne hden0).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
      have htpos : 0 < t := htpos
      let u : ℝ → Fin (m + 1) → ℂ := fun δ => v + (t : ℂ) • (ω • e0) + (δ : ℂ) • (Complex.I • e0)
      let q' : ℝ → Fin (m + 1) → ℂ := fun δ i => chart σ f (u δ) (some i.succ) / (chart σ f (u δ) none + chart σ f (u δ) (some 0))
      have hq0 : q' 0 = c t := by simp [q', u, c, Yc]
      have hchart : Continuous (chart σ f) := by
        unfold chart lor hat
        refine continuous_pi fun o => ?_
        rcases o with _ | j <;>
        · simp only [Pi.add_apply, Pi.smul_apply, t0_none, t0_some, emb_none, emb_some, Finset.sum_apply, smul_eq_mul]
          fun_prop
      have hucont : Continuous u := by simp only [u]; fun_prop
      have hcy : ∀ o, Continuous fun δ => chart σ f (u δ) o := fun o => (continuous_apply o).comp (hchart.comp hucont)
      have hqc : ContinuousAt q' 0 := by
        refine continuousAt_pi.2 fun i => ?_
        refine (hcy _).continuousAt.div ((hcy _).add (hcy _)).continuousAt ?_
        have : u 0 = v + (t : ℂ) • (ω • e0) := by simp [u]
        rw [this]; exact ht
      have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), CBall (q' δ) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ : 0 < δ := hδ
        have hT : Tube (u δ) := by
          have h1 := tube_near hy0 hy (tube_smul (tube_I_e0 (m := m)) (show 0 < t * ω.im + δ by positivity))
          have e : ∀ i, (u δ i).im = ((Complex.I • cvec y + ((t * ω.im + δ : ℝ) : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) i).im := by
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [u, hv]; ring
            · simp [u, hv]
          exact ⟨by rw [e]; exact h1.1, by simp only [e]; exact h1.2⟩
        exact (chart_ball hf hT).2.1.cball
      have hcl : IsClosed {q : Fin (m + 1) → ℂ | CBall q} := isCompact_cball.isClosed
      have := hcl.mem_of_tendsto (hqc.tendsto.mono_left nhdsWithin_le_nhds) hmem
      rw [hq0] at this; exact this
    · -- the derivative along the curve
      have h1 : HasDerivAt (fun t : ℝ => eval (v + (t : ℂ) • (ω • e0)) G) (jet1 G v (ω • e0)) 0 := by
        have hl : HasDerivAt (fun t : ℝ => v + (t : ℂ) • (ω • (e0 : Fin (m + 1) → ℂ))) (ω • e0) 0 := by
          have := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const (ω • (e0 : Fin (m + 1) → ℂ))
          simpa using this.const_add v
        have := hasDerivAt_eval G hl
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => ((Yc t none + Yc t (some 0)) / 2) ^ N * eval (c t) (pull F))
          (((Yc 0 none + Yc 0 (some 0)) / 2) ^ N * jet1 (pull F) q (fun i => deriv (fun t => c t i) 0)) 0 := by
        have h3 : DifferentiableAt ℝ (fun t : ℝ => ((Yc t none + Yc t (some 0)) / 2) ^ N) 0 :=
          (((hYd none).fun_add (hYd (some 0))).div_const 2).fun_pow N
        have h4 := hasDerivAt_eval (pull F) hcd
        have h5 := h3.hasDerivAt.fun_mul h4
        rw [hc0, eval_pull, h0, mul_zero, zero_add] at h5
        exact h5
      have h6 : (fun t : ℝ => eval (v + (t : ℂ) • (ω • e0)) G) =ᶠ[𝓝 0]
          fun t : ℝ => ((Yc t none + Yc t (some 0)) / 2) ^ N * eval (c t) (pull F) := by
        filter_upwards [((hYd none).continuousAt.add (hYd (some 0)).continuousAt).eventually_ne hden0] with t ht
        rw [hG, eval_pull, ← hom_eval_smul hF]
        exact congrArg (fun z => eval z F) (chart_eq_cone hf ht)
      have h7 := (h1.congr_of_eventuallyEq h6.symm).unique h2
      rw [hden] at h7
      have h8 : jet1 G v (ω • e0) = box G v := by rw [map_smul, smul_eq_mul, hω]; field_simp
      rw [h8, hbox, hYq, hom_eval_smul (lap_hom hF)] at h7
      have h9 : (2 * (1 + qq q)⁻¹ / 2) ^ N = ((1 + qq q)⁻¹) ^ N := by congr 1; ring
      rw [h9] at h7
      exact (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hX)) h7).symm


end RH.RotorLeeYang
