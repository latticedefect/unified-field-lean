import Vendor.Whole.Dec24.GravityLaw.KerrWave.Separation

/-!
# First-order operators on `(t, r, φ)` and the triples that close into `sl(2, ℝ)`

A real vector field `V` on `ℝ³` acts on complex functions by `act V`; `opH V = i · act V`. `lieBr` is the Lie bracket of vector
fields and `act_comm` says that it is the commutator of the operators on functions that are `C²` at the point.

`fam M a α β u₀ u₂ v₀ v₂ ε` is the vector field `e^{−ε(αt + βφ)} ((u₀ r + v₀)/√Δ ∂_t + ε √Δ ∂_r + (u₂ r + v₂)/√Δ ∂_φ)` and `famZero` is
`u₀ ∂_t + u₂ ∂_φ`. If `αu₀ + βu₂ = 1` and `αv₀ + βv₂ = −M` the three fields `ε = 1, 0, −1` close into `sl(2, ℝ)`
(`lieBr_famZero_fam`, `lieBr_fam_fam`) and their Casimir has no first-order term but `Δ'∂_r` (`cas_fam`).

On the proof path: the two triples of Castro, Maloney and Strominger are the two instances used for the Kerr metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrWave

open Matrix RH.GravityLaw.Calculus RH.GravityLaw.Horizon Filter
open scoped Topology

/-! ## Vector fields as operators -/

/-- The derivative of `Φ` along the vector field `V`. -/
def act (V : Coord 3 → Coord 3) (Φ : Coord 3 → ℂ) (p : Coord 3) : ℂ := ∑ i, (V p i : ℂ) * coordPartial i Φ p

/-- The operator `i V`. -/
def opH (V : Coord 3 → Coord 3) (Φ : Coord 3 → ℂ) (p : Coord 3) : ℂ := Complex.I * act V Φ p

/-- The Lie bracket `[V, W]^k = V^i ∂_i W^k − W^i ∂_i V^k`. -/
def lieBr (V W : Coord 3 → Coord 3) (p : Coord 3) : Coord 3 := fun k =>
  ∑ i, (V p i * coordPartial i (fun q => W q k) p - W p i * coordPartial i (fun q => V q k) p)

/-- The Casimir `−H₀² + ½(H₁H₋₁ + H₋₁H₁)` of the operators `H = i V` of three vector fields. -/
def cas (V1 V0 Vm : Coord 3 → Coord 3) (Φ : Coord 3 → ℂ) (p : Coord 3) : ℂ :=
  -opH V0 (opH V0 Φ) p + 1 / 2 * (opH V1 (opH Vm Φ) p + opH Vm (opH V1 Φ) p)

variable {V W : Coord 3 → Coord 3} {Φ : Coord 3 → ℂ} {p : Coord 3}

/-- The components of `V` are differentiable at `p`. -/
def DiffAt (V : Coord 3 → Coord 3) (p : Coord 3) : Prop := ∀ k, DifferentiableAt ℝ (fun q => V q k) p

theorem differentiableAt_act (hW : DiffAt W p) (hΦ : ContDiffAt ℝ 2 Φ p) : DifferentiableAt ℝ (act W Φ) p := by
  have h : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun q => (W q i : ℂ) * coordPartial i Φ q) p := fun i _ =>
    (Complex.ofRealCLM.differentiableAt.comp p (hW i)).fun_mul (differentiableAt_coordPartial hΦ i)
  exact DifferentiableAt.fun_sum h

/-- The composition of two such operators. -/
theorem act_act (hW : DiffAt W p) (hΦ : ContDiffAt ℝ 2 Φ p) :
    act V (act W Φ) p = ∑ i, ∑ j, ((V p i * W p j : ℝ) : ℂ) * coordPartial i (coordPartial j Φ) p +
      ∑ j, ((∑ i, V p i * coordPartial i (fun q => W q j) p : ℝ) : ℂ) * coordPartial j Φ p := by
  have h1 : ∀ i, coordPartial i (act W Φ) p =
      ∑ j, ((W p j : ℂ) * coordPartial i (coordPartial j Φ) p +
        ((coordPartial i (fun q => W q j) p : ℝ) : ℂ) * coordPartial j Φ p) := by
    intro i
    have h : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (fun q => W q j • coordPartial j Φ q) p := fun j _ =>
      (hW j).fun_smul (differentiableAt_coordPartial hΦ j)
    have e : act W Φ = fun q => ∑ j, W q j • coordPartial j Φ q := by funext q; simp [act]
    rw [e, coordPartial_sum _ h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordPartial_smul (hW j) (differentiableAt_coordPartial hΦ j), Complex.real_smul, Complex.real_smul]
  rw [act]
  simp only [h1, Fin.sum_univ_three]
  push_cast
  ring

/-- **The commutator of the operators is the operator of the Lie bracket.** -/
theorem act_comm (hV : DiffAt V p) (hW : DiffAt W p) (hΦ : ContDiffAt ℝ 2 Φ p) :
    act V (act W Φ) p - act W (act V Φ) p = act (lieBr V W) Φ p := by
  rw [act_act hW hΦ, act_act hV hΦ, act]
  simp only [lieBr, Fin.sum_univ_three]
  rw [coordPartial_comm hΦ 1 0, coordPartial_comm hΦ 2 0, coordPartial_comm hΦ 2 1]
  push_cast
  ring

theorem opH_opH (hW : DiffAt W p) (hΦ : ContDiffAt ℝ 2 Φ p) : opH V (opH W Φ) p = -act V (act W Φ) p := by
  have h : ∀ i, coordPartial i (opH W Φ) p = Complex.I * coordPartial i (act W Φ) p := fun i =>
    coordPartial_const_mulC Complex.I (differentiableAt_act hW hΦ) i
  show Complex.I * ∑ i, (V p i : ℂ) * coordPartial i (opH W Φ) p = -∑ i, (V p i : ℂ) * coordPartial i (act W Φ) p
  simp only [h, Fin.sum_univ_three]
  linear_combination ((V p 0 : ℂ) * coordPartial 0 (act W Φ) p + (V p 1 : ℂ) * coordPartial 1 (act W Φ) p +
    (V p 2 : ℂ) * coordPartial 2 (act W Φ) p) * Complex.I_sq

/-- If `[V, W] = c Z` at `p` then `[iV, iW] = i c (iZ)` on functions that are `C²` at `p`. -/
theorem opH_comm {Z : Coord 3 → Coord 3} {c : ℝ} (hV : DiffAt V p) (hW : DiffAt W p) (hΦ : ContDiffAt ℝ 2 Φ p)
    (h : lieBr V W p = c • Z p) : opH V (opH W Φ) p - opH W (opH V Φ) p = Complex.I * c * opH Z Φ p := by
  have h1 := act_comm hV hW hΦ
  have h2 : act (lieBr V W) Φ p = c * act Z Φ p := by
    simp only [act, h, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
  rw [opH_opH hW hΦ, opH_opH hV hΦ, opH]
  linear_combination -h1 - h2 - (c : ℂ) * act Z Φ p * Complex.I_sq

/-- The Casimir in terms of the components. -/
theorem cas_eq {V1 V0 Vm : Coord 3 → Coord 3} (h1 : DiffAt V1 p) (h0 : DiffAt V0 p) (hm : DiffAt Vm p) (hΦ : ContDiffAt ℝ 2 Φ p) :
    cas V1 V0 Vm Φ p =
      ∑ i, ∑ j, ((V0 p i * V0 p j - (V1 p i * Vm p j + Vm p i * V1 p j) / 2 : ℝ) : ℂ) * coordPartial i (coordPartial j Φ) p +
      ∑ j, ((∑ i, (V0 p i * coordPartial i (fun q => V0 q j) p - (V1 p i * coordPartial i (fun q => Vm q j) p +
        Vm p i * coordPartial i (fun q => V1 q j) p) / 2) : ℝ) : ℂ) * coordPartial j Φ p := by
  rw [cas, opH_opH h0 hΦ, opH_opH hm hΦ, opH_opH h1 hΦ, act_act h0 hΦ, act_act hm hΦ, act_act h1 hΦ]
  simp only [Fin.sum_univ_three]
  push_cast
  ring

/-! ## The triples -/

/-- `u₀ ∂_t + u₂ ∂_φ`. -/
def famZero (u0 u2 : ℝ) : Coord 3 → Coord 3 := fun _ => ![u0, 0, u2]

/-- `e^{−ε(αt + βφ)} ((u₀ r + v₀)/√Δ ∂_t + ε √Δ ∂_r + (u₂ r + v₂)/√Δ ∂_φ)`. -/
def fam (M a α β u0 u2 v0 v2 ε : ℝ) : Coord 3 → Coord 3 := fun p =>
  Real.exp (-ε * (α * p 0 + β * p 2)) •
    ![(u0 * p 1 + v0) / √(Del M a (p 1)), ε * √(Del M a (p 1)), (u2 * p 1 + v2) / √(Del M a (p 1))]

variable {M a α β u0 u2 v0 v2 ε : ℝ}

theorem hasDerivAt_sqrt_Del {r : ℝ} (h : 0 < Del M a r) :
    HasDerivAt (fun x => √(Del M a x)) ((r - M) / √(Del M a r)) r := by
  refine ((hasDerivAt_Del M a r).sqrt h.ne').congr_deriv ?_
  have := Real.sqrt_pos.2 h
  field_simp

theorem hasDerivAt_lin_div (u v : ℝ) {r : ℝ} (h : 0 < Del M a r) :
    HasDerivAt (fun x => (u * x + v) / √(Del M a x))
      (u / √(Del M a r) - (u * r + v) * (r - M) / √(Del M a r) ^ 3) r := by
  have hs := Real.sqrt_pos.2 h
  have h1 : HasDerivAt (fun x : ℝ => u * x + v) u r := by simpa using ((hasDerivAt_id r).const_mul u).add_const v
  refine (h1.div (hasDerivAt_sqrt_Del h) hs.ne').congr_deriv ?_
  field_simp

/-- A function `e^{αt + βφ} f(r)`: its partials. -/
theorem expProd {f : ℝ → ℝ} {f' : ℝ} (α β : ℝ) (hf : HasDerivAt f f' (p 1)) :
    DifferentiableAt ℝ (fun q : Coord 3 => Real.exp (α * q 0 + β * q 2) * f (q 1)) p ∧
      coordPartial 0 (fun q : Coord 3 => Real.exp (α * q 0 + β * q 2) * f (q 1)) p =
        Real.exp (α * p 0 + β * p 2) * (α * f (p 1)) ∧
      coordPartial 1 (fun q : Coord 3 => Real.exp (α * q 0 + β * q 2) * f (q 1)) p = Real.exp (α * p 0 + β * p 2) * f' ∧
      coordPartial 2 (fun q : Coord 3 => Real.exp (α * q 0 + β * q 2) * f (q 1)) p =
        Real.exp (α * p 0 + β * p 2) * (β * f (p 1)) := by
  have hl : DifferentiableAt ℝ (fun q : Coord 3 => α * q 0 + β * q 2) p := by fun_prop
  have he : DifferentiableAt ℝ (fun q : Coord 3 => Real.exp (α * q 0 + β * q 2)) p := by fun_prop
  have hg : DifferentiableAt ℝ (fun q : Coord 3 => f (q 1)) p :=
    DifferentiableAt.comp (f := fun q : Coord 3 => q 1) (g := f) p hf.differentiableAt (by fun_prop)
  have key : ∀ i, coordPartial i (fun q : Coord 3 => Real.exp (α * q 0 + β * q 2) * f (q 1)) p =
      Real.exp (α * p 0 + β * p 2) * (α * (if i = 0 then 1 else 0) + β * (if i = 2 then 1 else 0)) * f (p 1) +
        Real.exp (α * p 0 + β * p 2) * (if i = 1 then f' else 0) := by
    intro i
    rw [coordPartial_mul he hg, coordPartial_exp hl, coordPartial_add (by fun_prop) (by fun_prop), coordPartial_const_mul,
      coordPartial_const_mul, coordPartial_coord, coordPartial_coord, coordPartial_coord_fun, hf.deriv]
  refine ⟨he.fun_mul hg, ?_, ?_, ?_⟩ <;> rw [key] <;> simp <;> ring

theorem fam_apply (k : Fin 3) (q : Coord 3) : fam M a α β u0 u2 v0 v2 ε q k = Real.exp ((-ε * α) * q 0 + (-ε * β) * q 2) *
    (![fun r => (u0 * r + v0) / √(Del M a r), fun r => ε * √(Del M a r), fun r => (u2 * r + v2) / √(Del M a r)] : Fin 3 → ℝ → ℝ) k
      (q 1) := by
  have e : -ε * (α * q 0 + β * q 2) = (-ε * α) * q 0 + (-ε * β) * q 2 := by ring
  simp only [fam, Pi.smul_apply, smul_eq_mul, e]
  fin_cases k <;> rfl

/-- The derivatives in `r` of the components without the exponential. -/
def famD (M a u0 u2 v0 v2 ε r : ℝ) : Fin 3 → ℝ :=
  ![u0 / √(Del M a r) - (u0 * r + v0) * (r - M) / √(Del M a r) ^ 3, ε * ((r - M) / √(Del M a r)),
    u2 / √(Del M a r) - (u2 * r + v2) * (r - M) / √(Del M a r) ^ 3]

theorem fam_partials (h : 0 < Del M a (p 1)) (k : Fin 3) :
    DifferentiableAt ℝ (fun q => fam M a α β u0 u2 v0 v2 ε q k) p ∧
      coordPartial 0 (fun q => fam M a α β u0 u2 v0 v2 ε q k) p = -ε * α * fam M a α β u0 u2 v0 v2 ε p k ∧
      coordPartial 1 (fun q => fam M a α β u0 u2 v0 v2 ε q k) p =
        Real.exp (-ε * (α * p 0 + β * p 2)) * famD M a u0 u2 v0 v2 ε (p 1) k ∧
      coordPartial 2 (fun q => fam M a α β u0 u2 v0 v2 ε q k) p = -ε * β * fam M a α β u0 u2 v0 v2 ε p k := by
  have hd : HasDerivAt ((![fun r => (u0 * r + v0) / √(Del M a r), fun r => ε * √(Del M a r),
      fun r => (u2 * r + v2) / √(Del M a r)] : Fin 3 → ℝ → ℝ) k) (famD M a u0 u2 v0 v2 ε (p 1) k) (p 1) := by
    fin_cases k
    · exact hasDerivAt_lin_div u0 v0 h
    · exact (hasDerivAt_sqrt_Del h).const_mul ε
    · exact hasDerivAt_lin_div u2 v2 h
  have e : -ε * (α * p 0 + β * p 2) = (-ε * α) * p 0 + (-ε * β) * p 2 := by ring
  obtain ⟨h1, h2, h3, h4⟩ := expProd (p := p) (-ε * α) (-ε * β) hd
  simp only [fam_apply, e]
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [h2]; ring
  · rw [h4]; ring

theorem diffAt_fam (h : 0 < Del M a (p 1)) : DiffAt (fam M a α β u0 u2 v0 v2 ε) p := fun k => (fam_partials h k).1

theorem diffAt_famZero : DiffAt (famZero u0 u2) p := fun _ => differentiableAt_const _

theorem partial_famZero (i k : Fin 3) : coordPartial i (fun q => famZero u0 u2 q k) p = 0 := coordPartial_const _ _ _

/-- **`[V₀, V_ε] = −ε V_ε`.** -/
theorem lieBr_famZero_fam (h : 0 < Del M a (p 1)) (h1 : α * u0 + β * u2 = 1) :
    lieBr (famZero u0 u2) (fam M a α β u0 u2 v0 v2 ε) p = (-ε) • fam M a α β u0 u2 v0 v2 ε p := by
  funext k
  obtain ⟨-, d0, d1, d2⟩ := fam_partials (α := α) (β := β) (u0 := u0) (u2 := u2) (v0 := v0) (v2 := v2) (ε := ε) h k
  simp only [lieBr, Fin.sum_univ_three, partial_famZero, d0, d1, d2, Pi.smul_apply, smul_eq_mul]
  simp only [famZero, cons_val_zero, cons_val_one, cons_val]
  linear_combination (-ε * fam M a α β u0 u2 v0 v2 ε p k) * h1

/-- The exponentials of `V₁` and `V₋₁` are inverse to each other. -/
theorem exp_pair (x : ℝ) : Real.exp (-(-1) * x) = (Real.exp (-1 * x))⁻¹ := by
  rw [← Real.exp_neg]; congr 1; ring

/-- **`[V₋₁, V₁] = −2 V₀`.** -/
theorem lieBr_fam_fam (h : 0 < Del M a (p 1)) (h1 : α * u0 + β * u2 = 1) (h2 : α * v0 + β * v2 = -M) :
    lieBr (fam M a α β u0 u2 v0 v2 (-1)) (fam M a α β u0 u2 v0 v2 1) p = (-2 : ℝ) • famZero u0 u2 p := by
  have hs := Real.sqrt_pos.2 h
  have hss : √(Del M a (p 1)) ^ 2 = Del M a (p 1) := Real.sq_sqrt h.le
  have hE := (Real.exp_pos (-1 * (α * p 0 + β * p 2))).ne'
  funext k
  obtain ⟨-, d0, d1, d2⟩ := fam_partials (α := α) (β := β) (u0 := u0) (u2 := u2) (v0 := v0) (v2 := v2) (ε := 1) h k
  obtain ⟨-, e0, e1, e2⟩ := fam_partials (α := α) (β := β) (u0 := u0) (u2 := u2) (v0 := v0) (v2 := v2) (ε := -1) h k
  simp only [lieBr, Fin.sum_univ_three, d0, d1, d2, e0, e1, e2, Pi.smul_apply, smul_eq_mul]
  simp only [fam, famZero, famD, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val, exp_pair]
  generalize Real.exp (-1 * (α * p 0 + β * p 2)) = E at *
  generalize √(Del M a (p 1)) = s at *
  generalize p 1 = r at *
  fin_cases k <;> simp <;> field_simp
  · linear_combination (-2 * r * (u0 * r + v0)) * h1 - 2 * (u0 * r + v0) * h2
  · ring
  · linear_combination (-2 * r * (u2 * r + v2)) * h1 - 2 * (u2 * r + v2) * h2

/-- **The Casimir of a triple**: `Δ ∂_r² + Δ' ∂_r` and second derivatives in `t` and `φ`. -/
theorem cas_fam (h : 0 < Del M a (p 1)) (h1 : α * u0 + β * u2 = 1) (h2 : α * v0 + β * v2 = -M) (hΦ : ContDiffAt ℝ 2 Φ p) :
    cas (fam M a α β u0 u2 v0 v2 1) (famZero u0 u2) (fam M a α β u0 u2 v0 v2 (-1)) Φ p =
      (Del M a (p 1) : ℂ) * coordPartial 1 (coordPartial 1 Φ) p + ((2 * p 1 - 2 * M : ℝ) : ℂ) * coordPartial 1 Φ p +
      ((u0 ^ 2 - (u0 * p 1 + v0) ^ 2 / Del M a (p 1) : ℝ) : ℂ) * coordPartial 0 (coordPartial 0 Φ) p +
      ((2 * (u0 * u2 - (u0 * p 1 + v0) * (u2 * p 1 + v2) / Del M a (p 1)) : ℝ) : ℂ) * coordPartial 0 (coordPartial 2 Φ) p +
      ((u2 ^ 2 - (u2 * p 1 + v2) ^ 2 / Del M a (p 1) : ℝ) : ℂ) * coordPartial 2 (coordPartial 2 Φ) p := by
  have hs := Real.sqrt_pos.2 h
  have hss : √(Del M a (p 1)) ^ 2 = Del M a (p 1) := Real.sq_sqrt h.le
  have hE := (Real.exp_pos (-1 * (α * p 0 + β * p 2))).ne'
  have hc : ∀ i j, famZero u0 u2 p i * famZero u0 u2 p j -
      (fam M a α β u0 u2 v0 v2 1 p i * fam M a α β u0 u2 v0 v2 (-1) p j +
        fam M a α β u0 u2 v0 v2 (-1) p i * fam M a α β u0 u2 v0 v2 1 p j) / 2 =
      (!![u0 ^ 2 - (u0 * p 1 + v0) ^ 2 / Del M a (p 1), 0, u0 * u2 - (u0 * p 1 + v0) * (u2 * p 1 + v2) / Del M a (p 1);
         0, Del M a (p 1), 0;
         u0 * u2 - (u0 * p 1 + v0) * (u2 * p 1 + v2) / Del M a (p 1), 0, u2 ^ 2 - (u2 * p 1 + v2) ^ 2 / Del M a (p 1)] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    simp only [fam, famZero, Pi.smul_apply, smul_eq_mul, exp_pair]
    generalize Real.exp (-1 * (α * p 0 + β * p 2)) = E at *
    generalize √(Del M a (p 1)) = s at *
    rw [← hss]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  have hb : ∀ j, ∑ i, (famZero u0 u2 p i * coordPartial i (fun q => famZero u0 u2 q j) p -
      (fam M a α β u0 u2 v0 v2 1 p i * coordPartial i (fun q => fam M a α β u0 u2 v0 v2 (-1) q j) p +
        fam M a α β u0 u2 v0 v2 (-1) p i * coordPartial i (fun q => fam M a α β u0 u2 v0 v2 1 q j) p) / 2) =
      (![0, 2 * p 1 - 2 * M, 0] : Fin 3 → ℝ) j := by
    intro k
    obtain ⟨-, d0, d1, d2⟩ := fam_partials (α := α) (β := β) (u0 := u0) (u2 := u2) (v0 := v0) (v2 := v2) (ε := 1) h k
    obtain ⟨-, e0, e1, e2⟩ := fam_partials (α := α) (β := β) (u0 := u0) (u2 := u2) (v0 := v0) (v2 := v2) (ε := -1) h k
    simp only [Fin.sum_univ_three, partial_famZero, d0, d1, d2, e0, e1, e2]
    simp only [fam, famD, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val, exp_pair]
    generalize Real.exp (-1 * (α * p 0 + β * p 2)) = E at *
    generalize √(Del M a (p 1)) = s at *
    generalize p 1 = r at *
    fin_cases k <;> simp <;> field_simp
    · ring
    · linear_combination (2 * r) * h1 + 2 * h2
    · ring
  rw [cas_eq (diffAt_fam h) diffAt_famZero (diffAt_fam h) hΦ]
  simp only [hc, hb]
  simp only [Fin.sum_univ_three, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, cons_val_fin_one]
  rw [coordPartial_comm hΦ 2 0]
  push_cast
  ring

end RH.GravityLaw.KerrWave
