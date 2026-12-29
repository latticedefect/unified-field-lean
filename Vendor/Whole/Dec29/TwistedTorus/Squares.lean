import Vendor.Whole.Dec29.TwistedTorus.Linear
import Vendor.Whole.Dec29.TwistedTorus.Moving

/-!
# The two sums of squares at the flat twisted field

`F1` on the links: the opened faces, the gauge function and the lengths. `F0` on the sites, with the field as a parameter: the gauge function along the orbit, and the lengths.

* `strict_F1`, `strict_F0`: their strict derivatives at the flat field are `L1` and `L0'`.
* **`L1_sq`** (by `hodge`): `∑ |L1 h|² = ∑_ν ⟨a_ν, Lap a_ν⟩ + ∑ (Re h)²`, `a = Im h`, `Lap = ∑_μ (2 − T_μ − T_μ⁻¹)`. **`L0_sq`**: `∑ |L0 ξ|² = |Lap (Im ξ)|² + ∑ (Re ξ)²`.
* `L1_inj`, `L0_bij`: under a gap `m > 0` of `Lap` on imaginary fields (`Gapped`), which is where the twist enters.

Why it is here: these are the hypotheses of `laplace` for the action on the links and for the average over the gauge group.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 Filter Topology
open scoped Quaternion

/-- An injective linear map into a finite product gives a positive quadratic function. -/
theorem qform_of_inj {E ι W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E →L[ℝ] (ι → W))
    (hL : Function.Injective L) : QForm fun h => 1 / 2 * ∑ i, ‖L h i‖ ^ 2 where
  cont := by fun_prop
  hom t h := by simp only [map_smul, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]; ring
  low := by
    obtain ⟨K, hK, hA⟩ := (L : E →ₗ[ℝ] (ι → W)).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    refine ⟨1 / 2 * ((K : ℝ) ^ 2)⁻¹, by positivity, fun h => ?_⟩
    have h1 : ‖h‖ ≤ K * ‖L h‖ := by simpa using hA.le_mul_dist h 0
    have h2 : ‖L h‖ ^ 2 ≤ ∑ i, ‖L h i‖ ^ 2 := by
      have h3 : ‖L h‖ ≤ √(∑ i, ‖L h i‖ ^ 2) := (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i =>
        le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖L h i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
      calc ‖L h‖ ^ 2 ≤ (√(∑ i, ‖L h i‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = _ := sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have h4 : ‖h‖ ^ 2 ≤ K ^ 2 * ∑ i, ‖L h i‖ ^ 2 :=
      calc ‖h‖ ^ 2 ≤ (K * ‖L h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = K ^ 2 * ‖L h‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    calc 1 / 2 * ((K : ℝ) ^ 2)⁻¹ * ‖h‖ ^ 2 ≤ 1 / 2 * ((K : ℝ) ^ 2)⁻¹ * (K ^ 2 * ∑ i, ‖L h i‖ ^ 2) := by gcongr
      _ = _ := by field_simp

/-- Quaternions on the links. -/
abbrev QL (X : Type) : Type := X → Fin 4 → ℍ[ℝ]
/-- Quaternions on the sites. -/
abbrev QS (X : Type) : Type := X → ℍ[ℝ]

theorem norm_sq_im (v : ℍ[ℝ]) : ‖v‖ ^ 2 = v.re ^ 2 + ‖v.im‖ ^ 2 := by
  rw [sq, sq ‖v.im‖, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.normSq_def']
  simp
  ring

theorem norm_sq_add_coe {v : ℍ[ℝ]} (hv : v.re = 0) (r : ℝ) : ‖v + (r : ℍ[ℝ])‖ ^ 2 = ‖v‖ ^ 2 + r ^ 2 := by
  rw [norm_sq_im, norm_sq_im v]
  simp [hv]
  ring

namespace Bg

variable {X : Type} [Fintype X] (B : Bg X)

/-- The imaginary part of the links of one direction. -/
def aL (μ : Fin 4) : QL X →ₗ[ℝ] QS X where
  toFun w x := (w x μ).im
  map_add' w w' := by funext x; exact Quaternion.im_add _ _
  map_smul' c w := by funext x; exact Quaternion.im_smul _ _

/-- **The gauge function** `∑_μ ∇_μ* Im w_μ`. -/
def gf : QL X →ₗ[ℝ] QS X := ∑ μ, (B.TL' μ ∘ₗ aL μ - aL μ)

theorem gf_apply (w : QL X) : B.gf w = ∑ μ, (B.TL' μ (aL μ w) - aL μ w) := by simp [gf]

theorem TL'_re {f : QS X} (hf : ∀ x, (f x).re = 0) (μ : Fin 4) (x : X) : (B.TL' μ f x).re = 0 := by
  have tr : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by rw [Quaternion.re_mul, Quaternion.re_mul]; ring
  show (star (qu (B.b μ ((B.τ μ).symm x))) * f ((B.τ μ).symm x) * qu (B.b μ ((B.τ μ).symm x))).re = 0
  rw [tr, ← mul_assoc, qu_mul_star, one_mul, hf]

theorem TL_re {f : QS X} (hf : ∀ x, (f x).re = 0) (μ : Fin 4) (x : X) : (B.TL μ f x).re = 0 := by
  have tr : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by rw [Quaternion.re_mul, Quaternion.re_mul]; ring
  rw [TL_apply, tr, ← mul_assoc, star_qu_mul, one_mul, hf]

/-- The gauge function is imaginary. -/
theorem gf_re (w : QL X) (x : X) : (B.gf w x).re = 0 := by
  have h : B.gf w x = ∑ μ, (B.TL' μ (aL μ w) x - aL μ w x) := by rw [gf_apply, Finset.sum_apply]; rfl
  have h2 : ∀ s : Finset (Fin 4), (∑ μ ∈ s, (B.TL' μ (aL μ w) x - aL μ w x)).re = 0 := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert μ s hμ ih =>
      rw [Finset.sum_insert hμ, Quaternion.re_add, ih, Quaternion.re_sub, B.TL'_re (fun y => by exact Quaternion.re_im _), add_zero]
      show 0 - ((w x μ).im).re = 0
      rw [Quaternion.re_im, sub_zero]
  rw [h]; exact h2 _

/-- The Laplacian `∑_μ (2 − T_μ − T_μ⁻¹)`. -/
def Lap : QS X →ₗ[ℝ] QS X := ∑ μ, ((2 : ℝ) • LinearMap.id - B.TL μ - B.TL' μ)

theorem Lap_apply (f : QS X) : B.Lap f = ∑ μ, ((2 : ℝ) • f - B.TL μ f - B.TL' μ f) := by simp [Lap]

/-- `⟨f, Lap f⟩ = ∑_μ |∇_μ f|²`. -/
theorem ip_Lap (f : QS X) : ip f (B.Lap f) = ∑ μ, ip (B.TL μ f - f) (B.TL μ f - f) := by
  rw [Lap_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 := B.ip_TL μ f f
  have h2 : ip f (B.TL' μ f) = ip (B.TL μ f) f := by rw [← B.ip_TL μ, TL_TL']
  have h3 := ip_symm (B.TL μ f) f
  simp only [map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]
  linarith

/-- **The gap of the flat twisted field**: the covariant differences of an imaginary field see all of it. -/
def Gapped (m : ℝ) : Prop := ∀ f : QS X, (∀ x, (f x).re = 0) → m * ip f f ≤ ∑ μ, ip (B.TL μ f - f) (B.TL μ f - f)

/-! ## On the links -/

/-- The squares: faces, sites, links. -/
abbrev Idx (X : Type) : Type := (X × Fin 4 × Fin 4) ⊕ (X ⊕ (X × Fin 4))

/-- The directions of all links. -/
def nL (w : QL X) : QL X := fun x μ => nrm (w x μ)

/-- **The functions whose squares are the action, the gauge function and the lengths.** -/
def F1 (w : QL X) : Idx X → ℍ[ℝ] :=
  Sum.elim (fun p => if p.2.1 < p.2.2 then B.opn (nL w) p.1 p.2.1 p.2.2 else 0) (Sum.elim (fun x => B.gf (nL w) x) fun p => ((‖w p.1 p.2‖ - 1 : ℝ) : ℍ[ℝ]))

/-- Their derivative at the flat field. -/
def L1 : QL X →L[ℝ] (Idx X → ℍ[ℝ]) := LinearMap.toContinuousLinearMap
  { toFun := fun h => Sum.elim (fun p => if p.2.1 < p.2.2 then (B.TL p.2.1 (aL p.2.2 h) p.1 - aL p.2.2 h p.1) - (B.TL p.2.2 (aL p.2.1 h) p.1 - aL p.2.1 h p.1) else 0)
      (Sum.elim (fun x => B.gf h x) fun p => (((h p.1 p.2).re : ℝ) : ℍ[ℝ]))
    map_add' := fun h h' => by
      funext k
      rcases k with p | x | p
      · simp only [Sum.elim_inl, map_add, Pi.add_apply]
        split_ifs <;> abel
      · simp only [Sum.elim_inr, Sum.elim_inl, map_add, Pi.add_apply]
      · simp only [Sum.elim_inr, Pi.add_apply, Quaternion.re_add, Quaternion.coe_add]
    map_smul' := fun c h => by
      funext k
      rcases k with p | x | p
      · simp only [Sum.elim_inl, map_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · rw [smul_sub, smul_sub, smul_sub]
        · rw [smul_zero]
      · simp only [Sum.elim_inr, Sum.elim_inl, map_smul, Pi.smul_apply, RingHom.id_apply]
      · simp only [Sum.elim_inr, Pi.smul_apply, Quaternion.re_smul, RingHom.id_apply, smul_eq_mul, Quaternion.coe_mul, Quaternion.coe_mul_eq_smul] }

/-- One link of the field. -/
def lk (x : X) (μ : Fin 4) : QL X →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap { toFun := fun w => w x μ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem lk_apply (x : X) (μ : Fin 4) (w : QL X) : lk x μ w = w x μ := rfl

/-- One site of a pair of a gauge transformation and a field. -/
def st (x : X) : QS X × QL X →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap { toFun := fun p => p.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- One link of such a pair. -/
def st' (x : X) (μ : Fin 4) : QS X × QL X →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap { toFun := fun p => p.2 x μ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem st_apply (x : X) (p : QS X × QL X) : st x p = p.1 x := rfl
theorem st'_apply (x : X) (μ : Fin 4) (p : QS X × QL X) : st' x μ p = p.2 x μ := rfl

/-- The conjugate. -/
def stL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap { toFun := fun x => star x, map_add' := fun x y => star_add x y, map_smul' := fun c x => by ext <;> simp }

theorem stL_apply (x : ℍ[ℝ]) : stL x = star x := rfl

theorem strict_link (x : X) (μ : Fin 4) : HasStrictFDerivAt (fun w : QL X => nrm (w x μ)) (imL.comp (lk x μ)) 1 :=
  HasStrictFDerivAt.comp (g := nrm) (1 : QL X) (show HasStrictFDerivAt nrm imL (lk x μ 1) from strict_nrm) (lk x μ).hasStrictFDerivAt

/-- The derivative of the directions of all links. -/
def imA : QL X →L[ℝ] QL X := ContinuousLinearMap.pi fun x => ContinuousLinearMap.pi fun μ => imL.comp (lk x μ)

theorem strict_nL : HasStrictFDerivAt (nL (X := X)) imA 1 :=
  hasStrictFDerivAt_pi'.2 fun x => hasStrictFDerivAt_pi'.2 fun μ => strict_link x μ

theorem nL_one : nL (1 : QL X) = 1 := by funext x μ; exact nrm_one

theorem gf_imA (h : QL X) : B.gf (imA h) = B.gf h := by
  have e : ∀ μ, aL μ (imA h) = aL μ h := fun μ => by funext x; exact Quaternion.im_idem (h x μ)
  simp only [gf_apply, e]

theorem strict_opn (x : X) (μ ν : Fin 4) : HasStrictFDerivAt (fun w : QL X => B.opn (nL w) x μ ν)
    (((ContinuousLinearMap.proj (Sum.inl (x, μ, ν))).comp B.L1 : QL X →L[ℝ] ℍ[ℝ]) + if μ < ν then 0 else
      (LinearMap.toContinuousLinearMap ((LinearMap.proj x).comp ((B.TL μ ∘ₗ aL ν - aL ν) - (B.TL ν ∘ₗ aL μ - aL μ)) : QL X →ₗ[ℝ] ℍ[ℝ]))) 1 := by
  have hs : ∀ (x : X) (μ ν : Fin 4), HasStrictFDerivAt (fun w : QL X => qu (B.b μ x) * nrm (w (B.τ μ x) ν) * star (qu (B.b μ x))) _ 1 := fun x μ ν =>
    ((strict_link (B.τ μ x) ν).const_mul (qu (B.b μ x))).mul_const' (star (qu (B.b μ x)))
  have h := ((strict_link x μ).mul' (hs x μ ν)).sub ((strict_link x ν).mul' (hs x ν μ))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun k => ?_
  have e1 : ((1 : QL X) x μ) = 1 := rfl
  have e2 : ∀ y κ, ((1 : QL X) y κ) = 1 := fun _ _ => rfl
  have key : ∀ (a b : ℍ[ℝ]), a + b = b + a := add_comm
  have goal2 : (((ContinuousLinearMap.proj (Sum.inl (x, μ, ν))).comp B.L1 : QL X →L[ℝ] ℍ[ℝ]) + if μ < ν then 0 else
      (LinearMap.toContinuousLinearMap ((LinearMap.proj x).comp ((B.TL μ ∘ₗ aL ν - aL ν) - (B.TL ν ∘ₗ aL μ - aL μ)) : QL X →ₗ[ℝ] ℍ[ℝ]))) k =
      (B.TL μ (aL ν k) x - aL ν k x) - (B.TL ν (aL μ k) x - aL μ k x) := by
    by_cases hμν : μ < ν
    · simp [L1, hμν]
    · simp [L1, hμν]
  rw [goal2]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, imL_apply, lk_apply, e2, nrm_one, one_smul,
    mul_one, MulOpposite.op_mul, TL_apply, aL, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, qu_mul_star]
  abel

/-- **The strict derivative on the links.** -/
theorem strict_F1 : HasStrictFDerivAt B.F1 B.L1 1 := by
  refine hasStrictFDerivAt_pi'.2 fun k => ?_
  rcases k with ⟨x, μ, ν⟩ | x | ⟨x, μ⟩
  · by_cases h : μ < ν
    · have h1 := B.strict_opn x μ ν
      simp only [h, if_true, add_zero] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [F1, h])
    · refine ((hasStrictFDerivAt_const (0 : ℍ[ℝ]) (1 : QL X)).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [F1, h])).congr_fderiv ?_
      ext k <;> simp [L1, h]
  · let G : QL X →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap ((LinearMap.proj x).comp B.gf)
    have h1 := HasStrictFDerivAt.comp (g := G) (1 : QL X) G.hasStrictFDerivAt strict_nL
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun k => ?_
    show B.gf (imA k) x = B.gf k x
    rw [gf_imA]
  · have h1 : HasStrictFDerivAt (fun w : QL X => ‖w x μ‖ - 1) (reL.comp (lk x μ)) 1 :=
      (HasStrictFDerivAt.comp (g := fun v : ℍ[ℝ] => ‖v‖) (1 : QL X) (show HasStrictFDerivAt (fun v : ℍ[ℝ] => ‖v‖) reL (lk x μ 1) from strict_norm) (lk x μ).hasStrictFDerivAt).sub_const 1
    let c : ℝ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap (Algebra.linearMap ℝ ℍ[ℝ])
    have h2 := HasStrictFDerivAt.comp (g := c) (1 : QL X) c.hasStrictFDerivAt h1
    exact h2

theorem F1_one : B.F1 1 = 0 := by
  have e : aL (X := X) = fun μ => aL μ := rfl
  funext k
  rcases k with ⟨x, μ, ν⟩ | x | ⟨x, μ⟩
  · simp only [F1, Sum.elim_inl, nL_one, opn, Tq, Pi.one_apply, mul_one, one_mul, qu_mul_star, sub_self, ite_self, Pi.zero_apply]
  · show B.gf (nL 1) x = 0
    rw [nL_one]
    have h : ∀ μ, aL μ (1 : QL X) = 0 := fun μ => by funext y; exact Quaternion.im_one
    simp [gf_apply, h]
  · simp [F1]

/-- **The squares of the derivative on the links: one Laplacian for each direction.** -/
theorem L1_sq (h : QL X) : ∑ k, ‖B.L1 h k‖ ^ 2 = ∑ ν, ip (aL ν h) (B.Lap (aL ν h)) + ∑ x, ∑ μ, (h x μ).re ^ 2 := by
  have hh := hodge (ip (X := X)) B.TL B.TL' ip_symm B.ip_TL B.TL_TL' B.TL_comm fun μ => aL μ h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have e1 : ∑ p : X × Fin 4 × Fin 4, ‖B.L1 h (Sum.inl p)‖ ^ 2 =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ip ((B.TL μ (aL ν h) - aL ν h) - (B.TL ν (aL μ h) - aL μ h)) ((B.TL μ (aL ν h) - aL ν h) - (B.TL ν (aL μ h) - aL μ h)) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hμν : μ < ν
    · rw [if_pos hμν, ip_self]
      exact Finset.sum_congr rfl fun x _ => by simp [L1, hμν]
    · rw [if_neg hμν]
      exact Finset.sum_eq_zero fun x _ => by simp [L1, hμν]
  have e2 : ∑ x : X, ‖B.L1 h (Sum.inr (Sum.inl x))‖ ^ 2 = ip (∑ μ, (B.TL' μ (aL μ h) - aL μ h)) (∑ μ, (B.TL' μ (aL μ h) - aL μ h)) := by
    rw [← gf_apply, ip_self]; rfl
  have e3 : ∑ p : X × Fin 4, ‖B.L1 h (Sum.inr (Sum.inr p))‖ ^ 2 = ∑ x, ∑ μ, (h x μ).re ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => ?_
    show ‖(((h x μ).re : ℝ) : ℍ[ℝ])‖ ^ 2 = _
    rw [Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
  rw [e1, e2, e3, ← add_assoc, hh, Finset.sum_comm]
  simp only [ip_Lap]

theorem ip_nonneg (f : QS X) : 0 ≤ ip f f := by rw [ip_self]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ip_eq_zero {f : QS X} (h : ip f f = 0) : f = 0 := by
  rw [ip_self] at h
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h x (Finset.mem_univ x)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem L1_inj {m : ℝ} (hm : 0 < m) (hB : B.Gapped m) : Function.Injective B.L1 := by
  refine (injective_iff_map_eq_zero _).2 fun h h0 => ?_
  have hs := B.L1_sq h
  rw [h0] at hs
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hs
  have hg : ∀ ν, m * ip (aL ν h) (aL ν h) ≤ ip (aL ν h) (B.Lap (aL ν h)) := fun ν => by
    rw [ip_Lap]; exact hB _ fun x => Quaternion.re_im _
  have hn : ∀ ν, 0 ≤ ip (aL ν h) (B.Lap (aL ν h)) := fun ν => (mul_nonneg hm.le (ip_nonneg _)).trans (hg ν)
  have hr : 0 ≤ ∑ x, ∑ μ, (h x μ).re ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsn : 0 ≤ ∑ ν, ip (aL ν h) (B.Lap (aL ν h)) := Finset.sum_nonneg fun ν _ => hn ν
  have h1 : ∑ ν, ip (aL ν h) (B.Lap (aL ν h)) = 0 := by linarith
  have h2 : ∑ x, ∑ μ, (h x μ).re ^ 2 = 0 := by linarith
  funext x μ
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ => hn ν).1 h1 μ (Finset.mem_univ μ)
  have h4 : ip (aL μ h) (aL μ h) = 0 := le_antisymm (by have := hg μ; rw [h3] at this; nlinarith) (ip_nonneg _)
  have h5 : (h x μ).im = 0 := congrFun (ip_eq_zero h4) x
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h2 x (Finset.mem_univ x)
  have h7 : (h x μ).re = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h6 μ (Finset.mem_univ μ))
  rw [← Quaternion.re_add_im (h x μ), h5, h7]
  simp

/-! ## On the sites, with the field as a parameter -/

/-- The gauge transformation of a field of quaternions. -/
def gq (g : QS X) (w : QL X) : QL X := fun x μ => g x * w x μ * star (B.TL μ g x)

/-- **The gauge function along the orbit, and the lengths.** -/
def F0 (p : QS X × QL X) : X → ℍ[ℝ] := fun x => B.gf (B.gq (fun y => nrm (p.1 y)) p.2) x + ((‖p.1 x‖ - 1 : ℝ) : ℍ[ℝ])

/-- The derivative of the gauge transformation. -/
def dgq : QS X × QL X →ₗ[ℝ] QL X where
  toFun p x μ := (p.1 x).im + p.2 x μ + star (B.TL μ (fun y => (p.1 y).im) x)
  map_add' p p' := by
    funext x μ
    have e : (fun y => ((p + p').1 y).im) = (fun y => (p.1 y).im) + fun y => (p'.1 y).im := by funext y; exact Quaternion.im_add _ _
    have h := congrFun (congrArg (B.TL μ) e) x
    rw [map_add, Pi.add_apply] at h
    rw [h, star_add]
    simp only [Pi.add_apply, Prod.snd_add, Prod.fst_add, Quaternion.im_add]
    abel
  map_smul' c p := by
    funext x μ
    have e : (fun y => ((c • p).1 y).im) = c • fun y => (p.1 y).im := by funext y; exact Quaternion.im_smul _ _
    have h := congrFun (congrArg (B.TL μ) e) x
    rw [map_smul, Pi.smul_apply] at h
    rw [h, ← stL_apply, map_smul, stL_apply]
    simp only [Pi.smul_apply, Prod.smul_snd, Prod.smul_fst, Quaternion.im_smul, RingHom.id_apply, smul_add]

/-- The derivative on the sites and the links. -/
def L0' : QS X × QL X →L[ℝ] (X → ℍ[ℝ]) := LinearMap.toContinuousLinearMap
  { toFun := fun p x => B.gf (B.dgq p) x + (((p.1 x).re : ℝ) : ℍ[ℝ])
    map_add' := fun p p' => by
      funext x
      simp only [map_add, Pi.add_apply, Prod.fst_add, Quaternion.re_add, Quaternion.coe_add]; abel
    map_smul' := fun c p => by
      funext x
      simp only [map_smul, Pi.smul_apply, Prod.smul_fst, Quaternion.re_smul, RingHom.id_apply, smul_eq_mul, Quaternion.coe_mul, Quaternion.coe_mul_eq_smul, smul_add] }

/-- The derivative on the sites. -/
def L0 : QS X →L[ℝ] (X → ℍ[ℝ]) := B.L0'.comp (ContinuousLinearMap.inl ℝ (QS X) (QL X))

theorem L0_apply (ξ : QS X) : B.L0 ξ = fun x => -(B.Lap (fun y => (ξ y).im) x) + (((ξ x).re : ℝ) : ℍ[ℝ]) := by
  funext x
  show B.gf (B.dgq (ξ, 0)) x + (((ξ x).re : ℝ) : ℍ[ℝ]) = _
  congr 1
  set f : QS X := fun y => (ξ y).im with hf
  have e : ∀ μ, aL μ (B.dgq (ξ, 0)) = f - B.TL μ f := fun μ => by
    funext y
    show ((ξ y).im + 0 + star (B.TL μ f y)).im = f y - B.TL μ f y
    have h2 : (B.TL μ f y).im = B.TL μ f y := by
      have h3 := Quaternion.re_add_im (B.TL μ f y)
      rw [B.TL_re (fun z => Quaternion.re_im _), Quaternion.coe_zero, zero_add] at h3
      exact h3
    rw [add_zero, Quaternion.im_add, Quaternion.im_idem, Quaternion.im_star, h2, sub_eq_add_neg]
  have h3 : B.gf (B.dgq (ξ, 0)) = -B.Lap f := by
    rw [gf_apply, Lap_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [e, map_sub, TL'_TL, two_smul]
    abel
  rw [h3]; rfl

theorem Lap_re {f : QS X} (hf : ∀ x, (f x).re = 0) (x : X) : (B.Lap f x).re = 0 := by
  have h2 : ∀ s : Finset (Fin 4), (∑ μ ∈ s, ((2 : ℝ) • f - B.TL μ f - B.TL' μ f) x).re = 0 := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert μ s hμ ih =>
      rw [Finset.sum_insert hμ, Quaternion.re_add, ih]
      simp only [Pi.sub_apply, Pi.smul_apply, Quaternion.re_sub, Quaternion.re_smul, hf, B.TL_re hf, B.TL'_re hf, smul_zero, sub_zero, add_zero]
  rw [Lap_apply, Finset.sum_apply]; exact h2 _

/-- **The squares of the derivative on the sites: the square of the Laplacian.** -/
theorem L0_sq (ξ : QS X) : ∑ x, ‖B.L0 ξ x‖ ^ 2 = ip (B.Lap fun y => (ξ y).im) (B.Lap fun y => (ξ y).im) + ∑ x, (ξ x).re ^ 2 := by
  rw [ip_self, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [L0_apply, norm_sq_add_coe (by rw [Quaternion.re_neg, B.Lap_re fun y => Quaternion.re_im _, neg_zero]), norm_neg]

theorem L0_bij {m : ℝ} (hm : 0 < m) (hB : B.Gapped m) : Function.Bijective B.L0 := by
  have hi : Function.Injective B.L0 := by
    refine (injective_iff_map_eq_zero _).2 fun ξ h0 => ?_
    have hs := B.L0_sq ξ
    rw [h0] at hs
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hs
    have hr : 0 ≤ ∑ x, (ξ x).re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hL := ip_nonneg (B.Lap fun y => (ξ y).im)
    have h1 : B.Lap (fun y => (ξ y).im) = 0 := ip_eq_zero (by linarith)
    have h2 : ∑ x, (ξ x).re ^ 2 = 0 := by linarith
    have h3 := hB (fun y => (ξ y).im) fun x => Quaternion.re_im _
    rw [← ip_Lap, h1, map_zero] at h3
    have h4 : (fun y => (ξ y).im) = 0 := ip_eq_zero (le_antisymm (by nlinarith) (ip_nonneg _))
    funext x
    have h5 : (ξ x).im = 0 := congrFun h4 x
    have h7 : (ξ x).re = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 x (Finset.mem_univ x))
    rw [← Quaternion.re_add_im (ξ x), h5, h7]
    simp
  exact ⟨hi, LinearMap.surjective_of_injective (f := (B.L0 : QS X →ₗ[ℝ] QS X)) hi⟩

theorem strict_site (x : X) : HasStrictFDerivAt (fun p : QS X × QL X => nrm (p.1 x)) (imL.comp (st x)) (1, 1) :=
  HasStrictFDerivAt.comp (g := nrm) ((1, 1) : QS X × QL X) (show HasStrictFDerivAt nrm imL (st x (1, 1)) from strict_nrm) (st x).hasStrictFDerivAt

theorem strict_gq : HasStrictFDerivAt (fun p : QS X × QL X => B.gq (fun y => nrm (p.1 y)) p.2) (LinearMap.toContinuousLinearMap B.dgq) (1, 1) := by
  refine hasStrictFDerivAt_pi'.2 fun x => hasStrictFDerivAt_pi'.2 fun μ => ?_
  have h1 : HasStrictFDerivAt (fun p : QS X × QL X => p.2 x μ) (st' x μ) (1, 1) := (st' x μ).hasStrictFDerivAt
  have h2 := HasStrictFDerivAt.comp (g := stL) ((1, 1) : QS X × QL X) stL.hasStrictFDerivAt (((strict_site (B.τ μ x)).const_mul (qu (B.b μ x))).mul_const' (star (qu (B.b μ x))))
  have h := ((strict_site x).mul' h1).mul' h2
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun k => ?_
  have e1 : ∀ y, ((1 : QS X) y) = 1 := fun _ => rfl
  have e2 : ∀ y κ, ((1 : QL X) y κ) = 1 := fun _ _ => rfl
  show _ = (k.1 x).im + k.2 x μ + star (B.TL μ (fun y => (k.1 y).im) x)
  simp only [Pi.mul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, imL_apply, st_apply, st'_apply, stL_apply, Function.comp_apply, e1, e2, nrm_one, one_smul,
    mul_one, MulOpposite.op_mul, TL_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, qu_mul_star, star_one]
  abel

/-- **The strict derivative on the sites and the field.** -/
theorem strict_F0 : HasStrictFDerivAt B.F0 B.L0' (1, 1) := by
  refine hasStrictFDerivAt_pi'.2 fun x => ?_
  let G : QL X →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap ((LinearMap.proj x).comp B.gf)
  have h1 := HasStrictFDerivAt.comp (g := G) ((1, 1) : QS X × QL X) G.hasStrictFDerivAt B.strict_gq
  have h2 : HasStrictFDerivAt (fun p : QS X × QL X => ‖p.1 x‖ - 1) (reL.comp (st x)) (1, 1) :=
    (HasStrictFDerivAt.comp (g := fun v : ℍ[ℝ] => ‖v‖) ((1, 1) : QS X × QL X) (show HasStrictFDerivAt (fun v : ℍ[ℝ] => ‖v‖) reL (st x (1, 1)) from strict_norm) (st x).hasStrictFDerivAt).sub_const 1
  let c : ℝ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap (Algebra.linearMap ℝ ℍ[ℝ])
  have h3 := HasStrictFDerivAt.comp (g := c) ((1, 1) : QS X × QL X) c.hasStrictFDerivAt h2
  exact h1.add h3

end Bg

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.Bg.strict_F1
#print axioms RH.TwistedTorus.Bg.strict_F0
#print axioms RH.TwistedTorus.Bg.L1_sq
#print axioms RH.TwistedTorus.Bg.L0_sq
#print axioms RH.TwistedTorus.Bg.L0_bij
