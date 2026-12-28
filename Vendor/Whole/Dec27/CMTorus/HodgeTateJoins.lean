import Vendor.Whole.Dec27.CMTorus.HodgeTateCurves
import Vendor.Whole.Dec27.CMTorus.HodgeNS
import Vendor.Whole.Dec27.CMTorus.HodgeJoins
import Vendor.Whole.Dec14.FreyStitch.LAdicTrace
import Vendor.Whole.Dec14.FreyStitch.TateModule

/-!
# The Frobenius corner, joined to the rest of the tree

`HodgeTate` and `HodgeTateCurves` read Frobenius of trace `a` and degree `q` as the corner at the shape `π − a`,
`π = holeShape q a`. This file joins that corner to every other place the tree has Frobenius.

* **The corner torus has the Frobenius root as an endomorphism** (`root_mem_endSet`): the Deuring lift, in the model.
  On periods, `π (xτ + y) = yτ + (ay − qx)` (`root_mul_period`). The model's Frobenius is the pullback of that
  multiplication (`frob_pullback`). It satisfies `X² − aX + q` (`frob_quadratic`).
* **Tate's theorem for `E × E` is the Néron–Severi lattice** (`tate_two_eq_NS`). The Tate classes of degree 2 are the
  rational points of `CMTorus`'s `NS = End ⊕ U` under `Φ`. The cup product is `ns(q, −a, 1)`, the norm form of `ℤ[π]`.
* **FLT's isogeny degree on `ℤ[Frobenius]` is the norm of the corner torus** (`deg_frob_line`, `deg_eq_normSq`):
  `d(m + nπ) = m² + mnt + n²q = |m + n·holeShape q t|²`, with `t` the degree trace of `WeilPos`. FLT's positivity of `d`,
  the Weil route to Hasse (`WeilPos.frobeniusTrace_sq_le`), is the positivity of the norm on the corner.
* **The Galois Frobenius** (`RH.FreyStitch.LAdicTrace`, `TateModule`).
  - Over `𝔽_p` the degree trace is strictly inside the band (`galois_strict`: `4p` is not a square). So its corner is
    CM, with the Frobenius root as an endomorphism (`galois_corner`).
  - On `E[ℓ]`, where Frobenius is not a scalar, there is a basis in which the Galois Frobenius has the model's formulas
    `α ↦ β`, `β ↦ −pα + tβ` (`galois_companion`).
  - On the Tate module, `σ² − tσ + p = 0` (`frobenius_quadratic_tate`): the relation of `frob_quadratic`.
  - Where `p ∤ t`, Tate's theorem holds in the model for the Galois Frobenius's own trace (`galois_tate`).
* **The Satake angle** (`RH.LucasDiophantine.lucasU_rotation`, `RH.FreyStitch.spin_angle`).
  - No power of `π/π̄` is one exactly when no Lucas number `U_d(a, q)` vanishes (`hgen_iff_lucasU`).
  - At `a = 2√q cos θ` that is: no `sin dθ` vanishes, i.e. `θ/π` is irrational (`hgen_iff_angle`).
  - So the Frobenius angle of every ordinary curve over a finite field is an irrational multiple of `π`
    (`ordinary_angle`).
* **The root's states are Frobenius roots** (`state_frobenius`, `network_frobenius`). A state of value `h` at `q`,
  strictly inside the band, has its shape as the eigenvalue of the model's Frobenius of trace `h`. This holds at every
  state of the supersingular network at every prime level.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra

variable {n : ℕ}

/-! ## The corner torus and its endomorphism -/

/-- **The Frobenius root is an endomorphism of its corner torus**: `π · 1 = τ + a` and `π · τ = −q` are periods of
`ℤτ + ℤ`, `τ = π − a`. This is the Deuring lift in the model: the curve over `𝔽_q` has Frobenius `π`, and the torus of
the shape `π − a` has complex multiplication by `π`. -/
theorem root_mem_endSet {a q : ℤ} (hb : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ)) :
    holeShape q a ∈ RH.CMTorus.HodgeLocus.endSet (holeShape q a - a) := by
  have h := (band_iff_holeShape_root (q : ℝ) (a : ℝ)).1 hb
  refine ⟨⟨1, a, by push_cast; ring⟩, ⟨0, -q, ?_⟩⟩
  push_cast
  linear_combination h

/-- **The Frobenius root on periods**: `π (xτ + y) = yτ + (ay − qx)`, `τ = π − a`. -/
theorem root_mul_period {a q : ℝ} (hb : a ^ 2 ≤ 4 * q) (x y : ℂ) :
    holeShape q a * (x * (holeShape q a - a) + y) = y * (holeShape q a - a) + ((a : ℂ) * y - (q : ℂ) * x) := by
  have h := (band_iff_holeShape_root q a).1 hb
  linear_combination x * h

/-- **The model's Frobenius on coefficients**: `c₁ dx + c₂ dy ↦ −q c₂ dx + (c₁ + a c₂) dy`. -/
theorem frob_coeff (a q : ℝ) (i : Fin n) (c₁ c₂ : ℂ) :
    frob n a q (c₁ • α n i + c₂ • β n i) = (-(q : ℂ) * c₂) • α n i + (c₁ + (a : ℂ) * c₂) • β n i := by
  rw [map_add, map_smul, map_smul, frob_α, frob_β]
  module

/-- **The model's Frobenius is the pullback by the Frobenius root.** Read `c₁ dx + c₂ dy` as the function
`xτ + y ↦ c₁ x + c₂ y` on `ℂ = ℝτ ⊕ ℝ`. Then `frob` of it is the function composed with multiplication by `π`. -/
theorem frob_pullback {a q : ℝ} (hb : a ^ 2 ≤ 4 * q) (i : Fin n) (c₁ c₂ x y : ℂ) :
    ∃ x' y' : ℂ, holeShape q a * (x * (holeShape q a - a) + y) = x' * (holeShape q a - a) + y' ∧
      ∃ d₁ d₂ : ℂ, frob n a q (c₁ • α n i + c₂ • β n i) = d₁ • α n i + d₂ • β n i ∧
        d₁ * x + d₂ * y = c₁ * x' + c₂ * y' :=
  ⟨y, (a : ℂ) * y - (q : ℂ) * x, root_mul_period hb x y, _, _, frob_coeff a q i c₁ c₂, by ring⟩

/-- **The model's Frobenius satisfies `X² − aX + q`.** -/
theorem frob_quadratic (a q : ℝ) :
    frob n a q ∘ₗ frob n a q - (a : ℂ) • frob n a q + (q : ℂ) • LinearMap.id = 0 := by
  refine (bas n).ext fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearMap.zero_apply]
    rw [show bas n (Fin.castAdd n i) = α n i from rfl, frob_α, frob_β]
    module
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearMap.zero_apply]
    rw [show bas n (Fin.natAdd n i) = β n i from rfl, frob_β, map_add, map_smul, map_smul, frob_α, frob_β]
    module

/-! ## Tate's theorem for `E × E` is the Néron–Severi lattice -/

theorem shape_normSq {a q : ℝ} (hb : a ^ 2 ≤ 4 * q) : Complex.normSq (holeShape q a - a) = q := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, holeShape_re, holeShape_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero]
  have hs : 0 ≤ 4 * q - a ^ 2 := by linarith
  have e := Real.mul_self_sqrt hs
  linear_combination e / 4

theorem shape_normSq_int {a q : ℤ} (hb : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ)) :
    Complex.normSq (holeShape q a - a) = q := by
  exact_mod_cast shape_normSq hb

theorem shape_re_int {a q : ℤ} : 2 * (holeShape q a - a).re = -a := by
  simp only [Complex.sub_re, holeShape_re, Complex.intCast_re]
  ring

/-- **Tate's theorem for `E × E`: the Tate classes of degree 2 are the Néron–Severi lattice.** At the corner `π − a`
the rational points of `CMTorus`'s `NS = End ⊕ U` under `Φ` are Tate classes and span all of them, and the cup product
is `ns(q, −a, 1)`: on `End = ℤ + ℤ(π − a)` this is the norm `x² − axy + qy²` of `ℤ[π]`. -/
theorem tate_two_eq_NS {a q : ℤ} (hb : (a : ℝ) ^ 2 < 4 * (q : ℝ))
    (hgen : ∀ d : ℕ, 0 < d → holeShape q a ^ d ≠ starRingEnd ℂ (holeShape q a) ^ d) :
    (∀ r : ℚ × ℚ × ℚ × ℚ, Phi (holeShape q a - a) (ratPt r) ∈ TateCl 2 a q 1) ∧
      TateCl 2 a q 1 ⊆ (Submodule.span ℚ (Set.range fun r => Phi (holeShape q a - a) (ratPt r)) : Set (Λ 2)) ∧
      ∀ X Y : RH.CMTorus.NS, Phi (holeShape q a - a) X * Phi (holeShape q a - a) Y =
        ((RH.CMTorus.ns q (-a) 1 X Y : ℝ) : ℂ) • pt2 := by
  have him := (shape_im_pos hb).ne'
  have hcm := frob_shape_isCM hb
  rw [tateCl_eq_Hdg hb hgen]
  refine ⟨fun r => Phi_mem_Hdg him hcm r, Hdg_one_eq_Phi him hcm, fun X Y => ?_⟩
  rw [Phi_mul, shape_normSq_int hb.le, shape_re_int]

/-! ## FLT's isogeny degree on `ℤ[Frobenius]` is the norm of the corner torus -/

section Degree

open WeierstrassCurve
open P2MW.S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring.WeierstrassCurve.DualExist
  (d d_para d_one q_line)

variable {F : Type*} [Field F] [Fintype F] (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k] [DecidableEq k]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- **The degree on the line `m + nπ`**: `d(m + nπ) = m² + mnt + n²q`, from FLT's parallelogram law. -/
theorem deg_frob_line (m l : ℤ) :
    d k W ((m : AddMonoid.End (W.baseChange k).toAffine.Point) +
        (l : AddMonoid.End (W.baseChange k).toAffine.Point) * WeilPos.frobeniusPoint k W) =
      m ^ 2 + m * l * WeilPos.frobeniusTrace k W + l ^ 2 * Fintype.card F := by
  let S := rationalEndSubring k W
  let qd : S → ℤ := fun x => d k W x.1
  have para : ∀ x y : S, qd (x + y) + qd (x - y) = 2 * qd x + 2 * qd y :=
    fun x y => d_para k W x.1 y.1 x.2 y.2
  let πS : S := ⟨WeilPos.frobeniusPoint k W, WeilPos.frobeniusPoint_mem_rationalEndSubring k W⟩
  have hm : qd (m : S) = m ^ 2 := WeilPos.d_intCast k W m
  have hπ : qd πS = Fintype.card F := WeilPos.d_frobeniusPoint k W
  have hO : qd 1 = 1 := d_one k W
  have hZ : qd (πS + 1) = 1 + WeilPos.frobeniusTrace k W + Fintype.card F := by
    have e1 : qd (πS + 1) = d k W (1 + WeilPos.frobeniusPoint k W) := by
      change d k W (WeilPos.frobeniusPoint k W + 1) = _
      rw [add_comm]
    rw [e1, WeilPos.frobeniusTrace]
    ring
  have hY : qd ((m : S) + πS) = Fintype.card F + m * WeilPos.frobeniusTrace k W + m ^ 2 := by
    have h2 := q_line qd para πS 1 m
    have e2 : πS + (m : S) * 1 = (m : S) + πS := by rw [mul_one, add_comm]
    rw [e2, hO, hZ, hπ] at h2
    rw [h2]
    ring
  have h1 := q_line qd para (m : S) πS l
  rw [hm, hY, hπ] at h1
  have e3 : d k W ((m : AddMonoid.End (W.baseChange k).toAffine.Point) +
      (l : AddMonoid.End (W.baseChange k).toAffine.Point) * WeilPos.frobeniusPoint k W) =
      qd ((m : S) + (l : S) * πS) := rfl
  rw [e3, h1]
  ring

/-- **FLT's degree on `ℤ[Frobenius]` is the norm of the corner torus**: `d(m + nπ) = |m + n·holeShape q t|²`. FLT's
positivity of the degree (the Weil route, `WeilPos.frobeniusTrace_sq_le`) is the positivity of the norm on the corner,
the Hodge index of `E × E` (`ring_hodge_index`). -/
theorem deg_eq_normSq (m l : ℤ) :
    ((d k W ((m : AddMonoid.End (W.baseChange k).toAffine.Point) +
        (l : AddMonoid.End (W.baseChange k).toAffine.Point) * WeilPos.frobeniusPoint k W) : ℤ) : ℝ) =
      Complex.normSq ((m : ℂ) + (l : ℂ) * holeShape (Fintype.card F : ℝ) (WeilPos.frobeniusTrace k W : ℝ)) := by
  rw [deg_frob_line]
  have hle : (WeilPos.frobeniusTrace k W : ℝ) ^ 2 ≤ 4 * (Fintype.card F : ℝ) := by
    exact_mod_cast WeilPos.frobeniusTrace_sq_le k W
  have hs : 0 ≤ 4 * (Fintype.card F : ℝ) - (WeilPos.frobeniusTrace k W : ℝ) ^ 2 := by linarith
  have e := Real.mul_self_sqrt hs
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, holeShape_re, holeShape_im]
  push_cast
  linear_combination (-(l : ℝ) ^ 2 / 4) * e

end Degree

/-! ## The Galois Frobenius -/

section Galois

open WeierstrassCurve WeierstrassCurve.Affine

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k]
  [Algebra.IsAlgebraic (ZMod p) k] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

omit [Algebra.IsAlgebraic (ZMod p) k] in
/-- **Over `𝔽_p` the Galois Frobenius is strictly inside the band**: `t² ≤ 4p` is FLT's positivity
(`WeilPos.frobeniusTrace_sq_le`), and `t² = 4p` would make `p` a square. -/
theorem galois_strict : ((WeilPos.frobeniusTrace k W : ℤ) : ℝ) ^ 2 < 4 * ((p : ℤ) : ℝ) := by
  have hle : WeilPos.frobeniusTrace k W ^ 2 ≤ 4 * (p : ℤ) := by
    have := WeilPos.frobeniusTrace_sq_le k W
    rwa [ZMod.card] at this
  have hne : WeilPos.frobeniusTrace k W ^ 2 ≠ 4 * (p : ℤ) := by
    have hp := (Fact.out : p.Prime)
    set a := WeilPos.frobeniusTrace k W
    intro h
    have h2 : (2 : ℤ) ∣ a := by
      have : (2 : ℤ) ∣ a ^ 2 := ⟨2 * p, by rw [h]; ring⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨b, hb2⟩ := h2
    rw [hb2] at h
    have hb : (b.natAbs) ^ 2 = p := by
      have : b ^ 2 = p := by nlinarith
      zify; rw [sq_abs]; exact this
    rcases hp.eq_one_or_self_of_dvd b.natAbs ⟨b.natAbs, by rw [← hb]; ring⟩ with h1 | h1
    · rw [h1] at hb; norm_num at hb; exact hp.one_lt.ne' hb.symm
    · rw [h1] at hb
      have : p * p = p * 1 := by rw [mul_one, ← sq]; exact hb
      exact hp.one_lt.ne' (Nat.eq_of_mul_eq_mul_left hp.pos this)
  exact_mod_cast lt_of_le_of_ne hle hne

omit [Algebra.IsAlgebraic (ZMod p) k] in
/-- **The Galois Frobenius's corner is CM, with the Frobenius root as an endomorphism.** -/
theorem galois_corner :
    RH.CMTorus.HodgeLocus.IsCM (holeShape (p : ℤ) (WeilPos.frobeniusTrace k W) - WeilPos.frobeniusTrace k W) ∧
      holeShape (p : ℤ) (WeilPos.frobeniusTrace k W) ∈
        RH.CMTorus.HodgeLocus.endSet (holeShape (p : ℤ) (WeilPos.frobeniusTrace k W) - WeilPos.frobeniusTrace k W) :=
  ⟨frob_shape_isCM (galois_strict (k := k) W), root_mem_endSet (galois_strict (k := k) W).le⟩

/-- **On `E[ℓ]` the Galois Frobenius has the model's formulas.** At a prime `ℓ ≠ p` where Frobenius is not a scalar on
`E[ℓ]`, there is a basis `b` of `E[ℓ]` with `Frob (b 0) = b 1` and `Frob (b 1) = −p b 0 + t b 1`: the formulas
`frob_α`, `frob_β` of the model, with the degree trace `t` and the degree `p`, read in `𝔽_ℓ`. -/
theorem galois_companion {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (hns : ∀ c : ZMod ℓ,
      Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) ≠ c • 1) :
    ∃ b : Module.Basis (Fin 2) (ZMod ℓ) (Submodule.torsionBy ℤ (W⁄k).Point ℓ),
      Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) (b 0) = b 1 ∧
      Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) (b 1) =
        (-((p : ℤ) : ZMod ℓ)) • b 0 + ((WeilPos.frobeniusTrace k W : ℤ) : ZMod ℓ) • b 1 := by
  set Fr := Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) with hFr
  obtain ⟨v, hv⟩ := RH.FreyStitch.exists_linearIndependent_pair (RH.FreyStitch.torsionBasis W hℓ) Fr hns
  have hcard : Fintype.card (Fin 2) = Module.finrank (ZMod ℓ) (Submodule.torsionBy ℤ (W⁄k).Point ℓ) := by
    rw [Module.finrank_eq_card_basis (RH.FreyStitch.torsionBasis W hℓ)]
  let b := basisOfLinearIndependentOfCardEqFinrank hv hcard
  have hb : ⇑b = ![v, Fr v] := coe_basisOfLinearIndependentOfCardEqFinrank hv hcard
  have hq : Fr * Fr - ((WeilPos.frobeniusTrace k W : ℤ) : ZMod ℓ) • Fr + ((p : ℤ) : ZMod ℓ) • 1 = 0 :=
    RH.FreyStitch.frobenius_quadratic_torsion (k := k) W ℓ
  have hv2 := congrArg (fun φ : Module.End (ZMod ℓ) (Submodule.torsionBy ℤ (W⁄k).Point ℓ) => φ v) hq
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, LinearMap.zero_apply] at hv2
  refine ⟨b, ?_, ?_⟩
  · rw [hb]
    rfl
  · rw [hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (norm := module) hv2

/-- **On the Tate module, `σ² − tσ + p = 0`.** The Galois Frobenius `σ` acts on `T_ℓ` pointwise
(`RH.FreyStitch.instDistribMulActionTate`) and satisfies the relation `frob_quadratic` of the model, with the degree
trace `t` and the degree `p`. -/
theorem frobenius_quadratic_tate (ℓ : ℕ) (x : RH.FreyStitch.tateModule (K := k) W ℓ) :
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k • FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k • x -
        WeilPos.frobeniusTrace k W • FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k • x + (p : ℤ) • x = 0 := by
  have hπ := WeilPos.frobenius_charPoly k W
  rw [ZMod.card] at hπ
  apply Subtype.ext
  funext m
  have hx := congrArg (fun φ : AddMonoid.End (W⁄k).Point => φ (x.1 m)) hπ
  have hx' : WeilPos.frobeniusPoint k W (WeilPos.frobeniusPoint k W (x.1 m)) -
      WeilPos.frobeniusTrace k W • WeilPos.frobeniusPoint k W (x.1 m) + (p : ℤ) • x.1 m = 0 := by
    rw [← AddMonoid.End.intCast_apply, ← AddMonoid.End.intCast_apply]
    exact hx
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, AddSubgroup.coe_zero, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, RH.FreyStitch.tate_smul_apply]
  rw [RH.FreyStitch.frobenius_smul_eq (k := k) W, RH.FreyStitch.frobenius_smul_eq (k := k) W]
  exact hx'

omit [Algebra.IsAlgebraic (ZMod p) k] in
/-- **Tate's theorem for the Galois Frobenius's own trace.** Over `𝔽_p`, where `p ∤ t`, every Tate class of the model of
`Wⁿ` with the Galois Frobenius's trace is a rational combination of products of divisor classes. -/
theorem galois_tate (hord : ¬ (p : ℤ) ∣ WeilPos.frobeniusTrace k W) (n j : ℕ) :
    TateCl n (WeilPos.frobeniusTrace k W) (p : ℤ) j ⊆
      (Submodule.span ℚ (TateCl n (WeilPos.frobeniusTrace k W) (p : ℤ) 1) ^ j : Submodule ℚ (Λ n)) := by
  have hq : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hc : IsCoprime (WeilPos.frobeniusTrace k W) (p : ℤ) := ((Prime.coprime_iff_not_dvd hpZ).2 hord).symm
  have hb := galois_strict (k := k) W
  exact tate_classes_generated_by_divisors hb (hgen_of_coprime hb hq hc) j

end Galois

/-! ## The Satake angle -/

/-- **No power of `π/π̄` is one exactly when no Lucas number `U_d(a, q)` vanishes**: `π^d − π̄^d = (π − π̄) U_d`. -/
theorem hgen_iff_lucasU {a q : ℝ} (hb : a ^ 2 < 4 * q) :
    (∀ d : ℕ, 0 < d → holeShape q a ^ d ≠ starRingEnd ℂ (holeShape q a) ^ d) ↔
      ∀ d : ℕ, 0 < d → RH.LucasDiophantine.lucasU a q d ≠ 0 := by
  have hne : holeShape q a - starRingEnd ℂ (holeShape q a) ≠ 0 := by
    intro h0
    have h2 := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h2
    have hpos := (holeShape_im_pos q a).2 hb
    linarith
  have key : ∀ d : ℕ, (holeShape q a - starRingEnd ℂ (holeShape q a)) *
      ((RH.LucasDiophantine.lucasU a q d : ℝ) : ℂ) = holeShape q a ^ d - starRingEnd ℂ (holeShape q a) ^ d := by
    intro d
    have h1 := RH.LucasDiophantine.lucasU_mul_sub_of_roots (holeShape_add_conj q a) (holeShape_mul_conj hb.le) d
    have h2 : ((RH.LucasDiophantine.lucasU a q d : ℝ) : ℂ) = RH.LucasDiophantine.lucasU (a : ℂ) (q : ℂ) d := by
      have := RH.LucasDiophantine.map_lucasU (P := a) (Q := q) (f := Complex.ofRealHom) (n := d)
      simpa using this
    rw [h2]
    exact h1
  constructor
  · intro h d hd h0
    apply h d hd
    rw [← sub_eq_zero, ← key d, h0]
    simp
  · intro h d hd heq
    apply h d hd
    have hk := key d
    rw [heq, sub_self] at hk
    exact_mod_cast (mul_eq_zero.1 hk).resolve_left hne

/-- **At the Satake angle, `hgen` says `θ/π` is irrational.** For `a = 2√q cos θ` with `sin θ ≠ 0`: no power of `π/π̄`
is one exactly when no `sin dθ`, `d ≥ 1`, vanishes (`lucasU_rotation`: `U_d sin θ = √q^{d−1} sin dθ`). -/
theorem hgen_iff_angle {q θ : ℝ} (hq : 0 < q) (hs : Real.sin θ ≠ 0) :
    (∀ d : ℕ, 0 < d → holeShape q (2 * √q * Real.cos θ) ^ d ≠
        starRingEnd ℂ (holeShape q (2 * √q * Real.cos θ)) ^ d) ↔
      ∀ d : ℕ, 0 < d → Real.sin (d * θ) ≠ 0 := by
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq.le
  have hb : (2 * √q * Real.cos θ) ^ 2 < 4 * q := by
    have hs2 : 0 < Real.sin θ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
    have h1 := Real.sin_sq_add_cos_sq θ
    have e : (2 * √q * Real.cos θ) ^ 2 = 4 * √q ^ 2 * Real.cos θ ^ 2 := by ring
    rw [e, hsq]
    nlinarith
  rw [hgen_iff_lucasU hb]
  have hsqrt : 0 < √q := Real.sqrt_pos.2 hq
  constructor
  · intro h d hd h0
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hr := RH.LucasDiophantine.lucasU_rotation hq.le θ m
    push_cast at h0
    rw [h0, mul_zero] at hr
    exact h (m + 1) hd ((mul_eq_zero.1 hr).resolve_right hs)
  · intro h d hd h0
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hr := RH.LucasDiophantine.lucasU_rotation hq.le θ m
    rw [h0, zero_mul] at hr
    have hpow : √q ^ m ≠ 0 := pow_ne_zero _ hsqrt.ne'
    have h3 : Real.sin (((m : ℝ) + 1) * θ) = 0 := (mul_eq_zero.1 hr.symm).resolve_left hpow
    exact h (m + 1) hd (by push_cast; exact h3)

section Curve

variable {k : Type} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic]

/-- **The Frobenius angle of an ordinary curve is an irrational multiple of `π`.** For an elliptic curve over a finite
field whose trace is prime to the size of the field, the angle `θ` of the spin circle (`a = 2√q cos θ`,
`RH.FreyStitch.spin_angle`) has `sin dθ ≠ 0` for every `d ≥ 1`. -/
theorem ordinary_angle (hord : IsCoprime W.traceOfFrobenius (Nat.card k : ℤ)) :
    ∃ θ : ℝ, (W.traceOfFrobenius : ℝ) = 2 * √(Nat.card k : ℝ) * Real.cos θ ∧
      ∀ d : ℕ, 0 < d → Real.sin (d * θ) ≠ 0 := by
  obtain ⟨r, _⟩ := CharP.exists k
  have : Fact r.Prime := ⟨CharP.char_is_prime k r⟩
  obtain ⟨θ, hθ, -⟩ := RH.FreyStitch.spin_angle (p := r) W
  have hq : (2 : ℤ) ≤ Nat.card k := by
    have := Finite.one_lt_card (α := k)
    omega
  have hb := strict_of_coprime (RH.FreyStitch.hasse_bound W) hq hord
  have hgen := hgen_of_coprime hb hq hord
  have hc : ((Nat.card k : ℤ) : ℝ) = (Nat.card k : ℝ) := Int.cast_natCast _
  rw [hc, hθ] at hgen hb
  have hq0 : (0 : ℝ) < Nat.card k := by exact_mod_cast (show 0 < Nat.card k by omega)
  have hsq := Real.sq_sqrt hq0.le
  have hs : Real.sin θ ≠ 0 := by
    intro h0
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [h0] at h1
    have hc2 : Real.cos θ ^ 2 = 1 := by nlinarith
    have e : (2 * √(Nat.card k : ℝ) * Real.cos θ) ^ 2 = 4 * (Nat.card k : ℝ) := by
      have e' : (2 * √(Nat.card k : ℝ) * Real.cos θ) ^ 2 = 4 * √(Nat.card k : ℝ) ^ 2 * Real.cos θ ^ 2 := by ring
      rw [e', hsq, hc2]
      ring
    linarith
  exact ⟨θ, hθ, (hgen_iff_angle hq0 hs).1 hgen⟩

end Curve

/-! ## The root's states are Frobenius roots -/

/-- **A state strictly inside the band is a Frobenius root.** For a step `S` and a state of value `h = S.hole l` with
`h² < 4q`: the state's shape `holeShape q h` is the eigenvalue of the model's Frobenius of trace `h` and degree `q` on
`dz` of the shape `π − h`. -/
theorem state_frobenius {S : RH.PastExtremal.Step} {l : ℝ} (hs : S.hole l ^ 2 < 4 * S.q) (i : Fin n) :
    frob n (S.hole l) S.q (e n (holeShape S.q (S.hole l) - S.hole l) i) =
      holeShape S.q (S.hole l) • e n (holeShape S.q (S.hole l) - S.hole l) i :=
  frob_e hs i

open ModularCurve in
/-- **The supersingular network, at every prime level**: every state is in the band (`every_level_root`), and every
state strictly inside it is the Frobenius root of the model's Frobenius whose trace is the state's value. -/
theorem network_frobenius (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), F.q = ℓ ∧
      ∀ l ∈ (RH.PastExtremal.brandtStep F).vals,
        RH.WaveDoors.Band ((RH.PastExtremal.brandtStep F).hole l) (RH.PastExtremal.brandtStep F).q ∧
        ((RH.PastExtremal.brandtStep F).hole l ^ 2 < 4 * (RH.PastExtremal.brandtStep F).q → ∀ (m : ℕ) (i : Fin m),
          frob m ((RH.PastExtremal.brandtStep F).hole l) (RH.PastExtremal.brandtStep F).q
              (e m (holeShape (RH.PastExtremal.brandtStep F).q ((RH.PastExtremal.brandtStep F).hole l) -
                (RH.PastExtremal.brandtStep F).hole l) i) =
            holeShape (RH.PastExtremal.brandtStep F).q ((RH.PastExtremal.brandtStep F).hole l) •
              e m (holeShape (RH.PastExtremal.brandtStep F).q ((RH.PastExtremal.brandtStep F).hole l) -
                (RH.PastExtremal.brandtStep F).hole l) i) := by
  obtain ⟨F, hq, -, -, hroot⟩ := RH.PastExtremal.every_level_root p hp A hA ℓ hℓp
  exact ⟨F, hq, fun l hl => ⟨hroot l hl, fun hs _ i => frob_e hs i⟩⟩

end RH.CMTorus.HodgeRing
