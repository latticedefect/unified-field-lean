import Vendor.Whole.Dec23.FltInputs.Applied
import Vendor.Whole.Dec25.PatchGap.QuatPlaq
import Vendor.Whole.Dec25.HiggsTorus.TurnedPeriod
import Vendor.Whole.Dec14.CdBalance.CdBalance

/-!
# At a supersingular prime the CM unit and Frobenius are a centre-vortex pair in `SU(2)`

At every prime `p ≡ 3 mod 4`, `p ≥ 5`, there are endomorphisms `ι`, `π` of `y² = x³ − x` over `κ = 𝔽̄_p` with the relations of
the quarter turn `(x, y) ↦ (−x, iy)` and of Frobenius, `ι² = −1`, `π² = −p`, `πι = −ιπ`. (The proof takes them to be those two
maps; the statements assert only the relations, which `ιπ` in place of `π` satisfies as well.) Carried by Deuring's map `θ` into the definite algebra `(−1, −p)` and from there into Hamilton's quaternions, are
two elements `X, Y ∈ SU(2)` with `XY = −YX`: a 't Hooft twist pair, and both have the heaviest Higgs mass `4`. The same holds
at `p ≡ 2 mod 3` for `I = 2ρ + 1` and Frobenius of `y² = x³ + 1` in `(−3, −p)`, while the third turn `ρ` itself has mass `3`
and no vortex partner.

* `toReal`: for `a, b ≤ 0`, the ring map `ℍ[ℚ, a, b] → ℍ`, `x ↦ ⟨re, √−a imI, √−b imJ, √−a √−b imK⟩`; `normSq_toReal`: it
  sends the reduced norm to the norm.
* `qu_injective`, `qu_negOne`: an element of `SU(2)` is fixed by its unit quaternion, and `−1 ↦ −1`.
* **`su2_pair_of_anticomm`**: in a definite `(a, b)`, `x² = a`, `y² = b`, `yx = −xy` give `X, Y ∈ SU(2)` with unit quaternions
  `x/√−a`, `y/√−b`, `Rel 1 X Y`, `higgsMass X = higgsMass Y = 4`, and `Re x = Re y = 0`.
* **`frobenius_vortex`**: the instance at `y² = x³ − x`, with `Λ`, `θ`, `ι`, `π`, `X`, `Y`, no hypothesis beyond
  `p ≡ 3 mod 4`, `p ≥ 5` and `κ` algebraically closed and algebraic over `𝔽_p`. It ends with `Re θπ = 0`: the trace of
  Frobenius is `0`, read off the gauge side.
* **`frobenius_twisted_box`**: with `X, Y` as the two holonomies of a plane box of side `L`, every field has step energy at
  least `4/L²` times its size.
* **`flux_vortex`**: the flux corner, and `higgsMass R = 3` for the unit quaternion `R` of `θρ`.

**Used by name.** `RH.FltInputs.OggShtuka.deuringEnd_of_flt`, `RH.FltInputs.OggShtuka.schwarzschild_quaternion_algClosed`,
`RH.FltInputs.OggShtuka.flux_quaternion_algClosed` (`Vendor/Whole/Dec23/FltInputs/Applied.lean`, the FLT inputs supplied);
`RH.OggShtuka.schCurve`, `schCurve_isElliptic`, `fluxE`, `fluxE_isElliptic`, `nrd_nonneg`
(`Vendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean`); `RH.OggShtuka.schCurve_supersingular`, `fluxE_supersingular`
(`Vendor/Whole/Dec23/DeuringBridge/EpochSupersingular.lean`); `RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family`,
`isDefiniteRamifiedExactlyAt_neg_three_family` (`Vendor/Whole/Dec15/CdData/Families.lean`); `RH.CdBalance.nrd_mul`
(`Vendor/Whole/Dec14/CdBalance/CdBalance.lean`); `QuaternionAlgebra.nrd` (`Definitions/Def_QuaternionAlgebra_ReducedNorm.lean`);
`RH.PatchGap.qu`, `qu_mul`, `qu_surj`, `qu_re`, `qu_toSU` (`Vendor/Whole/Dec25/PatchGap/QuatPlaq.lean`);
`RH.RotorLeeYang.toSU_surjective`, `suMat4` (`Vendor/Whole/Dec23/RotorLeeYang/SU2Haar.lean`); `RH.TwinObjects.Rel`, `Rel.symm`
(`Vendor/Whole/Dec25/TwinObjects/TwistEaters.lean`); `cs_one`, `negOne` (`Vendor/Whole/Dec18/SethWilsonNotes`);
`RH.HiggsTorus.higgsMass`, `vortex_iff_heaviest` (`Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean`); `twisted_box_gap`, `field`,
`ad` (`Vendor/Whole/Dec25/HiggsTorus/TurnedPeriod.lean`, `HiggsTorus.lean`).

**New.** `toReal` with `normSq_toReal` (the tree had only `castQ` for `(−1, −1)`), `qu_injective`, `qu_negOne`, the abstract pair
lemma, and the three joins.

**How thin.** On the `SU(2)` side the three relations force everything: any `x² = a < 0`, `y² = b < 0`, `yx = −xy` in a definite
algebra does it, and the pair is `(D, J)` of `exists_eater` up to conjugation, not a new `SU(2)` object. Mass `4` is the
statement `Re x = 0`, i.e. trace `0`. For normalised Frobenius, trace `0` is what happens at these supersingular primes. It is not one condition
with supersingularity in general: the quarter turn has trace `0`, hence mass `4`, at ordinary primes too, and only one
direction is proved, for these two curves (`trace_eq_zero_of_mod_four` in
`GaussianFrobenius` is the point-count side of the same fact, and `noTorsion_of_frobenius_anticomm` in `CMReductionSeven` reads
anticommutation as forcing supersingularity). What is not by construction is the arithmetic input: Deuring's `θ` and the
curve supply such a pair at every `p ≡ 3 mod 4` (and `2 mod 3`), `p ≥ 5`, with no hypothesis left. The join itself is the content:
the endomorphisms of the curve are gauge holonomies of a twisted box.

**What it does not say.** `frobenius_twisted_box` is the free field on a twisted box, falling like `1/L²`; it is not the mass
gap, and the boxes of the existence proof are untwisted. Nothing here is about the Wilson measure.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VortexJoins

open scoped Quaternion Matrix.Norms.Frobenius
open QuaternionAlgebra StatementsV3 YMIRBasin.ConcreteHaar YMCentre.Twist.ElectricRP

/-! ## 1. A definite rational quaternion algebra inside `ℍ` -/

/-- `x ↦ ⟨re, √−a imI, √−b imJ, √−a √−b imK⟩`. -/
def toRealFun (a b : ℚ) (x : ℍ[ℚ, a, b]) : ℍ[ℝ] :=
  ⟨x.re, √(-(a : ℝ)) * x.imI, √(-(b : ℝ)) * x.imJ, √(-(a : ℝ)) * √(-(b : ℝ)) * x.imK⟩

theorem sq_sqrt_neg {a : ℚ} (ha : a ≤ 0) : √(-(a : ℝ)) ^ 2 = -(a : ℝ) :=
  Real.sq_sqrt (by have : (a : ℝ) ≤ 0 := by exact_mod_cast ha
                   linarith)

@[simp] theorem toRealFun_re (a b : ℚ) (x : ℍ[ℚ, a, b]) : (toRealFun a b x).re = (x.re : ℝ) := rfl
@[simp] theorem toRealFun_imI (a b : ℚ) (x : ℍ[ℚ, a, b]) : (toRealFun a b x).imI = √(-(a : ℝ)) * x.imI := rfl
@[simp] theorem toRealFun_imJ (a b : ℚ) (x : ℍ[ℚ, a, b]) : (toRealFun a b x).imJ = √(-(b : ℝ)) * x.imJ := rfl
@[simp] theorem toRealFun_imK (a b : ℚ) (x : ℍ[ℚ, a, b]) :
    (toRealFun a b x).imK = √(-(a : ℝ)) * √(-(b : ℝ)) * x.imK := rfl

/-- **A ring map from the algebra `(a, b)` to Hamilton's quaternions**, for `a, b ≤ 0`; an embedding when `a, b < 0`
(injectivity is not stated here). -/
def toReal {a b : ℚ} (ha : a ≤ 0) (hb : b ≤ 0) : ℍ[ℚ, a, b] →+* ℍ[ℝ] where
  toFun := toRealFun a b
  map_one' := by
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
      simp [Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  map_zero' := by
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
      simp [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]
  map_add' x y := by
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
      simp [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add] <;> ring
  map_mul' x y := by
    have h1 := sq_sqrt_neg ha
    have h2 := sq_sqrt_neg hb
    obtain ⟨x0, x1, x2, x3⟩ := x
    obtain ⟨y0, y1, y2, y3⟩ := y
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, toRealFun_re,
        toRealFun_imI, toRealFun_imJ, toRealFun_imK, QuaternionAlgebra.mk_mul_mk] <;> push_cast <;>
      generalize √(-(a : ℝ)) = s at h1 ⊢ <;> generalize √(-(b : ℝ)) = t at h2 ⊢ <;>
      (have ea : (a : ℝ) = -s ^ 2 := by linarith) <;> (have eb : (b : ℝ) = -t ^ 2 := by linarith) <;>
      (try simp only [ea, eb]) <;> ring

theorem toReal_re {a b : ℚ} (ha : a ≤ 0) (hb : b ≤ 0) (x : ℍ[ℚ, a, b]) : (toReal ha hb x).re = (x.re : ℝ) := rfl

/-- The norm of the image is the reduced norm. -/
theorem normSq_toReal {a b : ℚ} (ha : a ≤ 0) (hb : b ≤ 0) (x : ℍ[ℚ, a, b]) :
    Quaternion.normSq (toReal ha hb x) = ((nrd x : ℚ) : ℝ) := by
  have h1 := sq_sqrt_neg ha
  have h2 := sq_sqrt_neg hb
  rw [Quaternion.normSq_def']
  show (x.re : ℝ) ^ 2 + (√(-(a : ℝ)) * x.imI) ^ 2 + (√(-(b : ℝ)) * x.imJ) ^ 2 +
    (√(-(a : ℝ)) * √(-(b : ℝ)) * x.imK) ^ 2 = _
  generalize √(-(a : ℝ)) = s at h1 ⊢
  generalize √(-(b : ℝ)) = t at h2 ⊢
  have ea : (a : ℝ) = -s ^ 2 := by linarith
  have eb : (b : ℝ) = -t ^ 2 := by linarith
  simp only [nrd]
  push_cast
  rw [ea, eb]
  ring

/-- In a definite algebra, `x² = c` with `c < 0` forces `nrd x = −c`. -/
theorem nrd_of_mul_self {a b : ℚ} (ha : a < 0) (hb : b < 0) {x : ℍ[ℚ, a, b]} {c : ℚ} (hc : c < 0)
    (h : x * x = (c : ℍ[ℚ, a, b])) : nrd x = -c := by
  have e := RH.CdBalance.nrd_mul x x
  rw [h] at e
  have ec : nrd (c : ℍ[ℚ, a, b]) = (-c) * (-c) := by simp [nrd]; ring
  rw [ec] at e
  exact (mul_self_inj (RH.OggShtuka.nrd_nonneg ha hb x) (by linarith)).1 e.symm

/-! ## 2. The `SU(2)` side: `qu` is injective, and `−1 ↦ −1` -/

theorem qu_negOne : RH.PatchGap.qu negOne = -1 := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
    simp [RH.PatchGap.qu, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

/-- **An element of `SU(2)` is fixed by its unit quaternion.** -/
theorem qu_injective : Function.Injective RH.PatchGap.qu := by
  intro U V h
  obtain ⟨s, rfl⟩ := RH.RotorLeeYang.toSU_surjective U
  obtain ⟨t, rfl⟩ := RH.RotorLeeYang.toSU_surjective V
  rw [RH.PatchGap.qu_toSU, RH.PatchGap.qu_toSU] at h
  have h0 := congrArg (fun q : ℍ[ℝ] => q.re) h
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp only [neg_inj] at h0 h1 h2 h3
  apply Subtype.ext
  show RH.RotorLeeYang.suMat4 (fun i => RH.RotorLeeYang.comp i s) = RH.RotorLeeYang.suMat4 (fun i => RH.RotorLeeYang.comp i t)
  congr 1
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3]

/-! ## 3. The abstract pair -/

/-- **Two anticommuting square roots of negative rationals are a centre-vortex pair.** In the definite algebra `(a, b)`,
`x² = a`, `y² = b`, `yx = −xy` give `X, Y ∈ SU(2)` with unit quaternions `x/√−a`, `y/√−b`, `XY = −YX`, the heaviest Higgs
mass `4` for both, and `Re x = Re y = 0`. -/
theorem su2_pair_of_anticomm {a b : ℚ} (ha : a < 0) (hb : b < 0) (x y : ℍ[ℚ, a, b])
    (hx : x * x = (a : ℍ[ℚ, a, b])) (hy : y * y = (b : ℍ[ℚ, a, b])) (hxy : y * x = -(x * y)) :
    ∃ X Y : SUN 2,
      RH.PatchGap.qu X = (√(-(a : ℝ)))⁻¹ • toReal ha.le hb.le x ∧
      RH.PatchGap.qu Y = (√(-(b : ℝ)))⁻¹ • toReal ha.le hb.le y ∧
      RH.TwinObjects.Rel 1 X Y ∧ RH.HiggsTorus.higgsMass X = 4 ∧ RH.HiggsTorus.higgsMass Y = 4 ∧
      x.re = 0 ∧ y.re = 0 := by
  have unit : ∀ {c : ℚ} (hc : c < 0) {z : ℍ[ℚ, a, b]}, z * z = (c : ℍ[ℚ, a, b]) →
      ‖(√(-(c : ℝ)))⁻¹ • toReal ha.le hb.le z‖ = 1 := by
    intro c hc z hz
    have hpos : 0 < √(-(c : ℝ)) := Real.sqrt_pos.2 (by have : (c : ℝ) < 0 := by exact_mod_cast hc
                                                       linarith)
    have hn : ‖toReal ha.le hb.le z‖ = √(-(c : ℝ)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self, normSq_toReal,
        nrd_of_mul_self ha hb hc hz]
      push_cast; rfl
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hn, inv_mul_cancel₀ hpos.ne']
  obtain ⟨X, hX⟩ := RH.PatchGap.qu_surj (unit ha hx)
  obtain ⟨Y, hY⟩ := RH.PatchGap.qu_surj (unit hb hy)
  have hrel : RH.TwinObjects.Rel 1 X Y := by
    unfold RH.TwinObjects.Rel
    apply qu_injective
    rw [RH.PatchGap.qu_mul, RH.PatchGap.qu_mul, RH.PatchGap.qu_mul, cs_one, qu_negOne, hX, hY,
      smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul, hxy, map_neg, mul_comm (√(-(b : ℝ)))⁻¹,
      smul_neg, neg_one_mul, neg_neg]
  have mX := (RH.HiggsTorus.vortex_iff_heaviest X).1 ⟨Y, hrel⟩
  have mY := (RH.HiggsTorus.vortex_iff_heaviest Y).1 ⟨X, hrel.symm⟩
  have re0 : ∀ {c : ℚ} (hc : c < 0) (Z : SUN 2) (z : ℍ[ℚ, a, b]),
      RH.PatchGap.qu Z = (√(-(c : ℝ)))⁻¹ • toReal ha.le hb.le z → RH.HiggsTorus.higgsMass Z = 4 → z.re = 0 := by
    intro c hc Z z hZ hm
    have hpos : 0 < √(-(c : ℝ)) := Real.sqrt_pos.2 (by have : (c : ℝ) < 0 := by exact_mod_cast hc
                                                       linarith)
    have h1 : YMCentre.Compactified.halfReTr Z = 0 := by
      unfold RH.HiggsTorus.higgsMass at hm
      nlinarith [sq_nonneg (YMCentre.Compactified.halfReTr Z)]
    have h2 := RH.PatchGap.qu_re Z
    rw [hZ, h1, Quaternion.re_smul, toReal_re, smul_eq_mul] at h2
    have : ((z.re : ℚ) : ℝ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (inv_ne_zero hpos.ne')
      · exact h
    exact_mod_cast this
  exact ⟨X, Y, hX, hY, hrel, mX, mY, re0 ha X x hX mX, re0 hb Y y hY mY⟩

/-! ## 4. The instance: the curve `y² = x³ − x` at an inert prime -/

/-- **At a supersingular prime the CM unit and Frobenius are a centre-vortex pair.** At every prime `p ≡ 3 mod 4`, `p ≥ 5`,
over `κ` algebraically closed and algebraic over `𝔽_p`: Deuring's injective map `θ` of the endomorphism ring of `y² = x³ − x`
onto a maximal order of `(−1, −p)`, the quarter turn `ι` and Frobenius `π` (`ι² = −1`, `π² = −p`, `πι = −ιπ`), and
`X, Y ∈ SU(2)` with unit quaternions `θι` and `θπ/√p`, `XY = −YX`, both of Higgs mass `4`; and the trace of `θπ` is `0`.
No hypothesis: the FLT inputs are supplied by `RH.FltInputs`. -/
theorem frobenius_vortex (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp5 : 5 ≤ p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] :
    ∃ (Λ : Submodule ℤ ℍ[ℚ, -1, -(p : ℚ)])
      (θ : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ)) →+* ℍ[ℚ, -1, -(p : ℚ)])
      (ι π : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ))) (X Y : SUN 2),
      IsMaximalOrder Λ ∧ Function.Injective θ ∧ Set.range θ = (Λ : Set ℍ[ℚ, -1, -(p : ℚ)]) ∧
      ι * ι = -1 ∧ π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ))) ∧
      π * ι = -(ι * π) ∧
      RH.PatchGap.qu X = toReal (neg_nonpos.2 zero_le_one) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ ι) ∧
      RH.PatchGap.qu Y = (√(p : ℝ))⁻¹ • toReal (neg_nonpos.2 zero_le_one) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ π) ∧
      RH.TwinObjects.Rel 1 X Y ∧ RH.HiggsTorus.higgsMass X = 4 ∧ RH.HiggsTorus.higgsMass Y = 4 ∧
      (θ ι).re = 0 ∧ (θ π).re = 0 := by
  have hp : p.Prime := Fact.out
  have : (RH.OggShtuka.schCurve κ).IsElliptic := RH.OggShtuka.schCurve_isElliptic (p := p) (by omega)
  have hdef := RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family p hp hp4
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := RH.FltInputs.OggShtuka.deuringEnd_of_flt p κ _ _ hdef (RH.OggShtuka.schCurve κ)
    (RH.OggShtuka.schCurve_supersingular hp4)
  obtain ⟨ι, π, h1, h2, h3⟩ := RH.FltInputs.OggShtuka.schwarzschild_quaternion_algClosed p hp4 hp5 κ
  have ha : (-1 : ℚ) < 0 := by norm_num
  have hb : -(p : ℚ) < 0 := neg_neg_of_pos (by exact_mod_cast hp.pos)
  have hx : θ ι * θ ι = (((-1 : ℚ)) : ℍ[ℚ, -1, -(p : ℚ)]) := by
    rw [← map_mul, h1, map_neg, map_one]; simp
  have hy : θ π * θ π = ((-(p : ℚ) : ℚ) : ℍ[ℚ, -1, -(p : ℚ)]) := by
    rw [← map_mul, h2, map_neg, map_natCast, QuaternionAlgebra.coe_neg, QuaternionAlgebra.coe_natCast]
  have hxy : θ π * θ ι = -(θ ι * θ π) := by rw [← map_mul, h3, map_neg, map_mul]
  obtain ⟨X, Y, hX, hY, hrel, mX, mY, r1, r2⟩ := su2_pair_of_anticomm ha hb (θ ι) (θ π) hx hy hxy
  have e1 : √(-(((-1 : ℚ) : ℚ) : ℝ)) = 1 := by simp
  have e2 : (-(((-(p : ℚ)) : ℚ) : ℝ)) = (p : ℝ) := by push_cast; ring
  rw [e1, inv_one, one_smul] at hX
  rw [e2] at hY
  exact ⟨Λ, θ, ι, π, X, Y, hΛ, hθ, hθΛ, h1, h2, h3, hX, hY, hrel, mX, mY, r1, r2⟩

/-- **The twisted box with arithmetic holonomies.** With the CM unit and Frobenius of `y² = x³ − x` at `p ≡ 3 mod 4` as the two
holonomies of a plane box of side `L`, every field has step energy at least `4/L²` times its size: no zero mode. -/
theorem frobenius_twisted_box (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp5 : 5 ≤ p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] :
    ∃ (θ : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ)) →+* ℍ[ℚ, -1, -(p : ℚ)])
      (ι π : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ))) (X Y : SUN 2),
      Function.Injective θ ∧ ι * ι = -1 ∧
      π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ))) ∧ π * ι = -(ι * π) ∧
      RH.PatchGap.qu X = toReal (neg_nonpos.2 zero_le_one) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ ι) ∧
      RH.PatchGap.qu Y = (√(p : ℝ))⁻¹ • toReal (neg_nonpos.2 zero_le_one) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ π) ∧
      ∀ {L : ℕ}, 0 < L → ∀ (h : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℂ),
        (∀ m n, RH.HiggsTorus.field (h (m + L) n) (w (m + L) n) =
          RH.HiggsTorus.ad X (RH.HiggsTorus.field (h m n) (w m n))) →
        (∀ m n, RH.HiggsTorus.field (h m (n + L)) (w m (n + L)) =
          RH.HiggsTorus.ad Y (RH.HiggsTorus.field (h m n) (w m n))) →
        4 / (L : ℝ) ^ 2 * ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, ‖RH.HiggsTorus.field (h m n) (w m n)‖ ^ 2 ≤
          ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L,
            (‖RH.HiggsTorus.field (h (m + 1) n) (w (m + 1) n) - RH.HiggsTorus.field (h m n) (w m n)‖ ^ 2 +
              ‖RH.HiggsTorus.field (h m (n + 1)) (w m (n + 1)) - RH.HiggsTorus.field (h m n) (w m n)‖ ^ 2) := by
  obtain ⟨-, θ, ι, π, X, Y, -, hθ, -, h1, h2, h3, hX, hY, hrel, -⟩ := frobenius_vortex p hp4 hp5 κ
  exact ⟨θ, ι, π, X, Y, hθ, h1, h2, h3, hX, hY, fun hL h w e1 e2 => RH.HiggsTorus.twisted_box_gap hrel hL h w e1 e2⟩

/-! ## 5. The flux corner: `y² = x³ + 1` at `p ≡ 2 mod 3` -/

/-- **The flux corner gives a vortex pair too, and its third turn does not.** At `p ≡ 2 mod 3`, `p ≥ 5`: Deuring's `θ` into
`(−3, −p)`, the third turn `ρ` and Frobenius `π` of `y² = x³ + 1`; `I = 2ρ + 1` and `π` give `X, Y ∈ SU(2)` with unit
quaternions `θI/√3`, `θπ/√p`, `XY = −YX`, both of Higgs mass `4`; and `θρ` itself is a unit quaternion `R` of Higgs
mass `3`, so the third turn has no vortex partner. -/
theorem flux_vortex (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 2) (hp5 : 5 ≤ p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] :
    ∃ (θ : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.fluxE κ)) →+* ℍ[ℚ, -3, -(p : ℚ)])
      (ρ π : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.fluxE κ))) (X Y R : SUN 2),
      Function.Injective θ ∧ ρ * ρ * ρ = 1 ∧ ρ * ρ + ρ + 1 = 0 ∧
      π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.fluxE κ))) ∧ π * ρ = ρ * ρ * π ∧
      RH.PatchGap.qu X = (√3)⁻¹ • toReal (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ (2 * ρ + 1)) ∧
      RH.PatchGap.qu Y = (√(p : ℝ))⁻¹ • toReal (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ π) ∧
      RH.TwinObjects.Rel 1 X Y ∧ RH.HiggsTorus.higgsMass X = 4 ∧ RH.HiggsTorus.higgsMass Y = 4 ∧ (θ π).re = 0 ∧
      RH.PatchGap.qu R = toReal (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ ρ) ∧
      RH.HiggsTorus.higgsMass R = 3 ∧ ¬ ∃ Z, RH.TwinObjects.Rel 1 R Z := by
  have hp : p.Prime := Fact.out
  have : (RH.OggShtuka.fluxE κ).IsElliptic := RH.OggShtuka.fluxE_isElliptic (p := p) (by omega) (by omega)
  have hdef := RH.CdData.isDefiniteRamifiedExactlyAt_neg_three_family p hp hp3 (by omega)
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := RH.FltInputs.OggShtuka.deuringEnd_of_flt p κ _ _ hdef (RH.OggShtuka.fluxE κ)
    (RH.OggShtuka.fluxE_supersingular hp3 (by omega))
  obtain ⟨ρ, π, r3, r2, h2, hπρ, hI, hπI⟩ := RH.FltInputs.OggShtuka.flux_quaternion_algClosed p hp3 hp5 κ
  have ha : (-3 : ℚ) < 0 := by norm_num
  have hb : -(p : ℚ) < 0 := neg_neg_of_pos (by exact_mod_cast hp.pos)
  have hx : θ (2 * ρ + 1) * θ (2 * ρ + 1) = (((-3 : ℚ)) : ℍ[ℚ, -3, -(p : ℚ)]) := by
    rw [← map_mul, hI, map_neg, map_ofNat]; simp
  have hy : θ π * θ π = ((-(p : ℚ) : ℚ) : ℍ[ℚ, -3, -(p : ℚ)]) := by
    rw [← map_mul, h2, map_neg, map_natCast, QuaternionAlgebra.coe_neg, QuaternionAlgebra.coe_natCast]
  have hxy : θ π * θ (2 * ρ + 1) = -(θ (2 * ρ + 1) * θ π) := by rw [← map_mul, hπI, map_neg, map_mul]
  obtain ⟨X, Y, hX, hY, hrel, mX, mY, rI, rπ⟩ := su2_pair_of_anticomm ha hb _ _ hx hy hxy
  have e1 : (-(((-3 : ℚ) : ℚ) : ℝ)) = 3 := by push_cast; ring
  have e2 : (-(((-(p : ℚ)) : ℚ) : ℝ)) = (p : ℝ) := by push_cast; ring
  rw [e1] at hX
  rw [e2] at hY
  -- the third turn
  have hn : nrd (θ ρ) = 1 := by
    have e := congrArg nrd (congrArg θ r3)
    rw [map_mul, map_mul, map_one, RH.CdBalance.nrd_mul, RH.CdBalance.nrd_mul, nrd_one] at e
    have h0 := RH.OggShtuka.nrd_nonneg ha hb (θ ρ)
    have hf : (nrd (θ ρ) - 1) * (nrd (θ ρ) ^ 2 + nrd (θ ρ) + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 hf with h | h
    · linarith
    · nlinarith
  have hre : (θ ρ).re = -1 / 2 := by
    have e : (θ (2 * ρ + 1)).re = 2 * (θ ρ).re + 1 := by
      rw [map_add, map_mul, map_ofNat, map_one]; simp
    rw [rI] at e; linarith
  have hu : ‖toReal (a := -3) (b := -(p : ℚ)) (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ ρ)‖ = 1 := by
    have h := normSq_toReal (a := -3) (b := -(p : ℚ)) (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ ρ)
    rw [hn, Quaternion.normSq_eq_norm_mul_self] at h
    push_cast at h
    nlinarith [norm_nonneg (toReal (a := -3) (b := -(p : ℚ)) (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg p)) (θ ρ))]
  obtain ⟨R, hR⟩ := RH.PatchGap.qu_surj hu
  have mR : RH.HiggsTorus.higgsMass R = 3 := by
    have h := RH.PatchGap.qu_re R
    rw [hR, toReal_re, hre] at h
    unfold RH.HiggsTorus.higgsMass
    rw [← h]; norm_num
  refine ⟨θ, ρ, π, X, Y, R, hθ, r3, r2, h2, hπρ, hX, hY, hrel, mX, mY, rπ, hR, mR, fun hZ => ?_⟩
  have := (RH.HiggsTorus.vortex_iff_heaviest R).1 hZ
  rw [mR] at this; norm_num at this

end RH.VortexJoins

#print axioms RH.VortexJoins.toReal
#print axioms RH.VortexJoins.qu_injective
#print axioms RH.VortexJoins.su2_pair_of_anticomm
#print axioms RH.VortexJoins.frobenius_vortex
#print axioms RH.VortexJoins.frobenius_twisted_box
#print axioms RH.VortexJoins.flux_vortex
