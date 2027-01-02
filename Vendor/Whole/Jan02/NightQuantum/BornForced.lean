import Vendor.Whole.Jan01.ThesisCh11.Bounds
import Vendor.Whole.Jan02.NightQuantum.NoSignalling

/-!
# Born's rule is forced once the chances of exclusive outcomes add (Busch's theorem)

**Tom's idea** (derivation chain, T.9c.7; thesis, chapter 11, §11.2): `P = |ψ|²` is forced and not put in.

An outcome of a measurement is an effect: a matrix `E` with `0 ≤ E ≤ 1`. A rule `f` gives each effect a chance. It is asked for three things (`Chances`): no chance is below 0; the chance that something happens is 1; and **the chances of exclusive outcomes add**, `f (E + F) = f E + f F` whenever `E + F ≤ 1`. Nothing is asked about waves, sums of waves, or squares.

* **`born_forced`**: then there is exactly one state `ρ`, with `ρ ≥ 0` and `tr ρ = 1`, such that `f E = tr (ρ E)` for every effect.
* **`born_square`**: and if the rule is sure of `ψ`, that is `f |ψ⟩⟨ψ| = 1`, then the chance of `m` is `|⟨m|ψ⟩|²`.
* **`near_rule`**: on two systems the chances of what is done at the near one are those of `near ρ` (`RH.NightQuantum.NoSignalling.near_sees`), whatever the far one is.

**Whose theorem.** It is Busch's (2003), and not Gleason's: it asks that the chances add on **all** effects, and not on projections only. For that it is true for one qubit too, where Gleason's is false. So "forced" is true from "the chances of exclusive outcomes add" on effects, and from nothing less here.

**What was there**, used by name: `RH.ThesisCh11.Bounds.trace_form`, `born_quadratic`, `born_pure`. They begin with a measure that is linear on all matrices. Here that is proved.

**What it teaches.** The square comes from the adding. A rule for chances that is not the square of the wave has to break the adding of chances somewhere.

**Triviality check.** A bounded function that adds on an interval is a straight line (`line`); effects span the Hermitian matrices, so the rule extends in one way (`ext_add`, `ext_smul`). The rest is the trace form.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.BornForced

open Matrix Complex Finset
open scoped Kronecker ComplexConjugate ComplexOrder

/-! ## A bounded function that adds is a line -/

/-- **A function that is never negative on `[0, 1]` and adds there is a straight line.** -/
theorem line {g : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ g t) (ha : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → g (s + t) = g s + g t) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    g t = t * g 1 := by
  have le : ∀ r, 0 ≤ r → r ≤ 1 → g r ≤ g 1 := fun r r0 r1 => by
    have h := ha r (1 - r) r0 (by linarith) (by linarith)
    rw [add_sub_cancel] at h
    linarith [h0 (1 - r) (by linarith) (by linarith)]
  have c0 : 0 ≤ g 1 := h0 1 zero_le_one le_rfl
  have step : ∀ N : ℕ, ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ g r - r * g 1 = N * (g t - t * g 1) := fun N => by
    induction N with
    | zero =>
      have z := ha 0 0 le_rfl le_rfl (by norm_num)
      rw [add_zero] at z
      exact ⟨0, le_rfl, zero_le_one, by push_cast; linarith⟩
    | succ N ih =>
      obtain ⟨r, r0, r1, e⟩ := ih
      by_cases h : r + t ≤ 1
      · exact ⟨r + t, by linarith, h, by rw [ha r t r0 t0 h]; push_cast; linarith⟩
      · have a1 := ha (r - (1 - t)) (1 - t) (by linarith) (by linarith) (by linarith)
        have a2 := ha t (1 - t) t0 (by linarith) (by linarith)
        rw [sub_add_cancel] at a1
        rw [add_sub_cancel] at a2
        exact ⟨r - (1 - t), by linarith, by linarith, by push_cast; linarith⟩
  have small : ∀ N : ℕ, N * |g t - t * g 1| ≤ g 1 := fun N => by
    obtain ⟨r, r0, r1, e⟩ := step N
    rw [← abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), ← abs_mul, ← e, abs_le]
    have := h0 r r0 r1
    have := le r r0 r1
    have : r * g 1 ≤ g 1 := by nlinarith
    have : 0 ≤ r * g 1 := mul_nonneg r0 c0
    constructor <;> linarith
  by_contra hne
  have p : 0 < |g t - t * g 1| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (g 1 / |g t - t * g 1|)
  rw [div_lt_iff₀ p] at hN
  linarith [small N]

/-! ## Effects and chances -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **An effect**: an outcome of a measurement, `0 ≤ E ≤ 1`. -/
def Effect (E : Matrix n n ℂ) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

/-- **A rule for chances**: never below 0, sure that something happens, and adding on exclusive outcomes. -/
structure Chances (f : Matrix n n ℂ → ℝ) : Prop where
  nonneg : ∀ E, Effect E → 0 ≤ f E
  sure : f 1 = 1
  adds : ∀ E F, Effect E → Effect F → Effect (E + F) → f (E + F) = f E + f F

theorem psd_smul {A : Matrix n n ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : (t • A).PosSemidef := by
  have h := hA.smul (α := ℂ) (a := (t : ℂ)) (by exact_mod_cast ht)
  have e : (t : ℂ) • A = t • A := by ext i j; simp
  rwa [e] at h

theorem effect_one : Effect (1 : Matrix n n ℂ) := ⟨PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero⟩

/-- A mixture of two effects is an effect. -/
theorem effect_mix {E F : Matrix n n ℂ} (hE : Effect E) (hF : Effect F) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : Effect (s • E + (1 - s) • F) := by
  refine ⟨(psd_smul hE.1 s0).add (psd_smul hF.1 (by linarith)), ?_⟩
  have e : (1 : Matrix n n ℂ) - (s • E + (1 - s) • F) = s • (1 - E) + (1 - s) • (1 - F) := by module
  rw [e]
  exact (psd_smul hE.2 s0).add (psd_smul hF.2 (by linarith))

theorem effect_zero : Effect (0 : Matrix n n ℂ) := ⟨PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one⟩

theorem effect_smul {E : Matrix n n ℂ} (hE : Effect E) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : Effect (s • E) := by
  have h := effect_mix hE effect_zero s0 s1
  rwa [smul_zero, add_zero] at h

section Rule

variable {f : Matrix n n ℂ → ℝ} (hf : Chances f)

include hf

/-- The chance of a part of an effect. -/
theorem f_smul {E : Matrix n n ℂ} (hE : Effect E) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : f (s • E) = s * f E := by
  have h := line (g := fun t => f (t • E)) (fun t t0 t1 => hf.nonneg _ (effect_smul hE t0 t1)) (fun a b a0 b0 ab => by
    show f ((a + b) • E) = _
    rw [add_smul]
    exact hf.adds _ _ (effect_smul hE a0 (by linarith)) (effect_smul hE b0 (by linarith)) (by rw [← add_smul]; exact effect_smul hE (by linarith) ab)) s0 s1
  simpa using h

/-- **The chance of a mixture is the mixture of the chances.** -/
theorem f_mix {E F : Matrix n n ℂ} (hE : Effect E) (hF : Effect F) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : f (s • E + (1 - s) • F) = s * f E + (1 - s) * f F := by
  rw [hf.adds _ _ (effect_smul hE s0 s1) (effect_smul hF (by linarith) (by linarith)) (effect_mix hE hF s0 s1), f_smul hf hE s0 s1, f_smul hf hF (by linarith) (by linarith)]

end Rule

/-! ## The rule on all Hermitian matrices -/

/-- `a` lies between `−r` and `r`. -/
def Within (r : ℝ) (a : Matrix n n ℂ) : Prop := (r • (1 : Matrix n n ℂ) - a).PosSemidef ∧ (r • (1 : Matrix n n ℂ) + a).PosSemidef

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Every Hermitian matrix lies between two numbers. -/
theorem exists_within {a : Matrix n n ℂ} (ha : a.IsHermitian) : ∃ r : ℝ, 0 < r ∧ Within r a := by
  have hs : IsSelfAdjoint a := ha
  have h1 := Matrix.le_iff.1 (IsSelfAdjoint.le_algebraMap_norm_self hs)
  have h2 := Matrix.le_iff.1 (IsSelfAdjoint.neg_algebraMap_norm_le_self hs)
  rw [Algebra.algebraMap_eq_smul_one] at h1 h2
  refine ⟨‖a‖ + 1, by positivity, ?_, ?_⟩
  · have e : (‖a‖ + 1) • (1 : Matrix n n ℂ) - a = (‖a‖ • 1 - a) + 1 := by module
    rw [e]; exact h1.add PosSemidef.one
  · have e : (‖a‖ + 1) • (1 : Matrix n n ℂ) + a = (a - -(‖a‖ • 1)) + 1 := by module
    rw [e]; exact h2.add PosSemidef.one

/-- The effect that stands for `a`: `½ + a/2r`. -/
def shift (r : ℝ) (a : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℝ) • (1 : Matrix n n ℂ) + (1 / (2 * r)) • a

theorem effect_shift {r : ℝ} (hr : 0 < r) {a : Matrix n n ℂ} (h : Within r a) : Effect (shift r a) := by
  have hn : 0 ≤ 1 / (2 * r) := by positivity
  have k : 1 / (2 * r) * r = 1 / 2 := by field_simp
  constructor
  · have e : shift r a = (1 / (2 * r)) • (r • (1 : Matrix n n ℂ) + a) := by rw [shift, smul_add, smul_smul, k]
    rw [e]; exact psd_smul h.2 hn
  · have e : 1 - shift r a = (1 / (2 * r)) • (r • (1 : Matrix n n ℂ) - a) := by rw [shift, smul_sub, smul_smul, k]; module
    rw [e]; exact psd_smul h.1 hn

/-- What the rule gives to `a` when it is read through the bound `r`. -/
def val (f : Matrix n n ℂ → ℝ) (r : ℝ) (a : Matrix n n ℂ) : ℝ := 2 * r * f (shift r a) - r

theorem within_mono {r r' : ℝ} (h : r ≤ r') {a : Matrix n n ℂ} (ha : Within r a) : Within r' a := by
  have p := psd_smul (PosSemidef.one (n := n) (R := ℂ)) (sub_nonneg.2 h)
  constructor
  · have e : r' • (1 : Matrix n n ℂ) - a = (r • 1 - a) + (r' - r) • 1 := by module
    rw [e]; exact ha.1.add p
  · have e : r' • (1 : Matrix n n ℂ) + a = (r • 1 + a) + (r' - r) • 1 := by module
    rw [e]; exact ha.2.add p

open Classical in
/-- **The rule on a Hermitian matrix.** -/
def ext (f : Matrix n n ℂ → ℝ) (a : Matrix n n ℂ) : ℝ := if h : ∃ r : ℝ, 0 < r ∧ Within r a then val f h.choose a else 0

section Rule

variable {f : Matrix n n ℂ → ℝ} (hf : Chances f)

include hf

theorem f_half : f ((1 / 2 : ℝ) • 1) = 1 / 2 := by rw [f_smul hf effect_one (by norm_num) (by norm_num), hf.sure, mul_one]

omit hf in
theorem effect_half : Effect ((1 / 2 : ℝ) • (1 : Matrix n n ℂ)) := effect_smul effect_one (by norm_num) (by norm_num)

/-- The value does not depend on the bound. -/
theorem val_mono {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') {a : Matrix n n ℂ} (ha : Within r a) : val f r' a = val f r a := by
  have hr' : 0 < r' := hr.trans_le h
  have s0 : 0 ≤ r / r' := by positivity
  have s1 : r / r' ≤ 1 := (div_le_one hr').2 h
  have e : shift r' a = (r / r') • shift r a + (1 - r / r') • ((1 / 2 : ℝ) • 1) := by
    have k : r / r' * (1 / (2 * r)) = 1 / (2 * r') := by field_simp
    rw [shift, shift, ← k]
    module
  rw [val, val, e, f_mix hf (effect_shift hr ha) effect_half s0 s1, f_half hf]
  field_simp; ring

theorem ext_eq {r : ℝ} (hr : 0 < r) {a : Matrix n n ℂ} (ha : Within r a) : ext f a = val f r a := by
  have h : ∃ r : ℝ, 0 < r ∧ Within r a := ⟨r, hr, ha⟩
  rw [ext, dif_pos h]
  obtain ⟨c0, cw⟩ := h.choose_spec
  rcases le_total r h.choose with l | l
  · exact val_mono hf hr l ha
  · exact (val_mono hf c0 l cw).symm

/-- **The extended rule adds.** -/
theorem ext_add {a b : Matrix n n ℂ} (ha : a.IsHermitian) (hb : b.IsHermitian) : ext f (a + b) = ext f a + ext f b := by
  obtain ⟨r, hr, wa⟩ := exists_within ha
  obtain ⟨r', hr', wb⟩ := exists_within hb
  have wa' : Within (r + r') a := within_mono (by linarith) wa
  have wb' : Within (r + r') b := within_mono (by linarith) wb
  have hR : 0 < r + r' := by linarith
  generalize r + r' = R at wa' wb' hR
  have w : Within (2 * R) (a + b) := by
    constructor
    · have e : (2 * R) • (1 : Matrix n n ℂ) - (a + b) = (R • 1 - a) + (R • 1 - b) := by module
      rw [e]; exact wa'.1.add wb'.1
    · have e : (2 * R) • (1 : Matrix n n ℂ) + (a + b) = (R • 1 + a) + (R • 1 + b) := by module
      rw [e]; exact wa'.2.add wb'.2
  have e : shift (2 * R) (a + b) = (1 / 2 : ℝ) • shift R a + (1 - 1 / 2 : ℝ) • shift R b := by
    have k : (1 / 2 : ℝ) * (1 / (2 * R)) = 1 / (2 * (2 * R)) := by field_simp
    rw [shift, shift, shift, ← k]
    module
  rw [ext_eq hf (by linarith) w, ext_eq hf hR wa', ext_eq hf hR wb', val, e, f_mix hf (effect_shift hR wa') (effect_shift hR wb') (by norm_num) (by norm_num), val, val]
  ring

theorem ext_zero : ext f (0 : Matrix n n ℂ) = 0 := by
  have h := ext_add hf (isHermitian_zero (n := n) (α := ℂ)) isHermitian_zero
  rw [add_zero] at h
  linarith

theorem ext_pos_smul {a : Matrix n n ℂ} (ha : a.IsHermitian) {t : ℝ} (ht : 0 ≤ t) : ext f (t • a) = t * ext f a := by
  obtain ⟨r, hr, w⟩ := exists_within ha
  have hT : 0 < (t + 1) * r := by positivity
  have p := psd_smul (PosSemidef.one (n := n) (R := ℂ)) hr.le
  have w' : Within ((t + 1) * r) (t • a) := by
    constructor
    · have e : ((t + 1) * r) • (1 : Matrix n n ℂ) - t • a = t • (r • 1 - a) + r • 1 := by module
      rw [e]; exact (psd_smul w.1 ht).add p
    · have e : ((t + 1) * r) • (1 : Matrix n n ℂ) + t • a = t • (r • 1 + a) + r • 1 := by module
      rw [e]; exact (psd_smul w.2 ht).add p
  have s0 : 0 ≤ t / (t + 1) := by positivity
  have s1 : t / (t + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have e : shift ((t + 1) * r) (t • a) = (t / (t + 1)) • shift r a + (1 - t / (t + 1)) • ((1 / 2 : ℝ) • 1) := by
    have k : t / (t + 1) * (1 / (2 * r)) = 1 / (2 * ((t + 1) * r)) * t := by field_simp
    rw [shift, shift, smul_smul, ← k]
    module
  rw [ext_eq hf hT w', ext_eq hf hr w, val, val, e, f_mix hf (effect_shift hr w) effect_half s0 s1, f_half hf]
  have : t + 1 ≠ 0 := by positivity
  field_simp; ring

/-- **The extended rule is a straight line along every Hermitian matrix.** -/
theorem ext_smul {a : Matrix n n ℂ} (ha : a.IsHermitian) (t : ℝ) : ext f (t • a) = t * ext f a := by
  rcases le_total 0 t with h | h
  · exact ext_pos_smul hf ha h
  · have hh : ∀ s : ℝ, (s • a).IsHermitian := fun s => by
      rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, ha]
    have k := ext_add hf (hh t) (hh (-t))
    rw [← add_smul, add_neg_cancel, zero_smul, ext_zero hf, ext_pos_smul hf ha (neg_nonneg.2 h)] at k
    linarith

/-- On effects it is the rule. -/
theorem ext_effect {E : Matrix n n ℂ} (hE : Effect E) : ext f E = f E := by
  have w : Within 1 E := ⟨by rw [one_smul]; exact hE.2, by rw [one_smul]; exact PosSemidef.one.add hE.1⟩
  have e : shift 1 E = (1 / 2 : ℝ) • E + (1 - 1 / 2 : ℝ) • 1 := by rw [shift]; module
  rw [ext_eq hf one_pos w, val, e, f_mix hf hE effect_one (by norm_num) (by norm_num), hf.sure]
  ring

/-- It is never negative on a positive matrix. -/
theorem ext_nonneg {a : Matrix n n ℂ} (ha : a.PosSemidef) : 0 ≤ ext f a := by
  obtain ⟨r, hr, w⟩ := exists_within ha.1
  have hE : Effect (r⁻¹ • a) := ⟨psd_smul ha (by positivity), by
    have e : 1 - r⁻¹ • a = r⁻¹ • (r • (1 : Matrix n n ℂ) - a) := by rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [e]; exact psd_smul w.1 (by positivity)⟩
  have h := ext_smul hf ha.1 r⁻¹
  rw [ext_effect hf hE] at h
  have := hf.nonneg _ hE
  rw [h] at this
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this

/-! ## The state -/

omit [Fintype n] [DecidableEq n] hf in
/-- The Hermitian part. -/
theorem herm_part (X : Matrix n n ℂ) : ((1 / 2 : ℝ) • (X + Xᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

/-- The rule on the Hermitian part of any matrix, linear over `ℝ`. -/
def realPart : Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun X := ext f ((1 / 2 : ℝ) • (X + Xᴴ))
  map_add' X Y := by
    rw [← ext_add hf (herm_part X) (herm_part Y), conjTranspose_add]
    congr 1; module
  map_smul' t X := by
    rw [RingHom.id_apply, smul_eq_mul, ← ext_smul hf (herm_part X), conjTranspose_smul, star_trivial]
    congr 1; module

/-- **The rule on all matrices, linear over `ℂ`.** -/
def measure : Matrix n n ℂ →ₗ[ℂ] ℂ := Module.Dual.extendRCLike (realPart hf)

theorem measure_herm {a : Matrix n n ℂ} (ha : a.IsHermitian) : measure hf a = (ext f a : ℂ) := by
  have h1 : realPart hf a = ext f a := by
    show ext f ((1 / 2 : ℝ) • (a + aᴴ)) = _
    rw [ha]; congr 1; module
  have h2 : realPart hf ((RCLike.I : ℂ) • a) = 0 := by
    show ext f ((1 / 2 : ℝ) • ((RCLike.I : ℂ) • a + ((RCLike.I : ℂ) • a)ᴴ)) = 0
    rw [conjTranspose_smul, ha]
    have : (RCLike.I : ℂ) • a + star (RCLike.I : ℂ) • a = 0 := by rw [← add_smul]; simp
    rw [this, smul_zero, ext_zero hf]
  rw [measure, Module.Dual.extendRCLike_apply, h1, h2]
  simp

/-- The state of the rule is positive. -/
theorem density_pos : (RH.ThesisCh11.Bounds.density (measure hf)).PosSemidef := by
  have q : ∀ v : n → ℂ, star v ⬝ᵥ (RH.ThesisCh11.Bounds.density (measure hf) *ᵥ v) = (ext f (vecMulVec v (star v)) : ℂ) := fun v => by
    rw [← (RH.ThesisCh11.Bounds.born_quadratic (measure hf) v).1, measure_herm hf (posSemidef_vecMulVec_self_star v).1]
  have hm : ∀ X, measure hf Xᴴ = conj (measure hf X) := fun X => by
    rw [measure, Module.Dual.extendRCLike_apply, Module.Dual.extendRCLike_apply]
    have h1 : realPart hf Xᴴ = realPart hf X := by
      show ext f _ = ext f _
      rw [conjTranspose_conjTranspose, add_comm]
    have h2 : realPart hf ((RCLike.I : ℂ) • Xᴴ) = -realPart hf ((RCLike.I : ℂ) • X) := by
      rw [← map_neg]
      show ext f _ = ext f _
      congr 2
      rw [conjTranspose_neg, conjTranspose_smul, conjTranspose_smul, conjTranspose_conjTranspose]
      have : star (RCLike.I : ℂ) = -RCLike.I := by simp
      rw [this]; module
    rw [h1, h2]
    simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    rw [conjTranspose_apply]
    show star (measure hf (Matrix.single i j 1)) = measure hf (Matrix.single j i 1)
    rw [Complex.star_def, ← hm]
    congr 1
    ext k l
    simp [Matrix.single_apply, and_comm]
  · rw [q]
    exact_mod_cast ext_nonneg hf (posSemidef_vecMulVec_self_star v)

/-- **Born's rule is forced**: a rule for chances that adds on exclusive outcomes is `tr (ρ E)`, for exactly one state `ρ`. -/
theorem born_forced : ∃! ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ E, Effect E → f E = (ρ * E).trace.re := by
  have val : ∀ E, Effect E → ((f E : ℝ) : ℂ) = (RH.ThesisCh11.Bounds.density (measure hf) * E).trace := fun E hE => by
    rw [← RH.ThesisCh11.Bounds.trace_form, measure_herm hf hE.1.1, ext_effect hf hE]
  refine ⟨RH.ThesisCh11.Bounds.density (measure hf), ⟨density_pos hf, ?_, fun E hE => ?_⟩, ?_⟩
  · have h := val 1 effect_one
    rw [hf.sure, Matrix.mul_one] at h
    rw [← h]; simp
  · rw [← val E hE, ofReal_re]
  · rintro σ ⟨σp, σ1, hσ⟩
    obtain ⟨r, hr, w⟩ := exists_within (σp.1.sub (density_pos hf).1)
    set D := σ - RH.ThesisCh11.Bounds.density (measure hf) with hD
    have dh : D.IsHermitian := σp.1.sub (density_pos hf).1
    have hs := effect_shift hr w
    have e1 := hσ _ hs
    have e2 := congrArg Complex.re (val _ hs)
    rw [ofReal_re] at e2
    have e3 : (D * shift r D).trace.re = 0 := by rw [hD, Matrix.sub_mul, trace_sub, sub_re, ← hD, ← e1, ← e2, sub_self]
    have t0 : D.trace = 0 := by
      have h := val 1 effect_one
      rw [hf.sure, Matrix.mul_one] at h
      rw [hD, trace_sub, σ1, ← h]; simp
    have e4 : (D * shift r D).trace = ((1 / (2 * r) : ℝ) : ℂ) * (D * D).trace := by
      rw [shift, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_smul, t0, smul_zero, zero_add, real_smul]
    rw [e4, re_ofReal_mul] at e3
    have e5 : (D * D).trace.re = 0 := (mul_eq_zero.1 e3).resolve_left (by positivity)
    have p : 0 ≤ (Dᴴ * D).trace := (posSemidef_conjTranspose_mul_self D).trace_nonneg
    rw [dh] at p
    have e6 : (Dᴴ * D).trace = 0 := by
      rw [dh]; exact Complex.ext e5 (Complex.le_def.1 p).2.symm
    exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 e6)

end Rule

/-! ## The square -/

/-- The projection on a unit vector is an effect. -/
theorem effect_unit {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) : Effect (vecMulVec v (star v)) := by
  refine ⟨posSemidef_vecMulVec_self_star v, ?_⟩
  have pp : vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v) := by rw [vecMulVec_mul_vecMulVec, hv, one_smul]
  have h : 1 - vecMulVec v (star v) = (1 - vecMulVec v (star v))ᴴ * (1 - vecMulVec v (star v)) := by
    rw [conjTranspose_sub, conjTranspose_one, (posSemidef_vecMulVec_self_star v).1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, pp, sub_self, sub_zero]
  rw [h]; exact posSemidef_conjTranspose_mul_self _

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem psd_factor {ρ : Matrix n n ℂ} (h : ρ.PosSemidef) : ∃ R : Matrix n n ℂ, ρ = Rᴴ * R := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg

/-- **A rule that is sure of `ψ` gives `m` the chance `|⟨m|ψ⟩|²`.** -/
theorem born_square {f : Matrix n n ℂ → ℝ} (hf : Chances f) {ψ m : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hm : star m ⬝ᵥ m = 1)
    (h1 : f (vecMulVec ψ (star ψ)) = 1) : f (vecMulVec m (star m)) = normSq (star m ⬝ᵥ ψ) := by
  obtain ⟨ρ, ⟨ρp, ρ1, hρ⟩, -⟩ := born_forced hf
  set P := vecMulVec ψ (star ψ) with hP
  have Pp : P * P = P := by rw [hP, vecMulVec_mul_vecMulVec, hψ, one_smul]
  have Ph : Pᴴ = P := (posSemidef_vecMulVec_self_star ψ).1
  obtain ⟨R, hR⟩ : ∃ R : Matrix n n ℂ, ρ = Rᴴ * R := psd_factor ρp
  have Qh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, Ph]
  have QQ : (1 - P) * (1 - P) = 1 - P := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Pp, sub_self, sub_zero]
  have t : ((R * (1 - P))ᴴ * (R * (1 - P))).trace = (ρ * (1 - P)).trace := by
    rw [conjTranspose_mul, Qh, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, QQ, ← Matrix.mul_assoc, ← hR]
  have tz : (ρ * (1 - P)).trace.re = 0 := by
    have := hρ _ (effect_unit hψ)
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, ρ1, sub_re, one_re, ← this, h1, sub_self]
  have z : ((R * (1 - P))ᴴ * (R * (1 - P))).trace = 0 := by
    have p : 0 ≤ ((R * (1 - P))ᴴ * (R * (1 - P))).trace := (posSemidef_conjTranspose_mul_self _).trace_nonneg
    exact Complex.ext (by rw [t]; exact tz) (Complex.le_def.1 p).2.symm
  have r0 := trace_conjTranspose_mul_self_eq_zero_iff.1 z
  have ρP : ρ * P = ρ := by
    have : ρ * (1 - P) = 0 := by rw [hR, Matrix.mul_assoc, r0, Matrix.mul_zero]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have Pρ : P * ρ = ρ := by
    have := congrArg conjTranspose ρP
    rwa [conjTranspose_mul, Ph, ρp.1] at this
  have k : ρ = (star ψ ⬝ᵥ (ρ *ᵥ ψ)) • P := by
    conv_lhs => rw [← Pρ, ← ρP]
    rw [hP, mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have c1 : star ψ ⬝ᵥ (ρ *ᵥ ψ) = 1 := by
    have := congrArg Matrix.trace k
    rw [ρ1, trace_smul, hP, trace_vecMulVec, dotProduct_comm ψ (star ψ), hψ, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [c1, one_smul] at k
  rw [hρ _ (effect_unit hm), k, RH.ThesisCh11.Bounds.born_pure, ofReal_re]

/-! ## Two systems -/

/-- **What is done at the near system has the chances of `near ρ`**, whatever the far system is. -/
theorem near_rule {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {f : Matrix (A × B) (A × B) ℂ → ℝ} (hf : Chances f) :
    ∃ ρ : Matrix (A × B) (A × B) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ E : Matrix A A ℂ, Effect E → f (E ⊗ₖ (1 : Matrix B B ℂ)) = (NoSignalling.near ρ * E).trace.re := by
  obtain ⟨ρ, ⟨ρp, ρ1, hρ⟩, -⟩ := born_forced hf
  refine ⟨ρ, ρp, ρ1, fun E hE => ?_⟩
  have h : Effect (E ⊗ₖ (1 : Matrix B B ℂ)) := ⟨hE.1.kronecker PosSemidef.one, by
    have e : (1 : Matrix (A × B) (A × B) ℂ) - E ⊗ₖ (1 : Matrix B B ℂ) = (1 - E) ⊗ₖ (1 : Matrix B B ℂ) := by
      rw [← one_kronecker_one (m := A) (n := B)]; ext ⟨a, b⟩ ⟨a', b'⟩; simp only [Matrix.sub_apply, kroneckerMap_apply]; ring
    rw [e]; exact hE.2.kronecker PosSemidef.one⟩
  rw [hρ _ h, trace_mul_comm, NoSignalling.near_sees, trace_mul_comm]

end RH.NightQuantum.BornForced

#print axioms RH.NightQuantum.BornForced.line
#print axioms RH.NightQuantum.BornForced.born_forced
#print axioms RH.NightQuantum.BornForced.born_square
#print axioms RH.NightQuantum.BornForced.near_rule
