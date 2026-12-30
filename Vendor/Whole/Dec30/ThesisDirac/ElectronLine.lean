import Vendor.Whole.Dec30.ThesisDirac.OneWilson
import Vendor.Nov03.FillM8
import Vendor.Whole.Dec29.ThesisCh14.EveryLevel
import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Definitions.Def_RH_Lattice_OrderLadder
import Definitions.Def_RH_Lattice_CoxeterFrobenius

/-!
# The electron's line at 197 on the one operator, and every other level

Tom, 2026-12-30: "Wire Wilson in". Fifteenth file of the folder. Most files before it in this folder read the golden pair of the network at 167 as the electron's two hands. The thesis puts the electron at 197.

**Where it was.** Tom's notes on chapter 10: `review_checks_2026-10-02/qed_electron_orbita_level_contract_audit.md` (no map that keeps the step at 2 carries the golden pair of 167 to the levels 197, 263 or 349) and `e197_charged_projector_audit.md` (at 197 there is one line with whole numbers besides light, where the step at 2 is `−2`; it is the line of the curve `y² + y = x³ − 5x + 4`, and the note proposes it for the electron and leaves
the function of the step that is its mass open). In Lean: the certified table and Ramanujan's bound at 197 (`RH.FillM8.c197`, `r197`, `BrandtCert.ramanujan_sq_vendored`, `ihara_rh_vendored`), and Ramanujan's bound at every prime level (`RH.FltInputs.ramanujan_every_level`, `RH.ThesisCh14.graph_rh_every_level`). `OneWilson.lean` holds for every reversible network, so it takes them all.

* `net`: the network of a certified level. **`zeta_level`**, `rest_level`, `zeta_family`, **`rest_every_level`**: at every certified level, and at every prime level but 2, a wave of the one operator at rest can only change by `1`, `½` or `2` in a step of time, the values of light, or by something of the size `1/√2` or `√2`.
* **`no_golden_at_197`**: the note's theorem for 197, in Lean: `B² + B − 1` can be inverted there.
* `electron_line`: the electron's wave, `+1` and `−1` on five places each. **`only_light_197`**: at 197 too only light is massless.
* **`electron_bare_mass`** `= 5`, and **`electron_points`**: that is the number of points of its curve over the field with two elements. The curve is the tree's `RH.Connect.OrderLadder.E197` (`curve_is_E197`), and its `a₂ = −2` stands in `aE197`.
* **`electron_at_rest`**, **`electron_turns`**: at rest it has a solution that changes by `(−1 + i)/2` in a step of time: it shrinks by `1/√2` and turns by 135°. After four steps it is `−¼` of itself, after eight `1/16`. (The others are the mirror image, and the inverses of the two, which grow.)
* **`points_in_window`**: an elliptic curve over the field with two elements has 1 to 5 points, by Hasse's bound (`RH.FreyStitch.hasse_bound`).

**What it teaches.** The golden pair of 167 has no copy at 197. What the network there gives the electron is a line and not a plane, so the two hands have to come from the spinor beside it, as in the one operator. That every wave but light lies inside the window from 0 to 6 is Ramanujan's bound: `3 − λ` is between `0.17` and `5.83`. On the line of a curve it is more: a whole number from 1 to 5, the number of points over the field with two
elements, and the electron's is the largest there is. That is before the flow. The flow turns the line into the other waves and moves its value (the note finds `−2/45` for a unit of the walk's flow), so with curvature the bare mass is no longer a number of points.

**Triviality check.** `electron_bare_mass` is one row sum for each place, and `electron_points` counts four pairs; that the table's line belongs to the curve is the note's and is not in Lean. `rest_every_level` is `rest_is_zeta` with a bound that the tree had. `eStep` solves `1 + 2t + 2t² = 0`.
**Put in:** what `OneWilson.lean` lists, and that the electron is this line. The bare mass 5 is in units of the lattice and for one choice of the function that the note leaves open, so it is not a mass of the electron in the world.
**Tested outside Lean:** the table in the thesis's Lean (`BrandtDet197.lean`) has another order of the places; there too the eigenvalue `−2` is simple, and its wave has five `+1` and five `−1`.

What is not here: charge on this line (the note's projector on the links); the Ricci flow at 197, where the note finds that the line moves and has to be carried along (`e197_ricci_charge_transport_audit.md`); the levels 263 and 349, which have no line with whole numbers besides light.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.FillM8
open RH.QuarkPair (eg)
open YangMills (Walk)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Every certified level is a network for the one operator -/

variable {n q : ℕ} {c : BrandtCert n}

/-- The network of a certified level: a step at 2 goes to each of three neighbours alike. -/
def net (hg : c.Good q) : Walk (Fin n) :=
  Walk.ofRowSum (fun i => (c.mass i : ℝ)) (fun i j => (c.B i j : ℝ)) 3 (fun i => by exact_mod_cast hg.2.2.1 i) (fun i j => by exact_mod_cast hg.2.2.2.1 i j) (by norm_num)
    (fun i => by exact_mod_cast hg.2.2.2.2.1 i) (fun i j => by exact_mod_cast hg.2.2.2.2.2.1 i j)

theorem net_P (hg : c.Good q) (i j : Fin n) : (net hg).P i j = (c.B i j : ℝ) / 3 := rfl

/-- **The same for every half-step family with Ramanujan's bound and `q = 2`.** -/
theorem zeta_family {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : F.q = 2) {t : ℂ} (ht : zetaDet F.walk t = 0) : t = 1 ∨ t = 1 / 2 ∨ ‖t‖ = 1 / Real.sqrt 2 := by
  refine zeta_circle (fun f l f0 _ hp hl => ?_) ht
  have h := RH.ThesisCh14.eigen_sq_le F hR f0 hp (lam := l) fun i => by
    rw [← hl i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = 3 * ((F.count i j : ℝ) / ((F.q : ℝ) + 1) * f j)
    rw [hq]; push_cast; ring
  rw [hq] at h; push_cast at h; linarith

/-- **At every certified level**, by the tree's certificate for it (`RH.FillM8.BrandtCert.ramanujan_sq_vendored`). -/
theorem zeta_level (hg : c.Good q) (r : RamCert n) (hr : r.Good c) {t : ℂ} (ht : zetaDet (net hg) t = 0) : t = 1 ∨ t = 1 / 2 ∨ ‖t‖ = 1 / Real.sqrt 2 := by
  refine zeta_circle (fun f l f0 _ hp hl => ?_) ht
  refine c.ramanujan_sq_vendored hg r hr f l (funext fun i => ?_) hp f0
  rw [Pi.smul_apply, smul_eq_mul, ← hl i, Finset.mul_sum]
  show ∑ j, ((c.B i j : ℤ) : ℝ) * f j = _
  exact Finset.sum_congr rfl fun j _ => by rw [net_P]; ring

/-- So the one operator at rest, at every certified level. -/
theorem rest_level (hg : c.Good q) (r : RamCert n) (hr : r.Good c) {t : ℂ} (ht : t ≠ 0) (h : ∃ u : Matrix (Fin 4) (Fin n) ℂ, u ≠ 0 ∧ ∀ x, oneWilson (net hg) (fun y => wave (rest t) y • u) x = 0) :
    (t = 1 ∨ t = 1 / 2 ∨ t = 2) ∨ ‖t‖ = 1 / Real.sqrt 2 ∨ ‖t‖ = Real.sqrt 2 := rest_circle (fun _ => zeta_level hg r hr) ht h

open ModularCurve in
/-- **At every prime level but 2**: the step at 2 between the supersingular places is a network on which a wave of the one operator at rest can only change by `1`, `½` or `2` in a step of time, the values of light, or by something of the size `1/√2` or `√2`. By the tree's `RH.FltInputs.ramanujan_every_level`, with its two inputs supplied. -/
theorem rest_every_level (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (l : Nat.Primes) (hl : (l : ℕ) = 2) [NeZero (l : ℕ)] :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), F.q = 2 ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 l
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 l) (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 l) j i) ∧
      ∀ t : ℂ, t ≠ 0 → (∃ u : Matrix (Fin 4) _ ℂ, u ≠ 0 ∧ ∀ x, oneWilson F.walk (fun y => wave (rest t) y • u) x = 0) → (t = 1 ∨ t = 1 / 2 ∨ t = 2) ∨ ‖t‖ = 1 / Real.sqrt 2 ∨ ‖t‖ = Real.sqrt 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (l : ℕ).Prime := ⟨l.2⟩
  have : IsAlgClosed (IsLocalRing.ResidueField A) := RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA l (by rw [hl]; exact hp2.symm)
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 l) (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 l)
  exact ⟨F, hq.trans hl, hc, fun t ht h => rest_circle (fun _ => zeta_family F hR (hq.trans hl)) ht h⟩

/-! ## The electron's line at 197 -/

/-- The network at 197, where the thesis has the electron. -/
abbrev net197 : Walk (Fin 17) := net good197_vendored

/-- The electron's wave at 197, in the order of the tree's table: `+1` and `−1` on five places each, and zero on seven. -/
def eWave : Fin 17 → ℤ := ![0, 0, 0, 0, 0, -1, -1, 1, 1, 1, 0, 0, -1, -1, -1, 1, 1]

/-- **The step at 2 multiplies the electron's wave by `−2`.** -/
theorem electron_line : ∀ i, ∑ j, c197.B i j * eWave j = -2 * eWave i := by decide +kernel

/-- 319 times the inverse of `B² + B − 1` at 197. -/
def goldInv : Matrix (Fin 17) (Fin 17) ℤ := !![602, 255, 684, -108, -438, -537, -306, 783, -570, 189, -42, -42, 189, -570, 783, -306, -537; 85, 222, -20, -64, 24, -141, -75, 145, -196, 112, 46, 46, 112, -196, 145, -75, -141; 228, -20, 134, 46, -97, -108, 24, 145, -218, 79, -53, -53, 79, -218, 145, 24, -108; -36, -64, 46, 211, 200, 101, 13, -174, 68, -130, -42, -42, -130, 68, -174, 13, 101; -146, 24, -97, 200, 244, 2, 35, -174, 134, -31, -64, -64, -31, 134, -174, 35, 2; -179, -141, -108, 101, 2, 387, -86, -174, 90, -97, 57, -262, -97, 409, -174, 233, 68; -102, -75, 24, 13, 35, -86, 409, -174, 299, -262, -119, 200, 57, -20, -174, -229, 233; 261, 145, 145, -174, -174, -174, -174, 464, -174, 145, -174, 145, 145, -493, 464, -174, -174; -190, -196, -218, 68, 134, 90, 299, -174, 288, -119, -9, -9, -119, 288, -493, -20, 409; 63, 112, 79, -130, -31, -97, -262, 145, -119, 68, 233, -86, 68, -119, 145, 57, -97; -14, 46, -53, -42, -64, 57, -119, -174, -9, 233, 90, 90, -86, -9, 145, 200, -262; -14, 46, -53, -42, -64, -262, 200, 145, -9, -86, 90, 90, 233, -9, -174, -119, 57; 63, 112, 79, -130, -31, -97, 57, 145, -119, 68, -86, 233, 68, -119, 145, -262, -97; -190, -196, -218, 68, 134, 409, -20, -493, 288, -119, -9, -9, -119, 288, -174, 299, 90; 261, 145, 145, -174, -174, -174, -174, 464, -493, 145, 145, -174, 145, -174, 464, -174, -174; -102, -75, 24, 13, 35, 233, -229, -174, -20, 57, 200, -119, -262, 299, -174, 409, -86; -179, -141, -108, 101, 2, 68, 233, -174, 409, -97, -262, 57, -97, 90, -174, -86, 387]

theorem gold_apart : goldInv * (Matrix.of c197.B * Matrix.of c197.B + Matrix.of c197.B - 1) = (319 : ℤ) • 1 := by decide +kernel

/-- **The golden pair of 167 has no copy at 197** (Tom's audit of 2 October, `qed_electron_orbita_level_contract_audit.md`): a map from a plane where the step at 2 obeys `A² + A = 1` into the network at 197 that keeps the step is zero. -/
theorem no_golden_at_197 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A * A + A = 1) {L : Matrix (Fin 17) (Fin 2) ℝ} (hL : (Matrix.of c197.B).map (Int.cast : ℤ → ℝ) * L = L * A) : L = 0 := by
  set M : Matrix (Fin 17) (Fin 17) ℝ := (Matrix.of c197.B).map (Int.cast : ℤ → ℝ) with hM
  have e : (M * M + M - 1) * L = 0 := by
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hL, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, ← Matrix.mul_add, hA, Matrix.mul_one, Matrix.one_mul, sub_self]
  have g := congrArg (fun K : Matrix (Fin 17) (Fin 17) ℤ => K.map (Int.castRingHom ℝ)) gold_apart
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add (Int.castRingHom ℝ)), Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), Matrix.map_one _ (map_zero (Int.castRingHom ℝ)) (map_one (Int.castRingHom ℝ))] at g
  have g' : goldInv.map (Int.castRingHom ℝ) * (M * M + M - 1) = (319 : ℝ) • 1 := by
    refine g.trans ?_
    ext i j
    show ((((319 : ℤ) • (1 : Matrix (Fin 17) (Fin 17) ℤ)) i j : ℤ) : ℝ) = _
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have h := congrArg (goldInv.map (Int.castRingHom ℝ) * ·) e
  simp only [← Matrix.mul_assoc, g', Matrix.mul_zero, Matrix.smul_mul, Matrix.one_mul] at h
  exact (smul_eq_zero.1 h).resolve_left (by norm_num)

/-- The network at 197 is alive: it hangs together, and one place has a road to itself. -/
theorem alive_197 : Alive net197 := by
  have pos : ∀ i j, 0 < c197.B i j → 0 < net197.P i j := fun i j h => by rw [net_P]; exact div_pos (by exact_mod_cast h) (by norm_num)
  have near : ∀ i j, (0 < c197.B i j ∨ 0 < c197.B j i) → 0 < net197.P i j ∨ 0 < net197.P j i := fun i j h => h.imp (pos i j) (pos j i)
  constructor
  · intro f hf
    have e : ∀ i j, (0 < c197.B i j ∨ 0 < c197.B j i) → f i = f j := fun i j h => (near i j h).elim (hf i j) fun h => (hf j i h).symm
    have r10 := e 10 3 (by decide); have r11 := e 11 3 (by decide)
    have r5 := (e 5 10 (by decide)).trans r10; have r7 := (e 7 10 (by decide)).trans r10; have r14 := (e 14 11 (by decide)).trans r11; have r16 := (e 16 11 (by decide)).trans r11
    have r8 := (e 8 5 (by decide)).trans r5; have r9 := (e 9 5 (by decide)).trans r5; have r6 := (e 6 7 (by decide)).trans r7; have r15 := (e 15 14 (by decide)).trans r14
    have r12 := (e 12 16 (by decide)).trans r16; have r13 := (e 13 16 (by decide)).trans r16; have r1 := (e 1 8 (by decide)).trans r8; have r2 := (e 2 9 (by decide)).trans r9
    have r4 := (e 4 6 (by decide)).trans r6; have r0 := (e 0 1 (by decide)).trans r1
    have all : ∀ i, f i = f 3 := fun i => by fin_cases i <;> first | assumption | rfl
    exact fun i j => (all i).trans (all j).symm
  · intro f hf
    have e : ∀ i j, (0 < c197.B i j ∨ 0 < c197.B j i) → f j = 0 → f i = 0 := fun i j h h0 => (near i j h).elim (fun h => by rw [hf i j h, h0, neg_zero]) fun h => by
      have := hf j i h; rw [h0] at this; linarith
    have r3 : f 3 = 0 := by have := (near 3 3 (by decide)).elim (hf 3 3) (hf 3 3); linarith
    have r10 := e 10 3 (by decide) r3; have r11 := e 11 3 (by decide) r3
    have r5 := e 5 10 (by decide) r10; have r7 := e 7 10 (by decide) r10; have r14 := e 14 11 (by decide) r11; have r16 := e 16 11 (by decide) r11
    have r8 := e 8 5 (by decide) r5; have r9 := e 9 5 (by decide) r5; have r6 := e 6 7 (by decide) r7; have r15 := e 15 14 (by decide) r14
    have r12 := e 12 16 (by decide) r16; have r13 := e 13 16 (by decide) r16; have r1 := e 1 8 (by decide) r8; have r2 := e 2 9 (by decide) r9
    have r4 := e 4 6 (by decide) r6; have r0 := e 0 1 (by decide) r1
    funext i; fin_cases i <;> assumption

/-- **At 197 too only light is massless.** -/
theorem only_light_197 (k : Fin 4 → ℝ) {u : Matrix (Fin 4) (Fin 17) ℂ} (hu : u ≠ 0) :
    (∀ x, oneWilson net197 (fun y => wave (phase4 k) y • u) x = 0) ↔ ((∀ μ, Real.cos (k μ) = 1) ∨ ∀ μ, Real.cos (k μ) = -1) ∧ ∀ s i j, u s i = u s j := only_light alive_197 k hu

/-- The field of the electron at 197: the spinor `(1, 0, −1, 0)` times the electron's wave. -/
def eField : Matrix (Fin 4) (Fin 17) ℂ := Matrix.vecMulVec ![1, 0, -1, 0] fun i => (eWave i : ℂ)

theorem eField_ne : eField ≠ 0 := fun h => by
  have := congrFun (congrFun h 0) 7
  simp [eField, Matrix.vecMulVec_apply, eWave] at this

/-- **The network's Wilson term gives the electron the bare mass 5**, inside the window from 0 to 6. -/
theorem electron_bare_mass : own net197 eField = (5 : ℂ) • eField := by
  ext s i
  have h : ∑ j, (c197.B i j : ℂ) * (eWave j : ℂ) = -2 * eWave i := by exact_mod_cast electron_line i
  rw [own_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  have e : ∀ j, 3 * (((net197.P i j : ℝ) : ℂ) * eField s j) = (![1, 0, -1, 0] : Fin 4 → ℂ) s * ((c197.B i j : ℂ) * (eWave j : ℂ)) := fun j => by
    rw [net_P, eField, Matrix.vecMulVec_apply]; push_cast; ring
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, h, eField, Matrix.vecMulVec_apply]; ring

/-- The curve of the note, `y² + y = x³ − 5x + 4`, over the whole numbers. -/
def curve : WeierstrassCurve ℤ := ⟨0, 0, 1, -5, 4⟩

/-- It is the tree's `E197`, whose discriminant is 197 (`RH.Connect.OrderLadder.E197_Δ`). -/
theorem curve_is_E197 : curve.map (Int.castRingHom ℚ) = RH.Connect.OrderLadder.E197 := by
  ext <;> simp [curve, RH.Connect.OrderLadder.E197]

/-- **The bare mass is a number of points.** Over the field with two elements the curve has four points and the one at infinity, five in all. That is `3 − a₂` with the tree's `a₂ = −2` of this curve, and `3 − λ` with the `λ = −2` of the electron's line: Wilson's term of the network is there the number of the curve's points. -/
theorem electron_points : ((Nat.card {P : ZMod 2 × ZMod 2 // (curve.map (Int.castRingHom (ZMod 2))).toAffine.Equation P.1 P.2} : ℤ) + 1 = 5) ∧ RH.Connect.CoxeterFrobenius.aE197.head? = some (-2) := by
  refine ⟨?_, rfl⟩
  have e : ∀ P : ZMod 2 × ZMod 2, (curve.map (Int.castRingHom (ZMod 2))).toAffine.Equation P.1 P.2 ↔ P.2 ^ 2 + P.2 = P.1 ^ 3 - 5 * P.1 + 4 := fun P => by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curve]
    simp [sub_eq_add_neg]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- **The number of points of an elliptic curve over the field with two elements is from 1 to 5**, by Hasse's bound: so on the line of a curve Wilson's term of the network lies inside the window, and the electron's is the largest there is. -/
theorem points_in_window {k : Type} [Field k] [Finite k] (hk : Nat.card k = 2) (W : WeierstrassCurve k) [W.IsElliptic] : 1 ≤ W.card ∧ W.card ≤ 5 := by
  have h := RH.FreyStitch.hasse_bound W
  rw [WeierstrassCurve.traceOfFrobenius, hk] at h
  push_cast at h
  constructor <;> by_contra h0 <;> push Not at h0 <;> [(have : (W.card : ℤ) ≤ 0 := by exact_mod_cast Nat.lt_one_iff.1 h0 |>.le); (have : (6 : ℤ) ≤ W.card := by exact_mod_cast h0)] <;> nlinarith

/-- What one step of time does to the electron at rest. -/
def eStep : ℂ := (-1 + Complex.I) / 2

/-- **The electron at rest.** On the network at 197 the electron's field, standing still in space and changing by `(−1 + i)/2` in a step of time, solves the one operator. (So do three more changes: the mirror image and the inverses of the two.) -/
theorem electron_at_rest (x : Fin 4 → ℤ) : oneWilson net197 (fun y => wave (rest eStep) y • eField) x = 0 := by
  have hs : eStep ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [eStep] at this
  have hi : eStep⁻¹ = -1 - Complex.I := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [eStep]; linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  rw [oneWilson_wave _ (rest_ne hs), symbol_rest, electron_bare_mass, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  have hp : eg 0 * eField = -eField := by
    rw [eField, Matrix.mul_vecMulVec, ← Matrix.neg_vecMulVec]; congr 1
    ext i; fin_cases i <;> simp [eg, RH.DiracTwistor.gam, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hp, half, skew, hi]
  have : (3 - 3 * ((eStep + (-1 - Complex.I)) / 2)) - (eStep - (-1 - Complex.I)) / 2 - 5 = 0 := by rw [eStep]; ring
  rw [show (3 - 3 * ((eStep + (-1 - Complex.I)) / 2)) • eField + ((eStep - (-1 - Complex.I)) / 2) • -eField - (5 : ℂ) • eField = ((3 - 3 * ((eStep + (-1 - Complex.I)) / 2)) - (eStep - (-1 - Complex.I)) / 2 - 5) • eField by module, this, zero_smul, smul_zero]

/-- **In one step of time it shrinks by `1/√2` and turns by 135°**; after four steps it is `−¼` of itself, after eight `1/16`. -/
theorem electron_turns : eStep = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) ∧ eStep ^ 4 = -(1 / 4) ∧ eStep ^ 8 = 1 / 16 := by
  have four : eStep ^ 4 = -(1 / 4) := by
    rw [eStep]; linear_combination ((1 / 16 : ℂ) * (Complex.I ^ 2 - 4 * Complex.I + 5)) * Complex.I_sq
  refine ⟨?_, four, by rw [show eStep ^ 8 = (eStep ^ 4) ^ 2 by ring, four]; norm_num⟩
  have c1 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have s1 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have h2 : (1 / Real.sqrt 2) * (Real.sqrt 2 / 2) = 1 / 2 := by have : Real.sqrt 2 ≠ 0 := by positivity
                                                                field_simp
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, c1, s1, mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h2, mul_neg, h2, eStep]
  push_cast; ring

end RH.ThesisDirac
