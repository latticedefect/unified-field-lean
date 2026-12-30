import Vendor.Whole.Dec30.ThesisDirac.CurvatureMass
import Vendor.Whole.Dec30.ThesisDirac.FccLinks

/-!
# Why the hands stay: a flow puts weights on bonds, and no weights turn the hands of the hop

Tom, 2026-12-30: "Why the hands stay: Try to prove the motion must keep the old hands, instead of putting it in". Eleventh file of the folder.

**The question.** `CurvatureMass.lean` gives the electron a mass by weighing the bonds of the step at 2, and puts in that the motion keeps the old hands `Z` (`γ⁵`) while that happens. A motion that took over the hands of the weighted step would have no mass (`own_hands`).

**The answer, and what is left of the question.** The motion is a hop between neighbouring cells, and its hands are in Dirac's matrices, not in the strength of the bonds. The curvature flow does one thing: it multiplies bonds by numbers. Let it act on the bonds of the motion too, with any numbers at all: the hop keeps `Z` and `−Z` and no other pair. So the flow
cannot turn the hands of the motion. What is not proved, and stays put in, is that `γ⁵` is matched to `Z` before the flow and is not matched again when the hands of the step have turned.

**What the tree had**, used by name: the hop with links, `linkHop`, and `links_keep_hands` (`FccLinks.lean`): without mass and Wilson's term it keeps the hands apart whatever the links are. The golden plane's Dirac matrices, `gold_eq`, `gold_alpha`. The Ricci flow of every network (`RH.RicciMirror.weight`), the step at 3 (`YangMills.brandt167_three`), which is `−1 − B₂` on the plane (`RH.OneRule.two_and_three`).

* `Hands M`: any pair of hands, a reflection of the plane. `massFor M C`: the mass that a step `C` has for them. **`massFor_spec`**: it is the part of `C` that anticommutes with `M`. **`energies_for`**: and it is half the gap, whatever the hands. **`massFor_zero_iff`**: it is zero exactly when `C` commutes with `M`.
* **`step_gold`**: what one hop does on the golden plane is `Z` times the spin along the way. `weightedHop a w`: the hop on the face-centred cubic lattice with the weight `w` on every bond, without mass and Wilson's term.
* **`weights_keep_hands`**: as long as one weight is not zero, the pairs of hands that this hop keeps are `Z` and `−Z`, and no others.
* **`hands_stay`**: so one step of the Ricci flow in the network gives every pair of hands that the weighted hop keeps the mass `2h/(3√5)`. **`lattice_gap`**, `cell_after_flow`: on the whole lattice, for any weights between the cells, the electron's operator less its constant part squares to that of the massless one plus `m²`; that is a gap if a bond weighs the same both ways.
* **`following_costs`**, `followed`, **`right_angle`**, `at_right_angle`: the energy is not the reason. With the lower level of each spin filled it is highest when the hands of the motion and of the step agree, and lowest when they are at a right angle.
* **`curvature3_46`** `= ½`, **`curvature3_47`** `= 0`, `flowed3_plane`, **`flows_disagree`**, **`agree_iff`**: and there is no one step to follow. The flow of the step at 3, by its own curvature, turns its hands by another angle than those at 2, unless the sizes are `h` and `4h/(3 + h)`.

**What it teaches.** If the network at 167 sits inside each cell of the lattice, there are two kinds of bond. Those inside a cell have their weights in the entries of the step, so they turn its hands. Those between cells carry the motion, and a weight there changes how strongly the electron hops and nothing about its hands. The mass from curvature is the
difference between the two.

**Triviality check.** One half of `weights_keep_hands` is `links_keep_hands`. The other half is that one hop alone, `Z` times a spin that is not zero, already determines the pair. `following_costs` and `right_angle` are the triangle inequality and its neighbour. `agree_iff` is a commutator.
**Put in, still:**
that the electron moves by Dirac's hop, and that its `γ⁵` is matched to the golden plane's `Z` once, before the flow, and not again after it (another match would do for the turned hands as well, `gold_eq` has nothing against it);
that the network sits inside every cell of the lattice, for which the tree has no reason;
that the hop has no Wilson term: with one it does not keep the hands, without one it has further waves of energy zero (`zeros_of_hop`), and for weights that do not tend to 1 the term does not go away as the cells get small (what the gap needs is less: a Wilson term of the sign of the mass leaves it, `WilsonGap.lean`);
that a flow gives a bond a number: a link of light has a phase, and the turn that the thesis gives to it does move `Z` (`link_turns`), so that round a loop with light in it `Z` comes back only for `det U = ±1` (`axes_return_iff`).
The energies of `lattice_gap` are real if the weight of a bond is the same both ways.

**A way that does not work.** To ask that the motion commute with the step at 3 instead of keeping `Z` is to ask the same thing: on this plane the step at 3 is `−1 − B₂`.
**Computed outside Lean**, with the tables of the tree for the primes up to 97: at the start the flow turns the hands of the step at 2 by `−4/15`, of 3 by `−1/5`, of 7 not at all, of 19 by `+3/20`, of 29 by `+26/75`. At 5, 11 and 47 the step has one value on the plane, so it has no hands. Followed to the end, the steps at 2, 3, 7, 13 and 17 come to share one pair of hands, those of `middle_gone`, and those at 29, 31, 37, 41 and 43 go to the pair at a right angle to it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden RH.ChemicalPotential RH.RicciMirror RH.DiracTwistor
open YangMills (level167_two level167_three)
open Thermo47 (cuboct)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Any pair of hands -/

/-- A pair of hands on the plane: a reflection. The motion along `M` moves the wave of the value `+1` one way and that of `−1` the other. -/
structure Hands (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  symm : M 1 0 = M 0 1
  tr : M 1 1 = -M 0 0
  sq : M 0 0 ^ 2 + M 0 1 ^ 2 = 1

theorem Hands.eq {M : Matrix (Fin 2) (Fin 2) ℝ} (h : Hands M) : M = !![M 0 0, M 0 1; M 0 1, -M 0 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h.symm, h.tr]

theorem hands_sq {M : Matrix (Fin 2) (Fin 2) ℝ} (h : Hands M) : M * M = 1 := by
  rw [h.eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination h.sq | ring

theorem hands_Z : Hands gZ where
  symm := by rw [gZ_eq]; simp
  tr := by rw [gZ_eq]; simp
  sq := by
    have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [gZ_eq]; simp; linear_combination 4 * s5

/-- **The mass that a step `C` has for the hands `M`**: how much of `C` exchanges them. -/
def massFor (M C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0 * C 0 1 - M 0 1 * (C 0 0 - C 1 1) / 2

/-- It is the part of `C` that anticommutes with `M`, `(C − MCM)/2`, up to a matrix that squares to one. -/
theorem massFor_spec {M C : Matrix (Fin 2) (Fin 2) ℝ} (h : Hands M) (hC : C 1 0 = C 0 1) : (1 / 2 : ℝ) • (C - M * C * M) = massFor M C • !![-M 0 1, M 0 0; M 0 0, M 0 1] := by
  have hs := h.sq
  have hM : ∀ i j, (M * C * M) i j = (M i 0 * C 0 0 + M i 1 * C 1 0) * M 0 j + (M i 0 * C 0 1 + M i 1 * C 1 1) * M 1 j := fun i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  ext i j
  rw [Matrix.smul_apply, Matrix.sub_apply, hM, Matrix.smul_apply, massFor]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, h.symm, h.tr, hC]
  · linear_combination (-(C 0 0) / 2) * hs
  · linear_combination (-(C 0 1) / 2) * hs
  · linear_combination (-(C 0 1) / 2) * hs
  · linear_combination (-(C 1 1) / 2) * hs

/-- For the old hands it is the part along `γ⁰`. -/
theorem massFor_Z {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C 1 0 = C 0 1) : massFor gZ C = (gX * C).trace / 2 := by
  rw [massFor, gZ_eq, gX_eq, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, hC]; ring

theorem massFor_neg (M C : Matrix (Fin 2) (Fin 2) ℝ) : massFor (-M) C = -massFor M C := by simp [massFor]; ring

/-- **It is half the gap, whatever the hands.** -/
theorem energies_for {M C : Matrix (Fin 2) (Fin 2) ℝ} (h : Hands M) (hC : C 1 0 = C 0 1) (p E : ℝ) :
    (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-p • M + C)).det = (E - C.trace / 2) ^ 2 - (p - (M * C).trace / 2) ^ 2 - massFor M C ^ 2 := by
  have hs := h.sq
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, massFor]
  simp [h.symm, h.tr, hC]
  linear_combination (-(p ^ 2) + ((C 0 0 - C 1 1) / 2) ^ 2 + C 0 1 ^ 2) * hs

/-- **No mass exactly when the step keeps the hands.** -/
theorem massFor_zero_iff {M C : Matrix (Fin 2) (Fin 2) ℝ} (h : Hands M) (hC : C 1 0 = C 0 1) : massFor M C = 0 ↔ M * C = C * M := by
  have e : M * C - C * M = (-(2 * massFor M C)) • J := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.smul_apply, massFor]
    fin_cases i <;> fin_cases j <;> simp [J, h.symm, h.tr, hC] <;> ring
  rw [← sub_eq_zero (a := M * C), e]
  constructor
  · intro h0; rw [h0]; simp
  · intro h0
    have := congrFun (congrFun h0 1) 0
    simp [J] at this; exact this

/-! ## What commutes with a step that has two values -/

/-- A pair of hands that commutes with `a + bZ`, `b ≠ 0`, is `Z` or `−Z`. -/
theorem hands_forced {M : Matrix (Fin 2) (Fin 2) ℝ} (h : Hands M) {a b : ℝ} (hb : b ≠ 0) (hc : M * (a • 1 + b • gZ) = (a • 1 + b • gZ) * M) : M = gZ ∨ M = -gZ := by
  have hZ : M * gZ = gZ * M := by
    have : b • (M * gZ) = b • (gZ * M) := by
      have e := hc
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at e
      exact add_left_cancel e
    exact smul_right_injective _ hb this
  have s5 : (Real.sqrt 5)⁻¹ ^ 2 = 5⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have h5 : (Real.sqrt 5)⁻¹ ≠ 0 := by positivity
  have h0 := (massFor_zero_iff h (by rw [gZ_eq]; simp)).2 hZ
  have hv : M 0 1 = -2 * M 0 0 := by
    rw [massFor, gZ_eq] at h0; simp at h0
    have : (Real.sqrt 5)⁻¹ * (M 0 1 + 2 * M 0 0) = 0 := by linear_combination -h0
    have := (mul_eq_zero.1 this).resolve_left h5
    linarith
  have hu : (M 0 0 - (Real.sqrt 5)⁻¹) * (M 0 0 + (Real.sqrt 5)⁻¹) = 0 := by
    have := h.sq; rw [hv] at this; linear_combination this / 5 - s5
  rcases mul_eq_zero.1 hu with h1 | h1
  · left
    have e : M 0 0 = (Real.sqrt 5)⁻¹ := by linarith
    rw [h.eq, gZ_eq, hv, e]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · right
    have e : M 0 0 = -(Real.sqrt 5)⁻¹ := by linarith
    rw [h.eq, gZ_eq, hv, e]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-! ## The motion's own bonds -/

theorem tens_apply (P Q : Matrix (Fin 2) (Fin 2) ℂ) (i j k l : Fin 2) : tens P Q (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = P i j * Q k l := by
  simp [tens, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

theorem onHands_inj {P P' : Matrix (Fin 2) (Fin 2) ℝ} (h : onHands P = onHands P') : P = P' := by
  ext i j
  have := congrFun (congrFun h (finProdFinEquiv (i, (0 : Fin 2)) : Fin (2 * 2))) (finProdFinEquiv (j, (0 : Fin 2)) : Fin (2 * 2))
  rw [onHands, onHands, tens_apply, tens_apply] at this
  simpa using this

theorem spin_sq (n : Fin 3 → ℝ) : spin n * spin n = ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 : ℝ) : ℂ) • 1 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, sig, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [hI] <;> ring

/-- The way to a neighbour, as a vector. -/
def toward (v : ℤ × ℤ × ℤ) : Fin 3 → ℝ := ![v.1, v.2.1, v.2.2]

/-- **What one hop does to the four components, on the golden plane**: the hand `Z` times the spin along the way. No weight is in it. -/
theorem step_gold (a : ℝ) (v : ℤ × ℤ × ℤ) : clock4 (-tilt) * step a 0 v * clock4 tilt = (Complex.I / (8 * a) : ℂ) • tens (toC gZ) (spin (toward v)) := by
  have key : ∀ k : Fin 3, clock4 (-tilt) * (gam 0 * gam k.succ) * clock4 tilt = -tens (toC gZ) (sig k) := fun k => by
    rw [← gold_alpha, ← gold_eq 0, ← gold_eq k.succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (clock4 tilt) (clock4 (-tilt)), clock4_mul_neg, Matrix.one_mul]
  have k0 := key 0; have k1 := key 1; have k2 := key 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl] at k0 k1 k2
  have hs : tens (toC gZ) (spin (toward v)) = (v.1 : ℂ) • tens (toC gZ) (sig 0) + (v.2.1 : ℂ) • tens (toC gZ) (sig 1) + (v.2.2 : ℂ) • tens (toC gZ) (sig 2) := by
    ext i j; simp [tens, spin, toward]; ring
  rw [step, hs]
  simp only [Complex.ofReal_zero, zero_div, zero_smul, sub_zero, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, k0, k1, k2]
  module

/-- The pair of hands `M` of the golden plane, in Dirac's own frame, in which the hop is written (`gold_eq`). -/
def asDirac (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℂ := clock4 tilt * onHands M * clock4 (-tilt)

theorem asDirac_Z : asDirac gZ = g5 := by
  have h1 : clock4 tilt * clock4 (-tilt) = 1 := clock4_mul_neg tilt
  rw [asDirac, show onHands gZ = gold5 from rfl, ← gold5_eq]
  simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The electron's hop without mass on the face-centred cubic lattice, with a weight `w` on every bond between cells (`linkHop`). -/
def weightedHop (a : ℝ) (w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ) : (ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ) → ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ :=
  linkHop (fun v => v) a 0 0 fun x v => (w x v : ℂ) • 1

/-- The hop keeps the hands `M`: it makes no difference whether they are told apart before it or after. -/
def Keeps (a : ℝ) (w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ ψ x, weightedHop a w (fun y => asDirac M * ψ y) x = asDirac M * weightedHop a w ψ x

/-- **Weights cannot turn the hands of the motion.** Whatever the weights on the bonds between the cells, as long as one of them is not zero, the hands that the hop keeps are `Z` and `−Z` and no others. -/
theorem weights_keep_hands {a : ℝ} (ha : a ≠ 0) {w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ} {x v : ℤ × ℤ × ℤ} (hv : v ∈ cuboct) (hw : w x v ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Hands M) :
    Keeps a w M ↔ M = gZ ∨ M = -gZ := by
  constructor
  · intro hk
    have h1 : clock4 (-tilt) * clock4 tilt = 1 := by simpa using clock4_mul_neg (-tilt)
    -- a field that lives on the neighbour `x + v` alone
    have one : ∀ (Ψ : Matrix (Fin 4) Unit ℂ), weightedHop a w (fun y => if y = x + v then Ψ else 0) x = (w x v : ℂ) • (step a 0 v * Ψ) := fun Ψ => by
      rw [weightedHop, linkHop, Finset.sum_eq_single v]
      · simp
      · intro u _ hu
        have : x + u ≠ x + v := fun e => hu (add_left_cancel e)
        simp [this]
      · intro h; exact absurd hv h
    have comm : ∀ Ψ : Matrix (Fin 4) Unit ℂ, step a 0 v * (asDirac M * Ψ) = asDirac M * (step a 0 v * Ψ) := fun Ψ => by
      have h := hk (fun y => if y = x + v then Ψ else 0) x
      have e : (fun y => asDirac M * (if y = x + v then Ψ else 0)) = fun y => if y = x + v then asDirac M * Ψ else 0 := by
        funext y; split_ifs <;> simp
      rw [e, one, one, Matrix.mul_smul] at h
      exact smul_right_injective _ (by exact_mod_cast hw) h
    have hc : step a 0 v * asDirac M = asDirac M * step a 0 v := by
      ext i k
      have h := congrFun (congrFun (comm (Matrix.of fun j _ => if j = k then 1 else 0)) i) ()
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
      simpa [Matrix.mul_apply] using h
    -- in the golden frame
    have hg : tens (toC gZ) (spin (toward v)) * onHands M = onHands M * tens (toC gZ) (spin (toward v)) := by
      have ha' : (Complex.I / (8 * a) : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ha))
      refine smul_right_injective _ ha' ?_
      show (Complex.I / (8 * a) : ℂ) • _ = (Complex.I / (8 * a) : ℂ) • _
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← step_gold]
      have e : onHands M = clock4 (-tilt) * asDirac M * clock4 tilt := by
        rw [asDirac]; simp only [Matrix.mul_assoc]; rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [e]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (clock4 tilt) (clock4 (-tilt)), clock4_mul_neg, Matrix.one_mul, ← Matrix.mul_assoc (clock4 tilt) (clock4 (-tilt)), clock4_mul_neg, Matrix.one_mul,
        ← Matrix.mul_assoc (step a 0 v), hc, Matrix.mul_assoc]
    have h2 : ((toward v 0 ^ 2 + toward v 1 ^ 2 + toward v 2 ^ 2 : ℝ) : ℂ) = 2 := by
      have : ∀ v ∈ cuboct, v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 := by decide
      have := this v hv
      simp only [toward, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact_mod_cast this
    have hz : onHands (gZ * M) = onHands (M * gZ) := by
      have h := congrArg (· * tens 1 (spin (toward v))) hg
      simp only [onHands, tens_mul, Matrix.mul_one, Matrix.one_mul, spin_sq, h2] at h
      have q : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, tens P ((2 : ℂ) • 1) = (2 : ℂ) • tens P 1 := fun P => by
        ext i j; simp only [tens, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [q, q, ← toC_mul, ← toC_mul] at h
      exact smul_right_injective _ (two_ne_zero) h
    refine hands_forced hM (a := 0) (b := 1) one_ne_zero ?_
    rw [zero_smul, zero_add, one_smul, onHands_inj hz]
  · have z : Keeps a w gZ := fun ψ x => by rw [asDirac_Z]; exact links_keep_hands _ _ _ _ _
    rintro (rfl | rfl)
    · exact z
    · intro ψ x
      have e : asDirac (-gZ) = -asDirac gZ := by
        have : onHands (-gZ) = -onHands gZ := by
          ext i j; simp only [onHands, tens, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply, Matrix.map_apply, map_neg, neg_mul]
        rw [asDirac, this, asDirac]; simp
      have n : ∀ φ : ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ, weightedHop a w (fun y => -φ y) x = -weightedHop a w φ x := fun φ => by
        simp only [weightedHop, linkHop, Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, smul_neg]; abel
      have := z ψ x
      simp only [e, Matrix.neg_mul]
      rw [n, this]

/-! ## So the curvature gives a mass, and nothing about the hands is put in after the start -/

variable {h : ℝ} (h0 : 0 < h) (h1 : h < 1)

theorem mass_old_hands {M : Matrix (Fin 2) (Fin 2) ℝ} (hc : M = gZ ∨ M = -gZ) : |massFor M (chain (put h0 h1 1 4 8) (put h0 h1 1 7 8))| = 2 * h / (3 * Real.sqrt 5) := by
  have hsym : ∀ a c : ℝ, chain a c 1 0 = chain a c 0 1 := fun a c => by simp [chain]
  have hz : massFor gZ (chain (put h0 h1 1 4 8) (put h0 h1 1 7 8)) = -(2 * h / (3 * Real.sqrt 5)) := by
    rw [massFor_Z (hsym _ _), ← (ricci_mass h0 h1).2, massShare, seen_of_plane (flow_mass h0 h1 1).2.1]
  have hp : 0 ≤ 2 * h / (3 * Real.sqrt 5) := by positivity
  rcases hc with rfl | rfl
  · rw [hz, abs_neg, abs_of_nonneg hp]
  · rw [massFor_neg, hz, neg_neg, abs_of_nonneg hp]

/-- **Why the hands stay.** Let a flow put whatever weights it likes on the bonds between the cells, not all of them zero, and let one step of the Ricci flow weigh the network inside them. Every pair of hands that the electron's hop keeps then has the mass `2h/(3√5)`. -/
theorem hands_stay {a : ℝ} (ha : a ≠ 0) {w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ} {x v : ℤ × ℤ × ℤ} (hv : v ∈ cuboct) (hw : w x v ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Hands M) (hk : Keeps a w M) :
    |massFor M (chain (put h0 h1 1 4 8) (put h0 h1 1 7 8))| = 2 * h / (3 * Real.sqrt 5) :=
  mass_old_hands h0 h1 ((weights_keep_hands ha hv hw hM).1 hk)

/-! ## The gap on the whole lattice -/

theorem hop_add (a : ℝ) (w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ) (φ ψ : ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ) (x : ℤ × ℤ × ℤ) :
    weightedHop a w (fun y => φ y + ψ y) x = weightedHop a w φ x + weightedHop a w ψ x := by
  simp only [weightedHop, linkHop, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]; abel

theorem hop_smul (a : ℝ) (w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ) (c : ℂ) (ψ : ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ) (x : ℤ × ℤ × ℤ) :
    weightedHop a w (fun y => c • ψ y) x = c • weightedHop a w ψ x := by
  simp only [weightedHop, linkHop, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_add, smul_comm c]

theorem asDirac_X : asDirac gX = gam 0 := by
  have h1 : clock4 tilt * clock4 (-tilt) = 1 := clock4_mul_neg tilt
  rw [asDirac, show onHands gX = gold 0 from rfl, ← gold_eq 0]
  simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- `γ⁰` anticommutes with the hop, whatever the weights. -/
theorem hop_exchange (a : ℝ) (w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ) (ψ : ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ) (x : ℤ × ℤ × ℤ) :
    weightedHop a w (fun y => gam 0 * ψ y) x = -(gam 0 * weightedHop a w ψ x) := by
  have g00 : gam 0 * gam 0 = 1 := by rw [gam_zero, tens_mul, ← toC_mul, Matrix.one_mul]; have : sx * sx = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sx, Matrix.mul_apply, Fin.sum_univ_two]
                                     rw [this, toC_one, tens_one]
  have anti : ∀ k : Fin 3, gam 0 * gam k.succ * gam 0 = -(gam 0 * (gam 0 * gam k.succ)) := fun k => by
    rw [gam_zero, gam_succ, tens_mul, tens_mul, tens_mul, ← toC_mul, ← toC_mul, ← toC_mul]
    have : sx * (sz * sx) * sx = -(sx * (sx * (sz * sx))) := by ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sz, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]
    ext i j; simp only [tens, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply, Matrix.map_apply, map_neg, Matrix.one_mul, Matrix.mul_one, neg_mul]
  have a0 := anti 0; have a1 := anti 1; have a2 := anti 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl] at a0 a1 a2
  have hstep : ∀ v, step a 0 v * gam 0 = -(gam 0 * step a 0 v) := fun v => by
    simp only [step, Complex.ofReal_zero, zero_div, zero_smul, sub_zero, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, a0, a1, a2]
    module
  simp only [weightedHop, linkHop, Matrix.mul_add, Matrix.mul_sum, neg_add_rev]
  rw [add_comm]
  congr 1
  · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Matrix.mul_assoc (step a 0 v), hstep, Matrix.neg_mul, Matrix.neg_mul]; simp only [Matrix.mul_assoc]

/-- The electron on the lattice, less the constant part: the weighted hop, a part `b` of `γ⁵` and a part `m` of `γ⁰` in every cell. -/
def cellHop (a : ℝ) (w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ) (b m : ℝ) (ψ : ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ) (x : ℤ × ℤ × ℤ) : Matrix (Fin 4) Unit ℂ :=
  weightedHop a w ψ x + (b : ℂ) • (g5 * ψ x) + (m : ℂ) • (gam 0 * ψ x)

/-- **On the whole lattice** `H² = H₀² + m²`, for any weights on the bonds between the cells; `H₀` is the same electron without the part along `γ⁰`. If a bond weighs the same both ways `H₀` is symmetric, and then `m` is a gap (`gap_of_chain` in `CurvatureGap.lean`). -/
theorem lattice_gap (a : ℝ) (w : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ) (b m : ℝ) (ψ : ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ) (x : ℤ × ℤ × ℤ) :
    cellHop a w b m (cellHop a w b m ψ) x = cellHop a w b 0 (cellHop a w b 0 ψ) x + ((m ^ 2 : ℝ) : ℂ) • ψ x := by
  have g00 : gam 0 * gam 0 = 1 := by rw [gam_zero, tens_mul, ← toC_mul, Matrix.one_mul]; have : sx * sx = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sx, Matrix.mul_apply, Fin.sum_univ_two]
                                     rw [this, toC_one, tens_one]
  have g50 : g5 * gam 0 = -(gam 0 * g5) := g5_time
  have e : cellHop a w b m ψ = fun y => cellHop a w b 0 ψ y + (m : ℂ) • (gam 0 * ψ y) := by
    funext y; simp only [cellHop, Complex.ofReal_zero, zero_smul, add_zero]
  have lin : ∀ φ : ℤ × ℤ × ℤ → Matrix (Fin 4) Unit ℂ, cellHop a w b m φ x = cellHop a w b 0 φ x + (m : ℂ) • (gam 0 * φ x) := fun φ => by
    simp only [cellHop, Complex.ofReal_zero, zero_smul, add_zero]
  have anti : cellHop a w b 0 (fun y => gam 0 * ψ y) x = -(gam 0 * cellHop a w b 0 ψ x) := by
    simp only [cellHop, Complex.ofReal_zero, zero_smul, add_zero, hop_exchange, Matrix.mul_add, Matrix.mul_smul]
    rw [← Matrix.mul_assoc g5, g50, Matrix.neg_mul, Matrix.mul_assoc]; module
  rw [e, lin]
  have split : cellHop a w b 0 (fun y => cellHop a w b 0 ψ y + (m : ℂ) • (gam 0 * ψ y)) x = cellHop a w b 0 (cellHop a w b 0 ψ) x + (m : ℂ) • cellHop a w b 0 (fun y => gam 0 * ψ y) x := by
    rw [cellHop, hop_add, hop_smul]
    simp only [cellHop, Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_add, Matrix.mul_smul]; module
  rw [split, anti, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc (gam 0) (gam 0), g00, Matrix.one_mul]
  push_cast; module

/-- After one step of the Ricci flow in the cells the step on the golden plane is a constant, a part of `γ⁵`, and `−2h/(3√5)` of `γ⁰`: the `m` of `lattice_gap`. -/
theorem cell_after_flow : asDirac (chain (put h0 h1 1 4 8) (put h0 h1 1 7 8)) = ((-(1 - h / 3) / 2 : ℝ) : ℂ) • 1 + (((5 + h) / (2 * Real.sqrt 5) : ℝ) : ℂ) • g5 + ((-(2 * h / (3 * Real.sqrt 5)) : ℝ) : ℂ) • gam 0 := by
  have h1' : clock4 tilt * clock4 (-tilt) = 1 := clock4_mul_neg tilt
  have hl : ∀ (x y z : ℝ), asDirac (x • 1 + y • gZ + z • gX) = (x : ℂ) • 1 + (y : ℂ) • asDirac gZ + (z : ℂ) • asDirac gX := fun x y z => by
    have : onHands (x • 1 + y • gZ + z • gX) = (x : ℂ) • 1 + (y : ℂ) • onHands gZ + (z : ℂ) • onHands gX := by
      have hc : toC (x • 1 + y • gZ + z • gX) = (x : ℂ) • 1 + (y : ℂ) • toC gZ + (z : ℂ) • toC gX := by ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [onHands, hc, tens_add, tens_add, tens_smul, tens_smul, tens_smul, tens_one]; rfl
    simp only [asDirac, this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1']
  rw [(first_step h0 h1).1, (first_step h0 h1).2, chain_split, hl, asDirac_Z, asDirac_X]
  congr 2
  · congr 2; push_cast; ring
  · congr 2; push_cast; field_simp; ring
  · push_cast; field_simp; ring

/-! ## The energy is not the reason -/

/-- `r` is the strength of a step, `ϑ` the angle between its hands and those of the motion, `p` the momentum. In each of the two spins the lower level is filled; together they lie by this sum below twice the constant, at every angle at least by `2 max(p, r)`, which is what they have if the hands agree. So agreement has the highest energy. -/
theorem following_costs (p r ϑ : ℝ) : 2 * max |p| |r| ≤ Real.sqrt ((p - r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2) + Real.sqrt ((p + r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2) := by
  set A := Real.sqrt ((p - r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2)
  set B := Real.sqrt ((p + r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2)
  have hc := Real.sin_sq_add_cos_sq ϑ
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have a2 : A ^ 2 = p ^ 2 + r ^ 2 - 2 * p * (r * Real.cos ϑ) := by rw [Real.sq_sqrt (by positivity)]; linear_combination r ^ 2 * hc
  have b2 : B ^ 2 = p ^ 2 + r ^ 2 + 2 * p * (r * Real.cos ϑ) := by rw [Real.sq_sqrt (by positivity)]; linear_combination r ^ 2 * hc
  have key : |p ^ 2 - r ^ 2| ≤ A * B := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hA hB)
    have : (A * B) ^ 2 = (p ^ 2 + r ^ 2) ^ 2 - (2 * p * (r * Real.cos ϑ)) ^ 2 := by rw [mul_pow, a2, b2]; ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg (p * r)) (sq_nonneg (Real.sin ϑ))]
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg hA hB) |>.2
  have hm : (2 * max |p| |r|) ^ 2 = 2 * (p ^ 2 + r ^ 2) + 2 * |p ^ 2 - r ^ 2| := by
    rcases le_total |p| |r| with hle | hle
    · have e : |p ^ 2 - r ^ 2| = r ^ 2 - p ^ 2 := by rw [abs_of_nonpos (by have := sq_le_sq.2 hle; linarith)]; ring
      rw [max_eq_right hle, e, mul_pow, sq_abs]; ring
    · have e : |p ^ 2 - r ^ 2| = p ^ 2 - r ^ 2 := abs_of_nonneg (by have := sq_le_sq.2 hle; linarith)
      rw [max_eq_left hle, e, mul_pow, sq_abs]; ring
  rw [hm]; nlinarith [key]

/-- With the hands of the step it is exactly that, so of all angles this is the one with the highest energy. -/
theorem followed (p r : ℝ) : Real.sqrt ((p - r * Real.cos 0) ^ 2 + (r * Real.sin 0) ^ 2) + Real.sqrt ((p + r * Real.cos 0) ^ 2 + (r * Real.sin 0) ^ 2) = 2 * max |p| |r| := by
  rw [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  rcases abs_cases p with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases r with ⟨b, _⟩ | ⟨b, _⟩ <;> rcases abs_cases (p - r) with ⟨c, _⟩ | ⟨c, _⟩ <;> rcases abs_cases (p + r) with ⟨d, _⟩ | ⟨d, _⟩ <;>
    rw [a, b, c, d] <;> first | (rw [max_eq_left (by linarith)]; linarith) | (rw [max_eq_right (by linarith)]; linarith)

/-- At a right angle the two levels lie together `2√(p² + r²)` below. -/
theorem at_right_angle (p r : ℝ) : Real.sqrt ((p - r * Real.cos (Real.pi / 2)) ^ 2 + (r * Real.sin (Real.pi / 2)) ^ 2) + Real.sqrt ((p + r * Real.cos (Real.pi / 2)) ^ 2 + (r * Real.sin (Real.pi / 2)) ^ 2) = 2 * Real.sqrt (p ^ 2 + r ^ 2) := by
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, sub_zero, add_zero, mul_one]; ring

/-- And no angle has a lower one. -/
theorem right_angle (p r ϑ : ℝ) : Real.sqrt ((p - r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2) + Real.sqrt ((p + r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2) ≤ 2 * Real.sqrt (p ^ 2 + r ^ 2) := by
  set A := Real.sqrt ((p - r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2)
  set B := Real.sqrt ((p + r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2)
  have hc := Real.sin_sq_add_cos_sq ϑ
  have a2 : A ^ 2 = p ^ 2 + r ^ 2 - 2 * p * (r * Real.cos ϑ) := by rw [Real.sq_sqrt (by positivity)]; linear_combination r ^ 2 * hc
  have b2 : B ^ 2 = p ^ 2 + r ^ 2 + 2 * p * (r * Real.cos ϑ) := by rw [Real.sq_sqrt (by positivity)]; linear_combination r ^ 2 * hc
  have hs : Real.sqrt (p ^ 2 + r ^ 2) ^ 2 = p ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg (A - B)]

/-! ## The step at 3 has a curvature of its own -/

/-- The walk of the step at 3. -/
abbrev walk3 : YangMills.Walk (Fin 15) := level167_three.walk

abbrev tab3 : Fin 15 → Fin 15 → ℕ := YangMills.brandt167_three

theorem walk3_P (i j : Fin 15) : walk3.P i j = (tab3 i j : ℝ) / 4 := by
  show ((tab3 i j : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = _
  norm_num

def near3 (i j : Fin 15) : Prop := i ≠ j ∧ (0 < tab3 i j ∨ 0 < tab3 j i)

instance : ∀ i j, Decidable (near3 i j) := fun i j => by unfold near3; infer_instance

theorem adj3_iff (i j : Fin 15) : (graph walk3.P).Adj i j ↔ near3 i j := by
  have h : ∀ i j, 0 < walk3.P i j ↔ 0 < tab3 i j := fun i j => by
    rw [walk3_P]; constructor
    · intro h; by_contra h0
      rw [Nat.le_zero.1 (not_lt.1 h0), Nat.cast_zero, zero_div] at h; exact lt_irrefl _ h
    · intro h; have : (0 : ℝ) < tab3 i j := by exact_mod_cast h
      positivity
  rw [graph, SimpleGraph.fromRel_adj, h, h, near3]

theorem reach3 (i : Fin 15) : (graph walk3.P).Reachable i 4 := by
  have s : ∀ i j, near3 i j → (graph walk3.P).Reachable i j := fun i j h => ((adj3_iff i j).2 h).reachable
  have r1 := s 1 4 (by decide); have r6 := s 6 4 (by decide); have r7 := s 7 4 (by decide); have r12 := s 12 4 (by decide)
  have r9 := (s 9 1 (by decide)).trans r1; have r14 := (s 14 1 (by decide)).trans r1; have r3 := (s 3 12 (by decide)).trans r12
  have r5 := (s 5 12 (by decide)).trans r12; have r2 := (s 2 7 (by decide)).trans r7; have r8 := (s 8 2 (by decide)).trans r2
  have r13 := (s 13 3 (by decide)).trans r3; have r10 := (s 10 9 (by decide)).trans r9; have r0 := (s 0 5 (by decide)).trans r5
  have r11 := (s 11 13 (by decide)).trans r13
  fin_cases i <;> first | assumption | exact SimpleGraph.Reachable.refl _

theorem le_hop3 {F : Fin 15 → ℤ} (hF : ∀ i j, near3 i j → F i - F j ≤ 1) (i j : Fin 15) : ((F i - F j : ℤ) : ℝ) ≤ hop walk3.P i j := by
  have w : ∀ {i j : Fin 15} (p : (graph walk3.P).Walk i j), F i - F j ≤ p.length := fun p => by
    induction p with
    | nil => simp
    | cons h p ih => rw [SimpleGraph.Walk.length_cons]; push_cast; have := hF _ _ ((adj3_iff _ _).1 h); linarith
  obtain ⟨p, hp⟩ := ((reach3 i).trans (reach3 j).symm).exists_walk_length_eq_dist
  have := w p
  rw [hp] at this
  unfold hop; exact_mod_cast this

theorem hop3_one {i j : Fin 15} (h : near3 i j) : hop walk3.P i j = 1 := by
  unfold hop; rw [SimpleGraph.dist_eq_one_iff_adj.2 ((adj3_iff i j).2 h), Nat.cast_one]

/-- Ollivier's curvature of a bond of the step at 3, from a plan by single steps and a potential, in whole numbers. -/
theorem curvature3_of {a b : Fin 15} (hab : near3 a b) (t : Fin 15 → Fin 15 → ℕ) (F : Fin 15 → ℤ) (k : ℤ) (h1 : ∀ i, ∑ j, t i j = tab3 a i) (h2 : ∀ j, ∑ i, t i j = tab3 b j)
    (hu : ∀ i j, t i j ≠ 0 → i = j ∨ near3 i j) (hk : ((∑ i, ∑ j, t i j * (if i = j then 0 else 1) : ℕ) : ℤ) = k) (hF : ∀ i j, near3 i j → F i - F j ≤ 1)
    (hv : ∑ i, (tab3 a i : ℤ) * F i - ∑ j, (tab3 b j : ℤ) * F j = k) : ollivier (hop walk3.P) walk3.P a b = 1 - k / 4 := by
  have hW : RH.ChemicalPotential.W1 (hop walk3.P) (walk3.P a) (walk3.P b) = (k : ℝ) / 4 := by
    refine W1_of_dual (T := fun i j => (t i j : ℝ) / 4) (f := fun i => (F i : ℝ)) ⟨fun i j => by positivity, fun i => ?_, fun j => ?_⟩ ?_ ?_ ?_
    · rw [← Finset.sum_div, walk3_P, ← h1 i]; push_cast; rfl
    · rw [← Finset.sum_div, walk3_P, ← h2 j]; push_cast; rfl
    · have e : (k : ℝ) / 4 = ∑ i, ∑ j, (t i j : ℝ) / 4 * (if i = j then 0 else 1 : ℝ) := by
        rw [← hk]; push_cast; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [e]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h0 : t i j = 0
      · rw [h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases hu i j h0 with rfl | h
        · unfold hop; rw [SimpleGraph.dist_self]; simp
        · rw [hop3_one h, if_neg h.1]
    · intro i j _ _
      have := le_hop3 hF i j
      push_cast at this; exact this
    · have hv' : (k : ℝ) = ∑ i, (tab3 a i : ℝ) * F i - ∑ j, (tab3 b j : ℝ) * F j := by rw [← hv]; push_cast; rfl
      simp only [walk3_P]
      rw [hv', sub_div, Finset.sum_div, Finset.sum_div]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [ollivier, if_neg hab.1, hW, hop3_one hab, div_one]

/-- In the step at 3 the bond from 4 to its conjugate 6 has the curvature `½`. -/
theorem curvature3_46 : ollivier (hop walk3.P) walk3.P 4 6 = 1 / 2 := by
  have h := curvature3_of (a := 4) (b := 6) (by decide) (fun i j => if (i = 1 ∧ j = 1) ∨ (i = 12 ∧ j = 12) ∨ (i = 7 ∧ j = 4) ∨ (i = 6 ∧ j = 8) then 1 else 0)
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [h]; norm_num

/-- And the bond from 4 to 7 is flat. -/
theorem curvature3_47 : ollivier (hop walk3.P) walk3.P 4 7 = 0 := by
  have h := curvature3_of (a := 4) (b := 7) (by decide) (fun i j => if (i = 1 ∧ j = 9) ∨ (i = 6 ∧ j = 4) ∨ (i = 7 ∧ j = 2) ∨ (i = 12 ∧ j = 5) then 1 else 0)
    ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [h]; norm_num

/-- What the plane sees of any matrix on the cells. -/
theorem seen_entries (T : Matrix (Fin 15) (Fin 15) ℝ) : seen T = !![(T 4 4 - T 4 6 - (T 6 4 - T 6 6)) / 2, (T 4 7 - T 4 8 - (T 6 7 - T 6 8)) / 2;
    (T 7 4 - T 7 6 - (T 8 4 - T 8 6)) / 2, (T 7 7 - T 7 8 - (T 8 7 - T 8 8)) / 2] := by
  have p : ∀ (v : Fin 15 → ℝ) (k : Fin 2), ∑ i, v i * plane i k = if k = 0 then v 4 - v 6 else v 7 - v 8 := fun v k => by
    fin_cases k <;> simp [Fin.sum_univ_succ, plane, goldenR, gold1, gold2] <;> ring
  ext a c
  have h : (planeᵀ * T * plane) a c = ∑ i, (∑ j, T i j * plane j c) * plane i a := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  rw [seen, Matrix.smul_apply, h, p]
  simp only [p]
  fin_cases a <;> fin_cases c <;> simp <;> ring

/-- A matrix that the swap `(4 6)(7 8)` leaves as it is commutes with Frobenius. -/
theorem perm_frob {T : Matrix (Fin 15) (Fin 15) ℝ} (hT : ∀ i j, T (frob167 i) (frob167 j) = T i j) : T * frobR = frobR * T := by
  have hf : ∀ i j, frobR i j = if frob167 i = j then 1 else 0 := fun i j => by
    simp only [frobR, frobZ, Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
    split_ifs <;> simp
  have hinv : ∀ i, frob167 (frob167 i) = i := by decide
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (frob167 j)]
  · rw [hinv, if_pos rfl, mul_one, ← hT i, hinv]
  · intro k _ hk
    rw [if_neg, mul_zero]
    intro e; exact hk (by rw [← e, hinv])
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- The step at 3 after one step of its own Ricci flow. -/
def flowed3 : Matrix (Fin 15) (Fin 15) ℝ := Matrix.of fun i j => weight level167_three h h0 h1 1 i j

/-- **On the golden plane** the bond of 4 with its conjugate 6 has got weaker, and nothing else has changed. -/
theorem flowed3_plane : flowed3 h0 h1 * plane = plane * !![-(1 - h / 2), 1; 1, 0] := by
  have hp : ∀ i j, flowed3 h0 h1 (frob167 i) (frob167 j) = flowed3 h0 h1 i j := fun i j => weight_perm level167_three frob167 (by decide +kernel) h0 h1 1 i j
  have hw : ∀ i j, flowed3 h0 h1 i j = (tab3 i j : ℝ) * (1 - h * ollivier (hop walk3.P) walk3.P i j) := fun i j => by
    show (tab3 i j : ℝ) * ∏ m ∈ Finset.range 1, _ = _
    rw [Finset.prod_range_one]; rfl
  have h2 := odd_in_plane (kept_no_crossing (perm_frob hp))
  rw [h2, ← Matrix.mul_assoc planeᵀ, show (1 / 2 : ℝ) • (planeᵀ * flowed3 h0 h1 * plane) = seen (flowed3 h0 h1) from rfl, seen_entries]
  have e4 : frob167 4 = 6 := by decide
  have e6 : frob167 6 = 4 := by decide
  have e7 : frob167 7 = 8 := by decide
  have m : ollivier (hop walk3.P) walk3.P 7 4 = 0 := by rw [ollivier_symm (hop_symm _), curvature3_47]
  have n46 : flowed3 h0 h1 4 6 = 1 - h / 2 := by rw [hw, curvature3_46, show tab3 4 6 = 1 by decide]; push_cast; ring
  have n64 : flowed3 h0 h1 6 4 = 1 - h / 2 := by rw [← n46, ← hp 4 6, e4, e6]
  have n47 : flowed3 h0 h1 4 7 = 1 := by rw [hw, curvature3_47, show tab3 4 7 = 1 by decide]; push_cast; ring
  have n68 : flowed3 h0 h1 6 8 = 1 := by rw [← n47, ← hp 4 7, e4, e7]
  have n74 : flowed3 h0 h1 7 4 = 1 := by rw [hw, m, show tab3 7 4 = 1 by decide]; push_cast; ring
  have n86 : flowed3 h0 h1 8 6 = 1 := by rw [← n74, ← hp 7 4, e4, e7]
  have z : ∀ i j, tab3 i j = 0 → flowed3 h0 h1 i j = 0 := fun i j e => by rw [hw, e]; simp
  rw [n46, n64, n47, n68, n74, n86, z 4 4 (by decide), z 6 6 (by decide), z 4 8 (by decide), z 6 7 (by decide), z 7 6 (by decide), z 8 4 (by decide), z 7 7 (by decide), z 7 8 (by decide), z 8 7 (by decide), z 8 8 (by decide)]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The flow turns the hands of the steps at 2 and at 3 by different angles.** With the size `h` at 2 and `k` at 3 the two weighted steps do not commute, by `2h/3 − k/2 − hk/6` of the quarter turn. -/
theorem flows_disagree {k : ℝ} : chain (put h0 h1 1 4 8) (put h0 h1 1 7 8) * !![-(1 - k / 2), 1; 1, 0] - !![-(1 - k / 2), 1; 1, 0] * chain (put h0 h1 1 4 8) (put h0 h1 1 7 8) =
    (2 * h / 3 - k / 2 - h * k / 6) • J := by
  rw [(first_step h0 h1).1, (first_step h0 h1).2, chain]
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- They have hands in common for one size only, `k = 4h/(3 + h)`; for the same size at both primes they have none. -/
theorem agree_iff {k : ℝ} : chain (put h0 h1 1 4 8) (put h0 h1 1 7 8) * !![-(1 - k / 2), 1; 1, 0] = !![-(1 - k / 2), 1; 1, 0] * chain (put h0 h1 1 4 8) (put h0 h1 1 7 8) ↔ k = 4 * h / (3 + h) := by
  have h3 : (3 + h : ℝ) ≠ 0 := by positivity
  rw [← sub_eq_zero, flows_disagree h0 h1, eq_div_iff h3]
  constructor
  · intro e
    have := congrFun (congrFun e 1) 0
    simp [J] at this; linarith
  · intro e
    have : 2 * h / 3 - k / 2 - h * k / 6 = 0 := by linarith
    rw [this, zero_smul]

end RH.ThesisDirac
