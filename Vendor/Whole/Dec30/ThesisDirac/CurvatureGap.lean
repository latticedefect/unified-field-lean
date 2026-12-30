import Vendor.Whole.Dec30.ThesisDirac.HandsStay

/-!
# From the curvature of the network at 167 to a gap of the electron on the golden plane, in one statement

Tom, 2026-12-30: "wire it up adn test we got this". Twelfth file of the folder. It joins `BondMass.lean` and `CurvatureMass.lean` into one theorem, and ties the hop in it to Dirac's in `FccLinks.lean`.

* `whole d A w T`: the electron on a lattice with the network at 167 in every site. A field has the 15 cells of the network and the two components of the spin. Its golden plane hops to the 12 neighbours of the face-centred cubic lattice of the spacing `A`, with a weight `w` on every bond; in every site it makes the network's step `T`.
* **`motion_is_hop`**: the hop is `linkHop`, Dirac's without mass and Wilson's term, in the frame of the golden plane. **`whole_plane`**: if `T` is a 2 by 2 matrix `C` on the golden plane, the electron is there the hop and `C`, and nothing leaves the plane. **`others_stay`**: the other 13 waves do not hop.
* **`motion_symm`**: the hop is symmetric if a bond weighs the same both ways.
* **`gap_of_chain`**: on any finite lattice, for any such weights, every energy of the electron on the golden plane is at least `|c − a|/√5` away from `−c/2`, for a step with `a` on the outer bonds of the chain `4 – 8 – 7 – 6` and `c` on the middle one.
* **`flow_gap`**: so after any number of steps of the network's own Ricci flow (`RH.RicciMirror.weight`). **`curvature_gap`**: after one step of the size `h` the distance from `−½ + h/6` is at least `2h/(3√5)`.
* **`gap_reached_on_torus`**, **`curvature_gap_reached`**: and it is reached from both sides, by two waves on a lattice of four sites round with equal weights and the spacing `2√5/(5 + h)`.

**The chain.** Ollivier's curvature is `+1/3` on the bond `7 – 8` and `−1/3` on `4 – 8` (`curvature_middle`, `curvature_outer`). The flow multiplies the bonds by `1 − h/3` and `1 + h/3` (`first_step`) and keeps Frobenius (`put_kept`), so the golden plane stays closed (`flow_mass`). On it the step has `−2h/(3√5)` of `γ⁰` (`chain_split`), and that anticommutes with
the hop. That the flow could not turn the hop as well is `weights_keep_hands`; the proof here does not need it, because the hop is given.

**Where the gap is.** With the hop's momentum `K` the energies are `−c/2 ± √((|K| ∓ b)² + m²)`, `b = (5 + h)/(2√5)`. The gap lies at `|K| = b` and not at rest. The hop's momentum is at most `1/A` along an axis, so on a lattice with `A` larger than about `1/b` the electron does not get there: the bound holds and is not reached, and then there is a distance without any flow too.

**Triviality check.** `gap_of_chain` is `(E + c/2)²|φ|² = |H₀φ|² + m²|φ|²`, because the mass term anticommutes with a symmetric `H₀`. What is not general is the number.
**Put in:** what `HandsStay.lean` lists: the network in every site, `γ⁵` matched to the golden `Z` before the flow and not again after it, no Wilson term, a number for each bond and no phase. And more: that the step at 2 is an energy, of the strength 1 in the units of the hop; that only the golden plane hops; that every site makes the same `h`; Ollivier's
curvature without idleness (with the other usual choice the bonds have `+2/3` and `−1/3`, and the mass is `h/√5`); that the counts are weighed and not the walk (`walk_slope`). With Wilson's term of the sign of the mass the bound stays, in every field of light and colour (`WilsonGap.lean`); one of the other sign can cancel the mass. That the golden pair is the electron's hands is a reading.
**Tested outside Lean** (numpy, the matrix of `whole`, the curvatures from a separate transport solver; and again by an independent reader with a matrix of their own): on 32 sites, 960 by 960, with random weights the bound holds and the golden states have nothing of the other 13 waves, to `10⁻¹⁵`. On the infinite lattice with equal weights and
`A = ½` it is reached, to six digits, after 1 to 12 steps of the flow of the size `0.3`. The least distance is zero if the bonds are left equal (no flow, or the curvature of the middle bond taken like that of the outer ones, or without its sign), and if the hands are matched again after the flow. After one step, for all `h` tried, no energy of the other 13 waves lies in the gap; after more it can (for `h = 0.3` from the seventh step on).

What is not here: that last sentence in Lean; what `h` is in the world.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden RH.ChemicalPotential RH.RicciMirror RH.DiracTwistor
open Thermo47 (cuboct)
attribute [-instance] Classical.decEq Classical.propDecidable

variable {X : Type*} [AddCommGroup X]

/-! ## The electron with the network in every cell -/

/-- The golden plane over `ℂ`. -/
def planeC : Matrix (Fin 15) (Fin 2) ℂ := plane.map Complex.ofRealHom

theorem planeC_gram : planeCᵀ * planeC = (2 : ℂ) • 1 := by
  rw [planeC, ← Matrix.transpose_map, ← Matrix.map_mul, plane_gram]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **The electron on a lattice with the network at 167 in every site.** A field has the 15 cells of the network (rows) and the two components of the spin (columns). It hops to the 12 neighbours by Dirac's hop on the golden plane, `Z` times the spin along the way (`step_gold`), with the weight `w` on every bond, and in every site it makes the
network's step `T`. -/
def whole (d : ℤ × ℤ × ℤ → X) (a : ℝ) (w : X → ℤ × ℤ × ℤ → ℝ) (T : Matrix (Fin 15) (Fin 15) ℝ) (ψ : X → Matrix (Fin 15) (Fin 2) ℂ) (x : X) : Matrix (Fin 15) (Fin 2) ℂ :=
  ∑ v ∈ cuboct, ((w x v : ℂ) * (Complex.I / (8 * a))) • (((1 / 2 : ℂ) • (planeC * toC gZ * planeCᵀ)) * ψ (x + d v) * (spin (toward v))ᵀ) + T.map Complex.ofRealHom * ψ x

/-- The hop on the golden plane by itself. -/
def motion (d : ℤ × ℤ × ℤ → X) (a : ℝ) (w : X → ℤ × ℤ × ℤ → ℝ) (φ : X → Matrix (Fin 2) (Fin 2) ℂ) (x : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ v ∈ cuboct, ((w x v : ℂ) * (Complex.I / (8 * a))) • (toC gZ * φ (x + d v) * (spin (toward v))ᵀ)

/-- A field of hands and spin as Dirac's four components. -/
def four (φ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) Unit ℂ := Matrix.of fun i _ => φ (finProdFinEquiv.symm i : Fin 2 × Fin 2).1 (finProdFinEquiv.symm i : Fin 2 × Fin 2).2

theorem tens_four (P Q φ : Matrix (Fin 2) (Fin 2) ℂ) : tens P Q * four φ = four (P * φ * Qᵀ) := by
  ext i u
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin (2 * 2)), Fintype.sum_prod_type]
  simp only [four, Matrix.of_apply, tens, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

/-- **It is the hop of `FccLinks.lean`**, Dirac's on the face-centred cubic lattice, without mass and Wilson's term and with a weight on every bond, in the frame of the golden plane. -/
theorem motion_is_hop (d : ℤ × ℤ × ℤ → X) (a : ℝ) (w : X → ℤ × ℤ × ℤ → ℝ) (φ : X → Matrix (Fin 2) (Fin 2) ℂ) (x : X) :
    linkHop d a 0 0 (fun x v => ((w x v : ℂ) • 1 : Matrix Unit Unit ℂ)) (fun y => clock4 tilt * four (φ y)) x = clock4 tilt * four (motion d a w φ x) := by
  have h1 : clock4 tilt * clock4 (-tilt) = 1 := clock4_mul_neg tilt
  have hs : ∀ v, step a 0 v * clock4 tilt = clock4 tilt * ((Complex.I / (8 * a) : ℂ) • tens (toC gZ) (spin (toward v))) := fun v => by
    rw [← step_gold]; simp only [← Matrix.mul_assoc]; rw [h1, Matrix.one_mul]
  have fs : ∀ (s : Finset (ℤ × ℤ × ℤ)) (f : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) ℂ), four (∑ v ∈ s, f v) = ∑ v ∈ s, four (f v) := fun s f => by
    ext i u; simp [four, Matrix.sum_apply]
  have fm : ∀ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ), four (c • M) = c • four M := fun c M => by ext i u; simp [four]
  rw [linkHop, motion, fs, Matrix.mul_sum]
  simp only [zero_div, mul_zero, add_zero, Complex.ofReal_zero, zero_smul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hU : four (φ (x + d v)) * ((w x v : ℂ) • (1 : Matrix Unit Unit ℂ))ᵀ = (w x v : ℂ) • four (φ (x + d v)) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one]
  rw [Matrix.mul_assoc (step a 0 v), Matrix.mul_assoc (clock4 tilt), hU, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (step a 0 v), hs, Matrix.mul_assoc (clock4 tilt), Matrix.smul_mul, tens_four, fm,
    Matrix.mul_smul, Matrix.mul_smul, smul_smul]

/-- **On the golden plane the whole electron is the hop and the plane's step**, with nothing left out. -/
theorem whole_plane {T : Matrix (Fin 15) (Fin 15) ℝ} {C : Matrix (Fin 2) (Fin 2) ℝ} (hT : T * plane = plane * C) (d : ℤ × ℤ × ℤ → X) (a : ℝ) (w : X → ℤ × ℤ × ℤ → ℝ) (φ : X → Matrix (Fin 2) (Fin 2) ℂ) (x : X) :
    whole d a w T (fun y => planeC * φ y) x = planeC * (motion d a w φ x + toC C * φ x) := by
  have h2 : T.map Complex.ofRealHom * planeC = planeC * toC C := by
    rw [planeC, ← Matrix.map_mul, hT, Matrix.map_mul]
  have e2 : T.map Complex.ofRealHom * (planeC * φ x) = planeC * (toC C * φ x) := by rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc]
  simp only [whole, motion, Matrix.mul_add, Matrix.mul_sum, e2]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_smul]
  congr 1
  have e : ((1 / 2 : ℂ) • (planeC * toC gZ * planeCᵀ)) * (planeC * φ (x + d v)) = planeC * (toC gZ * φ (x + d v)) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc (planeC * toC gZ) planeCᵀ, ← Matrix.mul_assoc planeCᵀ planeC, planeC_gram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    norm_num
  rw [e]; simp only [Matrix.mul_assoc]

/-! ## Energies on finitely many sites -/

variable [Fintype X]

/-- The product of two fields. -/
def pair2 (φ χ : X → Matrix (Fin 2) (Fin 2) ℂ) : ℂ := ∑ x, ((φ x)ᴴ * χ x).trace

theorem spin_herm (n : Fin 3 → ℝ) : (spin n)ᴴ = spin n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin, sig, Matrix.conjTranspose_apply]

theorem spin_back (v : ℤ × ℤ × ℤ) : spin (toward (-v)) = -spin (toward v) := by
  simp only [spin, toward, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Complex.ofReal_neg, neg_smul, neg_add]

theorem real_herm {M : Matrix (Fin 2) (Fin 2) ℝ} (h : Mᵀ = M) : (toC M)ᴴ = toC M := by
  ext i j
  have := congrFun (congrFun h i) j
  rw [Matrix.transpose_apply] at this
  simp [Matrix.conjTranspose_apply, this]

/-- **The hop is symmetric** if a bond weighs the same both ways. -/
theorem motion_symm {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) (a : ℝ) {w : X → ℤ × ℤ × ℤ → ℝ} (hw : ∀ x, ∀ v ∈ cuboct, w (x + d v) (-v) = w x v) (φ χ : X → Matrix (Fin 2) (Fin 2) ℂ) :
    pair2 φ (motion d a w χ) = pair2 (motion d a w φ) χ := by
  have hneg : ∀ v ∈ cuboct, -v ∈ cuboct := by decide +kernel
  have hZ : (toC gZ)ᴴ = toC gZ := real_herm (by rw [gZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  simp only [pair2, motion, Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := cuboct)]
  refine Finset.sum_nbij' (fun v => -v) (fun v => -v) hneg hneg (by simp) (by simp) fun v hv => ?_
  refine Fintype.sum_equiv (Equiv.addRight (d v)) _ _ fun x => ?_
  have hT : ((spin (toward v))ᵀ)ᴴ = (spin (toward v))ᵀ := by
    ext i j
    show star (spin (toward v) i j) = spin (toward v) j i
    exact congrFun (congrFun (spin_herm (toward v)) j) i
  have hI : star ((w x v : ℂ) * (Complex.I / (8 * a))) = -((w x v : ℂ) * (Complex.I / (8 * a))) := by
    simp [Complex.conj_ofReal, map_div₀]; ring
  simp only [Equiv.coe_addRight, hw x v hv, hd, add_neg_cancel_right, spin_back, Matrix.transpose_neg, Matrix.mul_neg, smul_neg, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hZ, hT, hI,
    neg_smul, neg_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
  congr 1
  rw [Matrix.mul_assoc (spin (toward v))ᵀ, Matrix.trace_mul_comm (spin (toward v))ᵀ]
  simp only [Matrix.mul_assoc]

theorem trace_self (A : Matrix (Fin 2) (Fin 2) ℂ) : (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- The square of the size of a field. -/
def size2 (φ : X → Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ∑ x, ∑ i, ∑ j, ‖φ x j i‖ ^ 2

theorem pair2_self (φ : X → Matrix (Fin 2) (Fin 2) ℂ) : pair2 φ φ = (size2 φ : ℂ) := by
  rw [pair2, size2]; push_cast
  exact Finset.sum_congr rfl fun x _ => by rw [trace_self]; push_cast; rfl

theorem size2_nonneg (φ : X → Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ size2 φ := by unfold size2; positivity

theorem size2_pos {φ : X → Matrix (Fin 2) (Fin 2) ℂ} (h : φ ≠ 0) : 0 < size2 φ := by
  refine lt_of_le_of_ne (size2_nonneg φ) fun h0 => h ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 h0.symm
  funext x; ext j i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 (h1 x (Finset.mem_univ x)) i (Finset.mem_univ i)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h2 j (Finset.mem_univ j)
  simpa using h3

/-- **The gap, for any step that is the chain on the golden plane.** Every energy of the whole electron on the golden plane is at least `|c − a|/√5` away from `−c/2`: on every finite lattice, for all weights between the sites that are the same both ways. -/
theorem gap_of_chain {T : Matrix (Fin 15) (Fin 15) ℝ} {α γ : ℝ} (hT : T * plane = plane * chain α γ) {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) (a : ℝ) {w : X → ℤ × ℤ × ℤ → ℝ}
    (hw : ∀ x, ∀ v ∈ cuboct, w (x + d v) (-v) = w x v) {φ : X → Matrix (Fin 2) (Fin 2) ℂ} (hφ : φ ≠ 0) {E : ℝ}
    (hE : ∀ x, whole d a w T (fun y => planeC * φ y) x = (E : ℂ) • (planeC * φ x)) : |γ - α| / Real.sqrt 5 ≤ |E + γ / 2| := by
  set b : ℝ := (4 * α + γ) / 2 * (Real.sqrt 5)⁻¹
  set m : ℝ := (γ - α) * (Real.sqrt 5)⁻¹ with hm
  set e : ℝ := E + γ / 2 with he
  have hc : toC (chain α γ) = ((-(γ / 2) : ℝ) : ℂ) • 1 + (b : ℂ) • toC gZ + (m : ℂ) • toC gX := by
    rw [chain_split]; ext i j; fin_cases i <;> fin_cases j <;> simp [b, m]
  have hZs : (toC gZ)ᴴ = toC gZ := real_herm (by rw [gZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hXs : (toC gX)ᴴ = toC gX := real_herm gX_transpose
  have hXX : toC gX * toC gX = 1 := by rw [← toC_mul, X_sq, toC_one]
  have hXZ : toC gX * toC gZ = -(toC gZ * toC gX) := by
    have : gX * gZ = -(gZ * gX) := by rw [gX_eq, gZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [← toC_mul, this, ← toC_mul]; ext i j; simp only [Matrix.map_apply, Matrix.neg_apply, map_neg]
  -- the equation on the plane
  have h1 : ∀ x, motion d a w φ x + toC (chain α γ) * φ x = (E : ℂ) • φ x := fun x => by
    have h := hE x
    rw [whole_plane hT, ← Matrix.mul_smul] at h
    have h' := congrArg (planeCᵀ * ·) h
    simp only [← Matrix.mul_assoc, planeC_gram, Matrix.smul_mul, Matrix.one_mul] at h'
    exact smul_right_injective _ (two_ne_zero) h'
  set A : X → Matrix (Fin 2) (Fin 2) ℂ := fun x => motion d a w φ x + (b : ℂ) • (toC gZ * φ x) with hA
  have h2 : ∀ x, (e : ℂ) • φ x = A x + (m : ℂ) • (toC gX * φ x) := fun x => by
    have h := h1 x
    rw [hc, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul] at h
    simp only [hA, he]; push_cast
    rw [add_smul, ← h]; push_cast; module
  -- the massless part is symmetric, and the mass term changes its sign
  have sZ : ∀ χ ξ : X → Matrix (Fin 2) (Fin 2) ℂ, pair2 χ (fun x => toC gZ * ξ x) = pair2 (fun x => toC gZ * χ x) ξ := fun χ ξ => by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_mul, hZs, Matrix.mul_assoc]
  have sX : ∀ χ ξ : X → Matrix (Fin 2) (Fin 2) ℂ, pair2 χ (fun x => toC gX * ξ x) = pair2 (fun x => toC gX * χ x) ξ := fun χ ξ => by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_mul, hXs, Matrix.mul_assoc]
  have add_r : ∀ χ ξ η : X → Matrix (Fin 2) (Fin 2) ℂ, pair2 χ (fun x => ξ x + η x) = pair2 χ ξ + pair2 χ η := fun χ ξ η => by
    simp only [pair2, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  have add_l : ∀ χ ξ η : X → Matrix (Fin 2) (Fin 2) ℂ, pair2 (fun x => χ x + ξ x) η = pair2 χ η + pair2 ξ η := fun χ ξ η => by
    simp only [pair2, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib]
  have mul_r : ∀ (t : ℝ) (χ ξ : X → Matrix (Fin 2) (Fin 2) ℂ), pair2 χ (fun x => (t : ℂ) • ξ x) = t * pair2 χ ξ := fun t χ ξ => by
    simp only [pair2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  have mul_l : ∀ (t : ℝ) (χ ξ : X → Matrix (Fin 2) (Fin 2) ℂ), pair2 (fun x => (t : ℂ) • χ x) ξ = t * pair2 χ ξ := fun t χ ξ => by
    simp only [pair2, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  set u : X → Matrix (Fin 2) (Fin 2) ℂ := fun x => toC gX * φ x with hu
  have hXA : ∀ x, toC gX * A x = -(motion d a w u x + (b : ℂ) • (toC gZ * u x)) := fun x => by
    simp only [hA, hu, motion, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← smul_neg]; congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXZ]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hXZ, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  have cross : pair2 A u + pair2 u A = 0 := by
    have e1 : pair2 u A = pair2 φ (fun x => toC gX * A x) := (sX φ A).symm
    have e2 : pair2 φ (fun x => toC gX * A x) = -(pair2 φ (motion d a w u) + b * pair2 φ (fun x => toC gZ * u x)) := by
      rw [show (fun x => toC gX * A x) = fun x => ((-1 : ℝ) : ℂ) • (motion d a w u x + (b : ℂ) • (toC gZ * u x)) from funext fun x => by rw [hXA]; push_cast; module, mul_r, add_r, mul_r]
      push_cast; ring
    have e3 : pair2 A u = pair2 (motion d a w φ) u + b * pair2 (fun x => toC gZ * φ x) u := by rw [hA, add_l, mul_l]
    rw [e1, e2, e3, motion_symm hd a hw, sZ]; ring
  have huu : pair2 u u = pair2 φ φ := by
    rw [hu, ← sX]
    refine Finset.sum_congr rfl fun x _ => ?_
    show ((φ x)ᴴ * (toC gX * (toC gX * φ x))).trace = _
    rw [← Matrix.mul_assoc (toC gX), hXX, Matrix.one_mul]
  have total : ((e ^ 2 * size2 φ : ℝ) : ℂ) = ((size2 A + m ^ 2 * size2 φ : ℝ) : ℂ) := by
    have l : pair2 (fun x => (e : ℂ) • φ x) (fun x => (e : ℂ) • φ x) = e * (e * pair2 φ φ) := by rw [mul_l, mul_r]
    have r : pair2 (fun x => (e : ℂ) • φ x) (fun x => (e : ℂ) • φ x) = pair2 A A + m * (pair2 A u + pair2 u A) + m * (m * pair2 u u) := by
      rw [show (fun x => (e : ℂ) • φ x) = fun x => A x + (m : ℂ) • u x from funext h2, add_l A (fun x => (m : ℂ) • u x), add_r A A (fun x => (m : ℂ) • u x), add_r (fun x => (m : ℂ) • u x) A (fun x => (m : ℂ) • u x), mul_r m A u, mul_l m u A,
        mul_l m u (fun x => (m : ℂ) • u x), mul_r m u u]; ring
    rw [cross, huu, mul_zero, add_zero, l] at r
    rw [pair2_self, pair2_self] at r
    push_cast; linear_combination r
  have real := Complex.ofReal_injective total
  have hp := size2_pos hφ
  have hA0 := size2_nonneg A
  have key : m ^ 2 ≤ e ^ 2 := by
    by_contra hn
    have : e ^ 2 * size2 φ < m ^ 2 * size2 φ := mul_lt_mul_of_pos_right (not_le.1 hn) hp
    linarith
  have : |m| ≤ |e| := sq_le_sq.1 key
  rwa [hm, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5))), ← div_eq_mul_inv] at this

/-! ## The whole chain -/

variable {h : ℝ} (h0 : 0 < h) (h1 : h < 1)

/-- **After any number of steps of the Ricci flow** the energies of the electron on the golden plane keep the distance that the middle bond has got from the outer ones, over `√5`. -/
theorem flow_gap (n : ℕ) {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) (a : ℝ) {w : X → ℤ × ℤ × ℤ → ℝ} (hw : ∀ x, ∀ v ∈ cuboct, w (x + d v) (-v) = w x v)
    {φ : X → Matrix (Fin 2) (Fin 2) ℂ} (hφ : φ ≠ 0) {E : ℝ} (hE : ∀ x, whole d a w (flowed h0 h1 n) (fun y => planeC * φ y) x = (E : ℂ) • (planeC * φ x)) :
    |put h0 h1 n 7 8 - put h0 h1 n 4 8| / Real.sqrt 5 ≤ |E + put h0 h1 n 7 8 / 2| :=
  gap_of_chain (flow_mass h0 h1 n).2.1 hd a hw hφ hE

/-- **From the curvature of the network to the gap of the electron.** Put the network at 167 in every site of a finite lattice, let each make one step `h` of its own Ricci flow, and let the electron hop between the sites by Dirac's hop, with any weights that are the same both ways. No energy it has on the golden plane is nearer to `−½ + h/6` than
`2h/(3√5)`. -/
theorem curvature_gap {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) (a : ℝ) {w : X → ℤ × ℤ × ℤ → ℝ} (hw : ∀ x, ∀ v ∈ cuboct, w (x + d v) (-v) = w x v)
    {φ : X → Matrix (Fin 2) (Fin 2) ℂ} (hφ : φ ≠ 0) {E : ℝ} (hE : ∀ x, whole d a w (flowed h0 h1 1) (fun y => planeC * φ y) x = (E : ℂ) • (planeC * φ x)) :
    2 * h / (3 * Real.sqrt 5) ≤ |E - (-(1 / 2) + h / 6)| := by
  have g := flow_gap h0 h1 1 hd a hw hφ hE
  rw [(first_step h0 h1).1, (first_step h0 h1).2] at g
  have e1 : |1 - h / 3 - (1 + h / 3)| / Real.sqrt 5 = 2 * h / (3 * Real.sqrt 5) := by
    rw [show 1 - h / 3 - (1 + h / 3) = -(2 * h / 3) by ring, abs_neg, abs_of_pos (by positivity)]; field_simp
  rw [e1, show E + (1 - h / 3) / 2 = E - (-(1 / 2) + h / 6) by ring] at g
  exact g

/-- The lattice of the test: four sites round in each direction. The neighbour the other way is the neighbour back. -/
def torus (v : ℤ × ℤ × ℤ) : ZMod 4 × ZMod 4 × ZMod 4 := (v.1, v.2.1, v.2.2)

theorem torus_neg (v : ℤ × ℤ × ℤ) : torus (-v) = -torus v := by simp [torus]

/-! ## The bound is reached -/

/-- A quarter turn from site to site. -/
def quarter (n : ZMod 4) : ℂ := ![1, Complex.I, -1, -Complex.I] n

theorem site_next (n : ZMod 4) : quarter (n + 1) = Complex.I * quarter n := by
  fin_cases n <;> simp [quarter] <;> rfl

theorem site_back (n : ZMod 4) : quarter (n + -1) = -(Complex.I * quarter n) := by
  have h := site_next (n + -1)
  rw [neg_add_cancel_right] at h
  rw [h, ← mul_assoc, Complex.I_mul_I]; ring

/-- Over the 12 neighbours the spins along the way, each with the quarter turn of its first step, add up to `8i σ₁`. -/
theorem wave_sum (n : ZMod 4) : ∑ v ∈ cuboct, quarter (n + (v.1 : ZMod 4)) • (spin (toward v))ᵀ = (8 * Complex.I * quarter n) • (sig 0)ᵀ := by
  have q1 := site_next n; have q2 := site_back n
  have s : ∀ g : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) ℂ, ∑ v ∈ cuboct, g v = g (1, 1, 0) + g (1, -1, 0) + g (-1, 1, 0) + g (-1, -1, 0) + g (1, 0, 1) + g (1, 0, -1) + g (-1, 0, 1) + g (-1, 0, -1) +
      g (0, 1, 1) + g (0, 1, -1) + g (0, -1, 1) + g (0, -1, -1) := fun g => by
    rw [cuboct]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; abel
  rw [s]
  simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, add_zero, q1, q2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, sig, toward] <;> ring

/-- **The bound is reached, from both sides.** On four sites round, with all weights 1 and the spacing `2√5/(4α + γ)`, there is a wave with the energy `−γ/2 + (γ − α)/√5`, and one with `−γ/2 − (γ − α)/√5`. -/
theorem gap_reached_on_torus {T : Matrix (Fin 15) (Fin 15) ℝ} {α γ : ℝ} (hT : T * plane = plane * chain α γ) (hb : 4 * α + γ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ φ : ZMod 4 × ZMod 4 × ZMod 4 → Matrix (Fin 2) (Fin 2) ℂ, φ ≠ 0 ∧ ∀ x, whole torus (2 * Real.sqrt 5 / (4 * α + γ)) (fun _ _ => 1) T (fun y => planeC * φ y) x =
      ((-(γ / 2) + s * ((γ - α) / Real.sqrt 5) : ℝ) : ℂ) • (planeC * φ x) := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have h5c : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h5
  have hbc : ((4 * α + γ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- a state of the mass term, with the spin along the first axis
  set N : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0] with hN
  set P : Matrix (Fin 2) (Fin 2) ℂ := (1 + (s : ℂ) • toC gX) * N with hP
  have hXX : toC gX * toC gX = 1 := by rw [← toC_mul, X_sq, toC_one]
  have hXP : toC gX * P = (s : ℂ) • P := by
    have : toC gX * (1 + (s : ℂ) • toC gX) = (s : ℂ) • (1 + (s : ℂ) • toC gX) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hXX, smul_add, smul_smul, show (s : ℂ) * s = 1 by exact_mod_cast ss, one_smul, add_comm]
    rw [hP, ← Matrix.mul_assoc, this, Matrix.smul_mul]
  have hPS : P * (sig 0)ᵀ = P := by
    have : N * (sig 0)ᵀ = N := by ext i j; fin_cases i <;> fin_cases j <;> simp [hN, sig, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hP, Matrix.mul_assoc, this]
  have hP0 : P ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 1) 0
    rw [hP, gX_eq] at h
    simp [hN, Matrix.mul_apply, Fin.sum_univ_two] at h
    rcases hs with rfl | rfl <;> simp [h5] at h
  refine ⟨fun x => quarter x.1 • P, fun h0 => ?_, fun x => ?_⟩
  · have h := congrFun h0 (0, 0, 0)
    have : quarter 0 = 1 := by simp [quarter]
    simp only [this, one_smul, Pi.zero_apply] at h
    exact hP0 h
  have hm : motion torus (2 * Real.sqrt 5 / (4 * α + γ)) (fun _ _ => 1) (fun x => quarter x.1 • P) x = (-(((4 * α + γ) / 2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ)) • (toC gZ * (quarter x.1 • P)) := by
    have e : ∀ v ∈ cuboct, (((1 : ℝ) : ℂ) * (Complex.I / (8 * ((2 * Real.sqrt 5 / (4 * α + γ) : ℝ) : ℂ)))) • (toC gZ * (quarter (x + torus v).1 • P) * (spin (toward v))ᵀ) =
        (Complex.I / (8 * ((2 * Real.sqrt 5 / (4 * α + γ) : ℝ) : ℂ))) • (toC gZ * P * (quarter (x.1 + (v.1 : ZMod 4)) • (spin (toward v))ᵀ)) := fun v _ => by
      show _ • (toC gZ * (quarter (x.1 + (v.1 : ZMod 4)) • P) * _) = _
      rw [Complex.ofReal_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [motion, Finset.sum_congr rfl e, ← Finset.smul_sum, ← Matrix.mul_sum, wave_sum, Matrix.mul_smul, Matrix.mul_assoc, hPS, smul_smul, Matrix.mul_smul, smul_smul]
    congr 1
    have h5s : ((Real.sqrt 5 : ℝ) : ℂ) * (Real.sqrt 5 : ℝ) = 5 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have key : Complex.I / (8 * ((2 * Real.sqrt 5 / (4 * α + γ) : ℝ) : ℂ)) = Complex.I * ((4 * α + γ : ℝ) : ℂ) / (16 * (Real.sqrt 5 : ℝ)) := by
      push_cast at hbc ⊢; field_simp; ring
    rw [key]
    push_cast
    field_simp
    linear_combination (16 * quarter x.1 * (4 * (α : ℂ) + γ)) * Complex.I_sq
  have hc : toC (chain α γ) = ((-(γ / 2) : ℝ) : ℂ) • 1 + (((4 * α + γ) / 2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • toC gZ + (((γ - α) * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • toC gX := by
    rw [chain_split]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [whole_plane hT, hm, hc]
  beta_reduce
  rw [← Matrix.mul_smul planeC]
  congr 1
  have hXY : toC gX * (quarter x.1 • P) = (s : ℂ) • (quarter x.1 • P) := by rw [Matrix.mul_smul, hXP, smul_comm]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hXY]
  generalize quarter x.1 • P = Y
  rw [div_eq_mul_inv]
  push_cast; module

/-- **After one step of the flow**: at the spacing `2√5/(5 + h)` two waves have the energies `−½ + h/6 ± 2h/(3√5)`. So `2h/(3√5)` in `curvature_gap` cannot be made larger. -/
theorem curvature_gap_reached {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ φ : ZMod 4 × ZMod 4 × ZMod 4 → Matrix (Fin 2) (Fin 2) ℂ, φ ≠ 0 ∧
    ∀ x, whole torus (2 * Real.sqrt 5 / (5 + h)) (fun _ _ => 1) (flowed h0 h1 1) (fun y => planeC * φ y) x = ((-(1 / 2) + h / 6 + s * (2 * h / (3 * Real.sqrt 5)) : ℝ) : ℂ) • (planeC * φ x) := by
  have hT := (flow_mass h0 h1 1).2.1
  rw [(first_step h0 h1).1, (first_step h0 h1).2] at hT
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨φ, hφ, hE⟩ := gap_reached_on_torus hT (by have : (0 : ℝ) < 5 + h := by linarith
                                                    rw [show 4 * (1 + h / 3) + (1 - h / 3) = 5 + h by ring]; exact this.ne') hs'
  refine ⟨φ, hφ, fun x => ?_⟩
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have e1 : 4 * (1 + h / 3) + (1 - h / 3) = 5 + h := by ring
  have e2 : -((1 - h / 3) / 2) + -s * ((1 - h / 3 - (1 + h / 3)) / Real.sqrt 5) = -(1 / 2) + h / 6 + s * (2 * h / (3 * Real.sqrt 5)) := by field_simp; ring
  have := hE x
  rwa [e1, e2] at this

/-- The other waves of the network do not hop: on a field that has nothing on the golden plane the whole electron is the network's step. -/
theorem others_stay (d : ℤ × ℤ × ℤ → X) (a : ℝ) (w : X → ℤ × ℤ × ℤ → ℝ) (T : Matrix (Fin 15) (Fin 15) ℝ) {ψ : X → Matrix (Fin 15) (Fin 2) ℂ} (hψ : ∀ x, planeCᵀ * ψ x = 0) (x : X) :
    whole d a w T ψ x = T.map Complex.ofRealHom * ψ x := by
  rw [whole, Finset.sum_eq_zero, zero_add]
  intro v _
  rw [Matrix.smul_mul, Matrix.mul_assoc (planeC * toC gZ), hψ]; simp

end RH.ThesisDirac
