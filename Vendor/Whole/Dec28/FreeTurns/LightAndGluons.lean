import Vendor.Whole.Dec28.FreeTurns.Sheet
import Vendor.Whole.Dec24.OpenaiLawBridge.Lattice
import Vendor.Whole.Dec23.OneBox.BoxFlux
import Vendor.Whole.Dec25.WeakCoupling.SharedFrame
import YmGapWick.UnitaryCommutant

/-!
# Light may be turned by any angle, the gluons of SU(2) only by a half turn

Tom, 2026-12-28: "there has to be something symetry of light vs symteyr of gluones"; "Prove the turning. Any angle for U(1), only ±1 for SU(2), in Lean; doesn't give the gap".

`Sheet.lean` at two gauge groups of the same lattice, OpenAI's `(ℤ/l)⁴`.

* **Light.** `u1Group` is U(1); `phase θ` its element `e^{iθ}`, and there are no others (`phase_surj`). **`light_free`**: a sheet of links turned by any angle leaves the energy of every field as it was. `light_sheet_iff`: the angle has to be the same all over the
  sheet. `light_law`: so every mean is the same after the turn, at every coupling. `light_line`: the loop once round the torus through the sheet gets the factor `e^{iθ}`.
* **Gluons.** **`su2_free_iff`**: for SU(2) the turn is free exactly for `1` and `-1`. `su2_sheet_iff`: also if each link of the sheet has its own turn. **`su2_angle_iff`**: a turn by the angle `θ` about an axis is free exactly when `sin θ = 0`. `gluon_line`: the half turn
  changes the sign of the loop round the torus.
* `suN_free_iff`: for SU(n + 1) the free turns are the scalars `ω` with `ω^{n+1} = 1`; three for SU(3).
* **The cost between.** **`su2_cost`**, `su2_angle_cost`: for a turn by `θ` there is a field of energy zero on which it costs `2 l³ sin² θ`, so an amount for every link of the sheet.
* `light_and_gluons`: the two side by side.

**What it says.** Light has a symmetry with a continuous angle, the gluons of SU(2) one with two values. In the physics of light at weak coupling the massless photon is the wave of that continuous symmetry; a symmetry with two values asks for no such wave. That part is **not in Lean**. It is
also the reason why the proof for rotors does not go across as it stands (joins record §139): there every angle is a symmetry of the spins.

**What is not here.** A mass gap. The statements are about the energy of a field, one field at a time. That nothing protects a massless gluon does not make it massive: with many flavours of quarks no gap is expected.

**Triviality check.** `light_free` is ym_gap's `wilsonEnergy_centerTwist` for a group whose elements all commute. `su2_free_iff` is `free_const_iff` and the centre of SU(2). The converse on the lattice and the cost are what the tree did not have.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FreeTurns

open YangMills RH.OpenaiLawBridge RH.SharedLink StatementsV3 MeasureTheory
open RH.OneBox (negOne)

variable {l : ℕ+}

/-! ### Light -/

/-- U(1) as a gauge group of the public lattice. -/
def u1Group : GaugeGroup where
  n := 0
  image := ⊤
  imageClosed := by rw [Subgroup.coe_top]; exact isClosed_univ
  lieAlgebra := (YangMills.UnitaryCommutant.unitaryGauge 0).lie
  generates := fun _ => Iff.rfl

lemma phase_mem (θ : ℝ) : Complex.exp (θ * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

/-- A unitary matrix of size one is a phase. -/
lemma phase_of {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M ∈ Matrix.unitaryGroup (Fin 1) ℂ) : ∃ θ : ℝ, Complex.exp (θ * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = M := by
  have h1 : M * star M = 1 := Matrix.mem_unitaryGroup_iff.1 hM
  have h2 : M 0 0 * star (M 0 0) = 1 := by
    have h := congrFun (congrFun h1 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h3 : ‖M 0 0‖ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
    have h4 : ‖M 0 0‖ ^ 2 = 1 := by exact_mod_cast h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
  have h5 := Complex.norm_mul_exp_arg_mul_I (M 0 0)
  rw [h3, Complex.ofReal_one, one_mul] at h5
  refine ⟨Complex.arg (M 0 0), ?_⟩
  rw [h5]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- The element `e^{iθ}`. -/
def phase (θ : ℝ) : u1Group.image := ⟨⟨Complex.exp (θ * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ), phase_mem θ⟩, Subgroup.mem_top _⟩

theorem isScalar_phase (θ : ℝ) : IsScalar (phase θ) (Complex.exp (θ * Complex.I)) := rfl

/-- U(1) has no other elements. -/
theorem phase_surj (z : u1Group.image) : ∃ θ, phase θ = z := by
  obtain ⟨θ, h⟩ := phase_of (M := z.val.val) z.val.2
  exact ⟨θ, Subtype.ext (Subtype.ext h)⟩

theorem u1_central (z h : u1Group.image) : z * h = h * z := by
  obtain ⟨θ, rfl⟩ := phase_surj z
  exact (isScalar_phase θ).central h

/-- **Light: a sheet of links turned by any angle leaves the energy of every field as it was.** -/
theorem light_free (θ : ℝ) (a : Axis) (t₀ : ZMod l.val) (U : Configuration u1Group l) : wilsonEnergy (centerTwist (phase θ) a t₀ U) = wilsonEnergy U :=
  wilsonEnergy_centerTwist (u1_central _) a t₀ U

/-- For light the only condition is that the angle is the same all over the sheet. -/
theorem light_sheet_iff (c : Site l → u1Group.image) (a : Axis) (t₀ : ZMod l.val) :
    (∀ U, wilsonEnergy (turnSheet c a t₀ U) = wilsonEnergy U) ↔ ∀ x y, x a = t₀ → y a = t₀ → c x = c y :=
  (free_iff c a t₀).trans ⟨fun h => h.1, fun h => ⟨h, fun _ _ => u1_central _⟩⟩

/-- **So the state of light is the same after the turn**: every mean, at every coupling, for every angle. -/
theorem light_law (β : ℝ) (haar : Measure u1Group.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (θ : ℝ) (a : Axis) (t₀ : ZMod l.val) (H : Configuration u1Group l → ℂ) (hH : Measurable H) :
    ∫ U, H (centerTwist (phase θ) a t₀ U) ∂wilsonLaw u1Group l β haar = ∫ U, H U ∂wilsonLaw u1Group l β haar :=
  integral_wilsonLaw_centerTwist β haar (u1_central _) a t₀ H hH

/-- What the turn does to light: the loop once round the torus gets the factor `e^{iθ}`. -/
theorem light_line (θ : ℝ) (a : Axis) (x : Site l) (U : Configuration u1Group l) :
    wilsonLoop (centerTwist (phase θ) a (x a) U) (polyakovLine x a) = Complex.exp (θ * Complex.I) * wilsonLoop U (polyakovLine x a) := by
  rw [wilsonLoop_centerTwist (isScalar_phase θ), crossing_polyakovLine, zpow_one]

/-! ### Gluons -/

/-- An element of SU(n + 1) in the public gauge group. -/
def su {n : ℕ} (z : SUN (n + 1)) : (suGroup n).image := suEquiv n z

lemma su_surj {n : ℕ} (h : (suGroup n).image) : ∃ z : SUN (n + 1), su z = h := ⟨(suEquiv n).symm h, (suEquiv n).apply_symm_apply h⟩

lemma su_central {n : ℕ} (z : SUN (n + 1)) : (∀ h, su z * h = h * su z) ↔ ∀ w : SUN (n + 1), z * w = w * z := by
  constructor
  · intro h w
    exact (suEquiv n).injective ((map_mul (suEquiv n) z w).trans ((h (su w)).trans (map_mul (suEquiv n) w z).symm))
  · intro h k
    obtain ⟨w, rfl⟩ := su_surj k
    exact (map_mul (suEquiv n) z w).symm.trans ((congrArg (suEquiv n) (h w)).trans (map_mul (suEquiv n) w z))

/-- **SU(n + 1): the free turns are the scalars `ω` with `ω^{n+1} = 1`.** -/
theorem suN_free_iff {n : ℕ} (z : SUN (n + 1)) (a : Axis) (t₀ : ZMod l.val) :
    (∀ U : Configuration (suGroup n) l, wilsonEnergy (centerTwist (su z) a t₀ U) = wilsonEnergy U) ↔
      ∃ ω : ℂ, ω ^ (n + 1) = 1 ∧ (z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = ω • 1 := by
  rw [free_const_iff, su_central]
  constructor
  · intro h
    obtain ⟨ω, hω⟩ := YangMills.SpecialUnitary.scalarCommutant_suGauge n (z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) fun k => by
      obtain ⟨w, hw⟩ := su_surj k
      have h1 := congrArg (fun u : SUN (n + 1) => (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (h w)
      rw [← hw]; exact h1.symm
    have hω' : (z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = ω • 1 := hω
    refine ⟨ω, ?_, hω'⟩
    have hd := (Matrix.mem_specialUnitaryGroup_iff.1 z.2).2
    rw [hω', Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
    exact hd
  · rintro ⟨ω, -, hω⟩ w
    apply Subtype.ext
    show (z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (w : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = (w : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    rw [hω, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- **SU(2): only `1` and `-1` are free.** -/
theorem su2_free_iff (z : SUN 2) (a : Axis) (t₀ : ZMod l.val) :
    (∀ U : Configuration (suGroup 1) l, wilsonEnergy (centerTwist (su z) a t₀ U) = wilsonEnergy U) ↔ z = 1 ∨ z = negOne := by
  rw [suN_free_iff (n := 1) z a t₀]
  constructor
  · rintro ⟨ω, h1, h2⟩
    have h3 : ω * ω = 1 := by rw [← sq]; exact h1
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · left; apply Subtype.ext; rw [h2, h, one_smul]; rfl
    · right; apply Subtype.ext; rw [h2, h, neg_one_smul]; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow _, by rw [one_smul]; rfl⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_smul]; rfl⟩

/-- The same if every link of the sheet has a turn of its own: all `1`, or all `-1`. -/
theorem su2_sheet_iff (c : Site l → SUN 2) (a : Axis) (t₀ : ZMod l.val) :
    (∀ U : Configuration (suGroup 1) l, wilsonEnergy (turnSheet (fun x => su (c x)) a t₀ U) = wilsonEnergy U) ↔
      (∀ x, x a = t₀ → c x = 1) ∨ ∀ x, x a = t₀ → c x = negOne := by
  rw [free_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ x, x a = t₀ → c x = c fun _ => t₀ := fun x hx => (suEquiv 1).injective (h1 x (fun _ => t₀) hx rfl)
    have h4 := (su2_free_iff (l := l) (c fun _ => t₀) a t₀).1 ((free_const_iff _ a t₀).2 (h2 (fun _ => t₀) rfl))
    exact h4.imp (fun h x hx => (h3 x hx).trans h) fun h x hx => (h3 x hx).trans h
  · intro h
    have key : ∀ z : SUN 2, (z = 1 ∨ z = negOne) → (∀ x, x a = t₀ → c x = z) → (∀ x y, x a = t₀ → y a = t₀ → su (c x) = su (c y)) ∧ ∀ x, x a = t₀ → ∀ h, su (c x) * h = h * su (c x) := fun z hz hc => by
      have hf := (free_const_iff (l := l) (su z) a t₀).1 ((su2_free_iff z a t₀).2 hz)
      exact ⟨fun x y hx hy => by rw [hc x hx, hc y hy], fun x hx => by rw [hc x hx]; exact hf⟩
    rcases h with h | h
    · exact key 1 (Or.inl rfl) h
    · exact key negOne (Or.inr rfl) h

lemma c_negOne : c0 negOne = -1 ∧ c1 negOne = 0 ∧ c2 negOne = 0 ∧ c3 negOne = 0 := by
  have e : ((negOne : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c0, c1, c2, c3, e]

/-- **A turn by the angle `θ` about an axis is free exactly when `sin θ = 0`.** -/
theorem su2_angle_iff (b : Axis3) (θ : ℝ) (a : Axis) (t₀ : ZMod l.val) :
    (∀ U : Configuration (suGroup 1) l, wilsonEnergy (centerTwist (su (rot b θ)) a t₀ U) = wilsonEnergy U) ↔ Real.sin θ = 0 := by
  rw [su2_free_iff]
  constructor
  · intro h
    have h1 : c1 (rot b θ) = 0 ∧ c2 (rot b θ) = 0 ∧ c3 (rot b θ) = 0 := by
      rcases h with h | h <;> rw [h]
      · exact c_one.2
      · exact c_negOne.2
    rw [c1_rot, c2_rot, c3_rot] at h1
    obtain ⟨p1, p2, p3⟩ := h1
    have h2 : Real.sin θ ^ 2 = 0 := by linear_combination Real.sin θ * b.a1 * p1 + Real.sin θ * b.a2 * p2 + Real.sin θ * b.a3 * p3 - Real.sin θ ^ 2 * b.unit
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  · intro h
    rcases Real.sin_eq_zero_iff_cos_eq.1 h with hc | hc
    · left
      obtain ⟨p0, p1, p2, p3⟩ := c_one
      apply sun2_ext <;> simp [c0_rot, c1_rot, c2_rot, c3_rot, h, hc, p0, p1, p2, p3]
    · right
      obtain ⟨p0, p1, p2, p3⟩ := c_negOne
      apply sun2_ext <;> simp [c0_rot, c1_rot, c2_rot, c3_rot, h, hc, p0, p1, p2, p3]

theorem isScalar_neg : IsScalar (su negOne) (-1) := by
  show ((negOne : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [neg_one_smul]; rfl

/-- What the half turn does to gluons: the loop once round the torus changes its sign. -/
theorem gluon_line (a : Axis) (x : Site l) (U : Configuration (suGroup 1) l) :
    wilsonLoop (centerTwist (su negOne) a (x a) U) (polyakovLine x a) = -wilsonLoop U (polyakovLine x a) := by
  rw [wilsonLoop_centerTwist isScalar_neg, crossing_polyakovLine, zpow_one, neg_one_mul]

/-! ### The cost of the angles between -/

lemma price_su (w : SUN 2) : price (su w) = 1 - c0 w := by
  rw [← halfReTr_eq]
  show 1 - (Matrix.trace (w : Matrix (Fin 2) (Fin 2) ℂ)).re / ((1 + 1 : ℕ) : ℝ) = 1 - (Matrix.trace (w : Matrix (Fin 2) (Fin 2) ℂ)).re / 2
  norm_num

/-- Carried round by a half turn about an axis at right angles to its own, a turn meets its inverse. -/
lemma comm_perp {z V : SUN 2} (h0 : c0 V = 0) (hp : c1 V * c1 z + c2 V * c2 z + c3 V * c3 z = 0) : c0 (z * V * z⁻¹ * V⁻¹) = 2 * c0 z ^ 2 - 1 := by
  have hv := sum_sq V
  have hz := sum_sq z
  rw [h0] at hv
  simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, h0]
  linear_combination (2 * (c1 V * c1 z + c2 V * c2 z + c3 V * c3 z)) * hp + (c0 z ^ 2 - c1 z ^ 2 - c2 z ^ 2 - c3 z ^ 2) * hv - hz

/-- There is an axis at right angles to that of any turn. -/
lemma exists_perp (z : SUN 2) : ∃ V : SUN 2, c0 V = 0 ∧ c1 V * c1 z + c2 V * c2 z + c3 V * c3 z = 0 := by
  by_cases h : c1 z ^ 2 + c2 z ^ 2 = 0
  · have h1 : c1 z = 0 := by nlinarith [sq_nonneg (c1 z), sq_nonneg (c2 z)]
    exact ⟨su2 0 1 0 0 (by norm_num), rfl, by simp [c1_su2, c2_su2, c3_su2, h1]⟩
  · have hpos : 0 < c1 z ^ 2 + c2 z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set r := √(c1 z ^ 2 + c2 z ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = c1 z ^ 2 + c2 z ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨su2 0 (-(c2 z) / r) (c1 z / r) 0 (by field_simp; rw [hr2]; ring), rfl, ?_⟩
    rw [c1_su2, c2_su2, c3_su2]; field_simp; ring

/-- **What a turn costs**: for every `z` in SU(2) there is a field of energy zero on which turning a sheet by `z` costs `2 l³ (1 - (½tr z)²)`. -/
theorem su2_cost (z : SUN 2) (a : Axis) (t₀ : ZMod l.val) :
    ∃ U : Configuration (suGroup 1) l, wilsonEnergy U = 0 ∧ wilsonEnergy (centerTwist (su z) a t₀ U) = 2 * (l : ℝ) ^ 3 * (1 - c0 z ^ 2) := by
  obtain ⟨V, h0, hp⟩ := exists_perp z
  obtain ⟨j, hj⟩ := exists_ne a
  refine ⟨along j (su V), energy_along j _, ?_⟩
  rw [cost_along _ _ hj]
  have e : su z * su V * (su z)⁻¹ * (su V)⁻¹ = su (z * V * z⁻¹ * V⁻¹) := rfl
  rw [e, price_su, comm_perp h0 hp]; ring

/-- For a turn by the angle `θ` that is `2 l³ sin² θ`: an amount for every link of the sheet, zero only at `1` and `-1`. -/
theorem su2_angle_cost (b : Axis3) (θ : ℝ) (a : Axis) (t₀ : ZMod l.val) :
    ∃ U : Configuration (suGroup 1) l, wilsonEnergy U = 0 ∧ wilsonEnergy (centerTwist (su (rot b θ)) a t₀ U) = 2 * (l : ℝ) ^ 3 * Real.sin θ ^ 2 := by
  obtain ⟨U, h1, h2⟩ := su2_cost (l := l) (rot b θ) a t₀
  exact ⟨U, h1, by rw [h2, c0_rot]; have := Real.sin_sq_add_cos_sq θ; linear_combination (-2 * (l : ℝ) ^ 3) * this⟩

/-- **Light and gluons side by side**: on the same lattice a sheet of links may be turned by every element of U(1), and only by `1` and `-1` of SU(2). -/
theorem light_and_gluons (a : Axis) (t₀ : ZMod l.val) :
    (∀ (z : u1Group.image) (U : Configuration u1Group l), wilsonEnergy (centerTwist z a t₀ U) = wilsonEnergy U) ∧
      ∀ z : SUN 2, (∀ U : Configuration (suGroup 1) l, wilsonEnergy (centerTwist (su z) a t₀ U) = wilsonEnergy U) ↔ z = 1 ∨ z = negOne :=
  ⟨fun z U => wilsonEnergy_centerTwist (u1_central z) a t₀ U, fun z => su2_free_iff z a t₀⟩

end RH.FreeTurns

end
