import Vendor.Whole.Dec25.TorusJoins.CoverQuaternion
import Vendor.Whole.Dec22.HartnollAdelic.ShtukaOneClass

/-!
# The lattice of a cover is the kernel of a quaternion modulo `ℓ`; the left ideals of norm `ℓ` are the lines

The join C3 of `dag/plans/2026-12-25_big_picture.md` §5, part C, as a statement about lattices and ideals, not about sums.
`CoverQuaternion.lean` matched the `ℓ + 1` covers of degree `ℓ` of the symmetry torus with the Hurwitz quaternions of norm `ℓ`
up to left units, but its sum `quaternion_cover_sum` holds for any `24`-to-`1` relabelling. Here the cover attached to a point
`o` of `ℙ¹(𝔽_ℓ)` is identified with a sublattice, and the quaternion with that sublattice.

**Used by name.**
* `RH.TorusJoins.proj`, `lineVec`, `lineVec_ne`, `proj_lineVec`, `proj_eq_of_det`, `smul_of_proj`, `qline`, `qline_spec`,
  `qline_eq_proj`, `qline_eq_iff`, `qline_surj`, `ne_zero_of_nrm`, `coverPt` (`Vendor/Whole/Dec25/TorusJoins/CoverQuaternion.lean`).
* The Hurwitz order `RH.DLadder.Four.ℌ`, `nrm`, `nrm_mul`, `nrm_eq_zero`, `S`, `mem_S`, `exists_divide` (left division with
  remainder), `Phi` (the splitting `ℌ → M₂(𝔽_ℓ)`), `Phi_det` (`Vendor/Nov02/DLadderFour.lean`).
* `RH.BilliardBound.hurwitz_left_principal`: every left ideal of `ℌ` is principal
  (`Vendor/Whole/Dec22/HartnollAdelic/ShtukaOneClass.lean`).
* Mathlib: `Matrix.exists_mulVec_eq_zero_iff`, `Matrix.mul_nonsing_inv`, `ZMod.intCast_zmod_eq_zero_iff_dvd`.

**New here.** The torus of shape `z` has period lattice `ℤ z + ℤ`; an integer vector `(a, b)` is the period `a z + b`.
* `onLine o a b`: the residue of `(a, b)` modulo `ℓ` lies on the line `o` (spanned by `lineVec o`: `∞ ↦ (0, 1)`, `j ↦ (1, j)`).
  `line_card`: the line has `ℓ` residues out of `ℓ²`, and `onLine_of_dvd`: it contains `ℓ ℤ²`; so the sublattice has index `ℓ`.
* **`cover_lattice`**: the periods `a z + b` with `(a, b)` on the line `o` are exactly `c_o · (ℤ + ℤ · coverPt ℓ o z)`, `c_∞ = 1`,
  `c_j = ℓ`. The torus of the cover `coverPt ℓ o z` is (up to the homothety `c_o`) the torus of the sublattice of the line `o`.
  `onLine_injective`: different points give different sublattices.
* **`kernel_onLine`, `kernel_lattice`**: for `N x = ℓ`, `Φ(x)` kills `(a, b)` modulo `ℓ` exactly when `(a, b)` is on the line
  `qline x`; so the periods killed by `Φ(x)` are `c · (ℤ + ℤ · coverPt ℓ (qline x) z)`: **the lattice of the cover of `x` is the
  kernel of `Φ(x)`** (the kernel, not the image).
* **`leftIdeal_eq_ann`**: for `N x = ℓ`, `ℌ x = {y : Φ(y) kills the line of x}`, the left ideal is the annihilator of the line.
  **`ideal_norm_eq_ann`**: every left ideal `I` containing an element of norm `ℓ` and with all norms divisible by `ℓ` is such an
  annihilator (class number one, from `hurwitz_left_principal`). **`ann_inj`**: the `ℓ + 1` annihilators are distinct, and each
  is `ℌ x` for an `x` of norm `ℓ` (`ann_eq_leftIdeal`). So the Brandt graph of `ℌ` at `ℓ` is one vertex with `ℓ + 1` loops, and
  the loops are the points of `ℙ¹(𝔽_ℓ)`: the left ideals of norm `ℓ` are the fibres of `qline`.
* **Structure.** `qline_mul_right`: for `ℓ ∤ N y` and `w ≠ 0` killed by `Φ(x y)`, `Φ(y) w ≠ 0` and `qline x = proj (Φ(y) w)`: right
  multiplication moves the line by `Φ(y)⁻¹`; `qline_mul_unit` is the unit case. `qline_mul_left`: left units do not move it.
* **Composition** (two odd primes `ℓ ≠ ℓ'`, `N x = ℓ`, `N y = ℓ'`, a splitting at each): **`ideal_mul`**: `ℌ (x y)` is the set of `w`
  with `Φ_{ℓ'}(w)` killing the line of `y` and `Φ_ℓ(w)` killing `Φ_ℓ(y)⁻¹ · (line of x)`; **`lattice_mul`**: the integer vectors
  killed by `x y` at `ℓ` and at `ℓ'` are those on the line of `y` at `ℓ'` whose image under `Φ_ℓ(y)` is on the line of `x` at `ℓ`.
  The lattice of `x y` is the cover of `y` intersected with the cover of `x` pulled back by `y` (that this intersection has index `ℓ ℓ'` is not proved here).

**Triviality check.** None of these holds for a relabelling: replacing `qline x` by any other point `o'` in `kernel_lattice` makes
it false, since `onLine_injective` gives a vector on one line and not the other. `cover_lattice` is the classical description of
the covers of degree `ℓ` as sublattices of index `ℓ`, proved here for `coverPt`; `kernel_onLine` is the statement that ties the
quaternion to it. The analytic content of the Hecke operator is not here; see `BrandtHecke.lean`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.TorusJoins

open RH.DLadder.Four

variable {p : ℕ} [hpf : Fact p.Prime]

/-! ## 1. The sublattice of a line, and the torus of a cover -/

/-- The residue of the integer vector `(a, b)` lies on the line `o` of `𝔽_ℓ²`. -/
def onLine (o : Option (ZMod p)) (a b : ℤ) : Prop :=
  (a : ZMod p) * lineVec o 1 = (b : ZMod p) * lineVec o 0

/-- The integer vector `(a, b)` modulo `ℓ`. -/
def vecOf (p : ℕ) (a b : ℤ) : Fin 2 → ZMod p := ![(a : ZMod p), (b : ZMod p)]

/-- The homothety between the sublattice of a line and the lattice of the cover: `1` at `∞`, `ℓ` at `j`. -/
def coverScale (p : ℕ) : Option (ZMod p) → ℂ
  | none => 1
  | some _ => p

/-- The periods `a z + b` of the torus of shape `z` with `(a, b)` on the line `o`. -/
def lineLat (o : Option (ZMod p)) (z : ℂ) : Set ℂ := {u | ∃ a b : ℤ, u = a * z + b ∧ onLine o a b}

/-- **The torus of the cover `coverPt ℓ o z` is the torus of the sublattice of the line `o`**: the periods `a z + b` with
`(a, b) mod ℓ` on `o` are `c_o (m + n · coverPt ℓ o z)`. -/
theorem cover_lattice (o : Option (ZMod p)) (z : ℂ) :
    lineLat o z = {u | ∃ m n : ℤ, u = coverScale p o * (m + n * coverPt p o z)} := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpf.out.ne_zero
  ext u
  simp only [lineLat, Set.mem_setOf_eq]
  cases o with
  | none =>
    simp only [onLine, lineVec, coverScale, coverPt, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, one_mul]
    constructor
    · rintro ⟨a, b, rfl, h⟩
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h
      exact ⟨b, k, by rw [hk]; push_cast; ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨n * p, m, by push_cast; ring, by push_cast; simp⟩
  | some j =>
    simp only [onLine, lineVec, coverScale, coverPt, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    constructor
    · rintro ⟨a, b, rfl, h⟩
      have h' : (((b - a * (j.val : ℤ)) : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ← h]
        ring
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h'
      have hb : (b : ℂ) = a * (j.val : ℂ) + p * m := by
        have : b = a * (j.val : ℤ) + p * m := by linarith
        rw [this]; push_cast; ring
      refine ⟨m, a, ?_⟩
      rw [hb]
      field_simp
      ring
    · rintro ⟨m, n, rfl⟩
      refine ⟨n, p * m + n * j.val, ?_, ?_⟩
      · field_simp
        push_cast
        ring
      · push_cast
        rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
        ring

/-- **A line of `𝔽_ℓ²` has `ℓ` points** (the count of residues; the index statement `[ℤ² : L_o] = ℓ` follows and is not stated). -/
theorem line_card (o : Option (ZMod p)) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun v => v.1 * lineVec o 1 = v.2 * lineVec o 0).card = p := by
  cases o with
  | none =>
    have e : ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun v =>
        v.1 * lineVec (none : Option (ZMod p)) 1 = v.2 * lineVec none 0) =
        Finset.univ.image (fun t : ZMod p => ((0 : ZMod p), t)) := by
      ext ⟨a, b⟩
      simp [lineVec, eq_comm]
    rw [e, Finset.card_image_of_injective _ (fun s t h => by simpa using h), Finset.card_univ, ZMod.card]
  | some j =>
    have e : ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun v =>
        v.1 * lineVec (some j) 1 = v.2 * lineVec (some j) 0) =
        Finset.univ.image (fun t : ZMod p => (t, t * j)) := by
      ext ⟨a, b⟩
      simp [lineVec]
    rw [e, Finset.card_image_of_injective _ (fun s t h => by simpa using congrArg Prod.fst h), Finset.card_univ, ZMod.card]

/-- The sublattice of a line contains `ℓ ℤ²`. -/
theorem onLine_of_dvd (o : Option (ZMod p)) {a b : ℤ} (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) : onLine o a b := by
  rw [onLine, (ZMod.intCast_zmod_eq_zero_iff_dvd a p).2 ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).2 hb]
  ring

/-- **Different points of `ℙ¹(𝔽_ℓ)` give different sublattices**: the integer lift of `lineVec o` is on `o` and not on `o'`. -/
theorem onLine_injective {o o' : Option (ZMod p)} (h : o ≠ o') :
    ∃ a b : ℤ, onLine o a b ∧ ¬ onLine o' a b := by
  refine ⟨((lineVec o 0).val : ℤ), ((lineVec o 1).val : ℤ), ?_, ?_⟩
  · simp only [onLine, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  · simp only [onLine, Int.cast_natCast, ZMod.natCast_zmod_val]
    intro hd
    apply h
    rw [← proj_lineVec o, ← proj_lineVec o']
    exact proj_eq_of_det (lineVec_ne o) (lineVec_ne o') hd

theorem onLine_iff_smul (o : Option (ZMod p)) (a b : ℤ) :
    onLine o a b ↔ ∃ c : ZMod p, vecOf p a b = c • lineVec o := by
  constructor
  · intro h
    cases o with
    | none =>
      simp only [onLine, lineVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero] at h
      refine ⟨(b : ZMod p), ?_⟩
      ext i; fin_cases i <;> simp [vecOf, lineVec, h]
    | some j =>
      simp only [onLine, lineVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h
      refine ⟨(a : ZMod p), ?_⟩
      ext i; fin_cases i <;> simp [vecOf, lineVec, h]
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [vecOf, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [onLine, h0, h1]
    ring

/-! ## 2. The lattice of the cover of a quaternion is the kernel of `Φ(x)` -/

variable (h2 : (2 : ZMod p) ≠ 0) (σ τ : ZMod p) (hst : σ ^ 2 + τ ^ 2 = -1)

/-- `Φ(x)` kills the vector of its line. -/
theorem qline_kills {x : ℌ} (hx : nrm x = p) : (Phi h2 σ τ hst x).mulVec (lineVec (qline h2 σ τ hst x)) = 0 := by
  obtain ⟨hv, hvk⟩ := qline_spec h2 σ τ hst hx
  have e : proj (Classical.epsilon fun v : Fin 2 → ZMod p => v ≠ 0 ∧ (Phi h2 σ τ hst x).mulVec v = 0) =
      proj (lineVec (qline h2 σ τ hst x)) := by rw [proj_lineVec]; rfl
  obtain ⟨c, -, hc⟩ := smul_of_proj hv (lineVec_ne _) e
  rw [hc, Matrix.mulVec_smul, hvk, smul_zero]

/-- **`Φ(x)` kills `(a, b)` modulo `ℓ` exactly when `(a, b)` is on the line of `x`.** -/
theorem kernel_onLine {x : ℌ} (hx : nrm x = p) (a b : ℤ) :
    (Phi h2 σ τ hst x).mulVec (vecOf p a b) = 0 ↔ onLine (qline h2 σ τ hst x) a b := by
  rw [onLine_iff_smul]
  constructor
  · intro hk
    by_cases h0 : vecOf p a b = 0
    · exact ⟨0, by rw [h0, zero_smul]⟩
    · have e : proj (lineVec (qline h2 σ τ hst x)) = proj (vecOf p a b) := by
        rw [proj_lineVec]; exact qline_eq_proj h2 σ τ hst hx h0 hk
      obtain ⟨c, -, hc⟩ := smul_of_proj (lineVec_ne _) h0 e
      exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    rw [hc, Matrix.mulVec_smul, qline_kills h2 σ τ hst hx, smul_zero]

/-- **The lattice of the cover of a quaternion of norm `ℓ` is the kernel of `Φ(x)`**: the periods `a z + b` with `Φ(x)` killing
`(a, b)` modulo `ℓ` are `c (ℤ + ℤ · coverPt ℓ (qline x) z)`. -/
theorem kernel_lattice {x : ℌ} (hx : x ∈ S p) (z : ℂ) :
    {u : ℂ | ∃ a b : ℤ, u = a * z + b ∧ (Phi h2 σ τ hst x).mulVec (vecOf p a b) = 0} =
      {u | ∃ m n : ℤ, u = coverScale p (qline h2 σ τ hst x) * (m + n * coverPt p (qline h2 σ τ hst x) z)} := by
  rw [← cover_lattice]
  ext u
  simp only [lineLat, Set.mem_setOf_eq, kernel_onLine h2 σ τ hst (mem_S.1 hx)]

/-! ## 3. The left ideals of norm `ℓ` are the lines -/

/-- The annihilator in `ℌ` of the line `o`. -/
def ann (o : Option (ZMod p)) : Set ℌ := {y | (Phi h2 σ τ hst y).mulVec (lineVec o) = 0}

/-- **The left ideal `ℌ x` of an element of norm `ℓ` is the annihilator of its line.** -/
theorem leftIdeal_eq_ann {x : ℌ} (hx : nrm x = p) (y : ℌ) :
    (∃ a : ℌ, y = a * x) ↔ (Phi h2 σ τ hst y).mulVec (lineVec (qline h2 σ τ hst x)) = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [map_mul, ← Matrix.mulVec_mulVec, qline_kills h2 σ τ hst hx, Matrix.mulVec_zero]
  · intro hy
    obtain ⟨q, r, hqr, hr⟩ := exists_divide y x (ne_zero_of_nrm hx)
    have hr' : r = y - q * x := eq_sub_of_add_eq' hqr.symm
    have hrk : (Phi h2 σ τ hst r).mulVec (lineVec (qline h2 σ τ hst x)) = 0 := by
      rw [hr', map_sub, Matrix.sub_mulVec, hy, map_mul, ← Matrix.mulVec_mulVec, qline_kills h2 σ τ hst hx,
        Matrix.mulVec_zero, sub_zero]
    have hdet : (Phi h2 σ τ hst r).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, lineVec_ne _, hrk⟩
    rw [Phi_det] at hdet
    have hdvd : p ∣ nrm r := (ZMod.natCast_eq_zero_iff _ _).1 hdet
    rw [hx] at hr
    have hr0 : nrm r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hr
    rw [nrm_eq_zero] at hr0
    exact ⟨q, by rw [hqr, hr0, add_zero]⟩

/-- **Each annihilator of a line is a left ideal `ℌ x` with `N x = ℓ`, `qline x = o`.** -/
theorem ann_eq_leftIdeal (o : Option (ZMod p)) :
    ∃ x ∈ S p, qline h2 σ τ hst x = o ∧ ∀ y, y ∈ ann h2 σ τ hst o ↔ ∃ a : ℌ, y = a * x := by
  obtain ⟨x, hx, hxo⟩ := qline_surj h2 σ τ hst o
  refine ⟨x, hx, hxo, fun y => ?_⟩
  rw [leftIdeal_eq_ann h2 σ τ hst (mem_S.1 hx), hxo]
  rfl

/-- **The `ℓ + 1` annihilators are distinct**: the loops of the Brandt graph at `ℓ` are the points of `ℙ¹(𝔽_ℓ)`. -/
theorem ann_inj {o o' : Option (ZMod p)} (h : ann h2 σ τ hst o = ann h2 σ τ hst o') : o = o' := by
  obtain ⟨x, hx, hxo, hann⟩ := ann_eq_leftIdeal h2 σ τ hst o
  have hmem : x ∈ ann h2 σ τ hst o := (hann x).2 ⟨1, (one_mul x).symm⟩
  rw [h] at hmem
  have := qline_eq_proj h2 σ τ hst (mem_S.1 hx) (lineVec_ne o') hmem
  rw [proj_lineVec] at this
  rw [← hxo, this]

/-- **Every left ideal of norm `ℓ` is the annihilator of a line** (class number one): if `I` contains `x` of norm `ℓ` and every
element of `I` has norm divisible by `ℓ`, then `I = ℌ x = ann (qline x)`. -/
theorem ideal_norm_eq_ann (I : Submodule ℌ ℌ) {x : ℌ} (hxI : x ∈ I) (hx : nrm x = p) (hI : ∀ y ∈ I, p ∣ nrm y) (y : ℌ) :
    y ∈ I ↔ (Phi h2 σ τ hst y).mulVec (lineVec (qline h2 σ τ hst x)) = 0 := by
  obtain ⟨g, rfl⟩ := RH.BilliardBound.hurwitz_left_principal I
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxI
  have hg : p ∣ nrm g := hI g (Submodule.mem_span_singleton_self g)
  have hxag : x = a * g := by rw [← ha, smul_eq_mul]
  have hn : nrm a * nrm g = p := by rw [← nrm_mul, ← hxag, hx]
  have hgp : nrm g = p := Nat.dvd_antisymm ⟨nrm a, by rw [← hn, mul_comm]⟩ hg
  have ha1 : nrm a = 1 := by
    rw [hgp] at hn
    exact (Nat.mul_eq_right hpf.out.ne_zero).1 hn
  have hq : qline h2 σ τ hst g = qline h2 σ τ hst x := (qline_eq_iff h2 σ τ hst hgp hx).2 ⟨a, ha1, hxag⟩
  rw [Submodule.mem_span_singleton, ← hq, ← leftIdeal_eq_ann h2 σ τ hst hgp]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, by rw [← hb, smul_eq_mul]⟩, fun ⟨b, hb⟩ => ⟨b, by rw [hb, smul_eq_mul]⟩⟩

/-! ## 4. How the line moves under multiplication -/

theorem det_ne_zero_of_not_dvd {y : ℌ} (hy : ¬ p ∣ nrm y) : (Phi h2 σ τ hst y).det ≠ 0 := by
  rw [Phi_det]
  intro h
  exact hy ((ZMod.natCast_eq_zero_iff _ _).1 h)

theorem mulVec_ne_zero_of_det {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det ≠ 0) {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    M.mulVec w ≠ 0 := fun h => hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, h⟩)

/-- **Right multiplication moves the line by `Φ(y)⁻¹`**: for `ℓ ∤ N y` and `w ≠ 0` killed by `Φ(x y)`, `Φ(y) w ≠ 0` is on the line of
`x`. -/
theorem qline_mul_right {x y : ℌ} (hx : nrm x = p) (hy : ¬ p ∣ nrm y) {w : Fin 2 → ZMod p} (hw : w ≠ 0)
    (hk : (Phi h2 σ τ hst (x * y)).mulVec w = 0) :
    (Phi h2 σ τ hst y).mulVec w ≠ 0 ∧ qline h2 σ τ hst x = proj ((Phi h2 σ τ hst y).mulVec w) := by
  have hne := mulVec_ne_zero_of_det (det_ne_zero_of_not_dvd h2 σ τ hst hy) hw
  refine ⟨hne, qline_eq_proj h2 σ τ hst hx hne ?_⟩
  rw [Matrix.mulVec_mulVec, ← map_mul, hk]

/-- **A unit on the right acts on `ℙ¹(𝔽_ℓ)` by `Φ(u)`**: `qline x = Φ(u) · qline (x u)`. -/
theorem qline_mul_unit {x u : ℌ} (hx : nrm x = p) (hu : nrm u = 1) :
    qline h2 σ τ hst x = proj ((Phi h2 σ τ hst u).mulVec (lineVec (qline h2 σ τ hst (x * u)))) := by
  have hxu : nrm (x * u) = p := by rw [nrm_mul, hu, hx, mul_one]
  refine (qline_mul_right h2 σ τ hst hx ?_ (lineVec_ne _) (qline_kills h2 σ τ hst hxu)).2
  rw [hu]
  exact hpf.out.not_dvd_one

/-- **A unit on the left does not move the line.** -/
theorem qline_mul_left {x u : ℌ} (hx : nrm x = p) (hu : nrm u = 1) : qline h2 σ τ hst (u * x) = qline h2 σ τ hst x :=
  ((qline_eq_iff h2 σ τ hst hx (by rw [nrm_mul, hu, hx, one_mul])).2 ⟨u, hu, rfl⟩).symm

/-! ## 5. The product of two covers -/

section Two

variable {q : ℕ} [hqf : Fact q.Prime] (h2' : (2 : ZMod q) ≠ 0) (σ' τ' : ZMod q) (hst' : σ' ^ 2 + τ' ^ 2 = -1)

theorem not_dvd_of_ne (hpq : p ≠ q) : ¬ p ∣ q := fun h =>
  hpq ((Nat.prime_dvd_prime_iff_eq hpf.out hqf.out).1 h)

/-- **The left ideal of a product is cut out by the two lines**: for `N x = ℓ`, `N y = ℓ'`, `ℓ ≠ ℓ'`, `w ∈ ℌ (x y)` exactly when
`Φ_{ℓ'}(w)` kills the line of `y` at `ℓ'` and `Φ_ℓ(w)` kills `Φ_ℓ(y)⁻¹` applied to the line of `x` at `ℓ`. -/
theorem ideal_mul (hpq : p ≠ q) {x y : ℌ} (hx : nrm x = p) (hy : nrm y = q) (w : ℌ) :
    (∃ a : ℌ, w = a * (x * y)) ↔
      (Phi h2' σ' τ' hst' w).mulVec (lineVec (qline h2' σ' τ' hst' y)) = 0 ∧
      (Phi h2 σ τ hst w).mulVec ((Phi h2 σ τ hst y)⁻¹.mulVec (lineVec (qline h2 σ τ hst x))) = 0 := by
  have hdet : IsUnit (Phi h2 σ τ hst y).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero_of_not_dvd h2 σ τ hst (by rw [hy]; exact not_dvd_of_ne hpq))
  have hinv : Phi h2 σ τ hst y * (Phi h2 σ τ hst y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc]
      exact (leftIdeal_eq_ann h2' σ' τ' hst' hy _).1 ⟨a * x, rfl⟩
    · rw [map_mul, map_mul, Matrix.mulVec_mulVec, mul_assoc, mul_assoc, hinv, mul_one, ← Matrix.mulVec_mulVec,
        qline_kills h2 σ τ hst hx, Matrix.mulVec_zero]
  · rintro ⟨h1, h2k⟩
    obtain ⟨b, rfl⟩ := (leftIdeal_eq_ann h2' σ' τ' hst' hy w).2 h1
    have hb : (Phi h2 σ τ hst b).mulVec (lineVec (qline h2 σ τ hst x)) = 0 := by
      rw [map_mul, Matrix.mulVec_mulVec, mul_assoc, hinv, mul_one] at h2k
      exact h2k
    obtain ⟨a, rfl⟩ := (leftIdeal_eq_ann h2 σ τ hst hx b).2 hb
    exact ⟨a, by rw [mul_assoc]⟩

/-- **The lattice of a product is the composite of the two covers**: the integer vectors killed by `x y` modulo `ℓ` and modulo
`ℓ'` are those on the line of `y` at `ℓ'` whose image under `Φ_ℓ(y)` is killed by `Φ_ℓ(x)`, i.e. lies on the line of `x`. -/
theorem lattice_mul (hpq : p ≠ q) {x y : ℌ} (hx : nrm x = p) (hy : nrm y = q) (a b : ℤ) :
    ((Phi h2 σ τ hst (x * y)).mulVec (vecOf p a b) = 0 ∧ (Phi h2' σ' τ' hst' (x * y)).mulVec (vecOf q a b) = 0) ↔
      ((Phi h2 σ τ hst x).mulVec ((Phi h2 σ τ hst y).mulVec (vecOf p a b)) = 0 ∧ onLine (qline h2' σ' τ' hst' y) a b) := by
  have hdx : (Phi h2' σ' τ' hst' x).det ≠ 0 :=
    det_ne_zero_of_not_dvd h2' σ' τ' hst' (by rw [hx]; exact not_dvd_of_ne (Ne.symm hpq))
  rw [← kernel_onLine h2' σ' τ' hst' hy, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => by rw [h, Matrix.mulVec_zero]⟩
  by_contra hne
  exact mulVec_ne_zero_of_det hdx hne h

end Two

end RH.TorusJoins

#print axioms RH.TorusJoins.cover_lattice
#print axioms RH.TorusJoins.line_card
#print axioms RH.TorusJoins.onLine_injective
#print axioms RH.TorusJoins.kernel_onLine
#print axioms RH.TorusJoins.kernel_lattice
#print axioms RH.TorusJoins.leftIdeal_eq_ann
#print axioms RH.TorusJoins.ann_eq_leftIdeal
#print axioms RH.TorusJoins.ann_inj
#print axioms RH.TorusJoins.ideal_norm_eq_ann
#print axioms RH.TorusJoins.qline_mul_right
#print axioms RH.TorusJoins.qline_mul_unit
#print axioms RH.TorusJoins.qline_mul_left
#print axioms RH.TorusJoins.ideal_mul
#print axioms RH.TorusJoins.lattice_mul
