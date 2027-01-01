import Vendor.Whole.Jan01.TorsionForms.Electron

/-!
# One wave of electrons does not turn the universe: Dirac's field as the source of torsion

**In plain words.** `Electron.lean` takes the electrons as many bodies, each with its own spin. Take them now as one wave, Dirac's field `ψ`, the same at every place. Its spin is the same `½`, but as a source of torsion it has three parts where the dust has one: it is antisymmetric in all three places. Einstein's tensor then leaves the same `−S/a⁶` as before.
But the electron also has an energy in the torsion that it makes, and that is four times as large and positive. Together: `3H² = 8πG (m|ψ|² + 6πG |w|²/a⁶)`. Both terms push the same way, the rate is never zero, and there is no turn.

* `mF`, `axConn`: the connection of the flat universe whose torsion is the spin in all three places. It is that of the spin fluid with one sign changed. `ax_keeps`, **`ax_skew`**: it keeps the metric, and its torsion is antisymmetric in all three places.
* `spinG`: how a spinor turns under it. **`spinG_fits`**: this is the one that keeps Dirac's matrices still, `[Γ, γ^a] = −L^a_c γ^c`, for each direction.
* `DiracHom`: Dirac's equation in this universe, for a field that is the same at every place.
* **`field_energy`**: so its energy density is `m|ψ|² + κ|w|²/a⁶`.
* **`field_no_turn`**: with the `tt` part of Einstein's equation the rate `a'/a` is never zero.

**What it teaches.** The bounce belongs to matter as many separate spins. One wave, all electrons in one state, is pulled together by its own torsion. That is the difference between `−¼` and `1 − ¼`.

**What it is not.** Only the `tt` part of Einstein's equation is used, and only for a field at rest and the same everywhere. That the Dirac field goes this way was found by Kerlick (1975); which of the two describes dense matter is not decided here. Pauli's rule forbids many electrons in one state, which speaks for the many bodies.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix Real RH.GravityLaw RH.GravityLaw.Covariance RH.TorsionBounce RH.DiracTwistor

/-! ## 1. The connection -/

/-- The connection with torsion in all three places: `mA` with the sign of the turning in time changed. -/
def mF (H b x y z : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, H, z, -y; 0, -z, H, x; 0, y, -x, H], mA H b x y z 1, mA H b x y z 2, mA H b x y z 3]

/-- Its rate of change. -/
def mFD (H J b x y z : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, J, -(3 * H * z), 3 * H * y; 0, 3 * H * z, J, -(3 * H * x); 0, -(3 * H * y), 3 * H * x, J], mD H J b x y z 1, mD H J b x y z 2, mD H J b x y z 3]

/-- **The connection of the universe filled with one Dirac wave** of the spin `w` in the volume `1`. -/
def axConn (κ : ℝ) (w : Fin 3 → ℝ) (a a' : ℝ → ℝ) : Conn 4 := fun i p =>
  mF (a' (p 0) / a (p 0)) (a (p 0) ^ 2) (κ * w 0 / (2 * a (p 0) ^ 3)) (κ * w 1 / (2 * a (p 0) ^ 3)) (κ * w 2 / (2 * a (p 0) ^ 3)) i

theorem ax_zero (κ : ℝ) (w : Fin 3 → ℝ) (a a' : ℝ → ℝ) : axConn κ w a a' 0 = fun q => (spinConn3 κ w a a' 0 q)ᵀ := by
  funext q; ext k l; fin_cases k <;> fin_cases l <;> simp [axConn, spinConn3, mF, mA]

theorem four_list {α : Type*} (A B C D : α) : ![A, B, C, D] 1 = B ∧ ![A, B, C, D] 2 = C ∧ ![A, B, C, D] 3 = D := ⟨rfl, rfl, rfl⟩

theorem mF_space (H b x y z : ℝ) : mF H b x y z 1 = mA H b x y z 1 ∧ mF H b x y z 2 = mA H b x y z 2 ∧ mF H b x y z 3 = mA H b x y z 3 := by
  unfold mF; exact four_list _ _ _ _

theorem ax_space (κ : ℝ) (w : Fin 3 → ℝ) (a a' : ℝ → ℝ) : axConn κ w a a' 1 = spinConn3 κ w a a' 1 ∧ axConn κ w a a' 2 = spinConn3 κ w a a' 2 ∧ axConn κ w a a' 3 = spinConn3 κ w a a' 3 := by
  unfold axConn spinConn3
  exact ⟨funext fun q => (mF_space _ _ _ _ _).1, funext fun q => (mF_space _ _ _ _ _).2.1, funext fun q => (mF_space _ _ _ _ _).2.2⟩

theorem mFD_zero (H J b x y z : ℝ) : mFD H J b x y z 0 = (mD H J b x y z 0)ᵀ := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [mFD, mD]

theorem mFD_space (H J b x y z : ℝ) : mFD H J b x y z 1 = mD H J b x y z 1 ∧ mFD H J b x y z 2 = mD H J b x y z 2 ∧ mFD H J b x y z 3 = mD H J b x y z 3 := by 
  unfold mFD; exact four_list _ _ _ _

section
variable {a a' a'' : ℝ → ℝ} (ha : ∀ t, 0 < a t) (h1 : ∀ t, HasDerivAt a (a' t) t) (h2 : ∀ t, HasDerivAt a' (a'' t) t) (κ : ℝ) (w : Fin 3 → ℝ)

include ha h1 in
theorem ax_keeps (p : Coord 4) : Keeps (uni a) (axConn κ w a a') p := fun i => by
  have := (ha (p 0)).ne'
  rw [uni_dM h1]
  ext k j
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [uni, axConn, mF, mA, Matrix.diagonal_mul] <;> field_simp <;> ring

/-- The torsion with all its places down. -/
def torsLow (g : MetricField 4) (A : Conn 4) (p : Coord 4) (l i j : Fin 4) : ℝ := ∑ k, g p l k * tors A p k i j

include ha in
/-- **Its torsion is antisymmetric in all three places**, as the spin of Dirac's field is, and its part `t x y` is that of the spin fluid. -/
theorem ax_skew (p : Coord 4) : (∀ l i j, torsLow (uni a) (axConn κ w a a') p l i j = -torsLow (uni a) (axConn κ w a a') p i l j ∧ torsLow (uni a) (axConn κ w a a') p l i j = -torsLow (uni a) (axConn κ w a a') p l j i) ∧
    ∀ i j, tors (axConn κ w a a') p 0 i j = κ * spinDensity w a p 0 i j := by
  have := (ha (p 0)).ne'
  refine ⟨fun l i j => ?_, fun i j => ?_⟩
  · fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [torsLow, tors, axConn, mF, mA, uni, Fin.sum_univ_four] <;> field_simp <;> (try constructor) <;> (try ring) <;> (try trivial)
  · fin_cases i <;> fin_cases j <;> simp [tors, axConn, mF, mA, spinDensity, area] <;> field_simp <;> ring

include ha h1 h2

theorem ax_dA (i j : Fin 4) (p : Coord 4) : dM i (axConn κ w a a' j) p = if i = 0 then
    mFD (a' (p 0) / a (p 0)) ((a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2) (a (p 0) ^ 2) (κ * w 0 / (2 * a (p 0) ^ 3)) (κ * w 1 / (2 * a (p 0) ^ 3)) (κ * w 2 / (2 * a (p 0) ^ 3)) j else 0 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · -- in time: the turning of the spin fluid with the other sign
    have t : dM i (axConn κ w a a' 0) p = (dM i (spinConn3 κ w a a' 0) p)ᵀ := by rw [ax_zero]; rfl
    rw [t, uni_dA ha h1 h2, mFD_zero]
    split_ifs
    · rfl
    · exact Matrix.transpose_zero
  · rw [(ax_space κ w a a').1, uni_dA ha h1 h2, (mFD_space _ _ _ _ _ _).1]
  · rw [(ax_space κ w a a').2.1, uni_dA ha h1 h2, (mFD_space _ _ _ _ _ _).2.1]
  · rw [(ax_space κ w a a').2.2, uni_dA ha h1 h2, (mFD_space _ _ _ _ _ _).2.2]

/-- The diagonal of Ricci's tensor: with `N = κ²|w|²/(4a⁶)` it is `−3(J + H²) − 2N` in time, and `3(J + 3H²) + 4N` in the three directions together. -/
theorem ax_ein_tt (p : Coord 4) : einA (uni a) (axConn κ w a a') p 0 0 = 3 * (a' (p 0) / a (p 0)) ^ 2 + κ ^ 2 * sq3 w / (4 * a (p 0) ^ 6) := by
  have hb := (ha (p 0)).ne'
  have hb2 : a (p 0) ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hN : κ ^ 2 * sq3 w / (4 * a (p 0) ^ 6) = (κ * w 0 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 1 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 2 / (2 * a (p 0) ^ 3)) ^ 2 := by
    unfold sq3; field_simp; ring
  have c : ∀ k j, ricA (axConn κ w a a') p k j = ∑ l, (dM l (axConn κ w a a' j) p - dM j (axConn κ w a a' l) p + (axConn κ w a a' l p * axConn κ w a a' j p - axConn κ w a a' j p * axConn κ w a a' l p)) l k := fun k j => rfl
  have g : ∀ k j, inverseMetric (uni a) p k j = Matrix.diagonal ![-1, (a (p 0) ^ 2)⁻¹, (a (p 0) ^ 2)⁻¹, (a (p 0) ^ 2)⁻¹] k j := fun k j => by rw [uni_inv ha]
  have r : ∀ k, ricA (axConn κ w a a') p k k = ![-3 * ((a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2 + (a' (p 0) / a (p 0)) ^ 2) - 2 * ((κ * w 0 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 1 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 2 / (2 * a (p 0) ^ 3)) ^ 2),
      a (p 0) ^ 2 * ((a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2 + 3 * (a' (p 0) / a (p 0)) ^ 2 + 2 * ((κ * w 1 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 2 / (2 * a (p 0) ^ 3)) ^ 2)),
      a (p 0) ^ 2 * ((a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2 + 3 * (a' (p 0) / a (p 0)) ^ 2 + 2 * ((κ * w 0 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 2 / (2 * a (p 0) ^ 3)) ^ 2)),
      a (p 0) ^ 2 * ((a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2 + 3 * (a' (p 0) / a (p 0)) ^ 2 + 2 * ((κ * w 0 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 1 / (2 * a (p 0) ^ 3)) ^ 2))] k := fun k => by
    rw [c]
    simp only [ax_dA ha h1 h2]
    simp only [axConn]
    generalize a' (p 0) / a (p 0) = H
    generalize (a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2 = J
    generalize a (p 0) ^ 2 = b
    generalize κ * w 0 / (2 * a (p 0) ^ 3) = x
    generalize κ * w 1 / (2 * a (p 0) ^ 3) = y
    generalize κ * w 2 / (2 * a (p 0) ^ 3) = z
    fin_cases k <;> simp [Fin.sum_univ_four, mF, mFD, mA, mD, Matrix.mul_apply] <;> ring
  have s : ∑ k, ∑ j, inverseMetric (uni a) p k j * ricA (axConn κ w a a') p k j = ∑ k, ![-1, (a (p 0) ^ 2)⁻¹, (a (p 0) ^ 2)⁻¹, (a (p 0) ^ 2)⁻¹] k * ricA (axConn κ w a a') p k k :=
    Finset.sum_congr rfl fun k _ => by
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [g, Matrix.diagonal_apply_ne _ hj.symm, zero_mul]) (by simp), g, Matrix.diagonal_apply_eq]
  rw [einA, Matrix.sub_apply, Matrix.smul_apply, s, hN]
  simp only [r, Fin.sum_univ_four]
  simp [uni]
  field_simp
  ring

end

/-! ## 2. The spinor -/

/-- How a spinor turns: in time, and along the three directions of unit length. -/
def spinG (H x y z : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![(-(1 / 2) : ℂ) • ((z : ℂ) • (gam 1 * gam 2) + (x : ℂ) • (gam 2 * gam 3) + (y : ℂ) • (gam 3 * gam 1)),
    (1 / 2 : ℂ) • (gam 0 * ((H : ℂ) • gam 1 + (z : ℂ) • gam 2 - (y : ℂ) • gam 3)),
    (1 / 2 : ℂ) • (gam 0 * (-(z : ℂ) • gam 1 + (H : ℂ) • gam 2 + (x : ℂ) • gam 3)),
    (1 / 2 : ℂ) • (gam 0 * ((y : ℂ) • gam 1 - (x : ℂ) • gam 2 + (H : ℂ) • gam 3))]

/-- The connection read in the frame of unit length: in time the turning alone, along each direction of space the three pushes. -/
def frameL (H x y z : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, 0, z, -y; 0, -z, 0, x; 0, y, -x, 0],
    !![0, H, z, -y; H, 0, 0, 0; z, 0, 0, 0; -y, 0, 0, 0],
    !![0, -z, H, x; -z, 0, 0, 0; H, 0, 0, 0; x, 0, 0, 0],
    !![0, y, -x, H; y, 0, 0, 0; -x, 0, 0, 0; H, 0, 0, 0]]

/-- It is `axConn` in that frame: `E⁻¹ (A E + E')` with `E = diag(1, 1/a, 1/a, 1/a)`, along the unit directions. -/
theorem frameL_is {α : ℝ} (hα : α ≠ 0) (H x y z : ℝ) (i : Fin 4) :
    (![1, α⁻¹, α⁻¹, α⁻¹] i) • (Matrix.diagonal ![1, α, α, α] * mF H (α ^ 2) x y z i * Matrix.diagonal ![1, α⁻¹, α⁻¹, α⁻¹]) + (if i = 0 then Matrix.diagonal ![0, -H, -H, -H] else 0) = frameL H x y z i := by
  ext k l
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [mF, mA, frameL, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> field_simp <;> (try ring)

/-- From Clifford's relations: what a pair does to one of Dirac's matrices. -/
theorem pair_comm (a b c : Fin 4) : gam a * gam b * gam c - gam c * (gam a * gam b) =
    (if b = c then (if b = 0 then 2 else -2) else 0 : ℂ) • gam a - (if a = c then (if a = 0 then 2 else -2) else 0 : ℂ) • gam b := by
  have h1 := congrArg (fun M => gam a * M) (gam_clifford b c)
  have h2 := congrArg (fun M => M * gam b) (gam_clifford a c)
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h1 h2
  rw [← h1, ← h2]; noncomm_ring

/-- **The spinor's turning keeps Dirac's matrices still**: `[Γᵢ, γ^a] = −∑ (Lᵢ)^a_c γ^c`. -/
theorem spinG_fits (H x y z : ℝ) (i c : Fin 4) : spinG H x y z i * gam c - gam c * spinG H x y z i = -∑ d, ((frameL H x y z i c d : ℝ) : ℂ) • gam d := by
  have t : ∀ (k p q r : ℂ) (M N L g : Matrix (Fin 4) (Fin 4) ℂ), k • (p • M + q • N + r • L) * g - g * (k • (p • M + q • N + r • L)) =
      k • (p • (M * g - g * M) + q • (N * g - g * N) + r • (L * g - g * L)) := fun k p q r M N L g => by
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_sub, smul_add]; abel
  have s : ∀ (k p q r : ℂ) (M N L g : Matrix (Fin 4) (Fin 4) ℂ), k • (gam 0 * (p • M + q • N + r • L)) = k • (p • (gam 0 * M) + q • (gam 0 * N) + r • (gam 0 * L)) := fun k p q r M N L g => by
    simp only [mul_smul_comm, mul_add]
  have e0 : spinG H x y z 0 = (-(1 / 2) : ℂ) • ((z : ℂ) • (gam 1 * gam 2) + (x : ℂ) • (gam 2 * gam 3) + (y : ℂ) • (gam 3 * gam 1)) := rfl
  have e1 : spinG H x y z 1 = (1 / 2 : ℂ) • ((H : ℂ) • (gam 0 * gam 1) + (z : ℂ) • (gam 0 * gam 2) + (-(y : ℂ)) • (gam 0 * gam 3)) := by
    rw [← s _ _ _ _ _ _ _ 0, neg_smul, ← sub_eq_add_neg]; rfl
  have e2 : spinG H x y z 2 = (1 / 2 : ℂ) • ((-(z : ℂ)) • (gam 0 * gam 1) + (H : ℂ) • (gam 0 * gam 2) + (x : ℂ) • (gam 0 * gam 3)) := by rw [← s _ _ _ _ _ _ _ 0]; rfl
  have e3 : spinG H x y z 3 = (1 / 2 : ℂ) • ((y : ℂ) • (gam 0 * gam 1) + (-(x : ℂ)) • (gam 0 * gam 2) + (H : ℂ) • (gam 0 * gam 3)) := by
    rw [← s _ _ _ _ _ _ _ 0, neg_smul, ← sub_eq_add_neg]; rfl
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [e0, t]; simp only [pair_comm, Fin.sum_univ_four]
    fin_cases c <;> simp [frameL] <;> module
  · rw [e1, t]; simp only [pair_comm, Fin.sum_univ_four]
    fin_cases c <;> simp [frameL] <;> module
  · rw [e2, t]; simp only [pair_comm, Fin.sum_univ_four]
    fin_cases c <;> simp [frameL] <;> module
  · rw [e3, t]; simp only [pair_comm, Fin.sum_univ_four]
    fin_cases c <;> simp [frameL] <;> module

/-- **Dirac's equation** in this universe for a field `ψ` that is the same at every place: `i γ⁰ (ψ' + Γ₀ψ) + i ∑ γᵏ Γₖ ψ = m ψ`. -/
def DiracHom (m H x y z : ℝ) (ψ ψ' : Fin 4 → ℂ) : Prop :=
  Complex.I • (gam 0 *ᵥ (ψ' + spinG H x y z 0 *ᵥ ψ)) + Complex.I • ∑ k : Fin 3, gam k.succ *ᵥ (spinG H x y z k.succ *ᵥ ψ) = (m : ℂ) • ψ

/-- The energy density of the field: `Re ψ† i(ψ' + Γ₀ψ)`. -/
def fieldEnergy (H x y z : ℝ) (ψ ψ' : Fin 4 → ℂ) : ℝ := (star ψ ⬝ᵥ (Complex.I • (ψ' + spinG H x y z 0 *ᵥ ψ))).re

/-- What the three directions of space add. -/
theorem space_part (H x y z : ℝ) (ψ : Fin 4 → ℂ) : ∑ k : Fin 3, gam k.succ *ᵥ (spinG H x y z k.succ *ᵥ ψ) =
    gam 0 *ᵥ (((3 / 2 * H : ℝ) : ℂ) • ψ - ((z : ℂ) • (gam 1 * gam 2) + (x : ℂ) • (gam 2 * gam 3) + (y : ℂ) • (gam 3 * gam 1)) *ᵥ ψ) := by
  rw [Fin.sum_univ_three]
  funext j
  fin_cases j <;> simp [spinG, gam, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four, Fin.succ] <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> (try ring)

/-- **The energy of the wave in its own torsion.** For a field at rest that solves Dirac's equation the energy density is `m|ψ|²` and twice the spin against `(x, y, z)`. -/
theorem field_energy {m H x y z : ℝ} {ψ ψ' : Fin 4 → ℂ} (rest : gam 0 *ᵥ ψ = ψ) (h : DiracHom m H x y z ψ ψ') :
    fieldEnergy H x y z ψ ψ' = m * amount ψ + 2 * (x * spinIn ψ 0 + y * spinIn ψ 1 + z * spinIn ψ 2) := by
  have g0 : gam 0 * gam 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gam, Matrix.mul_apply, Fin.sum_univ_four]
  have e : Complex.I • (ψ' + spinG H x y z 0 *ᵥ ψ) = (m : ℂ) • ψ - Complex.I • (((3 / 2 * H : ℝ) : ℂ) • ψ - ((z : ℂ) • (gam 1 * gam 2) + (x : ℂ) • (gam 2 * gam 3) + (y : ℂ) • (gam 3 * gam 1)) *ᵥ ψ) := by
    have g1 : ∀ v, gam 0 *ᵥ (gam 0 *ᵥ v) = v := fun v => by rw [mulVec_mulVec, g0, one_mulVec]
    have h' := congrArg (fun v => gam 0 *ᵥ v) h
    simp only [space_part] at h'
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, g1, g1, rest] at h'
    exact eq_sub_of_add_eq h'
  rw [fieldEnergy, e]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, add_mulVec, smul_mulVec, dotProduct_add, spinIn, spinM, amount, mul_sub, Complex.sub_re, Complex.add_re, mul_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have im0 : (star ψ ⬝ᵥ ψ).im = 0 := by
    simp [dotProduct, Fin.sum_univ_four]; ring
  generalize star ψ ⬝ᵥ ψ = P at im0
  generalize star ψ ⬝ᵥ ((gam 1 * gam 2) *ᵥ ψ) = Z
  generalize star ψ ⬝ᵥ ((gam 2 * gam 3) *ᵥ ψ) = X
  generalize star ψ ⬝ᵥ ((gam 3 * gam 1) *ᵥ ψ) = Y
  simp [im0]
  ring

/-! ## 3. No turn -/

/-- **One wave of electrons does not turn the universe.** A flat universe with the scale `a`, filled with a Dirac field `ψ` of the mass `m > 0`, at rest and the same at every place, that is not zero. Let `ψ` solve Dirac's equation in the connection whose torsion is its own spin, and let the `tt` part of Einstein's equation hold for that connection and the energy of the field.
Then `3H² = 8πG (m|ψ|² + 6πG |⟨S⟩|²)`, which is not zero at any time. -/
theorem field_no_turn {a a' a'' : ℝ → ℝ} (ha : ∀ t, 0 < a t) (h1 : ∀ t, HasDerivAt a (a' t) t) (h2 : ∀ t, HasDerivAt a' (a'' t) t) {G m : ℝ} (hG : 0 < G) (hm : 0 < m) {w : Fin 3 → ℝ} {ψ ψ' : ℝ → Fin 4 → ℂ}
    (rest : ∀ t, gam 0 *ᵥ ψ t = ψ t) (some : ∀ t, ψ t ≠ 0) (spin : ∀ t i, spinIn (ψ t) i = w i / a t ^ 3)
    (dirac : ∀ t, DiracHom m (a' t / a t) (8 * π * G * w 0 / (2 * a t ^ 3)) (8 * π * G * w 1 / (2 * a t ^ 3)) (8 * π * G * w 2 / (2 * a t ^ 3)) (ψ t) (ψ' t))
    (einstein : ∀ p : Coord 4, einA (uni a) (axConn (8 * π * G) w a a') p 0 0 = 8 * π * G * fieldEnergy (a' (p 0) / a (p 0)) (8 * π * G * w 0 / (2 * a (p 0) ^ 3)) (8 * π * G * w 1 / (2 * a (p 0) ^ 3)) (8 * π * G * w 2 / (2 * a (p 0) ^ 3)) (ψ (p 0)) (ψ' (p 0))) (t : ℝ) :
    3 * (a' t / a t) ^ 2 = 8 * π * G * (m * amount (ψ t) + 6 * π * G * (sq3 w / a t ^ 6)) ∧ a' t ≠ 0 := by
  have hπ := pi_pos
  have h0 := (ha t).ne'
  have hE := einstein fun _ => t
  rw [ax_ein_tt ha h1 h2, field_energy (rest t) (dirac t), spin t 0, spin t 1, spin t 2] at hE
  have hA : 0 < amount (ψ t) := by
    have e : amount (ψ t) = ∑ i, ‖ψ t i‖ ^ 2 := by
      simp only [amount, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_mul']; norm_cast
    rw [e]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (some t)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by have := norm_pos_iff.2 hi; positivity⟩
  have key : 3 * (a' t / a t) ^ 2 = 8 * π * G * (m * amount (ψ t) + 6 * π * G * (sq3 w / a t ^ 6)) := by
    have : 8 * π * G * (2 * (8 * π * G * w 0 / (2 * a t ^ 3) * (w 0 / a t ^ 3) + 8 * π * G * w 1 / (2 * a t ^ 3) * (w 1 / a t ^ 3) + 8 * π * G * w 2 / (2 * a t ^ 3) * (w 2 / a t ^ 3))) - (8 * π * G) ^ 2 * sq3 w / (4 * a t ^ 6) = 8 * π * G * (6 * π * G * (sq3 w / a t ^ 6)) := by
      unfold sq3; field_simp; ring
    linear_combination hE + this
  refine ⟨key, fun z => ?_⟩
  rw [z, zero_div] at key
  have q : 0 ≤ sq3 w := by unfold sq3; positivity
  have : 0 < 8 * π * G * (m * amount (ψ t) + 6 * π * G * (sq3 w / a t ^ 6)) := by have := ha t; positivity
  rw [← key] at this; norm_num at this

end RH.TorsionForms

#print axioms RH.TorsionForms.ax_skew
#print axioms RH.TorsionForms.spinG_fits
#print axioms RH.TorsionForms.field_energy
#print axioms RH.TorsionForms.field_no_turn
