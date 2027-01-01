import Vendor.Whole.Jan01.Pauli.Exclusion
import Vendor.Whole.Jan01.TorsionForms.Electron
import Vendor.Whole.Dec29.SpinSlip.SeaBox

/-!
# Why the electron is of the second kind: with the first kind Dirac's world has no lowest energy

**In plain words.** Dirac's electron has states of negative energy, half of all. If electrons could share a state, one could put any number into one such state and the energy would fall without end. If exchange changes the sign, each state takes one electron, and the lowest energy is that of the filled sea. There are only these two kinds (`two_kinds`), so an electron with a lowest energy obeys Pauli.

* `Energies e P`: the energies of any number of particles of the kind `P` with the levels `e`.
* **`same_falls`**: of the first kind, with one level below zero: no lowest energy. **`anti_least`**: of the second kind: the least energy is the sum of the levels below zero, and it is reached.
* **`electron_is_anti`**: for Dirac's electron, at any finite list of momenta. The least energy is `RH.SpinSlip.seaEnergy`'s, `−2E(p)` for each momentum: what that file takes as the sea is the ground state.
* **`at_rest_two`**: at rest, at one momentum, there is room for two electrons and not for three.

**What it is not.** No fields, no light cone, no interaction between the electrons: this is Dirac's own argument from the sea (1930), made into a theorem, and not the spin-statistics theorem of Fierz and Pauli for every spin.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Finset Equiv Matrix RH.SpinSlip RH.DiracTwistor RH.TorsionForms

section levels
variable {ι : Type*} (e : ι → ℝ)

/-- **The energies of any number of particles** with the levels `e`, of the kind `P`. -/
def Energies (P : ∀ n, ((Fin n → ι) → ℂ) → Prop) : Set ℝ :=
  {E | ∃ (n : ℕ) (Ψ : (Fin n → ι) → ℂ), Ψ ≠ 0 ∧ P n Ψ ∧ ∀ x, ((∑ j, e (x j) : ℝ) : ℂ) * Ψ x = (E : ℂ) * Ψ x}

/-- **If particles may share a state, one level below zero is enough for the energy to fall without end.** -/
theorem same_falls [DecidableEq ι] {i : ι} (hi : e i < 0) : ¬ BddBelow (Energies e fun _ => Same) := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B / e i)
  have mem : (n : ℝ) * e i ∈ Energies e fun _ => Same := by
    refine ⟨n, fun x => if ∀ j, x j = i then 1 else 0, fun h => ?_, fun σ x => ?_, fun x => ?_⟩
    · have := congrFun h fun _ => i
      simp at this
    · have : (∀ j, (x ∘ σ) j = i) ↔ ∀ j, x j = i := ⟨fun h j => by simpa using h (σ.symm j), fun h j => h (σ j)⟩
      simp only [this]
    · dsimp only
      split_ifs with h
      · simp [h]
      · simp
  have h1 := hB mem
  have h2 := (div_lt_iff_of_neg hi).1 hn
  linarith

/-- **If exchange changes the sign, the least energy is that of the filled sea**: every level below zero, once. -/
theorem anti_least [Fintype ι] [DecidableEq ι] : IsLeast (Energies e fun _ => Anti) (∑ i, min (e i) 0) := by
  constructor
  · let S := univ.filter fun i => e i < 0
    let f : Fin S.card ≃ S := S.equivFin.symm
    let φ : Fin S.card → ι → ℂ := fun k i => if i = (f k : ι) then 1 else 0
    refine ⟨S.card, slater φ, fun h => ?_, slater_anti φ, fun x => ?_⟩
    · have := congrFun h fun k => (f k : ι)
      have e1 : (of fun i j => φ i (f j : ι)) = (1 : Matrix (Fin S.card) (Fin S.card) ℂ) := by
        ext i j
        simp only [φ, of_apply, Matrix.one_apply, Subtype.coe_inj, f.injective.eq_iff, eq_comm]
      rw [slater, e1, det_one] at this
      exact one_ne_zero this
    · by_cases hz : slater φ x = 0
      · rw [hz, mul_zero, mul_zero]
      · rw [slater, det_apply] at hz
        obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
        have hp : ∀ i, x i = (f (σ i) : ι) := fun i => by
          by_contra hne
          refine hσ ?_
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [φ, hne]), smul_zero]
        congr 2
        calc ∑ j, e (x j) = ∑ j, e (f (σ j) : ι) := Finset.sum_congr rfl fun j _ => by rw [hp]
          _ = ∑ s : S, e s := (σ.trans f).sum_comp fun s : S => e s
          _ = ∑ i ∈ S, e i := Finset.sum_coe_sort S e
          _ = ∑ i, min (e i) 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with h
            · rw [min_eq_left h.le]
            · rw [min_eq_right (not_lt.1 h)]
  · rintro E ⟨n, Ψ, h0, ha, hE⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    have hx : Ψ x ≠ 0 := hx
    have inj : Function.Injective x := fun i j hij => by
      by_contra hne
      exact hx (no_two_alike ha hne hij)
    have eE : ∑ j, e (x j) = E := by exact_mod_cast mul_right_cancel₀ hx (hE x)
    rw [← eE]
    calc ∑ i, min (e i) 0 ≤ ∑ i ∈ univ.image x, min (e i) 0 := by
          rw [← Finset.sum_sdiff (Finset.subset_univ (univ.image x))]
          have := Finset.sum_nonpos fun i (_ : i ∈ univ \ univ.image x) => min_le_right (e i) 0
          linarith
      _ ≤ ∑ i ∈ univ.image x, e i := Finset.sum_le_sum fun i _ => min_le_left _ _
      _ = ∑ j, e (x j) := Finset.sum_image fun i _ j _ h => inj h

end levels

/-! ## Dirac's electron -/

/-- The four levels at a momentum add to zero, and each is `±E`. -/
theorem lev_sum (m : ℝ) (p : Fin 3 → ℝ) : ∑ s, lev m p s = 0 := by
  have := (ham_herm m p).trace_eq_sum_eigenvalues
  rw [ham_trace] at this
  exact Complex.ofReal_injective (by rw [Complex.ofReal_sum, Complex.ofReal_zero]; exact this.symm)

theorem sea_level {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : ∑ s, min (lev m p s) 0 = -(2 * energy m p) := by
  have e : ∀ s, min (lev m p s) 0 = (lev m p s - energy m p) / 2 := fun s => by
    rw [← lev_abs hm p s]
    rcases le_total (lev m p s) 0 with h | h
    · rw [min_eq_left h, abs_of_nonpos h]; ring
    · rw [min_eq_right h, abs_of_nonneg h]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_div, Finset.sum_sub_distrib, lev_sum]
  simp; ring

/-- **The electron obeys Pauli.** Dirac's electrons with the momenta of any finite list `K` that is not empty: of the first kind they have no lowest energy; of the second kind the lowest energy is that of the filled sea, `−2E(p)` for each momentum. -/
theorem electron_is_anti {m : ℝ} (hm : 0 < m) {K : Finset (Fin 3 → ℝ)} (hK : K.Nonempty) :
    (¬ BddBelow (Energies (fun x : K × Fin 4 => lev m x.1 x.2) fun _ => Same)) ∧
    IsLeast (Energies (fun x : K × Fin 4 => lev m x.1 x.2) fun _ => Anti) (∑ p : K, seaEnergy (ham_herm m (p : Fin 3 → ℝ))) ∧
    ∀ p, seaEnergy (ham_herm m p) = -(2 * energy m p) := by
  classical
  obtain ⟨p, hp⟩ := hK
  refine ⟨?_, ?_, fun p => sea_level hm p⟩
  · have : ∃ s, lev m p s < 0 := by
      by_contra h
      push Not at h
      have h1 := sea_level hm p
      rw [Finset.sum_congr rfl fun s _ => min_eq_right (h s)] at h1
      have := energy_pos hm p
      simp at h1; linarith
    obtain ⟨s, hs⟩ := this
    exact same_falls _ (i := (⟨p, hp⟩, s)) hs
  · have := anti_least fun x : K × Fin 4 => lev m x.1 x.2
    rw [Fintype.sum_prod_type] at this
    exact this

/-- **Room for two at rest, and not for three**: the two spins of one momentum. -/
theorem at_rest_two {n : ℕ} {φ : Fin n → Fin 4 → ℂ} (h : ∀ i, gam 0 *ᵥ φ i = φ i) (hs : slater φ ≠ 0) : n ≤ 2 := by
  have li := (slater_ne_zero_iff φ).1 hs
  let f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v => ![v 0, v 1, v 0, v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> rfl
      map_smul' := fun c v => by ext i; fin_cases i <;> rfl }
  have e : φ = f ∘ fun i => ![φ i 0, φ i 1] := by
    funext i k
    obtain ⟨h2, h3⟩ := rest_two (h i)
    fin_cases k
    · rfl
    · rfl
    · exact h2
    · exact h3
  rw [e] at li
  simpa using (LinearIndependent.of_comp f li).fintype_card_le_finrank

/-- And two there are: one spin up and one down. -/
theorem two_at_rest : (∀ i : Fin 2, gam 0 *ᵥ (![![1, 0, 1, 0], ![0, 1, 0, 1]] : Fin 2 → Fin 4 → ℂ) i = (![![1, 0, 1, 0], ![0, 1, 0, 1]] : Fin 2 → Fin 4 → ℂ) i) ∧
    slater (![![1, 0, 1, 0], ![0, 1, 0, 1]] : Fin 2 → Fin 4 → ℂ) ≠ 0 := by
  constructor
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [gam, mulVec, dotProduct, Fin.sum_univ_four]
  · intro h
    have := congrFun h ![0, 1]
    rw [slater, det_fin_two] at this
    simp at this

end RH.Pauli

#print axioms RH.Pauli.same_falls
#print axioms RH.Pauli.anti_least
#print axioms RH.Pauli.electron_is_anti
#print axioms RH.Pauli.at_rest_two
#print axioms RH.Pauli.two_at_rest
