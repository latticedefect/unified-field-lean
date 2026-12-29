import Vendor.Whole.Dec29.SymplecticCodes.Symplectic

/-!
# CSS subspaces: `C_X × C_Z` is isotropic when `C_Z ⊥ C_X`, and its symplectic complement is `C_Z^⊥ × C_X^⊥`

Calderbank, Rains, Shor and Sloane (*Quantum error correction via codes over GF(4)*, 1998) describe a stabilizer code on `n`
qubits by an isotropic subspace of `F₂^{2n}` for the symplectic form `ω` of `Symplectic.lean`: a Pauli operator `X^x Z^z` is the
pair `(x, z)`, two operators commute exactly when `ω` vanishes on them, the code's operators that commute with every check form
the symplectic complement, and a maximal isotropic subspace (a Lagrangian) is a stabilizer state. The Calderbank–Shor–Steane
construction takes two classical codes, `C_X` for the `X`-checks and `C_Z` for the `Z`-checks. That dictionary is a reading here;
what Lean checks is the linear algebra, over every commutative ring (so qudits `ℤ/n` too).

* `orth C`: the dual code for the dot product. `css Cx Cz = Cx × Cz`.
* **`css_isotropic_iff`**: `C_X × C_Z` is isotropic exactly when `C_Z ≤ C_X^⊥`.
* **`orthogonal_css`**: the symplectic complement of `C_X × C_Z` is `C_Z^⊥ × C_X^⊥` (the normalizer of the code).
* `swt`: the symplectic weight, the number of places where `x` or `z` is nonzero. **`css_swt_ge`**: if the words of `N_X`
  outside `C_X` and of `N_Z` outside `C_Z` have at least `d` nonzero places, so does every element of `N_X × N_Z` outside
  `C_X × C_Z`: the distance of a CSS code from its two classical distances.
* `finrank_css`: over a field `dim (C_X × C_Z) = dim C_X + dim C_Z`.

Used in `Steane.lean` (self-dual codes, Golay, Steane) and `Toric.lean` (the tree's toric code).

**Triviality check.** All four are short: `css_isotropic_iff` and `orthogonal_css` test `ω` on `(x, 0)` and `(0, z)`;
`css_swt_ge` is a case split. Their use is that the tree's codes become stabilizer codes by name, not that they are deep.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SymplecticCodes

open Matrix Module Finset

section General

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- **The dual code**: the words orthogonal to every word of `C` for the dot product. -/
def orth (C : Submodule R (ι → R)) : Submodule R (ι → R) where
  carrier := {y | ∀ x ∈ C, x ⬝ᵥ y = 0}
  add_mem' {y y'} hy hy' x hx := by rw [dotProduct_add, hy x hx, hy' x hx, add_zero]
  zero_mem' x _ := dotProduct_zero x
  smul_mem' c y hy x hx := by rw [dotProduct_smul, hy x hx, smul_zero]

theorem mem_orth {C : Submodule R (ι → R)} {y : ι → R} : y ∈ orth C ↔ ∀ x ∈ C, x ⬝ᵥ y = 0 := Iff.rfl

/-- **The CSS subspace** of two codes: the pairs `(x, z)` with `x ∈ C_X` and `z ∈ C_Z`. -/
def css (Cx Cz : Submodule R (ι → R)) : Submodule R ((ι → R) × (ι → R)) := Cx.prod Cz

omit [Fintype ι] in
theorem mem_css {Cx Cz : Submodule R (ι → R)} {u : (ι → R) × (ι → R)} : u ∈ css Cx Cz ↔ u.1 ∈ Cx ∧ u.2 ∈ Cz :=
  Iff.rfl

/-- **`C_X × C_Z` is isotropic exactly when every word of `C_Z` is orthogonal to every word of `C_X`.** -/
theorem css_isotropic_iff (Cx Cz : Submodule R (ι → R)) : Isotropic (css Cx Cz) ↔ Cz ≤ orth Cx := by
  constructor
  · intro h z hz x hx
    simpa using h (x, 0) ⟨hx, Cz.zero_mem⟩ (0, z) ⟨Cx.zero_mem, hz⟩
  · rintro h ⟨x, z⟩ ⟨hx, hz⟩ ⟨x', z'⟩ ⟨hx', hz'⟩
    simp only [sympForm_apply]
    rw [h hz' x hx, dotProduct_comm, h hz x' hx', sub_self]

/-- **The symplectic complement of `C_X × C_Z` is `C_Z^⊥ × C_X^⊥`**: an `X`-part commutes with every `Z`-check exactly
when it is in `C_Z^⊥`, a `Z`-part with every `X`-check exactly when it is in `C_X^⊥`. -/
theorem orthogonal_css (Cx Cz : Submodule R (ι → R)) :
    sympForm.orthogonal (css Cx Cz) = css (orth Cz) (orth Cx) := by
  ext ⟨a, b⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_css, mem_orth, mem_orth]
  constructor
  · intro h
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · simpa using h (0, z) ⟨Cx.zero_mem, hz⟩
    · simpa using h (x, 0) ⟨hx, Cz.zero_mem⟩
  · rintro ⟨ha, hb⟩ ⟨x, z⟩ ⟨hx, hz⟩
    simp only [sympForm_apply]
    rw [hb x hx, ha z hz, sub_self]

/-- **The symplectic weight** of `(x, z)`: the number of places where `x` or `z` is not zero (the qubits on which the
Pauli operator `X^x Z^z` acts). -/
def swt [DecidableEq R] (u : (ι → R) × (ι → R)) : ℕ := (univ.filter fun i => u.1 i ≠ 0 ∨ u.2 i ≠ 0).card

theorem card_fst_le_swt [DecidableEq R] (u : (ι → R) × (ι → R)) :
    (univ.filter fun i => u.1 i ≠ 0).card ≤ swt u :=
  card_le_card fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact Or.inl hi

theorem card_snd_le_swt [DecidableEq R] (u : (ι → R) × (ι → R)) :
    (univ.filter fun i => u.2 i ≠ 0).card ≤ swt u :=
  card_le_card fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact Or.inr hi

/-- **The distance of a CSS code.** If every `X`-part in `N_X` outside `C_X` and every `Z`-part in `N_Z` outside `C_Z` has
at least `d` nonzero places, then every element of `N_X × N_Z` outside `C_X × C_Z` has symplectic weight at least `d`. -/
theorem css_swt_ge [DecidableEq R] {Cx Cz Nx Nz : Submodule R (ι → R)} {d : ℕ}
    (hx : ∀ x ∈ Nx, x ∉ Cx → d ≤ (univ.filter fun i => x i ≠ 0).card)
    (hz : ∀ z ∈ Nz, z ∉ Cz → d ≤ (univ.filter fun i => z i ≠ 0).card) :
    ∀ u ∈ css Nx Nz, u ∉ css Cx Cz → d ≤ swt u := by
  rintro ⟨x, z⟩ ⟨hxN, hzN⟩ hn
  by_cases hxC : x ∈ Cx
  · exact (hz z hzN fun hzC => hn ⟨hxC, hzC⟩).trans (card_snd_le_swt (x, z))
  · exact (hx x hxN hxC).trans (card_fst_le_swt (x, z))

end General

section Field

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- **`dim (C_X × C_Z) = dim C_X + dim C_Z`.** -/
theorem finrank_css (Cx Cz : Submodule K (ι → K)) : finrank K (css Cx Cz) = finrank K Cx + finrank K Cz := by
  have h : css Cx Cz = LinearMap.range (Cx.subtype.prodMap Cz.subtype) := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
    rfl
  rw [h, LinearMap.finrank_range_of_inj, Module.finrank_prod]
  rintro ⟨a, b⟩ ⟨c, d⟩ hab
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))

end Field

end RH.SymplecticCodes

end
