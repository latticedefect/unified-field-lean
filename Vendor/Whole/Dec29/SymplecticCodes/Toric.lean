import Vendor.Whole.Dec29.SymplecticCodes.CSS
import Vendor.Whole.Dec25.ToricCode.EdgeDual

/-!
# The tree's toric code is the CSS stabilizer code of the stars and the face boundaries

`Vendor/Whole/Dec25/ToricCode/EdgeCode.lean` and `EdgeDual.lean` are Kitaev's toric code on the periodic lattice `(ℤ/L)²`, over
every commutative ring `R`: `stars R L` (the vertex checks `A_v`), `faces R L` (the boundaries of faces, the face checks `B_f`),
`edgeCode R L` (the words obeying the rule at every site), `coCode R L` (the rule at every face), `mem_edgeCode_iff_sum`,
`mem_coCode_iff_sum` (the two sides are each other's transposes), `homology`, `cohomology` (each side modulo its checks is `R²`),
`le_weight`, `le_coweight` (distance `L`), `toricCode_parameters` (`[[2L², 2, L]]`). Here those are joined to `CSS.lean`: the code
is the CSS subspace `stars × faces` of `R^E × R^E`.

* **`orth_stars`**: the dual of the stars is `edgeCode`; **`orth_faces`**: the dual of the face boundaries is `coCode`.
* `toricStab R L = css (stars R L) (faces R L)`. **`toricStab_isotropic`**: isotropic, from `faces_le` (a boundary of faces
  obeys the rule at every site).
* **`orthogonal_toricStab`**: its symplectic complement is `coCode × edgeCode`.
* **`toric_distance`**: every element of the complement outside the stabilizer has symplectic weight at least `L`;
  **`toric_distance_attained`**: the cut `coloopWord R 0` as an `X`-operator has weight exactly `L`.
* **`toric_stabilizer_code`**: the whole statement together, with `cohomology` and `homology` for the two logical sides.
* **`toric_two_logical`**: over a field the complement has `2 · 2` dimensions more than the stabilizer: two logical qudits.

**What it says.** The tree's toric code is exactly a CSS stabilizer code in the sense of Calderbank–Rains–Shor–Sloane: `X`-checks
from the stars, `Z`-checks from the face boundaries; the stabilizer is isotropic for `ω` because `∂∂ = 0`, the operators that
commute with it are the two cycle codes, and the logical operators are the homology and cohomology of the torus. Over `ℤ/2` this
is Kitaev's `[[2L², 2, L]]` (the qubit reading is not formalised); over `ℤ/n` the same statements hold with signs.

**What is not here.** The four-dimensional `RH.CubeGlue.faceCode` as a stabilizer code (its checks would be the cubes and the
links; not joined here); the Pauli group itself; the Hamiltonian `−Σ A_v − Σ B_f`.

**Triviality check.** `orth_stars` and `orth_faces` are `mem_edgeCode_iff_sum` and `mem_coCode_iff_sum` restated; the content is
in those (the transposes) and in `le_weight`, `le_coweight`, `homology`, `cohomology`, all from `Dec25/ToricCode`. New here:
the identification of the complement (`orthogonal_toricStab`, through `orthogonal_css`), the symplectic distance and its attainment,
and the count `toric_two_logical`. Not vacuous: the distance `L` is attained for every `L ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SymplecticCodes

open Module Finset RH.ToricCode

section Ring

variable {R : Type} [CommRing R] {L : ℕ} [NeZero L]

/-- **The dual of the stars is the code of the edges**: a word is orthogonal to every star exactly when it obeys the rule
at every site (`RH.ToricCode.mem_edgeCode_iff_sum`). -/
theorem orth_stars : orth (stars R L) = edgeCode R L := by
  ext y
  rw [mem_orth, mem_edgeCode_iff_sum]
  constructor
  · intro h g
    exact h _ ⟨g, rfl⟩
  · rintro h _ ⟨g, rfl⟩
    exact h g

/-- **The dual of the face boundaries is the other side** (`RH.ToricCode.mem_coCode_iff_sum`). -/
theorem orth_faces : orth (faces R L) = coCode R L := by
  ext y
  rw [mem_orth, mem_coCode_iff_sum]
  constructor
  · intro h f
    have := h _ ⟨f, rfl⟩
    rw [dotProduct_comm] at this
    exact this
  · rintro h _ ⟨f, rfl⟩
    rw [dotProduct_comm]
    exact h f

/-- **The toric code's stabilizer**: the stars of the sites as `X`-checks, the boundaries of the faces as `Z`-checks. -/
def toricStab (R : Type) [CommRing R] (L : ℕ) [NeZero L] : Submodule R ((Edge L → R) × (Edge L → R)) :=
  css (stars R L) (faces R L)

/-- **The stabilizer is isotropic**: every star check commutes with every face check, because a boundary of faces obeys
the rule at every site (`RH.ToricCode.faces_le`). -/
theorem toricStab_isotropic : Isotropic (toricStab R L) := by
  rw [toricStab, css_isotropic_iff, orth_stars]
  exact faces_le

/-- **The normalizer is `coCode × edgeCode`**: the operators that commute with every check are the `X`-parts obeying the
rule at every face and the `Z`-parts obeying the rule at every site. -/
theorem orthogonal_toricStab : sympForm.orthogonal (toricStab R L) = css (coCode R L) (edgeCode R L) := by
  rw [toricStab, orthogonal_css, orth_faces, orth_stars]

/-- **Distance `L`**: every operator that commutes with all the checks and is not a check acts on at least `L` edges
(`RH.ToricCode.le_coweight`, `RH.ToricCode.le_weight`). -/
theorem toric_distance [DecidableEq R] :
    ∀ u ∈ sympForm.orthogonal (toricStab R L), u ∉ toricStab R L → L ≤ swt u := by
  rw [orthogonal_toricStab]
  exact css_swt_ge (fun _ hx hxs => le_coweight hx hxs) (fun _ hz hzs => le_weight hz hzs)

/-- **The distance is attained**: the cut across a direction, as an `X`-operator, commutes with every check, is not a check,
and acts on exactly `L` edges. -/
theorem toric_distance_attained [Nontrivial R] [DecidableEq R] :
    ∃ u ∈ sympForm.orthogonal (toricStab R L), u ∉ toricStab R L ∧ swt u = L := by
  refine ⟨(coloopWord R 0, 0), ?_, fun h => coloopWord_not_mem_stars 0 h.1, ?_⟩
  · rw [orthogonal_toricStab]
    exact ⟨coloopWord_mem 0, Submodule.zero_mem _⟩
  · rw [swt]
    simp only [Pi.zero_apply, ne_eq, not_true_eq_false, or_false]
    exact coloopWord_weight 0

/-- **The toric code as a stabilizer code, over every commutative ring `R`** (`R = ℤ/2`: Kitaev's qubits; `R = ℤ/n`:
qudits). The checks form an isotropic subspace of `R^E × R^E`; its symplectic complement is `coCode × edgeCode`; each side
of the complement modulo the checks is `R²` (`RH.ToricCode.cohomology`, `RH.ToricCode.homology`); the distance is `L`. -/
theorem toric_stabilizer_code [Nontrivial R] [DecidableEq R] :
    Isotropic (toricStab R L) ∧
      sympForm.orthogonal (toricStab R L) = css (coCode R L) (edgeCode R L) ∧
      Nonempty ((coCode R L ⧸ (stars R L).comap (coCode R L).subtype) ≃ₗ[R] (Fin 2 → R)) ∧
      Nonempty ((edgeCode R L ⧸ (faces R L).comap (edgeCode R L).subtype) ≃ₗ[R] (Fin 2 → R)) ∧
      (∀ u ∈ sympForm.orthogonal (toricStab R L), u ∉ toricStab R L → L ≤ swt u) ∧
      ∃ u ∈ sympForm.orthogonal (toricStab R L), u ∉ toricStab R L ∧ swt u = L :=
  ⟨toricStab_isotropic, orthogonal_toricStab, ⟨cohomology R L⟩, ⟨homology R L⟩, toric_distance,
    toric_distance_attained⟩

end Ring

section Field

variable {K : Type} [Field K] {L : ℕ} [NeZero L]

/-- A side of the code has two dimensions more than its checks. -/
theorem finrank_side {C N : Submodule K (Edge L → K)} (hNC : N ≤ C)
    (e : (C ⧸ N.comap C.subtype) ≃ₗ[K] (Fin 2 → K)) : finrank K C = finrank K N + 2 := by
  have h1 := Submodule.finrank_quotient_add_finrank (N.comap C.subtype)
  rw [e.finrank_eq, Module.finrank_fin_fun, (Submodule.comapSubtypeEquivOfLe hNC).finrank_eq] at h1
  omega

/-- **Two logical qudits**: over a field the normalizer has `2 · 2` dimensions more than the stabilizer. -/
theorem toric_two_logical :
    finrank K (sympForm.orthogonal (toricStab K L)) = finrank K (toricStab K L) + 2 * 2 := by
  rw [orthogonal_toricStab, toricStab, finrank_css, finrank_css, finrank_side stars_le (cohomology K L),
    finrank_side faces_le (homology K L)]
  ring

end Field

end RH.SymplecticCodes

end
