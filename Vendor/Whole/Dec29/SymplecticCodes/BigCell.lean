import Vendor.Whole.Dec29.SymplecticCodes.Symplectic

/-!
# The big cell of the Lagrangian Grassmannian is the space of symmetric matrices

arXiv:1212.5605 fixes the gauge in which the first `k` columns are the identity, `C = (1 | R)` (ABJM: (13.30)). For the
symplectic form the gauge `(1 | S)` reaches exactly the Lagrangians that meet `{0} × K^n` only in `0`, and `S` is then unique
and symmetric. Over `F₂` this counts the big cell.

* `vertical R ι`: the subspace `{0} × R^ι`. `mem_rowSpace_one`: `(x, z)` is in the row space of `(1 | S)` exactly when
  `z = x S`. `rowSpace_inf_vertical`: that row space meets the vertical only in `0`. **`rowSpace_one_injective`**: the row space
  determines `S`.
* **`eq_rowSpace_of_transverse`**: over a field, every Lagrangian `W` with `W ⊓ vertical = ⊥` is the row space of `(1 | S)`
  for a symmetric `S`. Projection to the first factor is injective on `W` (transversality) and so bijective (`dim W = n`);
  `S` is the matrix of the second factor composed with its inverse; symmetry is `graph_lagrangian_iff`.
* **`bigCellEquiv`**: the symmetric matrices are in bijection with the Lagrangians transverse to the vertical.
* `card_symm_one`, `card_symm_two`, `card_symm_three` (kernel counts: `2`, `8`, `64` symmetric matrices over `F₂`), and
  **`card_bigCell`**: the big cell of the Lagrangian Grassmannian of `F₂^{2n}` has `2^{n(n+1)/2}` points for `n = 1, 2, 3`.

**What it says.** The chart `(1 | S)` of the null symplectic Grassmannian is the affine space of symmetric matrices, as ABJM's
chart `(1 | R)` is the orthogonal group. Reading (not formalised): over `F₂` a symmetric `S` is the adjacency matrix of a graph
with a phase on each vertex, so the big cell is the set of graph states up to local phase gates.

**What is not here.** The total number of Lagrangians of `F₂^{2n}`, `∏_{i=1}^{n} (2^i + 1)` (`3`, `15`, `135`): it needs the
other Schubert cells (Lagrangians meeting the vertical) or symplectic reduction, neither built here. The formula `2^{n(n+1)/2}`
for general `n` (only `n ≤ 3`, by kernel count).

**Triviality check.** `eq_rowSpace_of_transverse` is the content (a dimension argument). `card_symm_*` are kernel enumerations
of `2^{n²}` matrices; `card_bigCell` transports them through `bigCellEquiv`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SymplecticCodes

open Matrix Module

section Ring

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The vertical subspace** `{0} × R^ι`, the `Z`-axis. -/
def vertical (R : Type*) [CommRing R] (ι : Type*) : Submodule R ((ι → R) × (ι → R)) :=
  LinearMap.ker (LinearMap.fst R (ι → R) (ι → R))

theorem mem_rowSpace_one {S : Matrix ι ι R} {u : (ι → R) × (ι → R)} :
    u ∈ rowSpace (1 : Matrix ι ι R) S ↔ u.2 = u.1 ᵥ* S := by
  constructor
  · rintro ⟨v, rfl⟩
    show v ᵥ* S = (v ᵥ* 1) ᵥ* S
    rw [vecMul_one]
  · intro h
    refine ⟨u.1, ?_⟩
    show (u.1 ᵥ* 1, u.1 ᵥ* S) = u
    rw [vecMul_one, ← h]

/-- **The row space of `(1 | S)` meets the vertical only in `0`.** -/
theorem rowSpace_inf_vertical (S : Matrix ι ι R) : rowSpace (1 : Matrix ι ι R) S ⊓ vertical R ι = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, z⟩ ⟨h1, h2⟩
  have hx : x = 0 := h2
  have hz := mem_rowSpace_one.1 h1
  simp only at hz
  rw [hx, zero_vecMul] at hz
  rw [Submodule.mem_bot, hx, hz, Prod.mk_zero_zero]

/-- **The gauge determines the matrix**: `S ↦ row space of (1 | S)` is injective. -/
theorem rowSpace_one_injective : Function.Injective fun S : Matrix ι ι R => rowSpace (1 : Matrix ι ι R) S := by
  intro S S' h
  have key : ∀ v : ι → R, v ᵥ* S = v ᵥ* S' := fun v => by
    have hv : (v, v ᵥ* S) ∈ rowSpace (1 : Matrix ι ι R) S' := by
      rw [← show rowSpace (1 : Matrix ι ι R) S = rowSpace 1 S' from h]
      exact mem_rowSpace_one.2 rfl
    exact mem_rowSpace_one.1 hv
  ext i j
  have := congrFun (key (Pi.single i 1)) j
  simpa [single_one_vecMul] using this

end Ring

section Field

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Every Lagrangian transverse to the vertical is the row space of `(1 | S)` with `S` symmetric**: the gauge
`(1 | S)` covers the big cell of the Lagrangian Grassmannian, with `S` unique (`rowSpace_one_injective`). -/
theorem eq_rowSpace_of_transverse {W : Submodule K ((ι → K) × (ι → K))} (hW : Lagrangian W)
    (ht : W ⊓ vertical K ι = ⊥) : ∃ S : Matrix ι ι K, Sᵀ = S ∧ W = rowSpace (1 : Matrix ι ι K) S := by
  set f : W →ₗ[K] (ι → K) := (LinearMap.fst K (ι → K) (ι → K)).domRestrict W with hf
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    have hw' : (w : (ι → K) × (ι → K)) ∈ W ⊓ vertical K ι := ⟨w.2, hw⟩
    rw [ht, Submodule.mem_bot] at hw'
    exact (Submodule.mem_bot K).2 (Subtype.ext hw')
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hW.2, Module.finrank_fintype_fun_eq_card])).1 hinj
  set e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩ with he
  set g : (ι → K) →ₗ[K] (ι → K) := (LinearMap.snd K (ι → K) (ι → K)) ∘ₗ W.subtype ∘ₗ e.symm.toLinearMap with hg
  set S : Matrix ι ι K := (LinearMap.toMatrix' g)ᵀ with hS
  have hgS : ∀ v, v ᵥ* S = g v := fun v => by rw [hS, vecMul_transpose, LinearMap.toMatrix'_mulVec]
  have hfst : ∀ v, ((e.symm v : W) : (ι → K) × (ι → K)).1 = v := fun v => by
    exact e.apply_symm_apply v
  have hle : rowSpace (1 : Matrix ι ι K) S ≤ W := by
    rintro u hu
    have h2 := mem_rowSpace_one.1 hu
    have : u = ((e.symm u.1 : W) : (ι → K) × (ι → K)) := by
      ext1
      · exact (hfst u.1).symm
      · rw [h2, hgS]
        rfl
    rw [this]
    exact (e.symm u.1).2
  have heq : rowSpace (1 : Matrix ι ι K) S = W :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_graph, hW.2])
  refine ⟨S, ?_, heq.symm⟩
  rw [← graph_lagrangian_iff, heq]
  exact hW

/-- **The big cell is the space of symmetric matrices**: `S ↦ row space of (1 | S)` is a bijection from the symmetric
matrices onto the Lagrangians transverse to the vertical. -/
def bigCellEquiv :
    {S : Matrix ι ι K // Sᵀ = S} ≃
      {W : Submodule K ((ι → K) × (ι → K)) // Lagrangian W ∧ W ⊓ vertical K ι = ⊥} :=
  Equiv.ofBijective
    (fun S => ⟨rowSpace (1 : Matrix ι ι K) S.1, (graph_lagrangian_iff S.1).2 S.2, rowSpace_inf_vertical S.1⟩)
    ⟨fun S S' h => Subtype.ext (rowSpace_one_injective (congrArg Subtype.val h)), fun W => by
      obtain ⟨S, hS, hW⟩ := eq_rowSpace_of_transverse W.2.1 W.2.2
      exact ⟨⟨S, hS⟩, Subtype.ext hW.symm⟩⟩

end Field

/-! ## Over `F₂`: the big cell has `2^{n(n+1)/2}` points for `n = 1, 2, 3` -/

theorem card_symm_one : Fintype.card {S : Matrix (Fin 1) (Fin 1) (ZMod 2) // Sᵀ = S} = 2 := by decide +kernel

theorem card_symm_two : Fintype.card {S : Matrix (Fin 2) (Fin 2) (ZMod 2) // Sᵀ = S} = 8 := by decide +kernel

theorem card_symm_three : Fintype.card {S : Matrix (Fin 3) (Fin 3) (ZMod 2) // Sᵀ = S} = 64 := by decide +kernel

/-- **The big cell of the Lagrangian Grassmannian of `F₂^{2n}`** has `2`, `8`, `64` points for `n = 1, 2, 3`
(`2^{n(n+1)/2}`), out of `3`, `15`, `135` Lagrangians in all (`∏ (2^i + 1)`, not counted here). -/
theorem card_bigCell :
    Nat.card {W : Submodule (ZMod 2) ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) // Lagrangian W ∧ W ⊓ vertical (ZMod 2) (Fin 1) = ⊥} = 2 ∧
    Nat.card {W : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) // Lagrangian W ∧ W ⊓ vertical (ZMod 2) (Fin 2) = ⊥} = 8 ∧
    Nat.card {W : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) // Lagrangian W ∧ W ⊓ vertical (ZMod 2) (Fin 3) = ⊥} = 64 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [← Nat.card_congr bigCellEquiv, Nat.card_eq_fintype_card]
  · exact card_symm_one
  · exact card_symm_two
  · exact card_symm_three

end RH.SymplecticCodes

end
