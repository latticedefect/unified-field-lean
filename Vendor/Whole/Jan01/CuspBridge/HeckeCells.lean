import Vendor.Whole.Jan01.OpenAIGalois.GRDefs
import Vendor.Whole.Dec29.GLnGalois.Statement

/-!
# Cusp bridge, part B3: OpenAI's Hecke cells are gln's cosets `K₀ t_r K₀ / K₀`

Tom, 2027-01-01: "do the bridge". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B3.

Over any nontrivially normed field `K` with an ultrametric norm and a uniformizer `ϖ` (OpenAI's `Sound.uniformizer` without its
degree clause: `‖ϖ‖ < 1` and every `‖y‖ < 1` has `‖y‖ ≤ ‖ϖ‖`), with `O = integers K`, `k = resField K`,
`K₀ = GL_n(O)` and `t_r = blockScalarDiagonal r ϖ = diag(ϖ,…,ϖ,1,…,1)` (gln's matrix):

* `mk_eq_mk_iff`: two matrices give the same coset `g K₀` iff they have the same column lattice `colLattice`.
* `colLattice_t`: the column lattice of `t_r` is the lattice of the coordinate subspace `S0` (the `x` with `x_a = 0` for `a < r`).
* `image_latticeOf`: `k ∈ GL_n(O)` sends the lattice of a residue subspace `S` to the lattice of `k̄ S`.
* `exists_gl_map_S0`, `exists_lift`: `GL_n(k)` is transitive on the subspaces of dimension `n − r`, and `GL_n(O) → GL_n(k)` is onto.
* `rep_colLattice`: every cell's `rep` has the cell's lattice as column lattice. **OpenAI's field `Sound.lattice` is a theorem**
  once a uniformizer exists (`sound_lattice_of_uniformizer`).
* `cells_bijOn` (main, (1)): `W ↦ W.rep K₀` is a bijection from `Satake.Cell n K r` onto the orbit `K₀ · t_r K₀` in `GL_n(K)/K₀`,
  for every subgroup `K₀` given by OpenAI's `Sound.integral` condition, `r ≤ n`.
* `sum_cells_eq_finsum`, `sum_cells_eq_hecke` (main, (2)): for every `f` on `GL_n(K)/K₀`, the cell sum is the `∑ᶠ` over the orbit;
  for a right-`K₀`-invariant `φ` on any group `H` that `GL_n(K)` maps to, `∑_W φ(g ι(W.rep)) = ∑ᶠ_{h ∈ K₀ t_r K₀/K₀} φ(g ι(h.out))`,
  which is gln's `hecke` word for word with `KO`, `finitePlaceEmbedding` replaced by `K₀`, `ι`.
* `openai_cell_sum`, `atlas_cell_sum`: OpenAI's operator `∑ W, σ.ρ W.rep` on `K₀`-fixed vectors is the sum over the cosets; for an
  `Atlas` with `Sound`, with `A.K v` and its own uniformizer.
* `cells_eq_gln_hecke` (main): for a ring isomorphism `e : K ≃+* v.adicCompletion F` carrying `integers K` onto
  `v.adicCompletionIntegers F` (what part B1 gives), the cell sum pushed through `e` and `finitePlaceEmbedding v` **is** gln's
  `hecke v (blockScalarDiagonal r (e ϖ)) φ g`, for every `φ` with gln's `Sat` invariance clause.
* `eigenvalue_normalisation` (main, (3)): OpenAI's `(√q)^(r(n−r)) e_r` and gln's `√(q v)^(i(n−i)) e_i` are the same complex number:
  both `q` are `Ideal.absNorm v.asIdeal` (OpenAI's `FinPlace.q : ℕ`, gln's `q v : ℝ`), the exponents are the same. Neither
  eigenvalue involves `ϖ`: the orbit `K₀ t_r K₀ / K₀` is the set of cells for every uniformizer (`cells_bijOn`), and OpenAI's
  `‖ϖ‖ ^ degree = q⁻¹`, gln's `Valued.v ϖ = exp(−1)` only pin the uniformizer, which enters no eigenvalue.

Not proved here: the isomorphism `e` and the integers clause (part B1), and `A.K v ↦ KO v n` under it (part B2); here both are
hypotheses of `cells_eq_gln_hecke`, in exactly the form B1–B2 produce. No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Satake OAI.NumberTheory.Langlands.Challenges
open scoped Matrix
open IsLocalRing Module

namespace RH.CuspBridge

/-! ## 1. Integers, residues, vectors -/

section general

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem mem_integers_iff_norm (x : K) : x ∈ integers K ↔ ‖x‖ ≤ 1 := by
  change NormedField.valuation x ≤ 1 ↔ _
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := (mem_integers_iff_norm _).1 x.2

theorem residue_eq_zero_iff_norm (x : integers K) :
    residue (integers K) x = 0 ↔ ‖(x : K)‖ < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    rcases (norm_coe_le_one x).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      apply h
      have hx0 : (x : K) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
      have hmem : (x : K)⁻¹ ∈ integers K := by
        rw [mem_integers_iff_norm, norm_inv, h1, inv_one]
      refine IsUnit.of_mul_eq_one (⟨_, hmem⟩ : integers K) ?_
      apply Subtype.ext
      show (x : K) * (x : K)⁻¹ = 1
      exact mul_inv_cancel₀ hx0
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
    have h3 : ‖(x : K)‖ * ‖(y : K)‖ = 1 := by rw [← norm_mul, h2, norm_one]
    have h4 := mul_le_mul_of_nonneg_left (norm_coe_le_one y) (norm_nonneg (x : K))
    linarith

variable (K) in
/-- The integral vectors `O^n` inside `K^n`. -/
def intVec (n : ℕ) : Set (Fin n → K) := {x | ∀ i, ‖x i‖ ≤ 1}

variable {n : ℕ}

theorem colLattice_eq_image (g : MGL n K) :
    colLattice g = (fun x => g.val *ᵥ x) '' intVec K n := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, fun i => norm_coe_le_one (v i), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i => ⟨y i, (mem_integers_iff_norm _).2 (hy i)⟩, rfl⟩

theorem mulVec_mem_intVec {M : Matrix (Fin n) (Fin n) K} (hM : ∀ i j, ‖M i j‖ ≤ 1)
    {x : Fin n → K} (hx : x ∈ intVec K n) : M *ᵥ x ∈ intVec K n := by
  intro i
  rw [← mem_integers_iff_norm]
  simp only [Matrix.mulVec, dotProduct]
  exact sum_mem fun j _ => mul_mem ((mem_integers_iff_norm _).2 (hM i j)) ((mem_integers_iff_norm _).2 (hx j))

theorem single_mem_intVec (j : Fin n) : (Pi.single j (1 : K) : Fin n → K) ∈ intVec K n := by
  intro i
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem entries_of_mapsTo {M : Matrix (Fin n) (Fin n) K}
    (h : ∀ x ∈ intVec K n, M *ᵥ x ∈ intVec K n) (i j : Fin n) : ‖M i j‖ ≤ 1 := by
  have := h _ (single_mem_intVec j) i
  simpa [Matrix.mulVec_single_one] using this

/-- OpenAI's `Sound.integral` condition: integral entries and integral inverse. -/
def Integral (g : MGL n K) : Prop := (∀ i j, ‖g i j‖ ≤ 1) ∧ ∀ i j, ‖(g⁻¹) i j‖ ≤ 1

theorem colLattice_one : colLattice (1 : MGL n K) = intVec K n := by
  rw [colLattice_eq_image]; simp

theorem colLattice_mul (g h : MGL n K) :
    colLattice (g * h) = (fun x => g.val *ᵥ x) '' colLattice h := by
  rw [colLattice_eq_image, colLattice_eq_image, Set.image_image]
  congr 1
  funext x
  simp only [Units.val_mul, Matrix.mulVec_mulVec]

theorem colLattice_eq_intVec_iff (m : MGL n K) : colLattice m = intVec K n ↔ Integral m := by
  constructor
  · intro h
    have sub : ∀ x ∈ intVec K n, m.val *ᵥ x ∈ intVec K n := fun x hx => by
      rw [← h, colLattice_eq_image]; exact ⟨x, hx, rfl⟩
    refine ⟨entries_of_mapsTo sub, entries_of_mapsTo fun x hx => ?_⟩
    rw [← h, colLattice_eq_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · rintro ⟨h1, h2⟩
    rw [colLattice_eq_image]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact mulVec_mem_intVec h1 hx
    · intro x hx
      refine ⟨(m⁻¹).val *ᵥ x, mulVec_mem_intVec h2 hx, ?_⟩
      simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem colLattice_eq_colLattice_iff (g h : MGL n K) :
    colLattice g = colLattice h ↔ Integral (g⁻¹ * h) := by
  rw [← colLattice_eq_intVec_iff]
  constructor
  · intro e
    rw [colLattice_mul, ← e, ← colLattice_mul, inv_mul_cancel, colLattice_one]
  · intro e
    have : h = g * (g⁻¹ * h) := (mul_inv_cancel_left g h).symm
    rw [this, colLattice_mul, e, ← colLattice_one, ← colLattice_mul, mul_one]

/-- **Cosets are column lattices.** For `K₀` given by OpenAI's `Sound.integral` condition, `g K₀ = h K₀` iff `g`, `h` have the
same column lattice. -/
theorem mk_eq_mk_iff (K₀ : Subgroup (MGL n K)) (hK : ∀ g, g ∈ K₀ ↔ Integral g) (g h : MGL n K) :
    (g : MGL n K ⧸ K₀) = h ↔ colLattice g = colLattice h := by
  rw [QuotientGroup.eq, hK, colLattice_eq_colLattice_iff]

end general

/-! ## 2. `GL_n` over a valuation subring -/

theorem mem_range_map_iff {L : Type} [Field L] (A : ValuationSubring L) {m : ℕ} (g : GL (Fin m) L) :
    g ∈ (Matrix.GeneralLinearGroup.map A.subtype).range ↔
      (∀ i j, g.val i j ∈ A) ∧ ∀ i j, (g⁻¹).val i j ∈ A := by
  constructor
  · rintro ⟨gO, rfl⟩
    refine ⟨fun i j => (gO i j).2, fun i j => ?_⟩
    rw [← map_inv (Matrix.GeneralLinearGroup.map A.subtype) gO]
    exact (gO⁻¹ i j).2
  · rintro ⟨h1, h2⟩
    let M : Matrix (Fin m) (Fin m) A := Matrix.of fun i j => ⟨g.val i j, h1 i j⟩
    let M' : Matrix (Fin m) (Fin m) A := Matrix.of fun i j => ⟨(g⁻¹).val i j, h2 i j⟩
    have hM : A.subtype.mapMatrix M = g.val := by ext i j; rfl
    have hM' : A.subtype.mapMatrix M' = (g⁻¹).val := by ext i j; rfl
    have inj : Function.Injective
        (A.subtype.mapMatrix : Matrix (Fin m) (Fin m) A →+* Matrix (Fin m) (Fin m) L) :=
      fun N N' hN => Matrix.map_injective (f := (A.subtype : A → L)) (fun a b hab => Subtype.ext hab) hN
    have e1 : M * M' = 1 := inj (by rw [map_mul, map_one, hM, hM']; exact Units.mul_inv g)
    have e2 : M' * M = 1 := inj (by rw [map_mul, map_one, hM, hM']; exact Units.inv_mul g)
    exact ⟨⟨M, M', e1, e2⟩, Matrix.GeneralLinearGroup.ext fun i j => rfl⟩

section general2

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

variable (n K) in
/-- `GL_n(O)` inside `GL_n(K)`, in gln's form (`KO v n`). -/
def K0 : Subgroup (MGL n K) := (Matrix.GeneralLinearGroup.map (integers K).subtype).range

theorem mem_K0_iff (g : MGL n K) : g ∈ K0 K n ↔ Integral g := by
  rw [K0, mem_range_map_iff]
  simp only [mem_integers_iff_norm]
  exact Iff.rfl

/-! ## 3. Residue subspaces and their lattices -/

/-- The lattice of a residue subspace: `Cell.lattice` without the cell. -/
def latticeOf (S : Submodule (resField K) (Fin n → resField K)) : Set (Fin n → K) :=
  (fun v : Fin n → integers K => fun i => (v i : K)) ''
    {v | (fun i => residue (integers K) (v i)) ∈ S}

theorem cell_lattice_eq {r : ℕ} (W : Cell n K r) : W.lattice = latticeOf W.sub := rfl

theorem latticeOf_injective : Function.Injective (latticeOf (K := K) (n := n)) := by
  suffices h : ∀ S S' : Submodule (resField K) (Fin n → resField K), latticeOf S = latticeOf S' → S ≤ S' from
    fun S S' e => le_antisymm (h S S' e) (h S' S e.symm)
  intro S S' e x hx
  obtain ⟨v, hv⟩ : ∃ v : Fin n → integers K, (fun i => residue (integers K) (v i)) = x :=
    ⟨fun i => Function.surjInv (residue_surjective : Function.Surjective (residue (integers K))) (x i),
      funext fun i => Function.surjInv_eq _ _⟩
  have hmem : (fun i => ((v i : integers K) : K)) ∈ latticeOf S' := by
    rw [← e]; exact ⟨v, by rw [Set.mem_ofPred_eq, hv]; exact hx, rfl⟩
  obtain ⟨w, hw, hwv⟩ := hmem
  have hwv' : w = v := funext fun i => Subtype.ext (congrFun hwv i)
  rw [hwv', Set.mem_ofPred_eq, hv] at hw
  exact hw

theorem cell_eq_of_sub_eq {r : ℕ} {W W' : Cell n K r} (h : W.sub = W'.sub) : W = W' := by
  cases W; cases W'; dsimp only at h; subst h; rfl

/-- A matrix in `GL_n(F)` acting on `F^n`. -/
def matEquiv {F : Type} [Field F] (g : GL (Fin n) F) : (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun x := g.val *ᵥ x
  map_add' x y := Matrix.mulVec_add _ _ _
  map_smul' c x := Matrix.mulVec_smul _ _ _
  invFun x := (g⁻¹).val *ᵥ x
  left_inv x := by simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv x := by simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem matEquiv_apply {F : Type} [Field F] (g : GL (Fin n) F) (x : Fin n → F) :
    (matEquiv g : (Fin n → F) →ₗ[F] (Fin n → F)) x = g.val *ᵥ x := rfl

theorem coe_mulVec (kO : GL (Fin n) (integers K)) (v : Fin n → integers K) :
    (Matrix.GeneralLinearGroup.map (integers K).subtype kO).val *ᵥ (fun i => (v i : K)) =
      fun i => ((kO.val *ᵥ v) i : K) := by
  funext i
  exact (RingHom.map_mulVec (integers K).subtype kO.val v i).symm

theorem residue_mulVec (kO : GL (Fin n) (integers K)) (v : Fin n → integers K) :
    (fun i => residue (integers K) ((kO.val *ᵥ v) i)) =
      (Matrix.GeneralLinearGroup.map (residue (integers K)) kO).val *ᵥ
        (fun i => residue (integers K) (v i)) := by
  funext i
  exact RingHom.map_mulVec _ _ _ i

/-- `k ∈ GL_n(O)` sends the lattice of `S` to the lattice of `k̄ S`. -/
theorem image_latticeOf (kO : GL (Fin n) (integers K)) (S : Submodule (resField K) (Fin n → resField K)) :
    (fun x => (Matrix.GeneralLinearGroup.map (integers K).subtype kO).val *ᵥ x) '' latticeOf S =
      latticeOf (S.map (matEquiv (Matrix.GeneralLinearGroup.map (residue (integers K)) kO) :
        (Fin n → resField K) →ₗ[resField K] (Fin n → resField K))) := by
  ext y
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨kO.val *ᵥ v, ?_, (coe_mulVec kO v).symm⟩
    rw [Set.mem_ofPred_eq, residue_mulVec]
    exact ⟨_, hv, rfl⟩
  · rintro ⟨w, ⟨s, hs, hsw⟩, rfl⟩
    refine ⟨_, ⟨(kO⁻¹).val *ᵥ w, ?_, rfl⟩, ?_⟩
    · show (fun i => residue (integers K) (((kO⁻¹).val *ᵥ w) i)) ∈ S
      rw [residue_mulVec, ← hsw, matEquiv_apply, Matrix.mulVec_mulVec,
        map_inv (Matrix.GeneralLinearGroup.map (residue (integers K))) kO, Units.inv_mul, Matrix.one_mulVec]
      exact hs
    · show (Matrix.GeneralLinearGroup.map (integers K).subtype kO).val *ᵥ
          (fun i => ((((kO⁻¹).val *ᵥ w) i : integers K) : K)) = _
      rw [coe_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-! ## 4. The coordinate subspace, transitivity, lifting -/

variable (F : Type) [Field F] (n) in
/-- The subspace `x_a = 0` for `a < r`: the residue subspace of `t_r`'s column lattice. -/
def S0 (r : ℕ) (hr : r ≤ n) : Submodule F (Fin n → F) :=
  LinearMap.ker (LinearMap.funLeft F F (Fin.castLE hr))

theorem mem_S0 {F : Type} [Field F] {r : ℕ} (hr : r ≤ n) (x : Fin n → F) :
    x ∈ S0 n F r hr ↔ ∀ a : Fin n, (a : ℕ) < r → x a = 0 := by
  rw [S0, LinearMap.mem_ker]
  constructor
  · intro h a ha
    have h1 := congrFun h ⟨a, ha⟩
    have h2 : Fin.castLE hr ⟨a, ha⟩ = a := Fin.ext rfl
    simp only [LinearMap.funLeft_apply, Function.comp_apply, Pi.zero_apply, h2] at h1
    exact h1
  · intro h
    funext i
    simp only [LinearMap.funLeft_apply, Function.comp_apply, Pi.zero_apply]
    exact h _ i.2

theorem finrank_S0 {F : Type} [Field F] {r : ℕ} (hr : r ≤ n) : finrank F (S0 n F r hr) + r = n := by
  have hs : Function.Surjective (LinearMap.funLeft F F (Fin.castLE hr)) :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (fun a b h => by have h' := congrArg Fin.val h; exact Fin.ext h')
  have := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft F F (Fin.castLE hr))
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
  rw [S0]; omega

/-- `GL_n(F)` is transitive on the subspaces of dimension `n − r`. -/
theorem exists_gl_map_S0 {F : Type} [Field F] {r : ℕ} (hr : r ≤ n) (S : Submodule F (Fin n → F))
    (hS : finrank F S + r = n) :
    ∃ g : GL (Fin n) F, (S0 n F r hr).map (matEquiv g : (Fin n → F) →ₗ[F] (Fin n → F)) = S := by
  obtain ⟨C0, h0⟩ := Submodule.exists_isCompl (S0 n F r hr)
  obtain ⟨C, h⟩ := Submodule.exists_isCompl S
  have f0 := finrank_S0 (F := F) hr
  have a0 := Submodule.finrank_add_eq_of_isCompl h0
  have a1 := Submodule.finrank_add_eq_of_isCompl h
  rw [Module.finrank_fin_fun] at a0 a1
  let e1 : S0 n F r hr ≃ₗ[F] S := LinearEquiv.ofFinrankEq _ _ (by omega)
  let e2 : C0 ≃ₗ[F] C := LinearEquiv.ofFinrankEq _ _ (by omega)
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    (Submodule.prodEquivOfIsCompl _ _ h0).symm.trans
      ((e1.prodCongr e2).trans (Submodule.prodEquivOfIsCompl _ _ h))
  have he : (S0 n F r hr).map (e : (Fin n → F) →ₗ[F] (Fin n → F)) = S := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, hx, rfl⟩
      have hsymm : (Submodule.prodEquivOfIsCompl _ _ h0).symm x = ((⟨x, hx⟩ : S0 n F r hr), (0 : C0)) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left _ _ h0 (⟨x, hx⟩ : S0 n F r hr)
      have hex : e x = ((e1 ⟨x, hx⟩ : S) : Fin n → F) := by
        simp only [e, LinearEquiv.trans_apply, hsymm, LinearEquiv.prodCongr_apply, map_zero,
          Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
      rw [LinearEquiv.coe_coe, hex]
      exact (e1 ⟨x, hx⟩).2
    · rw [LinearEquiv.finrank_map_eq]; omega
  let M := LinearMap.toMatrix' (e : (Fin n → F) →ₗ[F] (Fin n → F))
  let M' := LinearMap.toMatrix' (e.symm : (Fin n → F) →ₗ[F] (Fin n → F))
  have c1 : (e : (Fin n → F) →ₗ[F] (Fin n → F)).comp (e.symm : (Fin n → F) →ₗ[F] (Fin n → F)) =
      LinearMap.id := LinearMap.ext fun x => by simp
  have c2 : (e.symm : (Fin n → F) →ₗ[F] (Fin n → F)).comp (e : (Fin n → F) →ₗ[F] (Fin n → F)) =
      LinearMap.id := LinearMap.ext fun x => by simp
  have h1 : M * M' = 1 := by
    simp only [M, M']; rw [← LinearMap.toMatrix'_comp, c1, LinearMap.toMatrix'_id]
  have h2 : M' * M = 1 := by
    simp only [M, M']; rw [← LinearMap.toMatrix'_comp, c2, LinearMap.toMatrix'_id]
  refine ⟨⟨M, M', h1, h2⟩, ?_⟩
  have hg : (matEquiv (⟨M, M', h1, h2⟩ : GL (Fin n) F) : (Fin n → F) →ₗ[F] (Fin n → F)) =
      (e : (Fin n → F) →ₗ[F] (Fin n → F)) :=
    LinearMap.ext fun x => LinearMap.toMatrix'_mulVec _ x
  rw [hg, he]

/-- `GL_n(O) → GL_n(k)` is onto. -/
theorem exists_lift (g : GL (Fin n) (resField K)) :
    ∃ gO : GL (Fin n) (integers K), Matrix.GeneralLinearGroup.map (residue (integers K)) gO = g := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) (integers K),
      (residue (integers K)).mapMatrix M = g.val :=
    ⟨Matrix.of fun i j =>
        Function.surjInv (residue_surjective : Function.Surjective (residue (integers K))) (g.val i j),
      by ext i j; exact Function.surjInv_eq _ _⟩
  have hdet : IsUnit M.det := by
    apply IsUnit.of_map (residue (integers K))
    rw [RingHom.map_det, hM]
    exact (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M).2 hdet
  refine ⟨u, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  show residue (integers K) (u.val i j) = g.val i j
  rw [hu, ← hM]; rfl

/-! ## 5. The uniformizer and `t_r` -/

/-- A uniformizer: OpenAI's `Sound.uniformizer` without its degree clause. -/
structure IsUnif (ϖ : Kˣ) : Prop where
  lt_one : ‖(ϖ : K)‖ < 1
  max : ∀ y : K, ‖y‖ < 1 → ‖y‖ ≤ ‖(ϖ : K)‖

open RH.GLnGalois.RamanujanSelberg in
/-- The column lattice of gln's `t_r = blockScalarDiagonal r ϖ` is the lattice of `S0`. -/
theorem colLattice_t {r : ℕ} (hr : r ≤ n) (ϖ : Kˣ) (hϖ : IsUnif ϖ) :
    colLattice (blockScalarDiagonal (n := n) r ϖ) = latticeOf (S0 n (resField K) r hr) := by
  have hd : (blockScalarDiagonal (n := n) r ϖ).val =
      Matrix.diagonal fun a : Fin n => if (a : ℕ) < r then (ϖ : K) else 1 := rfl
  rw [colLattice_eq_image, hd]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hmem : ∀ a : Fin n, (if (a : ℕ) < r then (ϖ : K) else 1) * y a ∈ integers K := fun a => by
      rw [mem_integers_iff_norm, norm_mul]
      split_ifs
      · have := mul_le_mul_of_nonneg_left (hy a) (norm_nonneg (ϖ : K))
        linarith [hϖ.lt_one]
      · rw [norm_one, one_mul]; exact hy a
    refine ⟨fun a => ⟨_, hmem a⟩, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, mem_S0]
      intro a ha
      rw [residue_eq_zero_iff_norm]
      show ‖(if (a : ℕ) < r then (ϖ : K) else 1) * y a‖ < 1
      rw [if_pos ha, norm_mul]
      have := mul_le_mul_of_nonneg_left (hy a) (norm_nonneg (ϖ : K))
      linarith [hϖ.lt_one]
    · funext a
      exact (Matrix.mulVec_diagonal (fun a : Fin n => if (a : ℕ) < r then (ϖ : K) else 1) y a).symm
  · rintro ⟨w, hw, rfl⟩
    rw [Set.mem_ofPred_eq, mem_S0] at hw
    refine ⟨fun a => if (a : ℕ) < r then (w a : K) / ϖ else w a, fun a => ?_, ?_⟩
    · show ‖if (a : ℕ) < r then (w a : K) / ϖ else w a‖ ≤ 1
      split_ifs with ha
      · have h1 : residue (integers K) (w a) = 0 := hw a ha
        rw [residue_eq_zero_iff_norm] at h1
        rw [norm_div]
        exact div_le_one_of_le₀ (hϖ.max _ h1) (norm_nonneg _)
      · exact norm_coe_le_one (w a)
    · funext a
      beta_reduce
      rw [Matrix.mulVec_diagonal]
      split_ifs with ha
      · field_simp
      · exact one_mul _

/-! ## 6. The cells are the cosets -/

/-- **Every cell's representative has the cell's lattice as column lattice**, once a uniformizer exists. -/
theorem rep_colLattice (hu : ∃ ϖ : Kˣ, IsUnif ϖ) {r : ℕ} (W : Cell n K r) :
    colLattice W.rep = W.lattice := by
  obtain ⟨ϖ, hϖ⟩ := hu
  have hr : r ≤ n := by have := W.rk; omega
  obtain ⟨g, hg⟩ := exists_gl_map_S0 hr W.sub W.rk
  obtain ⟨kO, hkO⟩ := exists_lift g
  have key : colLattice (Matrix.GeneralLinearGroup.map (integers K).subtype kO *
      RH.GLnGalois.RamanujanSelberg.blockScalarDiagonal r ϖ) = W.lattice := by
    rw [colLattice_mul, colLattice_t hr ϖ hϖ, image_latticeOf, hkO, hg]; rfl
  have h : ∃ g, colLattice g = W.lattice := ⟨_, key⟩
  unfold Cell.rep
  rw [dif_pos h]
  exact h.choose_spec

variable (K₀ : Subgroup (MGL n K)) (hK : ∀ g, g ∈ K₀ ↔ Integral g)

open RH.GLnGalois.RamanujanSelberg in
include hK in
/-- **(1) The cells are the cosets.** `W ↦ W.rep K₀` is a bijection from OpenAI's `Satake.Cell n K r` onto the orbit
`K₀ · t_r K₀ = K₀ t_r K₀ / K₀`, `t_r = blockScalarDiagonal r ϖ`. -/
theorem cells_bijOn {r : ℕ} (hr : r ≤ n) (ϖ : Kˣ) (hϖ : IsUnif ϖ) :
    Set.BijOn (fun W : Cell n K r => (W.rep : MGL n K ⧸ K₀)) Set.univ
      (MulAction.orbit K₀ ((blockScalarDiagonal r ϖ : MGL n K) : MGL n K ⧸ K₀)) := by
  have hmk := mk_eq_mk_iff K₀ hK
  have hrep : ∀ W : Cell n K r, colLattice W.rep = W.lattice := rep_colLattice ⟨ϖ, hϖ⟩
  have ht := colLattice_t hr ϖ hϖ
  refine ⟨fun W _ => ?_, fun W _ W' _ e => ?_, fun y hy => ?_⟩
  · obtain ⟨g, hg⟩ := exists_gl_map_S0 hr W.sub W.rk
    obtain ⟨kO, hkO⟩ := exists_lift g
    have hk : Matrix.GeneralLinearGroup.map (integers K).subtype kO ∈ K₀ :=
      (hK _).2 ((mem_K0_iff _).1 ⟨kO, rfl⟩)
    refine ⟨⟨_, hk⟩, ?_⟩
    show ((Matrix.GeneralLinearGroup.map (integers K).subtype kO * blockScalarDiagonal r ϖ : MGL n K) :
      MGL n K ⧸ K₀) = W.rep
    rw [hmk, hrep, colLattice_mul, ht, image_latticeOf, hkO, hg]; rfl
  · have e' := (hmk _ _).1 e
    rw [hrep, hrep] at e'
    exact cell_eq_of_sub_eq (latticeOf_injective e')
  · obtain ⟨⟨k, hk⟩, rfl⟩ := hy
    obtain ⟨kO, rfl⟩ : k ∈ K0 K n := (mem_K0_iff k).2 ((hK k).1 hk)
    have hS : finrank (resField K) ((S0 n (resField K) r hr).map
        (matEquiv (Matrix.GeneralLinearGroup.map (residue (integers K)) kO) :
          (Fin n → resField K) →ₗ[resField K] (Fin n → resField K))) + r = n := by
      rw [LinearEquiv.finrank_map_eq]; exact finrank_S0 hr
    refine ⟨⟨_, hS⟩, trivial, ?_⟩
    show ((Cell.rep ⟨_, hS⟩ : MGL n K) : MGL n K ⧸ K₀) =
      ((Matrix.GeneralLinearGroup.map (integers K).subtype kO * blockScalarDiagonal r ϖ : MGL n K) :
        MGL n K ⧸ K₀)
    rw [hmk, hrep, colLattice_mul, ht, image_latticeOf]; rfl

open RH.GLnGalois.RamanujanSelberg in
include hK in
/-- **(2) The cell sum is the coset sum**, for every function on `GL_n(K)/K₀`. -/
theorem sum_cells_eq_finsum {r : ℕ} (hr : r ≤ n) (ϖ : Kˣ) (hϖ : IsUnif ϖ) [Fintype (Cell n K r)]
    {M : Type*} [AddCommMonoid M] (f : MGL n K ⧸ K₀ → M) :
    ∑ W : Cell n K r, f W.rep =
      ∑ᶠ y ∈ MulAction.orbit K₀ ((blockScalarDiagonal r ϖ : MGL n K) : MGL n K ⧸ K₀), f y := by
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
  exact finsum_mem_eq_of_bijOn _ (cells_bijOn K₀ hK hr ϖ hϖ) (fun _ _ => rfl)

open RH.GLnGalois.RamanujanSelberg in
include hK in
/-- **(2) OpenAI's cell sum is gln's `hecke`.** For a right-`K₀`-invariant `φ` on a group `H` that `GL_n(K)` maps to,
`∑_W φ(g ι(W.rep)) = ∑ᶠ_{h ∈ K₀ t_r K₀ / K₀} φ(g ι(h.out))`: the right side is gln's `hecke` with `KO`, `finitePlaceEmbedding`
written `K₀`, `ι`. -/
theorem sum_cells_eq_hecke {r : ℕ} (hr : r ≤ n) (ϖ : Kˣ) (hϖ : IsUnif ϖ) [Fintype (Cell n K r)]
    {H : Type*} [Group H] (ι : MGL n K →* H) {M : Type*} [AddCommMonoid M] (φ : H → M)
    (hφ : ∀ k ∈ K₀, ∀ g, φ (g * ι k) = φ g) (g : H) :
    ∑ W : Cell n K r, φ (g * ι W.rep) =
      ∑ᶠ h ∈ MulAction.orbit K₀ ((blockScalarDiagonal r ϖ : MGL n K) : MGL n K ⧸ K₀),
        φ (g * ι h.out) := by
  rw [← sum_cells_eq_finsum K₀ hK hr ϖ hϖ (fun h => φ (g * ι h.out))]
  refine Finset.sum_congr rfl fun W _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K₀ W.rep
  show φ (g * ι W.rep) = φ (g * ι (QuotientGroup.mk W.rep : MGL n K ⧸ K₀).out)
  rw [hk, map_mul, ← mul_assoc, hφ _ k.2]

open RH.GLnGalois.RamanujanSelberg in
include hK in
/-- OpenAI's operator `∑ W, σ.ρ W.rep` on `K₀`-fixed vectors is the sum over the cosets `K₀ t_r K₀ / K₀`. -/
theorem openai_cell_sum {r : ℕ} (hr : r ≤ n) (ϖ : Kˣ) (hϖ : IsUnif ϖ) [Fintype (Cell n K r)]
    (σ : HilbRep (MGL n K)) (x : σ) (hx : ∀ k ∈ K₀, σ.ρ k x = x) :
    ∑ W : Cell n K r, σ.ρ W.rep x =
      ∑ᶠ h ∈ MulAction.orbit K₀ ((blockScalarDiagonal r ϖ : MGL n K) : MGL n K ⧸ K₀), σ.ρ h.out x := by
  have := sum_cells_eq_hecke K₀ hK hr ϖ hϖ (MonoidHom.id _) (fun g => σ.ρ g x)
    (fun k hk g => by simp only [MonoidHom.id_apply, map_mul, ContinuousLinearMap.mul_apply, hx k hk]) 1
  simpa only [one_mul, MonoidHom.id_apply] using this

end general2

/-- **OpenAI's field `Sound.lattice` is a theorem**: over any ultrametric field with a uniformizer, every cell's `rep` has the
cell's lattice as column lattice. -/
theorem sound_lattice_of_uniformizer {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n r : ℕ}
    (hu : ∃ ϖ : K, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ ∀ y : K, ‖y‖ < 1 → ‖y‖ ≤ ‖ϖ‖) (W : Cell n K r) :
    colLattice W.rep = W.lattice := by
  obtain ⟨ϖ, h0, h1, h2⟩ := hu
  exact rep_colLattice ⟨Units.mk0 ϖ (norm_pos_iff.1 h0), ⟨h1, h2⟩⟩ W

/-! ## 7. On OpenAI's `Atlas` -/

open RH.GLnGalois.RamanujanSelberg in
/-- For an `Atlas` with `Sound`, at a finite place: OpenAI's Hecke operator on `A.K v`-fixed vectors is the sum over the
cosets `A.K v · t_r (A.K v)`, `t_r` built from a uniformizer of `Sound.uniformizer`. -/
theorem atlas_cell_sum {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n)
    (hA : A.Sound) (v : FinPlace F) {r : ℕ} (hr : r ≤ n) (σ : Local C n v.toPlace) (x : σ)
    (hx : A.Fixed v σ x) :
    ∃ ϖ : (C.K v.toPlace)ˣ, IsUnif ϖ ∧
      ∑ W : Satake.Cell n (C.K v.toPlace) r, σ.ρ W.rep x =
        ∑ᶠ h ∈ MulAction.orbit (A.K v)
          ((blockScalarDiagonal r ϖ : MGL n (C.K v.toPlace)) : MGL n (C.K v.toPlace) ⧸ A.K v),
          σ.ρ h.out x := by
  obtain ⟨ϖ, h0, h1, _, h2⟩ := hA.uniformizer v
  refine ⟨Units.mk0 ϖ (norm_pos_iff.1 h0), ⟨h1, h2⟩, ?_⟩
  exact openai_cell_sum (A.K v) (fun g => hA.integral v g) hr _ ⟨h1, h2⟩ σ x hx

/-! ## 8. gln's `hecke`, through an isomorphism of fields -/

section gln

open RH.GLnGalois.RamanujanSelberg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
variable {F : Type} [Field F] [NumberField F]

theorem mem_KO_iff (v : Pl F) (g : GL (Fin n) (v.adicCompletion F)) :
    g ∈ KO v n ↔ (∀ i j, g.val i j ∈ v.adicCompletionIntegers F) ∧
      ∀ i j, (g⁻¹).val i j ∈ v.adicCompletionIntegers F :=
  mem_range_map_iff _ g

/-- Under a field isomorphism carrying the integers onto gln's integers, `GL_n(O)` goes to `KO v n`. -/
theorem map_mem_KO_iff (v : Pl F) (e : K ≃+* v.adicCompletion F)
    (he : ∀ x : K, x ∈ integers K ↔ e x ∈ v.adicCompletionIntegers F) (a : MGL n K) :
    Matrix.GeneralLinearGroup.map (e : K →+* v.adicCompletion F) a ∈ KO v n ↔ a ∈ K0 K n := by
  rw [mem_KO_iff, K0, mem_range_map_iff, ← map_inv]
  simp only [Matrix.GeneralLinearGroup.map_apply, he]
  exact Iff.rfl

/-- `t_r` goes to `t_r`. -/
theorem map_blockScalarDiagonal (v : Pl F) (e : K ≃+* v.adicCompletion F) (r : ℕ) (ϖ : Kˣ) :
    Matrix.GeneralLinearGroup.map (e : K →+* v.adicCompletion F) (blockScalarDiagonal (n := n) r ϖ) =
      blockScalarDiagonal r (Units.map (e : K →* v.adicCompletion F) ϖ) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [Matrix.GeneralLinearGroup.map_apply]
  show e (Matrix.diagonal (fun a : Fin n => if (a : ℕ) < r then (ϖ : K) else 1) i j) =
    Matrix.diagonal (fun a : Fin n => if (a : ℕ) < r then
      ((Units.map (e : K →* v.adicCompletion F) ϖ : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1) i j
  simp only [Matrix.diagonal_apply]
  split_ifs <;> simp

/-- **The cell sum is gln's `hecke`.** For a ring isomorphism `e : K ≃+* K_v` carrying `integers K` onto
`v.adicCompletionIntegers F` (part B1), and every `φ` with gln's right-`KO` invariance (the second clause of `Sat`), OpenAI's
cell sum pushed through `e` and `finitePlaceEmbedding v` is gln's `hecke v (blockScalarDiagonal r (e ϖ)) φ g`. -/
theorem cells_eq_gln_hecke (v : Pl F) (e : K ≃+* v.adicCompletion F)
    (he : ∀ x : K, x ∈ integers K ↔ e x ∈ v.adicCompletionIntegers F)
    {r : ℕ} (hr : r ≤ n) (ϖ : Kˣ) (hϖ : IsUnif ϖ) [Fintype (Cell n K r)]
    (φ : G F n → ℂ) (hφ : ∀ k ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) (g : G F n) :
    ∑ W : Cell n K r,
        φ (g * finitePlaceEmbedding v (Matrix.GeneralLinearGroup.map (e : K →+* v.adicCompletion F) W.rep)) =
      hecke v (blockScalarDiagonal r (Units.map (e : K →* v.adicCompletion F) ϖ)) φ g := by
  set E := Matrix.GeneralLinearGroup.map (n := Fin n) (e : K →+* v.adicCompletion F) with hE
  set E' := Matrix.GeneralLinearGroup.map (n := Fin n) (e.symm : v.adicCompletion F →+* K) with hE'
  have hEE' : ∀ b, E (E' b) = b := fun b => Matrix.GeneralLinearGroup.ext fun i j => by
    simp [hE, hE', Matrix.GeneralLinearGroup.map_apply]
  have hKO := map_mem_KO_iff v e he (n := n)
  have hK : ∀ g, g ∈ K0 K n ↔ Integral g := mem_K0_iff
  have hmkK : ∀ a b : MGL n K, (a : MGL n K ⧸ K0 K n) = b ↔ (E a : GL (Fin n) (v.adicCompletion F) ⧸ KO v n) = E b := by
    intro a b
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, hKO]
  have bij := cells_bijOn (K0 K n) hK hr ϖ hϖ
  set t := (blockScalarDiagonal r ϖ : MGL n K) with ht
  have hEt : E t = blockScalarDiagonal r (Units.map (e : K →* v.adicCompletion F) ϖ) :=
    map_blockScalarDiagonal v e r ϖ
  have bij' : Set.BijOn (fun W : Cell n K r => (E W.rep : GL (Fin n) (v.adicCompletion F) ⧸ KO v n)) Set.univ
      (MulAction.orbit (KO v n) ((E t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ KO v n)) := by
    refine ⟨fun W _ => ?_, fun W _ W' _ h => ?_, fun y hy => ?_⟩
    · obtain ⟨⟨k, hk⟩, hkW⟩ := bij.mapsTo (Set.mem_univ W)
      refine ⟨⟨E k, (hKO k).2 hk⟩, ?_⟩
      show ((E k * E t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ KO v n) = E W.rep
      rw [← map_mul, ← hmkK]
      exact hkW
    · exact bij.injOn (Set.mem_univ W) (Set.mem_univ W') ((hmkK _ _).2 h)
    · obtain ⟨⟨k', hk'⟩, rfl⟩ := hy
      have hk : E' k' ∈ K0 K n := (hKO _).1 (by rw [hEE']; exact hk')
      obtain ⟨W, -, hW⟩ := bij.surjOn (⟨⟨E' k', hk⟩, rfl⟩ : ((E' k' * t : MGL n K) : MGL n K ⧸ K0 K n) ∈
        MulAction.orbit (K0 K n) (t : MGL n K ⧸ K0 K n))
      refine ⟨W, trivial, ?_⟩
      show (E W.rep : GL (Fin n) (v.adicCompletion F) ⧸ KO v n) = ((k' * E t : GL (Fin n) _) : _ ⧸ KO v n)
      have : k' * E t = E (E' k' * t) := by rw [map_mul, hEE']
      rw [this, ← hmkK]
      exact hW
  rw [← hEt]
  show _ = ∑ᶠ h ∈ MulAction.orbit (KO v n) ((E t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ KO v n),
    φ (g * finitePlaceEmbedding v h.out)
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
  refine finsum_mem_eq_of_bijOn _ bij' (fun W _ => ?_)
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (E W.rep)
  show φ (g * finitePlaceEmbedding v (E W.rep)) =
    φ (g * finitePlaceEmbedding v (QuotientGroup.mk (E W.rep) : GL (Fin n) _ ⧸ KO v n).out)
  rw [hk, map_mul, ← mul_assoc, hφ _ k.2]

end gln

/-! ## 9. The normalisations -/

open RH.GLnGalois.RamanujanSelberg in
/-- **(3) The two eigenvalues are the same number.** OpenAI's `(√q)^(r(n−r)) e_r` (in `Atlas.Hecke.eigen`) and gln's
`√(q v)^(i(n−i)) e_i` (in `Sat`): both `q` are `Ideal.absNorm v.asIdeal`. -/
theorem eigenvalue_normalisation {F : Type} [Field F] [NumberField F] (v : FinPlace F) (i n : ℕ)
    (a : Multiset ℂ) (z : ℂ) :
    ((Real.sqrt v.q : ℂ) ^ (i * (n - i)) * a.esymm i) * z =
      Real.sqrt (q v) ^ (i * (n - i)) * a.esymm i * z := by
  simp only [q, FinPlace.q]

end RH.CuspBridge

#print axioms RH.CuspBridge.mk_eq_mk_iff
#print axioms RH.CuspBridge.colLattice_t
#print axioms RH.CuspBridge.image_latticeOf
#print axioms RH.CuspBridge.exists_gl_map_S0
#print axioms RH.CuspBridge.exists_lift
#print axioms RH.CuspBridge.rep_colLattice
#print axioms RH.CuspBridge.sound_lattice_of_uniformizer
#print axioms RH.CuspBridge.cells_bijOn
#print axioms RH.CuspBridge.sum_cells_eq_finsum
#print axioms RH.CuspBridge.sum_cells_eq_hecke
#print axioms RH.CuspBridge.openai_cell_sum
#print axioms RH.CuspBridge.atlas_cell_sum
#print axioms RH.CuspBridge.cells_eq_gln_hecke
#print axioms RH.CuspBridge.eigenvalue_normalisation
