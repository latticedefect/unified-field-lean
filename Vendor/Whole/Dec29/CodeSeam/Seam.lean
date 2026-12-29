import Vendor.Whole.Dec29.CodeSeam.Halves
import Vendor.Whole.Dec27.ColourTime.ColourTime
import Vendor.Whole.Dec24.WittEight.D4Glue

/-!
# The code's glue is the seam's glue: the two moves of the defect bound are the two `D₄` of `E₈`, and triality turns both

**Used by name.**
* `Halves.lean`: `movesGen` (the two moves `e8Moves` of `e8_cells_lose`), `rep4`, `rep4Pair`, `codeClass`,
  `codeClass_eq_zero_iff`, `codeClass_surj`, `constrA_iso_half`, `d4B`, `d4K`, `d4W`, `d4_gram`, `d4_BK`, `d4_KB`,
  `mem_moves_iff_blk`.
* `RH.OpenAIERH.Tensor`: `cA`, `rootB`, `phi`, `phi_mem`, `gram_rootB`; `RH.CodeLadder`: `hamGen`, `hamR`, `ham_orth`,
  `ham_R`, `rowCode_eq_ker` (the `E₈` code is its own dual), `constrA_hamGen`, `lift_mem`, `redN_lift`, `blockGen` and its
  identities.
* `RH.GrassmannCluster` (`Vendor/Whole/Dec26/GrassmannCluster/Seam.lean`): `InD4D4`, `glueClass`, `glueTurn`,
  `glueClass_tri`, `rootsDbl`, `rootsDbl_nodup`, `rootsDbl_mem`, `rootsDbl_toFinset`, `glue_root_counts`, the seed form
  `A38`, `P38`, `A38_E8`, `leftV`, `rightV`, `UD`, `UDinv`, `halves_D4`; `RH.LisiTriality.tri`, `tri_inE8`, `tri_tri_tri`;
  `RH.ColourTime.dot_tri`; `RH.GluedGenus.InE8Dbl`; `RH.E8Anisotropy.mem_e8ShellDbl`; `RH.WittEight.J`, `J_apply`.

**New here.**
1. **`had`**: the integer map `x ↦ (x₀ ± x₁, x₂ ± x₃, x₄ ± x₅, x₆ ± x₇)`, which is the tree's `RH.WittEight.J` on integer
   vectors (`had_eq_J`), doubles the dot product (`had_dot`) and carries Construction A of the `E₈` code exactly onto the
   doubled `E₈` of `RH.GluedGenus.InE8Dbl` (`had_mem`, `halfHad_mem`, `had_halfHad`, **`inE8Dbl_iff_had`**).
2. **`had_moves_iff`**: it carries Construction A of the two moves, `D₄ ⊕ D₄`, exactly onto `InD4D4`; **`glueClass_had`**:
   the seam's glue class of `had x` is the code class of `x mod 2`. So the code's glue *is* the seam's glue.
3. **`moves_relIndex`**: `D₄ ⊕ D₄` has index 4 in `cA`, the quotient being `(ℤ/2)²` by the code class (`glueQuotA`).
4. **`code_root_counts`**: the 240 roots of `cA` (vectors of dot square 4) split `48 + 64 + 64 + 64` by code class,
   carried from `glue_root_counts` by `had`, not recounted.
5. **`triA`**: Lisi's triality carried to the code coordinates, an isometry of `cA` of order 3 (`triA_mem`, `triA_dot`,
   `triA_cube`) that turns the code glue `(a, b) ↦ (a + b, a)` (**`codeClass_triA`**) and keeps `D₄ ⊕ D₄`. The same turn is
   made by a permutation of the eight cells that keeps both moves (**`codeTri`**, `codeTri_ham`, `codeTri_class`,
   `codeTri_moves`): the code's own triality.
6. **The seed.** Each move's `D₄` carries the form of a `Gr(3, 6)` half of the seed: Construction A of `rep₄` in the basis
   `seedB = UDᵀ d4B` has Gram `2 A38[leftV, leftV]` (`seed_half_lattice`, from `halves_D4`), and Construction A of the two
   moves is the orthogonal sum of the two halves' forms (**`moves_seed_lattice`**). The seed's own basis in `cA`
   (`seedV = P38ᵀ rootB`, Gram `2 A38`, `seedV_gram`) has its left half carried by the automorphism `swapG` of `cA`
   (`swapG_mem`, `swapG_dot`, `swapG_bij`) onto a basis of the first move's `D₄` (**`left_half_to_move`**).

**What it says.** The two free moves of the defect bound `e8_cells_lose` are the two `D₄` of `E₈`: `rep₄ ⊕ rep₄` in the code,
`D₄ ⊕ D₄` in the lattice, with the same `(ℤ/2)²` glue as the seam's `glueClass`, the same `48 + 3 · 64` split of the roots,
and the same turn of the glue by triality. Each move's lattice is a `Gr(3, 6)` half of the `Gr(3, 8)` seed.

**What is not here, and why.** The two halves of the seed are not the two moves at once: the seed's halves are not
orthogonal (`seam_not_orth`: `A38[leftV, rightV] ≠ 0`, the seam's three arrows), while the two moves' lattices are (the
blocks of `moves_lattice`, `RH.CodeLadder.dotProduct_blk`). `swapG` carries the left half onto the first move's `D₄`
(`left_half_to_move`) but not the right half onto the second move's: the seed's vertex 2 goes to a vector of glue class
`(0, 1)` (`right_vertex_glue`). That the second move's `D₄` is the orthogonal complement of the image of the left half is
true but not proved here. The seed glues its two `D₄` by a unimodular seam; the code glues its two orthogonally with index
4; both give `E₈` (`A38_E8`, `constructionA_e8`). And no isometry of `cA` sends the left half into the block `0–3` and the
right half into the block `4–7` (**`halves_not_moves`**): the seed's vertices 1 and 2 have product `2 A38₁₂ = 2`, vectors on
disjoint blocks have product `0`.

**Triviality check.** `had` is a fixed integer matrix; that it carries `cA` *onto* `InE8Dbl` uses the self-duality of the
`E₈` code (`rowCode_eq_ker`) to write `cA` by four parity checks, and an explicit inverse. `glueClass_had` compares two
formulas defined independently (one on `ℤ⁸` in doubled coordinates, one on words); `code_root_counts` is
`glue_root_counts` transported along a bijection proved here, so its content is the bijection. `codeClass_triA` is
`glueClass_tri` transported; `codeTri` is a separate, code-level fact checked on the 16 words. None of the statements is the
same expression twice or vacuous: each `∃ e` is given with its formula `c ↦ c ᵥ* B`.
-/

set_option autoImplicit false

namespace RH.CodeSeam

open Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.AmplituhedronCodes RH.GrassmannCluster RH.LisiTriality
  RH.GluedGenus RH.E8Anisotropy

/-! ## 1. Construction A of the `E₈` code is the doubled `E₈`, through `had` -/

/-- `x ↦ (x₀ + x₁, x₀ − x₁, x₂ + x₃, x₂ − x₃, x₄ + x₅, x₄ − x₅, x₆ + x₇, x₆ − x₇)`. -/
def had (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3, x 4 + x 5, x 4 - x 5, x 6 + x 7, x 6 - x 7]

/-- `had` is the tree's `RH.WittEight.J` (the map of `D4Glue` that glues two `D₄` into `E₈`) on integer vectors. -/
theorem had_eq_J (x : Fin 8 → ℤ) :
    (fun i => (had x i : ℚ)) = RH.WittEight.J (![(x 0 : ℚ), x 1, x 2, x 3], ![(x 4 : ℚ), x 5, x 6, x 7]) := by
  rw [RH.WittEight.J_apply]
  funext i
  fin_cases i <;> simp [had]

theorem had_dot (x x' : Fin 8 → ℤ) : had x ⬝ᵥ had x' = 2 * (x ⬝ᵥ x') := by
  simp [had, dotProduct, Fin.sum_univ_eight]
  ring

theorem had_had (x : Fin 8 → ℤ) : had (had x) = (2 : ℤ) • x := by
  funext i
  fin_cases i <;> simp [had] <;> ring

theorem had_injective : Function.Injective had := by
  intro x x' h
  have h2 := congrArg had h
  rw [had_had, had_had] at h2
  exact smul_right_injective (Fin 8 → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) h2

/-- **Construction A of the `E₈` code by four parity checks** (the code is its own dual, `rowCode_eq_ker`). -/
theorem mem_cA_iff (x : Fin 8 → ℤ) : x ∈ cA ↔
    (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7) % 2 = 0 ∧ (x 1 + x 3 + x 5 + x 7) % 2 = 0 ∧
      (x 2 + x 3 + x 6 + x 7) % 2 = 0 ∧ (x 4 + x 5 + x 6 + x 7) % 2 = 0 := by
  rw [← constrA_hamGen]
  show redN 8 x ∈ rowCode hamGen ↔ _
  rw [rowCode_eq_ker hamGen hamR ham_orth ham_R rfl, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have h : hamGen *ᵥ redN 8 x = ![((x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 : ℤ) : ZMod 2),
      ((x 1 + x 3 + x 5 + x 7 : ℤ) : ZMod 2), ((x 2 + x 3 + x 6 + x 7 : ℤ) : ZMod 2),
      ((x 4 + x 5 + x 6 + x 7 : ℤ) : ZMod 2)] := by
    funext i
    fin_cases i <;> simp [hamGen, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, redN_apply]
  rw [h]
  simp only [Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_true, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  omega

/-- **`had` carries `cA` into the doubled `E₈`.** -/
theorem had_mem {x : Fin 8 → ℤ} (hx : x ∈ cA) : InE8Dbl (had x) := by
  rw [mem_cA_iff] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [had] <;> omega
  · simp [had, Fin.sum_univ_eight]
    omega

/-- The inverse of `had` on the doubled `E₈`: `z ↦ had z / 2`. -/
def halfHad (z : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => had z i / 2

theorem had_halfHad {z : Fin 8 → ℤ} (hz : InE8Dbl z) : had (halfHad z) = z := by
  obtain ⟨hp, hs⟩ := hz
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have p4 := hp 4
  have p5 := hp 5
  have p6 := hp 6
  have p7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  funext i
  fin_cases i <;> simp [had, halfHad] <;> omega

/-- **The converse of `had_mem`**: if `had x` is in the doubled `E₈`, then `x ∈ cA`. -/
theorem mem_cA_of_had {x : Fin 8 → ℤ} (h : InE8Dbl (had x)) : x ∈ cA := by
  obtain ⟨hp, hs⟩ := h
  have e1 := hp 1
  have e2 := hp 2
  have e3 := hp 3
  have e4 := hp 4
  have e5 := hp 5
  have e6 := hp 6
  have e7 := hp 7
  simp [had] at e1 e2 e3 e4 e5 e6 e7
  simp [had, Fin.sum_univ_eight] at hs
  clear hp
  rw [mem_cA_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem halfHad_mem {z : Fin 8 → ℤ} (hz : InE8Dbl z) : halfHad z ∈ cA :=
  mem_cA_of_had (by rw [had_halfHad hz]; exact hz)

theorem halfHad_had (x : Fin 8 → ℤ) : halfHad (had x) = x := by
  funext i
  simp only [halfHad, had_had, Pi.smul_apply, smul_eq_mul]
  omega

/-- **Construction A of the `E₈` code is the doubled `E₈`**: a vector is in `InE8Dbl` exactly when it is `had x` for an
`x ∈ cA`; `had` is injective and doubles the dot product. -/
theorem inE8Dbl_iff_had (z : Fin 8 → ℤ) : InE8Dbl z ↔ ∃ x ∈ cA, had x = z :=
  ⟨fun hz => ⟨halfHad z, halfHad_mem hz, had_halfHad hz⟩, fun ⟨_, hx, h⟩ => h ▸ had_mem hx⟩

/-! ## 2. `D₄ ⊕ D₄` goes to `InD4D4`, and the code class is the seam's glue class -/

/-- Construction A of the two moves: each block of four has one parity. -/
theorem mem_moves_iff (x : Fin 8 → ℤ) : x ∈ constrA movesGen ↔
    x 1 % 2 = x 0 % 2 ∧ x 2 % 2 = x 0 % 2 ∧ x 3 % 2 = x 0 % 2 ∧
      x 5 % 2 = x 4 % 2 ∧ x 6 % 2 = x 4 % 2 ∧ x 7 % 2 = x 4 % 2 := by
  show redN 8 x ∈ rowCode movesGen ↔ _
  rw [mem_rowCode_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hv : ∀ i : Fin 8, (x i : ZMod 2) = if (i : ℕ) < 4 then b 1 else b 0 := by
      intro i
      have := congrFun hb i
      rw [redN_apply] at this
      rw [← this]
      fin_cases i <;> simp [movesGen, e8Moves, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have e : ∀ i j : Fin 8, (x i : ZMod 2) = (x j : ZMod 2) → x i % 2 = x j % 2 := fun i j hij => by
      have := (ZMod.intCast_eq_intCast_iff' (x i) (x j) 2).1 hij
      exact_mod_cast this
    exact ⟨e 1 0 (by simp [hv]), e 2 0 (by simp [hv]), e 3 0 (by simp [hv]), e 5 4 (by simp [hv]),
      e 6 4 (by simp [hv]), e 7 4 (by simp [hv])⟩
  · rintro ⟨h1, h2, h3, h5, h6, h7⟩
    refine ⟨![(x 4 : ZMod 2), (x 0 : ZMod 2)], ?_⟩
    have c : ∀ i j : Fin 8, x i % 2 = x j % 2 → (x i : ZMod 2) = (x j : ZMod 2) := fun i j hij =>
      (ZMod.intCast_eq_intCast_iff' (x i) (x j) 2).2 (by exact_mod_cast hij)
    funext i
    rw [redN_apply]
    fin_cases i <;> simp [movesGen, e8Moves, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exacts [(c 1 0 h1).symm, (c 2 0 h2).symm, (c 3 0 h3).symm, (c 5 4 h5).symm, (c 6 4 h6).symm, (c 7 4 h7).symm]

/-- **`had` carries `D₄ ⊕ D₄` (Construction A of the two moves) exactly onto the seam's `InD4D4`.** -/
theorem had_moves_iff (x : Fin 8 → ℤ) : x ∈ constrA movesGen ↔ InD4D4 (had x) := by
  rw [mem_moves_iff]
  constructor
  · rintro ⟨h1, h2, h3, h5, h6, h7⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [had] <;> omega
    · simp [had]
      omega
    · simp [had]
      omega
  · rintro ⟨he, hb1, hb2⟩
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    have e3 := he 3
    have e4 := he 4
    have e5 := he 5
    have e6 := he 6
    have e7 := he 7
    simp [had] at e0 e1 e2 e3 e4 e5 e6 e7 hb1 hb2
    omega

theorem moves_le_cA : constrA movesGen ≤ cA := by
  intro y hy
  rw [← constrA_hamGen]
  exact moves_le_e8 hy

/-- A class of `(ℤ/2)²` as a pair of integers `0, 1`, as `glueClass` gives it. -/
def toPair (c : ZMod 2 × ZMod 2) : ℤ × ℤ := ((c.1.val : ℤ), (c.2.val : ℤ))

theorem toPair_injective : Function.Injective toPair := by
  intro a b
  revert a b
  decide

/-- **The seam's glue class is the code class**: `glueClass (had x)` is the code class of `x mod 2`, for every `x`. -/
theorem glueClass_had (x : Fin 8 → ℤ) : glueClass (had x) = toPair (codeClass (redN 8 x)) := by
  simp only [glueClass, had, toPair, codeClass_apply, redN_apply, ← Int.cast_add, ZMod.val_intCast]
  simp only [Matrix.cons_val, Prod.mk.injEq]
  push_cast
  constructor <;> omega

/-! ## 3. The index of `D₄ ⊕ D₄` in `cA` is 4 -/

/-- The code class of a vector of `cA`. -/
def classA : cA →+ ZMod 2 × ZMod 2 := ((codeClass.toAddMonoidHom).comp (redN 8)).comp cA.subtype

theorem classA_apply (y : cA) : classA y = codeClass (redN 8 (y : Fin 8 → ℤ)) := rfl

theorem red_mem_ham {y : Fin 8 → ℤ} (hy : y ∈ cA) : redN 8 y ∈ rowCode hamGen := by
  rw [← constrA_hamGen] at hy
  exact hy

/-- For `y ∈ cA`, `y ∈ D₄ ⊕ D₄` exactly when its code class is `0`. -/
theorem mem_moves_iff_class {y : Fin 8 → ℤ} (hy : y ∈ cA) : y ∈ constrA movesGen ↔ codeClass (redN 8 y) = 0 :=
  (codeClass_eq_zero_iff (red_mem_ham hy)).symm

theorem ker_classA : classA.ker = (constrA movesGen).addSubgroupOf cA := by
  ext y
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, classA_apply, mem_moves_iff_class y.2]

theorem classA_surjective : Function.Surjective classA := by
  intro c
  obtain ⟨w, hw, hc⟩ := codeClass_surj c
  have hl : lift w ∈ cA := by
    rw [← constrA_hamGen]
    exact lift_mem hw
  exact ⟨⟨lift w, hl⟩, by rw [classA_apply, redN_lift, hc]⟩

/-- **The glue of the lattice**: `cA / (D₄ ⊕ D₄) ≅ (ℤ/2)²` by the code class. -/
noncomputable def glueQuotA : cA ⧸ (constrA movesGen).addSubgroupOf cA ≃+ ZMod 2 × ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_classA.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective classA classA_surjective)

/-- **`D₄ ⊕ D₄` has index 4 in `E₈`.** -/
theorem moves_relIndex : (constrA movesGen).relIndex cA = 4 := by
  rw [AddSubgroup.relIndex, AddSubgroup.index, Nat.card_congr glueQuotA.toEquiv, Nat.card_prod, Nat.card_zmod]

/-! ## 4. The 240 roots by code class: `48 + 64 + 64 + 64` -/

/-- The roots of `cA` of one code class correspond, through `had`, to the roots of `rootsDbl` of the same glue class. -/
theorem ncard_class (c : ZMod 2 × ZMod 2) :
    {y : Fin 8 → ℤ | y ∈ cA ∧ y ⬝ᵥ y = 4 ∧ codeClass (redN 8 y) = c}.ncard =
      (rootsDbl.filter fun z => decide (glueClass z = toPair c)).length := by
  have himg : had '' {y : Fin 8 → ℤ | y ∈ cA ∧ y ⬝ᵥ y = 4 ∧ codeClass (redN 8 y) = c} =
      ↑((rootsDbl.filter fun z => decide (glueClass z = toPair c)).toFinset) := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨y, ⟨hy, hn, hc⟩, rfl⟩
      refine ⟨?_, by rw [glueClass_had, hc]⟩
      have hs : had y ∈ e8ShellDbl 1 := by
        rw [mem_e8ShellDbl]
        refine ⟨had_mem hy, ?_⟩
        have h2 := had_dot y y
        rw [hn] at h2
        have h3 : had y ⬝ᵥ had y = ∑ i, had y i ^ 2 := by simp [dotProduct, sq]
        rw [← h3, h2]
        norm_num
      rw [← rootsDbl_toFinset] at hs
      exact List.mem_toFinset.1 hs
    · rintro ⟨hz, hc⟩
      have hs := rootsDbl_mem z hz
      rw [mem_e8ShellDbl] at hs
      refine ⟨halfHad z, ⟨halfHad_mem hs.1, ?_, ?_⟩, had_halfHad hs.1⟩
      · have h2 := had_dot (halfHad z) (halfHad z)
        rw [had_halfHad hs.1] at h2
        have h3 : z ⬝ᵥ z = ∑ i, z i ^ 2 := by simp [dotProduct, sq]
        rw [h3, hs.2] at h2
        norm_num at h2
        omega
      · apply toPair_injective
        rw [← glueClass_had, had_halfHad hs.1, hc]
  rw [← Set.ncard_image_of_injective _ had_injective, himg, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (rootsDbl_nodup.filter _)]

/-- **The 240 roots of the code's `E₈` split `48 + 64 + 64 + 64` by code class**: 48 in `D₄ ⊕ D₄` (class `0`), 64 in each
of the three glue classes. -/
theorem code_root_counts :
    {y : Fin 8 → ℤ | y ∈ cA ∧ y ⬝ᵥ y = 4 ∧ codeClass (redN 8 y) = (0, 0)}.ncard = 48 ∧
    {y : Fin 8 → ℤ | y ∈ cA ∧ y ⬝ᵥ y = 4 ∧ codeClass (redN 8 y) = (0, 1)}.ncard = 64 ∧
    {y : Fin 8 → ℤ | y ∈ cA ∧ y ⬝ᵥ y = 4 ∧ codeClass (redN 8 y) = (1, 0)}.ncard = 64 ∧
    {y : Fin 8 → ℤ | y ∈ cA ∧ y ⬝ᵥ y = 4 ∧ codeClass (redN 8 y) = (1, 1)}.ncard = 64 := by
  have t00 : toPair (0, 0) = (0, 0) := rfl
  have t01 : toPair (0, 1) = (0, 1) := rfl
  have t10 : toPair (1, 0) = (1, 0) := rfl
  have t11 : toPair (1, 1) = (1, 1) := rfl
  obtain ⟨g0, g1, g2, g3⟩ := glue_root_counts
  rw [ncard_class, ncard_class, ncard_class, ncard_class, t00, t01, t10, t11]
  exact ⟨g0, g1, g2, g3⟩

/-! ## 5. Triality turns the code glue -/

/-- The turn of the code glue: `(a, b) ↦ (a + b, a)`. -/
def codeTurn (c : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (c.1 + c.2, c.1)

theorem toPair_codeTurn (c : ZMod 2 × ZMod 2) : toPair (codeTurn c) = glueTurn (toPair c) := by
  revert c
  decide

/-- Lisi's triality carried to the code coordinates: `x ↦ had⁻¹ (tri (had x))`. -/
def triA (x : Fin 8 → ℤ) : Fin 8 → ℤ := halfHad (tri (had x))

theorem had_triA {x : Fin 8 → ℤ} (hx : x ∈ cA) : had (triA x) = tri (had x) :=
  had_halfHad (tri_inE8 (had_mem hx))

theorem triA_mem {x : Fin 8 → ℤ} (hx : x ∈ cA) : triA x ∈ cA :=
  halfHad_mem (tri_inE8 (had_mem hx))

/-- `triA` keeps the dot product on `cA` (`RH.ColourTime.dot_tri`). -/
theorem triA_dot {x x' : Fin 8 → ℤ} (hx : x ∈ cA) (hx' : x' ∈ cA) : triA x ⬝ᵥ triA x' = x ⬝ᵥ x' := by
  have h := had_dot (triA x) (triA x')
  rw [had_triA hx, had_triA hx', RH.ColourTime.dot_tri (had_mem hx) (had_mem hx'), had_dot] at h
  omega

/-- `triA` has order 3 on `cA` (`tri_tri_tri`). -/
theorem triA_cube {x : Fin 8 → ℤ} (hx : x ∈ cA) : triA (triA (triA x)) = x := by
  apply had_injective
  rw [had_triA (triA_mem (triA_mem hx)), had_triA (triA_mem hx), had_triA hx, tri_tri_tri (had_mem hx)]

/-- **Triality turns the code glue** `(a, b) ↦ (a + b, a)`, as it turns the seam's glue (`glueClass_tri`). -/
theorem codeClass_triA {x : Fin 8 → ℤ} (hx : x ∈ cA) :
    codeClass (redN 8 (triA x)) = codeTurn (codeClass (redN 8 x)) := by
  apply toPair_injective
  rw [← glueClass_had, had_triA hx, glueClass_tri (had_mem hx), glueClass_had, toPair_codeTurn]

/-- `triA` keeps `D₄ ⊕ D₄`. -/
theorem triA_moves {x : Fin 8 → ℤ} (hx : x ∈ constrA movesGen) : triA x ∈ constrA movesGen := by
  have hA := moves_le_cA hx
  rw [mem_moves_iff_class (triA_mem hA), codeClass_triA hA, (mem_moves_iff_class hA).1 hx]
  rfl

/-- The code's own triality: the permutation `1 → 3 → 2 → 1`, `5 → 7 → 6 → 5` of the eight cells (the linear map
`(b₀, b₁, b₂) ↦ (b₀ + b₁, b₀, b₂)` of the cube). -/
def codeTri : Fin 8 → Fin 8 := ![0, 3, 1, 2, 4, 7, 5, 6]

theorem codeTri_cube : ∀ i, codeTri (codeTri (codeTri i)) = i := by decide

/-- `codeTri` keeps the `E₈` code. -/
theorem codeTri_ham : ∀ a : Fin 4 → ZMod 2, ∃ b : Fin 4 → ZMod 2, b ᵥ* hamGen = (a ᵥ* hamGen) ∘ codeTri := by
  decide +kernel

/-- **`codeTri` turns the code glue** `(a, b) ↦ (a + b, a)`, as triality does. -/
theorem codeTri_class : ∀ a : Fin 4 → ZMod 2,
    codeClass ((a ᵥ* hamGen) ∘ codeTri) = codeTurn (codeClass (a ᵥ* hamGen)) := by
  decide +kernel

/-- `codeTri` fixes each of the two moves of `e8_cells_lose`. -/
theorem codeTri_moves : ∀ j : Fin 2, e8Moves j ∘ codeTri = e8Moves j := by decide

/-! ## 6. The seed: each move's `D₄` is a `Gr(3, 6)` half -/

/-- The basis of Construction A of `rep₄` in which the form is that of a `Gr(3, 6)` half of the seed. -/
def seedB : Matrix (Fin 4) (Fin 4) ℤ := UDᵀ * d4B

/-- Twice the inverse of `seedB`. -/
def seedK : Matrix (Fin 4) (Fin 4) ℤ := d4K * UDinvᵀ

theorem UDinv_UD : UDinv * UD = 1 := by decide

theorem seed_gram : seedB * seedBᵀ = (2 : ℤ) • A38.submatrix leftV leftV := by
  rw [halves_D4.1, seedB, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc d4B,
    d4_gram, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem seed_BK : seedB * seedK = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rw [seedB, seedK, Matrix.mul_assoc, ← Matrix.mul_assoc d4B, d4_BK, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    ← Matrix.transpose_mul, UDinv_UD, Matrix.transpose_one]

theorem seed_KB : seedK * seedB = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rw [seedB, seedK, Matrix.mul_assoc, ← Matrix.mul_assoc UDinvᵀ, ← Matrix.transpose_mul, halves_D4.2.2,
    Matrix.transpose_one, Matrix.one_mul, d4_KB]

theorem seed_W : seedB.map (Int.cast : ℤ → ZMod 2) = (UDᵀ.map (Int.cast : ℤ → ZMod 2) * d4W) * rep4 := by
  decide +kernel

theorem seed_K : rep4 * seedK.map (Int.cast : ℤ → ZMod 2) = 0 := by decide +kernel

/-- **Each move's `D₄` is a `Gr(3, 6)` half of the seed**: Construction A of `rep₄`, in the basis `seedB`, has the form
`A38[leftV, leftV]`, which is also `A38[rightV, rightV]` (`halves_D4`). -/
theorem seed_half_lattice : ∃ e : (Fin 4 → ℤ) ≃+ constrA rep4, (∀ c, (e c : Fin 4 → ℤ) = c ᵥ* seedB) ∧
    (∀ c c', (e c : Fin 4 → ℤ) ⬝ᵥ (e c' : Fin 4 → ℤ) = 2 * (c ⬝ᵥ (A38.submatrix leftV leftV *ᵥ c'))) ∧
    A38.submatrix rightV rightV = A38.submatrix leftV leftV :=
  ⟨(constrA_iso_half rep4 seedB _ seedK _ seed_W seed_gram seed_BK seed_KB seed_K).choose,
    (constrA_iso_half rep4 seedB _ seedK _ seed_W seed_gram seed_BK seed_KB seed_K).choose_spec.1,
    (constrA_iso_half rep4 seedB _ seedK _ seed_W seed_gram seed_BK seed_KB seed_K).choose_spec.2,
    halves_D4.2.1.trans halves_D4.1.symm⟩

/-- The forms of the two `Gr(3, 6)` halves of the seed, block by block. -/
def seedForm : Fin 2 → Matrix (Fin 4) (Fin 4) ℤ := ![A38.submatrix leftV leftV, A38.submatrix rightV rightV]

/-- **The two moves are the two `Gr(3, 6)` halves, side by side**: Construction A of the two moves is `ℤ⁸` with the
orthogonal sum of the forms of the left and right halves of the `Gr(3, 8)` seed. -/
theorem moves_seed_lattice : ∃ e : (Fin (2 * 4) → ℤ) ≃+ constrA rep4Pair,
    ∀ c c', (e c : Fin (2 * 4) → ℤ) ⬝ᵥ (e c' : Fin (2 * 4) → ℤ) = 2 * (c ⬝ᵥ (blockGen seedForm *ᵥ c')) := by
  have hg : ∀ j, seedB * seedBᵀ = (2 : ℤ) • seedForm j := by
    intro j
    fin_cases j
    · exact seed_gram
    · rw [seed_gram]
      simp [seedForm, halves_D4.2.1.trans halves_D4.1.symm]
  have hW : (blockGen fun _ : Fin 2 => seedB).map (Int.cast : ℤ → ZMod 2) =
      blockGen (fun _ : Fin 2 => UDᵀ.map (Int.cast : ℤ → ZMod 2) * d4W) * rep4Pair := by
    rw [blockGen_map _ _ (Int.cast_zero), rep4Pair, blockGen_mul]
    simp only [seed_W]
  have hgram : (blockGen fun _ : Fin 2 => seedB) * (blockGen fun _ : Fin 2 => seedB)ᵀ =
      (2 : ℤ) • blockGen seedForm := by
    rw [blockGen_transpose, blockGen_mul, ← blockGen_smul]
    exact congrArg blockGen (funext hg)
  have hBK : (blockGen fun _ : Fin 2 => seedB) * (blockGen fun _ : Fin 2 => seedK) =
      (2 : ℤ) • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ) := by
    rw [blockGen_mul]
    simp only [seed_BK]
    rw [blockGen_smul, blockGen_one]
  have hKB : (blockGen fun _ : Fin 2 => seedK) * (blockGen fun _ : Fin 2 => seedB) =
      (2 : ℤ) • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ) := by
    rw [blockGen_mul]
    simp only [seed_KB]
    rw [blockGen_smul, blockGen_one]
  have hK : rep4Pair * (blockGen fun _ : Fin 2 => seedK).map (Int.cast : ℤ → ZMod 2) = 0 := by
    rw [blockGen_map _ _ (Int.cast_zero), rep4Pair, blockGen_mul]
    simp only [seed_K]
    exact blockGen_zero
  obtain ⟨e, -, he⟩ := constrA_iso_half rep4Pair _ (blockGen seedForm) _ _ hW hgram hBK hKB hK
  exact ⟨e, he⟩

/-- The seed's basis in the code coordinates: the columns of `P38` (`A38 = P38ᵀ E₈ P38`) through the simple roots. -/
def seedV : Matrix (Fin 8) (Fin 8) ℤ := P38ᵀ * rootB

theorem seedV_mem (j : Fin 8) : seedV j ∈ cA := by
  have h : seedV j = phi (P38ᵀ j) := by
    funext i
    simp [seedV, phi, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [h]
  exact phi_mem _

/-- **The seed's basis in `cA` has Gram `2 A38`** (`gram_rootB`, `A38_E8`). -/
theorem seedV_gram : seedV * seedVᵀ = (2 : ℤ) • A38 := by
  rw [seedV, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc rootB,
    gram_rootB, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, A38_E8.1]

/-- **The two halves of the seed are not orthogonal**: the seam couples them. -/
theorem seam_not_orth : A38.submatrix leftV rightV ≠ 0 := by decide

/-- The permutation of the doubled coordinates `(y₀, y₄, y₅, y₇, y₁, y₂, y₃, y₆)`: it keeps `InE8Dbl`. -/
def permD (y : Fin 8 → ℤ) : Fin 8 → ℤ := ![y 0, y 4, y 5, y 7, y 1, y 2, y 3, y 6]

/-- Its inverse. -/
def permDinv (y : Fin 8 → ℤ) : Fin 8 → ℤ := ![y 0, y 4, y 5, y 6, y 1, y 2, y 7, y 3]

theorem permD_inE8 {y : Fin 8 → ℤ} (hy : InE8Dbl y) : InE8Dbl (permD y) := by
  obtain ⟨hp, hs⟩ := hy
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have p4 := hp 4
  have p5 := hp 5
  have p6 := hp 6
  have p7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [permD] <;> omega
  · simp [permD, Fin.sum_univ_eight]
    omega

theorem permDinv_inE8 {y : Fin 8 → ℤ} (hy : InE8Dbl y) : InE8Dbl (permDinv y) := by
  obtain ⟨hp, hs⟩ := hy
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have p4 := hp 4
  have p5 := hp 5
  have p6 := hp 6
  have p7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [permDinv] <;> omega
  · simp [permDinv, Fin.sum_univ_eight]
    omega

theorem permD_dot (y y' : Fin 8 → ℤ) : permD y ⬝ᵥ permD y' = y ⬝ᵥ y' := by
  simp [permD, dotProduct, Fin.sum_univ_eight]
  ring

theorem permD_permDinv (y : Fin 8 → ℤ) : permD (permDinv y) = y := by
  funext i
  fin_cases i <;> rfl

/-- The automorphism of `cA` that is `permD` in doubled coordinates. -/
def swapG (x : Fin 8 → ℤ) : Fin 8 → ℤ := halfHad (permD (had x))

theorem had_swapG {x : Fin 8 → ℤ} (hx : x ∈ cA) : had (swapG x) = permD (had x) :=
  had_halfHad (permD_inE8 (had_mem hx))

theorem swapG_mem {x : Fin 8 → ℤ} (hx : x ∈ cA) : swapG x ∈ cA := halfHad_mem (permD_inE8 (had_mem hx))

/-- `swapG` keeps the dot product on `cA`. -/
theorem swapG_dot {x x' : Fin 8 → ℤ} (hx : x ∈ cA) (hx' : x' ∈ cA) : swapG x ⬝ᵥ swapG x' = x ⬝ᵥ x' := by
  have h := had_dot (swapG x) (swapG x')
  rw [had_swapG hx, had_swapG hx', permD_dot, had_dot] at h
  omega

/-- `swapG` is a bijection of `cA` onto itself. -/
theorem swapG_bij : (∀ x ∈ cA, ∀ x' ∈ cA, swapG x = swapG x' → x = x') ∧ ∀ y ∈ cA, ∃ x ∈ cA, swapG x = y := by
  refine ⟨fun x hx x' hx' h => ?_, fun y hy => ?_⟩
  · have h2 := congrArg had h
    rw [had_swapG hx, had_swapG hx'] at h2
    have h3 := congrArg permDinv h2
    have hinv : ∀ z : Fin 8 → ℤ, permDinv (permD z) = z := fun z => by funext i; fin_cases i <;> rfl
    rw [hinv, hinv] at h3
    exact had_injective h3
  · have hz := permDinv_inE8 (had_mem hy)
    refine ⟨halfHad (permDinv (had y)), halfHad_mem hz, ?_⟩
    apply had_injective
    rw [had_swapG (halfHad_mem hz), had_halfHad hz, permD_permDinv]

/-- The images of the left half of the seed, block `0–3` of the first move: rows `swapG (seedV j)`, `j ∈ leftV`. -/
def leftImg : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 1, -1, 1; -1, 1, -1, -1; -1, -1, -1, 1; -2, 0, 0, 0]

/-- Twice the inverse of `leftImg`. -/
def leftK : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 1, 0, -1, 0; 0, -1, -1, 1; 1, -1, 0, 0]

theorem swapG_left : ∀ i : Fin 4, swapG (seedV (leftV i)) = ![leftImg i 0, leftImg i 1, leftImg i 2, leftImg i 3, 0, 0, 0, 0] := by
  decide +kernel

/-- **The left `Gr(3, 6)` half of the seed goes onto the first move's `D₄`**: the automorphism `swapG` of `cA` carries the
four left vertices of the seed to the rows of `leftImg` on the block `0–3` (zero on `4–7`), and these rows are a basis of
Construction A of `rep₄` in which the form is `A38[leftV, leftV]`. -/
theorem left_half_to_move :
    (∀ i : Fin 4, swapG (seedV (leftV i)) = ![leftImg i 0, leftImg i 1, leftImg i 2, leftImg i 3, 0, 0, 0, 0]) ∧
    ∃ e : (Fin 4 → ℤ) ≃+ constrA rep4, (∀ c, (e c : Fin 4 → ℤ) = c ᵥ* leftImg) ∧
      ∀ c c', (e c : Fin 4 → ℤ) ⬝ᵥ (e c' : Fin 4 → ℤ) = 2 * (c ⬝ᵥ (A38.submatrix leftV leftV *ᵥ c')) := by
  refine ⟨swapG_left, ?_⟩
  exact constrA_iso_half rep4 leftImg _ leftK !![1; 1; 1; 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The right half is glued, not orthogonal**: `swapG` sends the seed's vertex 2 (a right vertex) to a vector of code
class `(0, 1)`, outside `D₄ ⊕ D₄`. -/
theorem right_vertex_glue : codeClass (redN 8 (swapG (seedV 2))) = (0, 1) := by decide +kernel

/-- **No isometry sends the two halves of the seed to the two moves' blocks**: the seam couples vertex 1 (left) and
vertex 2 (right), `seedV 1 ⬝ seedV 2 = 2 A38₁₂ = 2`, while vectors on the blocks `0–3` and `4–7` are orthogonal. -/
theorem halves_not_moves (g : (Fin 8 → ℤ) → Fin 8 → ℤ) (hg : ∀ x ∈ cA, ∀ x' ∈ cA, g x ⬝ᵥ g x' = x ⬝ᵥ x') :
    ¬ ((∀ i : Fin 4, ∀ k : Fin 8, 4 ≤ (k : ℕ) → g (seedV (leftV i)) k = 0) ∧
      (∀ i : Fin 4, ∀ k : Fin 8, (k : ℕ) < 4 → g (seedV (rightV i)) k = 0)) := by
  rintro ⟨hl, hr⟩
  have h := hg _ (seedV_mem (leftV 1)) _ (seedV_mem (rightV 0))
  have h2 : seedV (leftV 1) ⬝ᵥ seedV (rightV 0) = 2 := by decide +kernel
  have h0 : g (seedV (leftV 1)) ⬝ᵥ g (seedV (rightV 0)) = 0 := by
    simp only [dotProduct, Fin.sum_univ_eight]
    rw [hr 0 0 (by decide), hr 0 1 (by decide), hr 0 2 (by decide), hr 0 3 (by decide), hl 1 4 (by decide),
      hl 1 5 (by decide), hl 1 6 (by decide), hl 1 7 (by decide)]
    ring
  rw [h0, h2] at h
  exact absurd h (by norm_num)

/-! ## 7. The join -/

/-- **The two free moves of the defect bound are the two `D₄` of `E₈`, glued as the seam glues them.**
1. the moves `e8Moves` are words of the `E₈` code and span `rep₄ ⊕ rep₄`, with quotient `(ℤ/2)²` (four classes);
2. Construction A of the two moves is `D₄ ⊕ D₄`, block by block Construction A of `rep₄`, of index 4 in `cA`;
3. `had` (the tree's `RH.WittEight.J`) carries `cA` onto the doubled `E₈`, `D₄ ⊕ D₄` onto the seam's `InD4D4`, and the code
   class onto the seam's `glueClass`;
4. the 240 roots split `48 + 64 + 64 + 64` by code class;
5. triality turns the code glue `(a, b) ↦ (a + b, a)`, as it turns the seam's;
6. each move's `D₄` carries the form of the `Gr(3, 6)` halves of the seed (`halves_D4`), the two side by side. -/
theorem moves_are_halves :
    (∀ j, e8Moves j ∈ rowCode hamGen) ∧ rowCode movesGen = rowCode rep4Pair ∧
    Nat.card (rowCode hamGen ⧸ (rowCode movesGen).comap (rowCode hamGen).subtype) = 4 ∧
    (∀ y : Fin (2 * 4) → ℤ, y ∈ constrA movesGen ↔ ∀ j : Fin 2, blk j y ∈ constrA rep4) ∧
    (constrA movesGen).relIndex cA = 4 ∧
    (∀ z, InE8Dbl z ↔ ∃ x ∈ cA, had x = z) ∧ (∀ x, x ∈ constrA movesGen ↔ InD4D4 (had x)) ∧
    (∀ x, glueClass (had x) = toPair (codeClass (redN 8 x))) ∧
    {y : Fin 8 → ℤ | y ∈ cA ∧ y ⬝ᵥ y = 4 ∧ codeClass (redN 8 y) = (0, 0)}.ncard = 48 ∧
    (∀ x ∈ cA, codeClass (redN 8 (triA x)) = codeTurn (codeClass (redN 8 x))) ∧
    (∃ e : (Fin (2 * 4) → ℤ) ≃+ constrA rep4Pair,
      ∀ c c', (e c : Fin (2 * 4) → ℤ) ⬝ᵥ (e c' : Fin (2 * 4) → ℤ) = 2 * (c ⬝ᵥ (blockGen seedForm *ᵥ c'))) :=
  ⟨e8Moves_mem, rowCode_moves_eq, card_glueQuot, mem_moves_iff_blk, moves_relIndex, inE8Dbl_iff_had, had_moves_iff,
    glueClass_had, code_root_counts.1, fun _ hx => codeClass_triA hx, moves_seed_lattice⟩

end RH.CodeSeam
