import Vendor.Whole.Dec27.SyntheticRR.HeckeFlow
import Vendor.Whole.Dec26.GrassmannCluster.Seam
import Theorems.Thm_RH_Hardy_hardy_zeta

/-!
# Axes glued along a Dynkin tree: OpenAI's `χ` is the Cartan determinant (2026-12-27)

Tom, 2026-12-27: "and we know that lines up wtih our gluing and grassmaninan as well".

OpenAI's Riemann–Roch is not only on two axes. A divisor on `n` axes (`SAC.Divisor n`) has a pole on each axis and a seam
on each pair, and when the seams form a forest `χ` is a determinant (`RiemannRoch.forest`): widths on the diagonal,
`√energy` on the glued pairs (`SAC.rrMatrix`). That matrix is the shape of the tree's cluster forms: `A38`, the positive
companion of the `Gr(3, 8)` seed in `GrassmannCluster/Seam.lean`, has `2` on the diagonal and `+1` on the arrows, and is
`E₈` in a unimodular basis (`A38_E8`); each of its two `Gr(3, 6)` halves is `D₄` (`halves_D4`), the star whose legs
triality turns (`starVar_rot2`).

**Here.** From OpenAI's cohomology: the energy of the seam carrying a pulse is half its zero sum (`energy_neg_carried`),
the zero seam has none (`energy_zero`), and a seam of energy exactly one exists (`exists_unit_seam`, from a zero of `ζ`
on the line, Hardy, and a pulse that sees it). Glue `n` axes along a tree `T` by unit seams with all widths `2`
(`treeDivisor`): its matrix is `T` itself (`rrMatrix_treeDivisor`), so `χ = det T` (`chi_treeDivisor`). For the `E₈`
tree (Mathlib's `CartanMatrix.E₈` with its signs made `+`), **`χ = 1`** (`chi_E8_tree`), the determinant of `E₈` and of
the `Gr(3, 8)` seed form (`det_A38`); for the `D₄` star, **`χ = 4`** (`chi_D4_star`), the
determinant of `D₄` and of each `Gr(3, 6)` half (`det_half_A38`). Outright with OpenAI's cohomology: `chi_E8_tree_sac`,
`chi_D4_star_sac`.

**What matches and what does not.** The match is of the forms: OpenAI's gluing matrix on a tree is the positive Cartan
form of the tree, and its `χ` is the lattice's discriminant. The `Gr(3, 8)` seed itself has cycles (two `Gr(3, 6)` and a
seam of three arrows), where OpenAI's Lean gives no determinant formula; it reaches `E₈` by mutation, a change of basis,
which `χ` of a divisor does not see.
-/

open MeasureTheory CategoryTheory CategoryTheory.Limits
open scoped ContDiff
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.Thesis

namespace RH.SyntheticRR

attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

/-! ## Two axes, through OpenAI's `star` formula -/

instance : Unique (Edge 2) where
  default := ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩
  uniq e := by
    obtain ⟨⟨a, b⟩, h⟩ := e
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

theorem default_edge_two : (default : Edge 2).val = ((0 : Fin 2), (1 : Fin 2)) := rfl

theorem width_pair_zero (w : Weights) (A B : Pole) (s : Seam) : width w (pair A B s) 0 = w.width A + w.μ s := by
  rw [width, Fintype.sum_unique, default_edge_two]
  simp [OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.pair]

theorem width_pair_one (w : Weights) (A B : Pole) (s : Seam) : width w (pair A B s) 1 = w.width B + w.ν s := by
  rw [width, Fintype.sum_unique, default_edge_two]
  simp [OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.pair]

/-- **`χ` on two axes**: `(w(A) + μ(s))(w(B) + ν(s)) − energy(s)`, from OpenAI's `star` formula. -/
theorem chi_pair {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) (A B : Pole) (s : Seam) :
    chi R (pair A B s) = (w.width A + w.μ s) * (w.width B + w.ν s) - w.energy s := by
  have h := hRR.star (pair A B s) 0 (fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact absurd hab (SimpleGraph.irrefl _)
    · left; rfl
    · right; rfl
    · exact absurd hab (SimpleGraph.irrefl _))
  rw [h, Fin.prod_univ_two, Fintype.sum_unique, width_pair_zero, width_pair_one]
  have he : ((Finset.univ.erase (default : Edge 2).val.1).erase (default : Edge 2).val.2) = (∅ : Finset (Fin 2)) := by
    rw [default_edge_two]; rfl
  rw [he, Finset.prod_empty, mul_one]
  rfl

/-- **The energy of a carried seam is half its zero sum.** Comparing OpenAI's `star` formula on `pair A B (−s)` with their
zeta formula at the widths `(0, 0)`, `(1, 0)`, `(0, 1)`: `μ(−s) = −P(0)`, `ν(−s) = −P(1)`, `energy(−s) = c/2`. -/
theorem energy_neg_carried {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) (hZ : Spectral.Zeta w R)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) :
    ∃ s : Seam, Spectral.Carries p s ∧ ∃ c : ℝ,
      HasSum (fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2) c ∧
      w.energy (-s) = c / 2 := by
  obtain ⟨-, -, -, s, hs, c, hc, hAB⟩ := hZ.intro_formula p hp hpc
  refine ⟨s, hs, c, hc, ?_⟩
  have h0 := (hAB 0 0).1
  have h1 := (hAB H 0).1
  have h2 := (hAB 0 H).1
  rw [chi_pair hRR] at h0 h1 h2
  simp only [map_zero, w.width_H] at h0 h1 h2
  have hν : w.ν (-s) = -Spectral.p1 p := by linear_combination h1 - h0
  have hμ : w.μ (-s) = -Spectral.p0 p := by linear_combination h2 - h0
  rw [hμ, hν] at h0
  linarith

theorem carries_zero_eq {s : Seam} (hs : Spectral.Carries (fun _ => (0 : ℝ)) s) : s = 0 := by
  apply Subtype.ext
  funext x
  obtain ⟨t, σ⟩ := x
  exact hs t σ

/-- **The zero seam has no energy.** -/
theorem energy_zero {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) (hZ : Spectral.Zeta w R) : w.energy 0 = 0 := by
  obtain ⟨s, hs, c, hc, he⟩ := energy_neg_carried hRR hZ (p := fun _ => 0) contDiff_const HasCompactSupport.zero
  have hs0 := carries_zero_eq hs
  have hc0 : c = 0 := by
    refine hc.unique ?_
    have : (fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace (fun _ => (0 : ℝ)) z‖ ^ 2)
        = fun _ => 0 := by
      funext z
      simp [Spectral.laplace]
    rw [this]
    exact hasSum_zero
  rw [hs0, neg_zero, hc0, zero_div] at he
  exact he

theorem laplace_smul (a : ℝ) (p : ℝ → ℝ) (z : ℂ) :
    Spectral.laplace (fun t => a * p t) z = a * Spectral.laplace p z := by
  unfold Spectral.laplace
  rw [← integral_const_mul]
  congr 1
  funext t
  push_cast
  ring

/-- **A seam of energy one**, from a zero of `ζ` on the line (Hardy) and a pulse that sees it, scaled. -/
theorem exists_unit_seam {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) (hZ : Spectral.Zeta w R) :
    ∃ s : Seam, w.energy (-s) = 1 := by
  obtain ⟨t, -, ht⟩ := RH.Hardy.hardy_zeta 0
  set ρ : ℂ := 1 / 2 + t * Complex.I with hρ
  have hρre : ρ.re = 1 / 2 := by simp [hρ]
  have hmem : ρ ∈ Spectral.zeros := by
    refine ⟨ht, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      rw [hρre] at this
      simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro h1
      have := congrArg Complex.re h1
      rw [hρre] at this
      norm_num at this
  let z : Spectral.zeros := ⟨ρ, hmem⟩
  obtain ⟨p, hp, hpc, hP⟩ := exists_laplace_ne_zero ρ
  obtain ⟨-, -, c, hc, -⟩ := energy_neg_carried hRR hZ hp hpc
  have hcpos : 0 < c := by
    have hle := le_hasSum hc z (fun z' _ => by positivity)
    have hm : (0 : ℝ) < Spectral.multiplicity z := by exact_mod_cast multiplicity_pos z
    have : 0 < ‖Spectral.laplace p ρ‖ := norm_pos_iff.mpr hP
    have : 0 < (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2 := by simp only [z]; positivity
    linarith
  set a := Real.sqrt (2 / c) with ha
  have ha2 : a ^ 2 = 2 / c := Real.sq_sqrt (by positivity)
  obtain ⟨s, -, c', hc', he⟩ := energy_neg_carried hRR hZ (p := fun t => a * p t)
    (contDiff_const.mul hp) hpc.mul_left
  have hcc : c' = a ^ 2 * c := by
    refine hc'.unique ?_
    have : (fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace (fun t => a * p t) z‖ ^ 2)
        = fun z => a ^ 2 * ((Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2) := by
      funext z
      rw [laplace_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [this]
    exact hc.mul_left _
  refine ⟨s, ?_⟩
  rw [he, hcc, ha2]
  field_simp

/-! ## Axes glued along a tree -/

/-- `n` axes glued along the tree `T` (off-diagonal entries `0` or `1`) by the seam `−s` on each edge, with poles chosen
so that every width is `2`. -/
noncomputable def treeDivisor (w : Weights) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (s : Seam) : Divisor n :=
  ((fun i => (2 - ∑ e : Edge n,
      (if i = e.val.1 then w.μ (if T e.val.1 e.val.2 ≠ 0 then -s else 0)
        else if i = e.val.2 then w.ν (if T e.val.1 e.val.2 ≠ 0 then -s else 0) else 0)) • H),
    fun e => if T e.val.1 e.val.2 ≠ 0 then -s else 0)

theorem width_treeDivisor (w : Weights) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (s : Seam) (i : Fin n) :
    width w (treeDivisor w T s) i = 2 := by
  unfold width treeDivisor
  rw [width_smul_H]
  ring

/-- The graph of a tree matrix. -/
def treeGraph {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (hsym : ∀ i j, T i j = T j i) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ T i j ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (hsym : ∀ i j, T i j = T j i) :
    DecidableRel (treeGraph T hsym).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ T i j ≠ 0))

theorem upperEnergy_treeDivisor (w : Weights) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (s : Seam)
    (h1 : w.energy (-s) = 1) (h0 : w.energy 0 = 0) (i j : Fin n) :
    upperEnergy w (treeDivisor w T s) i j = if i < j ∧ T i j ≠ 0 then 1 else 0 := by
  unfold upperEnergy treeDivisor
  by_cases hij : i < j
  · rw [dif_pos hij]
    simp only
    by_cases hT : T i j ≠ 0
    · rw [if_pos hT, h1, if_pos ⟨hij, hT⟩]
    · rw [if_neg hT, h0, if_neg (fun h => hT h.2)]
  · rw [dif_neg hij, if_neg (fun h => hij h.1)]

theorem graph_treeDivisor (w : Weights) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (hsym : ∀ i j, T i j = T j i)
    (s : Seam) (h1 : w.energy (-s) = 1) (h0 : w.energy 0 = 0) :
    graph w (treeDivisor w T s) = treeGraph T hsym := by
  ext i j
  simp only [graph, treeGraph, upperEnergy_treeDivisor w T s h1 h0]
  constructor
  · rintro (h | h)
    · split_ifs at h with hc
      · exact ⟨ne_of_lt hc.1, hc.2⟩
      · exact absurd rfl h
    · split_ifs at h with hc
      · exact ⟨(ne_of_lt hc.1).symm, by rw [hsym]; exact hc.2⟩
      · exact absurd rfl h
  · rintro ⟨hne, hT⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; rw [if_pos ⟨hlt, hT⟩]; exact one_ne_zero
    · right; rw [if_pos ⟨hgt, by rw [hsym]; exact hT⟩]; exact one_ne_zero

/-- **The gluing matrix of a tree divisor is the tree's positive Cartan form.** -/
theorem rrMatrix_treeDivisor (w : Weights) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (hdiag : ∀ i, T i i = 2)
    (hoff : ∀ i j, i ≠ j → T i j = 0 ∨ T i j = 1) (hsym : ∀ i j, T i j = T j i)
    (s : Seam) (h1 : w.energy (-s) = 1) (h0 : w.energy 0 = 0) :
    rrMatrix w (treeDivisor w T s) = T.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [rrMatrix, Matrix.of_apply, Matrix.map_apply, upperEnergy_treeDivisor w T s h1 h0]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, width_treeDivisor, hdiag]
    norm_num
  · rw [if_neg hij]
    rcases hoff i j hij with h | h
    · have h' : T j i = 0 := by rw [← hsym]; exact h
      rw [if_neg (fun hc => hc.2 h), if_neg (fun hc => hc.2 h'), h]
      simp
    · have h' : T j i = 1 := by rw [← hsym]; exact h
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [if_pos ⟨hlt, by rw [h]; exact one_ne_zero⟩, if_neg (fun hc => absurd hc.1 (not_lt.mpr hlt.le)), h]
        simp
      · rw [if_neg (fun hc => absurd hc.1 (not_lt.mpr hgt.le)), if_pos ⟨hgt, by rw [h']; exact one_ne_zero⟩, h]
        simp

/-- **OpenAI's `χ` of axes glued along a tree is the determinant of the tree's form.** -/
theorem chi_treeDivisor {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (hdiag : ∀ i, T i i = 2) (hoff : ∀ i j, i ≠ j → T i j = 0 ∨ T i j = 1) (hsym : ∀ i j, T i j = T j i)
    (hacyc : (treeGraph T hsym).IsAcyclic) (s : Seam) (h1 : w.energy (-s) = 1) (h0 : w.energy 0 = 0) :
    chi R (treeDivisor w T s) = (T.det : ℝ) := by
  rw [hRR.forest (treeDivisor w T s) (by rw [graph_treeDivisor w T hsym s h1 h0]; exact hacyc),
    rrMatrix_treeDivisor w T hdiag hoff hsym s h1 h0]
  exact (RingHom.map_det (Int.castRingHom ℝ) T).symm

/-! ## `E₈` and `D₄` -/

/-- Mathlib's `E₈` with its signs made `+`: the tree's positive Cartan form. -/
def absE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, 1, 0, 0, 0, 0, 0; 0, 2, 0, 1, 0, 0, 0, 0; 1, 0, 2, 1, 0, 0, 0, 0; 0, 1, 1, 2, 1, 0, 0, 0;
     0, 0, 0, 1, 2, 1, 0, 0; 0, 0, 0, 0, 1, 2, 1, 0; 0, 0, 0, 0, 0, 1, 2, 1; 0, 0, 0, 0, 0, 0, 1, 2]

theorem absE8_eq_abs : ∀ i j, absE8 i j = |CartanMatrix.E₈ i j| := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

theorem absE8_det : absE8.det = 1 := by simp only [absE8, norm_det]

theorem absE8_sym : ∀ i j, absE8 i j = absE8 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem absE8_isTree : (treeGraph absE8 absE8_sym).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have adj : ∀ i j : Fin 8, i ≠ j ∧ absE8 i j ≠ 0 → (treeGraph absE8 absE8_sym).Adj i j := fun i j h => h
    have r : ∀ i : Fin 8, (treeGraph absE8 absE8_sym).Reachable i 3 := by
      have a23 := (adj 2 3 (by decide)).reachable
      have a02 := (adj 0 2 (by decide)).reachable
      have a13 := (adj 1 3 (by decide)).reachable
      have a43 := (adj 4 3 (by decide)).reachable
      have a54 := (adj 5 4 (by decide)).reachable
      have a65 := (adj 6 5 (by decide)).reachable
      have a76 := (adj 7 6 (by decide)).reachable
      intro i
      fin_cases i
      · exact a02.trans a23
      · exact a13
      · exact a23
      · exact SimpleGraph.Reachable.refl _
      · exact a43
      · exact a54.trans a43
      · exact a65.trans (a54.trans a43)
      · exact a76.trans (a65.trans (a54.trans a43))
    exact ⟨fun u v => (r u).trans (r v).symm⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide

/-- Mathlib's `D₄` with its signs made `+`: the star with centre `1` and legs `0, 2, 3`. -/
def absD4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 1, 0, 0; 1, 2, 1, 1; 0, 1, 2, 0; 0, 1, 0, 2]

theorem absD4_eq_abs : ∀ i j, absD4 i j = |CartanMatrix.D 4 i j| := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

theorem absD4_det : absD4.det = 4 := by simp only [absD4, norm_det]

theorem absD4_sym : ∀ i j, absD4 i j = absD4 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem absD4_isTree : (treeGraph absD4 absD4_sym).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have adj : ∀ i j : Fin 4, i ≠ j ∧ absD4 i j ≠ 0 → (treeGraph absD4 absD4_sym).Adj i j := fun i j h => h
    have r : ∀ i : Fin 4, (treeGraph absD4 absD4_sym).Reachable i 1 := by
      intro i
      fin_cases i
      · exact (adj 0 1 (by decide)).reachable
      · exact SimpleGraph.Reachable.refl _
      · exact (adj 2 1 (by decide)).reachable
      · exact (adj 3 1 (by decide)).reachable
    exact ⟨fun u v => (r u).trans (r v).symm⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide

theorem cartanD4_det : (CartanMatrix.D 4).det = 4 := by
  have : CartanMatrix.D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]
  simp only [norm_det]

/-- **Eight axes glued along the `E₈` tree by unit seams, all widths `2`: `χ = 1`**, the determinant of `E₈`. -/
theorem chi_E8_tree {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) (hZ : Spectral.Zeta w R) :
    ∃ D : Divisor 8, graph w D = treeGraph absE8 absE8_sym ∧ (∀ i, width w D i = 2) ∧
      chi R D = 1 ∧ chi R D = (CartanMatrix.E₈.det : ℝ) := by
  obtain ⟨s, hs⟩ := exists_unit_seam hRR hZ
  have h0 := energy_zero hRR hZ
  have hoff : ∀ i j, i ≠ j → absE8 i j = 0 ∨ absE8 i j = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdiag : ∀ i, absE8 i i = 2 := by intro i; fin_cases i <;> rfl
  have hchi := chi_treeDivisor hRR absE8 hdiag hoff absE8_sym absE8_isTree.isAcyclic s hs h0
  rw [absE8_det] at hchi
  refine ⟨treeDivisor w absE8 s, graph_treeDivisor w absE8 absE8_sym s hs h0, width_treeDivisor w absE8 s,
    by norm_num [hchi], by norm_num [hchi, CartanMatrix.E₈_det]⟩

/-- **Four axes glued along the `D₄` star by unit seams, all widths `2`: `χ = 4`**, the determinant of `D₄`, the star
of the `Gr(3, 6)` seed whose three legs triality turns. -/
theorem chi_D4_star {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) (hZ : Spectral.Zeta w R) :
    ∃ D : Divisor 4, graph w D = treeGraph absD4 absD4_sym ∧ (∀ i, width w D i = 2) ∧
      chi R D = 4 ∧ chi R D = ((CartanMatrix.D 4).det : ℝ) := by
  obtain ⟨s, hs⟩ := exists_unit_seam hRR hZ
  have h0 := energy_zero hRR hZ
  have hoff : ∀ i j, i ≠ j → absD4 i j = 0 ∨ absD4 i j = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdiag : ∀ i, absD4 i i = 2 := by intro i; fin_cases i <;> rfl
  have hchi := chi_treeDivisor hRR absD4 hdiag hoff absD4_sym absD4_isTree.isAcyclic s hs h0
  rw [absD4_det] at hchi
  refine ⟨treeDivisor w absD4 s, graph_treeDivisor w absD4 absD4_sym s hs h0, width_treeDivisor w absD4 s,
    by norm_num [hchi], by norm_num [hchi, cartanD4_det]⟩

/-! ## The Grassmannian side -/

/-- **The `Gr(3, 8)` seed form has determinant `1`**: `A38 = P38ᵀ E₈ P38` with `P38` invertible over `ℤ` (`A38_E8`). -/
theorem det_A38 : RH.GrassmannCluster.A38.det = 1 := by
  obtain ⟨h1, h2⟩ := RH.GrassmannCluster.A38_E8
  have hP : RH.GrassmannCluster.P38.det * RH.GrassmannCluster.Q38.det = 1 := by
    rw [← Matrix.det_mul, h2, Matrix.det_one]
  rw [← h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, CartanMatrix.E₈_det, mul_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hP with h | h <;> rw [h] <;> norm_num

/-- **Each `Gr(3, 6)` half of the seed has determinant `4`**, that of `D₄` (`halves_D4`). -/
theorem det_half_A38 :
    (RH.GrassmannCluster.A38.submatrix RH.GrassmannCluster.leftV RH.GrassmannCluster.leftV).det = 4 ∧
      (RH.GrassmannCluster.A38.submatrix RH.GrassmannCluster.rightV RH.GrassmannCluster.rightV).det = 4 := by
  obtain ⟨hl, hr, hU⟩ := RH.GrassmannCluster.halves_D4
  have hP : RH.GrassmannCluster.UD.det * RH.GrassmannCluster.UDinv.det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  have key : (Matrix.transpose RH.GrassmannCluster.UD * CartanMatrix.D 4 * RH.GrassmannCluster.UD).det = 4 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, cartanD4_det]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hP with h | h <;> rw [h] <;> norm_num
  exact ⟨by rw [hl]; exact key, by rw [hr]; exact key⟩

/-- **OpenAI's `E₈`-glued divisor has the `χ` of the `Gr(3, 8)` seed form.** -/
theorem chi_E8_tree_eq_seed {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) (hZ : Spectral.Zeta w R) :
    ∃ D : Divisor 8, graph w D = treeGraph absE8 absE8_sym ∧ chi R D = (RH.GrassmannCluster.A38.det : ℝ) := by
  obtain ⟨D, hg, -, h1, -⟩ := chi_E8_tree hRR hZ
  exact ⟨D, hg, by norm_num [h1, det_A38]⟩

/-! ## Outright, with OpenAI's cohomology -/

theorem chi_E8_tree_sac :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧
      ∃ D : Divisor 8, graph w D = treeGraph absE8 absE8_sym ∧ (∀ i, width w D i = 2) ∧
        chi R D = 1 ∧ chi R D = (RH.GrassmannCluster.A38.det : ℝ) := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  obtain ⟨D, hg, hw, h1, -⟩ := chi_E8_tree hRR hZ
  exact ⟨w, A, i1, i2, R, hRR, D, hg, hw, h1, by norm_num [h1, det_A38]⟩

theorem chi_D4_star_sac :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧
      ∃ D : Divisor 4, graph w D = treeGraph absD4 absD4_sym ∧ (∀ i, width w D i = 2) ∧
        chi R D = 4 ∧
        chi R D = ((RH.GrassmannCluster.A38.submatrix RH.GrassmannCluster.leftV RH.GrassmannCluster.leftV).det : ℝ) := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  obtain ⟨D, hg, hw, h4, -⟩ := chi_D4_star hRR hZ
  exact ⟨w, A, i1, i2, R, hRR, D, hg, hw, h4, by norm_num [h4, det_half_A38.1]⟩

end RH.SyntheticRR
