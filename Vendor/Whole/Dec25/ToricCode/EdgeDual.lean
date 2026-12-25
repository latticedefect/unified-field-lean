import Vendor.Whole.Dec25.ToricCode.EdgeCode

/-!
# The other side of the toric code: stars, the rule at the faces, and `[[2L², 2, L]]`

`Vendor.Whole.Dec25.ToricCode.EdgeCode` has one side of the code of the edges of `(ℤ/L)²`: the words that obey the rule at
every site, and among them the boundaries of the faces. Over `ℤ/2` those are the `Z` operators that commute with the vertex
checks, and the face checks. This file has the other side, the `X` operators: the words that obey the rule at every face
(`coCode`), and among them the stars of the sites (`stars`), the vertex checks. Everything is for every commutative ring `R`
and every `L ≥ 1`.

* `cobdy₀`, `cobdy₁`, `cobdy₁_cobdy₀`: the star of a word on the sites, the rule at a face (the word round its four edges),
  and "a star obeys the rule at every face".
* **`sum_cobdy₀_mul`**, **`sum_mul_bdy₂`**: the two sides are each other's transposes. The star is the transpose of the rule at
  the sites, and the rule at the faces is the transpose of the boundary of the faces. So the stars are orthogonal to
  `edgeCode` and the boundaries of the faces to `coCode` (`mem_edgeCode_iff_sum`, `mem_coCode_iff_sum`): every star check
  commutes with every face check.
* `dual`: a word turned a quarter, onto the edges that cross its edges. **`bdy₁_dual`**: the rule at the sites of the turned
  word is the rule at the faces of the word. `dual_cobdy₀`: a turned star is the boundary of a face. `weight_dual`: turning
  keeps the number of nonzero edges. This is the square lattice being its own dual.
* `coloopWord R μ`: the cut across the direction `μ`. `wind_eq_sum`: the winding of `EdgeCode` is the sum of a word against
  the cut. `loopSum ν`: the sum of a word round the loop `ν`; `loopSum_coloop`: a cut meets its own loop once and the other
  loop not at all, the pairing of the two sides.
* **`cocodeword_decomp`**, `mem_stars_iff`, **`cohomology`**: every word of `coCode` is a star plus its two loop sums times
  the two cuts, and `coCode` modulo the stars is `R²`.
* **`le_coweight`**, `coloopWord_weight`: a word of `coCode` that is not a star has at least `L` nonzero edges, and a cut has
  exactly `L`.
* **`toricCode_parameters`**: `[[2L², 2, L]]`. `2L²` edges; each side modulo its checks is `R²`; on each side a word that is
  not a check has at least `L` nonzero edges, and one has exactly `L`.

The statement is that of H. Zhou, *Toric and Surface Codes in Space and Time*, MIT 6.S980 Lecture 5 (2026-09-24), section 2,
there over `ℤ/2`. What it stands on: `EdgeCode`'s `mem_faces_of_wind_zero`, `windAt_eq_wind` and `le_weight`, carried to this
side by `dual`. In ym_gap's `ℤ/2` torus the same turn, in four dimensions, is `Z2Count.faceDual` and `d2T_eq_d1`
(`.lake/ym_gap/YMGap/Z2Count.lean`, not in this build).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

variable {R : Type} [CommRing R] {L : ℕ}

/-! ## Stars and the rule at a face -/

/-- The star of a word on the sites: on each edge, the value at the site it leaves less the value at the site it reaches.
The star of one site is `1` on the two edges that leave it and `-1` on the two that end there. -/
def cobdy₀ : (Site L → R) →ₗ[R] (Edge L → R) where
  toFun g e := if e.2 = 0 then g e.1 - g (e.1.1 + 1, e.1.2) else g e.1 - g (e.1.1, e.1.2 + 1)
  map_add' f g := by funext e; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a f := by funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem cobdy₀_zero (g : Site L → R) (a b : ZMod L) : cobdy₀ g ((a, b), 0) = g (a, b) - g (a + 1, b) := by
  simp [cobdy₀]

theorem cobdy₀_one (g : Site L → R) (a b : ZMod L) : cobdy₀ g ((a, b), 1) = g (a, b) - g (a, b + 1) := by
  simp [cobdy₀]

/-- The rule at a face: the word round the four edges of the face at `x`. -/
def cobdy₁ : (Edge L → R) →ₗ[R] (Site L → R) where
  toFun y x := y (x, 0) + y ((x.1 + 1, x.2), 1) - y ((x.1, x.2 + 1), 0) - y (x, 1)
  map_add' c d := by funext x; simp only [Pi.add_apply]; ring
  map_smul' a c := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem cobdy₁_apply (y : Edge L → R) (a b : ZMod L) :
    cobdy₁ y (a, b) = y ((a, b), 0) + y ((a + 1, b), 1) - y ((a, b + 1), 0) - y ((a, b), 1) := rfl

/-- **A star obeys the rule at every face.** -/
theorem cobdy₁_cobdy₀ (g : Site L → R) : cobdy₁ (cobdy₀ g) = 0 := by
  funext ⟨a, b⟩
  rw [cobdy₁_apply, cobdy₀_zero, cobdy₀_one, cobdy₀_zero, cobdy₀_one]
  simp only [Pi.zero_apply]; ring

/-- **The other side of the code**: the words that obey the rule at every face. -/
def coCode (R : Type) [CommRing R] (L : ℕ) : Submodule R (Edge L → R) := LinearMap.ker cobdy₁

/-- The words that are stars. -/
def stars (R : Type) [CommRing R] (L : ℕ) : Submodule R (Edge L → R) := LinearMap.range cobdy₀

theorem stars_le : stars R L ≤ coCode R L := by
  rintro _ ⟨g, rfl⟩; exact cobdy₁_cobdy₀ g

/-! ## The quarter turn -/

/-- A word turned a quarter: its value on an edge is, up to sign, the value of the word on the edge that crosses it. -/
def dual : (Edge L → R) →ₗ[R] (Edge L → R) where
  toFun y e := if e.2 = 0 then y ((e.1.1 + 1, e.1.2), 1) else -y ((e.1.1, e.1.2 + 1), 0)
  map_add' c d := by funext e; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a c := by funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem dual_zero (y : Edge L → R) (a b : ZMod L) : dual y ((a, b), 0) = y ((a + 1, b), 1) := by simp [dual]

theorem dual_one (y : Edge L → R) (a b : ZMod L) : dual y ((a, b), 1) = -y ((a, b + 1), 0) := by simp [dual]

/-- The turn back. -/
def undual : (Edge L → R) →ₗ[R] (Edge L → R) where
  toFun z e := if e.2 = 0 then -z ((e.1.1, e.1.2 - 1), 1) else z ((e.1.1 - 1, e.1.2), 0)
  map_add' c d := by funext e; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a c := by funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem undual_dual (y : Edge L → R) : undual (dual y) = y := by
  funext ⟨⟨a, b⟩, μ⟩
  fin_cases μ
  · show undual (dual y) ((a, b), 0) = y ((a, b), 0)
    simp [undual, dual]
  · show undual (dual y) ((a, b), 1) = y ((a, b), 1)
    simp [undual, dual]

theorem dual_injective : Function.Injective (dual : (Edge L → R) → (Edge L → R)) :=
  Function.LeftInverse.injective undual_dual

/-- **The rule at the sites of the turned word is the rule at the faces of the word.** -/
theorem bdy₁_dual (y : Edge L → R) : bdy₁ (dual y) = cobdy₁ y := by
  funext ⟨a, b⟩
  rw [bdy₁_apply, cobdy₁_apply, dual_zero, dual_zero, dual_one, dual_one]
  simp only [sub_add_cancel]; ring

/-- A turned star is the boundary of a word on the faces: the star of a site is the boundary of the face below and to
the left of it. -/
theorem dual_cobdy₀ (g : Site L → R) : dual (cobdy₀ g) = bdy₂ (fun x => -g (x.1 + 1, x.2 + 1)) := by
  funext ⟨⟨a, b⟩, μ⟩
  fin_cases μ
  · show dual (cobdy₀ g) ((a, b), 0) = bdy₂ (fun x => -g (x.1 + 1, x.2 + 1)) ((a, b), 0)
    rw [dual_zero, cobdy₀_one, bdy₂_zero]; simp only [sub_add_cancel]; ring
  · show dual (cobdy₀ g) ((a, b), 1) = bdy₂ (fun x => -g (x.1 + 1, x.2 + 1)) ((a, b), 1)
    rw [dual_one, cobdy₀_zero, bdy₂_one]; simp only [sub_add_cancel]; ring

/-- A word obeys the rule at the faces exactly when its turn obeys the rule at the sites. -/
theorem dual_mem_edgeCode {y : Edge L → R} : dual y ∈ edgeCode R L ↔ y ∈ coCode R L := by
  show bdy₁ (dual y) = 0 ↔ cobdy₁ y = 0
  rw [bdy₁_dual]

/-- A word is a star exactly when its turn is a boundary of faces. -/
theorem dual_mem_faces {y : Edge L → R} : dual y ∈ faces R L ↔ y ∈ stars R L := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x => -f (x.1 - 1, x.2 - 1), dual_injective ?_⟩
    rw [dual_cobdy₀, ← hf]
    congr 1
    funext x
    simp
  · rintro ⟨g, rfl⟩
    rw [dual_cobdy₀]; exact LinearMap.mem_range_self _ _

/-- The edge that crosses an edge. -/
def turn : Edge L ≃ Edge L where
  toFun e := if e.2 = 0 then ((e.1.1 + 1, e.1.2), 1) else ((e.1.1, e.1.2 + 1), 0)
  invFun e := if e.2 = 0 then ((e.1.1, e.1.2 - 1), 1) else ((e.1.1 - 1, e.1.2), 0)
  left_inv := by rintro ⟨⟨a, b⟩, μ⟩; fin_cases μ <;> simp
  right_inv := by rintro ⟨⟨a, b⟩, μ⟩; fin_cases μ <;> simp

theorem dual_ne_zero_iff (y : Edge L → R) (e : Edge L) : dual y e ≠ 0 ↔ y (turn e) ≠ 0 := by
  obtain ⟨⟨a, b⟩, μ⟩ := e
  fin_cases μ <;> simp [dual, turn]

variable [NeZero L]

/-- Turning keeps the number of nonzero edges. -/
theorem weight_dual [DecidableEq R] (y : Edge L → R) :
    (Finset.univ.filter fun e => dual y e ≠ 0).card = (Finset.univ.filter fun e => y e ≠ 0).card :=
  Finset.card_equiv turn fun e => by simp [dual_ne_zero_iff]

/-! ## The two sides are each other's transposes -/

/-- **The star is the transpose of the rule at the sites.** -/
theorem sum_cobdy₀_mul (g : Site L → R) (c : Edge L → R) : ∑ e, cobdy₀ g e * c e = ∑ x, g x * bdy₁ c x := by
  have h1 : ∑ a : ZMod L, ∑ b : ZMod L, g (a + 1, b) * c ((a, b), 0)
      = ∑ a : ZMod L, ∑ b : ZMod L, g (a, b) * c ((a - 1, b), 0) := by
    have := Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun a => ∑ b : ZMod L, g (a + 1, b) * c ((a, b), 0)
    simp only [Equiv.subRight_apply, sub_add_cancel] at this
    exact this.symm
  have h2 : ∑ a : ZMod L, ∑ b : ZMod L, g (a, b + 1) * c ((a, b), 1)
      = ∑ a : ZMod L, ∑ b : ZMod L, g (a, b) * c ((a, b - 1), 1) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have := Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun b => g (a, b + 1) * c ((a, b), 1)
    simp only [Equiv.subRight_apply, sub_add_cancel] at this
    exact this.symm
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [cobdy₀_zero, cobdy₀_one, bdy₁_apply, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linear_combination (-1 : R) * h1 - h2

/-- **The rule at the faces is the transpose of the boundary of the faces.** -/
theorem sum_mul_bdy₂ (y : Edge L → R) (f : Site L → R) : ∑ e, y e * bdy₂ f e = ∑ x, cobdy₁ y x * f x := by
  have k1 : ∑ a : ZMod L, ∑ b : ZMod L, y ((a, b), 0) * f (a, b - 1)
      = ∑ a : ZMod L, ∑ b : ZMod L, y ((a, b + 1), 0) * f (a, b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have := Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun b => y ((a, b + 1), 0) * f (a, b)
    simp only [Equiv.subRight_apply, sub_add_cancel] at this
    exact this
  have k2 : ∑ a : ZMod L, ∑ b : ZMod L, y ((a, b), 1) * f (a - 1, b)
      = ∑ a : ZMod L, ∑ b : ZMod L, y ((a + 1, b), 1) * f (a, b) := by
    have := Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun a => ∑ b : ZMod L, y ((a + 1, b), 1) * f (a, b)
    simp only [Equiv.subRight_apply, sub_add_cancel] at this
    exact this
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [bdy₂_zero, bdy₂_one, cobdy₁_apply, sub_mul, add_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linear_combination (-1 : R) * k1 + k2

/-- A word obeys the rule at every site exactly when it is orthogonal to every star. -/
theorem mem_edgeCode_iff_sum {c : Edge L → R} : c ∈ edgeCode R L ↔ ∀ g : Site L → R, ∑ e, cobdy₀ g e * c e = 0 := by
  constructor
  · intro hc g
    rw [sum_cobdy₀_mul, show bdy₁ c = 0 from hc]; simp
  · intro h
    show bdy₁ c = 0
    funext x
    have := h (Pi.single x 1)
    rw [sum_cobdy₀_mul] at this
    simpa [Pi.single_apply] using this

/-- A word obeys the rule at every face exactly when it is orthogonal to every boundary of faces. -/
theorem mem_coCode_iff_sum {y : Edge L → R} : y ∈ coCode R L ↔ ∀ f : Site L → R, ∑ e, y e * bdy₂ f e = 0 := by
  constructor
  · intro hy f
    rw [sum_mul_bdy₂, show cobdy₁ y = 0 from hy]; simp
  · intro h
    show cobdy₁ y = 0
    funext x
    have := h (Pi.single x 1)
    rw [sum_mul_bdy₂] at this
    simpa [Pi.single_apply] using this

/-! ## The two cuts, and the sums round the two loops -/

/-- The cut across the direction `μ`: the edges along `μ` that leave the sites at the origin of `μ`. -/
def coloopWord (R : Type) [CommRing R] (μ : Fin 2) : Edge L → R := fun e =>
  if e.2 = μ ∧ along μ e.1 = 0 then 1 else 0

omit [NeZero L] in
/-- **A cut obeys the rule at every face.** -/
theorem coloopWord_mem (μ : Fin 2) : coloopWord R μ ∈ coCode R L := by
  show cobdy₁ (coloopWord R μ) = 0
  funext ⟨a, b⟩
  rw [cobdy₁_apply]
  fin_cases μ <;> simp [coloopWord]

/-- **The winding of a word is its sum against the cut.** -/
theorem wind_eq_sum (μ : Fin 2) (c : Edge L → R) : wind μ c = ∑ e, coloopWord R μ e * c e := by
  show windAt μ 0 c = ∑ e, coloopWord R μ e * c e
  rw [windAt_apply, Fintype.sum_prod_type (f := fun e : Edge L => coloopWord R μ e * c e)]
  refine Finset.sum_congr rfl fun x _ => ?_
  fin_cases μ <;> simp [coloopWord, Fin.sum_univ_two]

/-- The sum of a word round the loop along `ν`. -/
def loopSum (ν : Fin 2) : (Edge L → R) →ₗ[R] R := ∑ e : Edge L, (loopWord R ν e) • LinearMap.proj e

theorem loopSum_apply (ν : Fin 2) (y : Edge L → R) : loopSum ν y = ∑ e, loopWord R ν e * y e := by
  simp only [loopSum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

theorem loopSum_zero_dir (y : Edge L → R) : loopSum 0 y = ∑ a, y ((a, 0), 0) := by
  rw [loopSum_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [loopWord, Fin.sum_univ_two]

theorem loopSum_one_dir (y : Edge L → R) : loopSum 1 y = ∑ b, y ((0, b), 1) := by
  rw [loopSum_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [loopWord, Fin.sum_univ_two]

/-- The winding along `0` of the turned word is the sum of the word round the loop along `1`. -/
theorem wind_zero_dual {y : Edge L → R} (hy : y ∈ coCode R L) : wind 0 (dual y) = loopSum 1 y := by
  rw [← windAt_eq_wind (dual_mem_edgeCode.2 hy) 0 (-1), windAt_zero_dir, loopSum_one_dir]
  simp only [dual_zero, neg_add_cancel]

/-- The winding along `1` of the turned word is minus the sum of the word round the loop along `0`. -/
theorem wind_one_dual {y : Edge L → R} (hy : y ∈ coCode R L) : wind 1 (dual y) = -loopSum 0 y := by
  rw [← windAt_eq_wind (dual_mem_edgeCode.2 hy) 1 (-1), windAt_one_dir, loopSum_zero_dir]
  simp only [dual_one, neg_add_cancel, Finset.sum_neg_distrib]

/-- A star sums to zero round each loop. -/
theorem loopSum_stars {y : Edge L → R} (hy : y ∈ stars R L) (ν : Fin 2) : loopSum ν y = 0 := by
  obtain ⟨g, rfl⟩ := hy
  rw [loopSum_apply]
  simp only [mul_comm (loopWord R ν _)]
  rw [sum_cobdy₀_mul, show bdy₁ (loopWord R ν : Edge L → R) = 0 from loopWord_mem ν]
  simp

/-- **A cut meets its own loop once and the other loop not at all.** -/
theorem loopSum_coloop (ν μ : Fin 2) : loopSum ν (coloopWord R μ : Edge L → R) = if ν = μ then 1 else 0 := by
  fin_cases ν <;> fin_cases μ
  · show loopSum 0 (coloopWord R 0 : Edge L → R) = _
    rw [loopSum_zero_dir]; simp [coloopWord]
  · show loopSum 0 (coloopWord R 1 : Edge L → R) = _
    rw [loopSum_zero_dir]; simp [coloopWord]
  · show loopSum 1 (coloopWord R 0 : Edge L → R) = _
    rw [loopSum_one_dir]; simp [coloopWord]
  · show loopSum 1 (coloopWord R 1 : Edge L → R) = _
    rw [loopSum_one_dir]; simp [coloopWord]

/-! ## The code on this side -/

/-- A word that obeys the rule at every face and sums to zero round both loops is a star. -/
theorem mem_stars_of_loopSum_zero {y : Edge L → R} (hy : y ∈ coCode R L) (h0 : loopSum 0 y = 0)
    (h1 : loopSum 1 y = 0) : y ∈ stars R L :=
  dual_mem_faces.1 (mem_faces_of_wind_zero (dual_mem_edgeCode.2 hy) (by rw [wind_zero_dual hy, h1])
    (by rw [wind_one_dual hy, h0, neg_zero]))

theorem mem_stars_iff {y : Edge L → R} (hy : y ∈ coCode R L) : y ∈ stars R L ↔ ∀ ν, loopSum ν y = 0 :=
  ⟨fun h ν => loopSum_stars h ν, fun h => mem_stars_of_loopSum_zero hy (h 0) (h 1)⟩

/-- **Every word that obeys the rule at the faces is a star plus its two loop sums times the two cuts.** -/
theorem cocodeword_decomp {y : Edge L → R} (hy : y ∈ coCode R L) :
    y - ∑ μ, loopSum μ y • coloopWord R μ ∈ stars R L := by
  have hm : y - ∑ μ, loopSum μ y • coloopWord R μ ∈ coCode R L :=
    Submodule.sub_mem _ hy (Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (coloopWord_mem μ))
  have hw : ∀ ν, loopSum ν (y - ∑ μ, loopSum μ y • coloopWord R μ) = 0 := fun ν => by
    rw [map_sub, map_sum, Finset.sum_eq_single ν]
    · rw [map_smul, loopSum_coloop, if_pos rfl, smul_eq_mul, mul_one, sub_self]
    · intro μ _ hμ; rw [map_smul, loopSum_coloop, if_neg (Ne.symm hμ), smul_zero]
    · simp
  exact mem_stars_of_loopSum_zero hm (hw 0) (hw 1)

/-- The two loop sums of a word of `coCode`. -/
def loopMap (R : Type) [CommRing R] (L : ℕ) [NeZero L] : coCode R L →ₗ[R] (Fin 2 → R) :=
  (LinearMap.pi fun ν => loopSum ν) ∘ₗ (coCode R L).subtype

theorem loopMap_apply (y : coCode R L) (ν : Fin 2) : loopMap R L y ν = loopSum ν (y : Edge L → R) := rfl

theorem loopMap_surjective : Function.Surjective (loopMap R L) := fun a =>
  ⟨⟨∑ μ, a μ • coloopWord R μ, Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (coloopWord_mem μ)⟩, by
    funext ν
    rw [loopMap_apply]
    simp only [map_sum, map_smul, loopSum_coloop, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp⟩

theorem ker_loopMap : LinearMap.ker (loopMap R L) = (stars R L).comap (coCode R L).subtype := by
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_stars_iff y.2]
  constructor
  · intro h ν; exact congrFun h ν
  · intro h; funext ν; exact h ν

/-- **The other side modulo the stars is `R²`**, by the sums round the two loops. -/
def cohomology (R : Type) [CommRing R] (L : ℕ) [NeZero L] :
    (coCode R L ⧸ (stars R L).comap (coCode R L).subtype) ≃ₗ[R] (Fin 2 → R) :=
  (Submodule.quotEquivOfEq _ _ ker_loopMap.symm).trans ((loopMap R L).quotKerEquivOfSurjective loopMap_surjective)

/-- **The distance on this side.** A word that obeys the rule at every face and is not a star has at least `L` nonzero
edges: its turn is a codeword of `edgeCode` that is not a boundary of faces. -/
theorem le_coweight [DecidableEq R] {y : Edge L → R} (hy : y ∈ coCode R L) (h : y ∉ stars R L) :
    L ≤ (Finset.univ.filter fun e => y e ≠ 0).card := by
  rw [← weight_dual]
  exact le_weight (dual_mem_edgeCode.2 hy) fun h' => h (dual_mem_faces.1 h')

/-- The edge of the cut across `μ` at the place `a`. -/
def coloopEdge (μ : Fin 2) (a : ZMod L) : Edge L := (if μ = 0 then (0, a) else (a, 0), μ)

/-- **A cut has exactly `L` nonzero edges.** -/
theorem coloopWord_weight [Nontrivial R] [DecidableEq R] (μ : Fin 2) :
    (Finset.univ.filter fun e : Edge L => coloopWord R μ e ≠ 0).card = L := by
  have e : (Finset.univ.filter fun e : Edge L => coloopWord R μ e ≠ 0) = Finset.univ.image (coloopEdge μ) := by
    ext ⟨⟨a, b⟩, ν⟩
    fin_cases μ <;> fin_cases ν <;> simp [coloopWord, coloopEdge, eq_comm]
  rw [e, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
  intro a b h
  fin_cases μ <;> simpa [coloopEdge] using h

/-- A cut is not a star. -/
theorem coloopWord_not_mem_stars [Nontrivial R] (μ : Fin 2) : (coloopWord R μ : Edge L → R) ∉ stars R L := fun h => by
  have := loopSum_stars h μ
  rw [loopSum_coloop, if_pos rfl] at this
  exact one_ne_zero this

/-- **The toric code has parameters `[[2L², 2, L]]`.** `2L²` edges; each side modulo its checks is `R²`; on each side a word
that is not a check has at least `L` nonzero edges, and one has exactly `L`. -/
theorem toricCode_parameters [Nontrivial R] [DecidableEq R] :
    Fintype.card (Edge L) = 2 * L ^ 2 ∧
      Nonempty ((edgeCode R L ⧸ (faces R L).comap (edgeCode R L).subtype) ≃ₗ[R] (Fin 2 → R)) ∧
      Nonempty ((coCode R L ⧸ (stars R L).comap (coCode R L).subtype) ≃ₗ[R] (Fin 2 → R)) ∧
      (∀ c ∈ edgeCode R L, c ∉ faces R L → L ≤ (Finset.univ.filter fun e => c e ≠ 0).card) ∧
      (∀ y ∈ coCode R L, y ∉ stars R L → L ≤ (Finset.univ.filter fun e => y e ≠ 0).card) ∧
      (∃ c ∈ edgeCode R L, c ∉ faces R L ∧ (Finset.univ.filter fun e => c e ≠ 0).card = L) ∧
      ∃ y ∈ coCode R L, y ∉ stars R L ∧ (Finset.univ.filter fun e => y e ≠ 0).card = L :=
  ⟨card_edge, ⟨homology R L⟩, ⟨cohomology R L⟩, fun _ hc h => le_weight hc h, fun _ hy h => le_coweight hy h,
    ⟨loopWord R 0, loopWord_mem 0, loopWord_not_mem_faces 0, loopWord_weight 0⟩,
    coloopWord R 0, coloopWord_mem 0, coloopWord_not_mem_stars 0, coloopWord_weight 0⟩

end RH.ToricCode
