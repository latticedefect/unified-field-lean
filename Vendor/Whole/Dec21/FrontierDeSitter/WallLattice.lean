import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceForm
import Vendor.Whole.Dec18.TurokCmHartnollMp.ModularHole
import Vendor.Whole.Dec12.OpenaiErh.ConstructionE8
import Definitions.Def_RH_Lattice_Octavians

/-!
# The energies of the vacuum are roots of the eleven-dimensional billiard

Near a spacelike singularity eleven-dimensional supergravity is a billiard in the ten logarithmic scale factors, whose walls
are roots of `E₁₀` (Damour–Henneaux, arXiv:hep-th/0012172; Damour–Henneaux–Nicolai, arXiv:hep-th/0212256): the octonionic
rung of the ladder `ℝ, ℂ, ℍ, 𝕆` of `RH.SelbergHalf.ladder_axes`. A term of energy density `ρ` is the wall `w` with
`det g · ρ = e^{−2⟨w, β⟩}`, `L_i = e^{−β_i}`, and walls pair by `(w|w′) = ∑ wᵢw′ᵢ − (∑ w)(∑ w′)/9`. Here the ten
directions are three of space and the seven lengths `X, Y, U, V, F, W, Z` of De Luca–Silverstein–Torroba
(arXiv:2612.30255), and the terms are those of their reference energy (eq. 4.15).

* `energies_are_walls`: the wall of each energy term.
* `wall_gram`: the curvature and the four fluxes are vectors of norm 2, pairwise orthogonal, except that the curvature and
  the flux sourced by the five-planes pair to `−2`.
* `null_root`: the sum `δ` of those two is null, orthogonal to all five, and **the tension of the five-planes is `δ/2`**.
* `balance_parabolic`: two norm-2 walls that pair to `−2` have a parabolic product of reflections, whose hole
  (`RH.ModularHole`) is extremal. This is the balance that `RH.DeSitterWell.first_balance_extremal` finds at the edge.
* `split_gram`, `split_mem`, `split_span`: **the lattice of walls is `E₈ ⊕ U`**, with the record's `cartanE8` and `δ` in the plane
  `U`. `fluxes_in_E8`: the four fluxes are roots of that `E₈`, and the curvature is `δ` minus the sourced flux.
* `flux_words`: on the cube whose points are space and the seven lengths, the four fluxes are words of weight 4 of the
  record's code `RM(1, 3)` (`RH.OpenAIERH.Tensor.rmWord`), and they span the words that vanish at `Z`
  (`flux_words_span`). The pairs exchanged by the paper's glides are antipodes of the cube (`glide_pairs`).
* `stiff_direction`: the stiffest direction of the certified minimum, `RH.ReferenceWell.sV`, is the curvature wall minus
  the sourced-flux wall.

Why it is here: it puts the vacuum of `RH.ReferenceWell` on the octonionic rung of Hartnoll's ladder, and its energies on
the record's `E₈` and its code. That real roots are fluxes and null roots are branes is the proposal of
Brown–Ganor–Helfgott (arXiv:hep-th/0401053); here it is computed for this vacuum.
-/

set_option autoImplicit false

namespace RH.WallLattice

open Real

/-! ## 1. The walls of the energy terms -/

/-- The pairing of two walls: the inverse kinetic form of ten logarithmic scale factors. -/
def pair (a b : Fin 10 → ℚ) : ℚ := ∑ i, a i * b i - (∑ i, a i) * (∑ i, b i) / 9

/-- The curvature of the twisted torus, `(F/(XY))²`. -/
def wCurv : Fin 10 → ℚ := ![1, 1, 1, 0, 0, 1, 1, 2, 1, 1]
/-- The flux sourced by the five-planes, `1/(UVFZ)²`. -/
def wFlux : Fin 10 → ℚ := ![1, 1, 1, 1, 1, 0, 0, 0, 1, 0]
/-- The three other fluxes, `1/(XVWZ)²`, `1/(YUWZ)²` and `1/(XYFZ)²`. -/
def wOne : Fin 10 → ℚ := ![1, 1, 1, 0, 1, 1, 0, 1, 0, 0]
def wTwo : Fin 10 → ℚ := ![1, 1, 1, 1, 0, 0, 1, 1, 0, 0]
def wThree : Fin 10 → ℚ := ![1, 1, 1, 0, 0, 1, 1, 0, 1, 0]
/-- The tension of the five-planes, `1/(XYUVZ)`. -/
def wTension : Fin 10 → ℚ := ![1, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 1, 1 / 2]
/-- The magnetic energy of the `E8` wall, `1/(Z(XU)²)`. -/
def wGauge : Fin 10 → ℚ := ![1, 1, 1, 0, 1, 0, 1, 1, 1, 1 / 2]

/-- The value of a wall on the logarithmic scale factors. -/
noncomputable def on (w : Fin 10 → ℚ) (b : Fin 10 → ℝ) : ℝ := ∑ i, (w i : ℝ) * b i

/-- **Each energy term is its wall**: with `L_i = e^{−β_i}` and `V` the product of the ten scale factors, `V²` times the
energy density is `e^{−2⟨w, β⟩}`. The directions are `0, 1, 2` for space and `3, …, 9` for `X, Y, U, V, F, W, Z`. -/
theorem energies_are_walls (b : Fin 10 → ℝ) (L : Fin 10 → ℝ) (hL : ∀ i, L i = exp (-b i)) :
    (∏ i, L i) ^ 2 * (L 7 / (L 3 * L 4)) ^ 2 = exp (-2 * on wCurv b) ∧
      (∏ i, L i) ^ 2 * (1 / (L 5 * L 6 * L 7 * L 9)) ^ 2 = exp (-2 * on wFlux b) ∧
      (∏ i, L i) ^ 2 * (1 / (L 3 * L 6 * L 8 * L 9)) ^ 2 = exp (-2 * on wOne b) ∧
      (∏ i, L i) ^ 2 * (1 / (L 4 * L 5 * L 8 * L 9)) ^ 2 = exp (-2 * on wTwo b) ∧
      (∏ i, L i) ^ 2 * (1 / (L 3 * L 4 * L 7 * L 9)) ^ 2 = exp (-2 * on wThree b) ∧
      (∏ i, L i) ^ 2 * (1 / (L 3 * L 4 * L 5 * L 6 * L 9)) = exp (-2 * on wTension b) ∧
      (∏ i, L i) ^ 2 * (1 / (L 9 * (L 3 * L 5) ^ 2)) = exp (-2 * on wGauge b) := by
  have hV : ∏ i, L i = exp (-(∑ i, b i)) := by
    simp only [hL, ← exp_sum, Finset.sum_neg_distrib]
  rw [hV]
  simp only [hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [one_div, ← exp_add, ← exp_sub, ← exp_neg, ← exp_nat_mul]
     congr 1
     simp only [on, Fin.sum_univ_succ, Fin.sum_univ_zero, wCurv, wFlux, wOne, wTwo, wThree, wTension, wGauge]
     simp
     ring)

/-! ## 2. The roots -/

/-- The five classical walls: curvature, sourced flux, and the three other fluxes. -/
def wall : Fin 5 → Fin 10 → ℚ := ![wCurv, wFlux, wOne, wTwo, wThree]

/-- The pairings of the classical walls. -/
def gram : Fin 5 → Fin 5 → ℚ :=
  ![![2, -2, 0, 0, 0], ![-2, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 2]]

/-- **The Gram matrix of the classical energies.** Each has norm 2; curvature and sourced flux pair to `−2`; all other
pairs are orthogonal. -/
theorem wall_gram : ∀ i j, pair (wall i) (wall j) = gram i j := by decide +kernel

/-- The null root of the five-planes. -/
def delta : Fin 10 → ℚ := ![2, 2, 2, 1, 1, 1, 1, 2, 2, 1]

/-- **The five-planes are a null root.** Curvature plus sourced flux is `δ`, which is null and orthogonal to all five
classical walls, and the tension of the five-planes is half of it. -/
theorem null_root : (∀ i, wCurv i + wFlux i = delta i) ∧ pair delta delta = 0 ∧ (∀ i, pair delta (wall i) = 0) ∧
    ∀ i, wTension i = delta i / 2 := by
  decide +kernel

/-- The magnetic energy of the `E8` wall has norm 1 and is orthogonal to the five-planes' null root. -/
theorem gauge_wall : pair wGauge wGauge = 1 ∧ pair delta wGauge = 0 := by decide +kernel

/-! ## 3. The balance is parabolic -/

/-- The product of the reflections in two norm-2 vectors that pair to `t`, on their plane, in the basis they form. -/
def twoReflections (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t ^ 2 - 1, t; -t, -1]

/-- It is that product: `s_α s_β α = (t² − 1)α − tβ` and `s_α s_β β = tα − β`, for `s_γ v = v − (v|γ)γ`. -/
theorem twoReflections_spec {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {α β : V} {t : ℝ}
    (ha : B α α = 2) (hb : B β β = 2) (h1 : B α β = t) (h2 : B β α = t) :
    (α - B α β • β) - B (α - B α β • β) α • α = (t ^ 2 - 1) • α + (-t) • β ∧
      (β - B β β • β) - B (β - B β β • β) α • α = t • α + (-1 : ℝ) • β := by
  constructor
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ha, h1, h2, smul_eq_mul]
    module
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hb, h2, smul_eq_mul]
    module

/-- **The balance of curvature and sourced flux is parabolic.** At `t = −2` the product of the two reflections has
determinant 1 and trace 2, is unipotent and not the identity, and its hole is extremal. -/
theorem balance_parabolic : (twoReflections (-2)).det = 1 ∧ (twoReflections (-2)).trace = 2 ∧
    (twoReflections (-2) - 1) ^ 2 = 0 ∧ twoReflections (-2) ≠ 1 ∧
    ∃ r₀ : ℝ, ∀ r, RH.HeckeHoles.kerrDelta ((twoReflections (-2)).trace / 4) (√1 / 2) r = (r - r₀) ^ 2 := by
  have ht : (twoReflections (-2)).trace = 2 := by
    rw [twoReflections, Matrix.trace_fin_two_of]; norm_num
  refine ⟨?_, ht, ?_, ?_, (RH.ModularHole.parabolic_iff _).1 (by rw [ht]; norm_num)⟩
  · rw [twoReflections, Matrix.det_fin_two_of]; norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoReflections, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [twoReflections] at this

/-- The trace of the product is `t² − 2`, so it is 2 exactly when the walls pair to `±2`. -/
theorem parabolic_pairing (t : ℝ) : (twoReflections t).trace = t ^ 2 - 2 ∧ ((twoReflections t).trace = 2 ↔ t ^ 2 = 4) := by
  have h : (twoReflections t).trace = t ^ 2 - 2 := by rw [twoReflections, Matrix.trace_fin_two_of]; ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor <;> intro h <;> linarith

/-! ## 4. The lattice of walls is `E₈ ⊕ U` -/

/-- Eight walls orthogonal to the five-planes' null root. -/
def simple : Fin 8 → Fin 10 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, -1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0, 1, 0], ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, -1], ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0]]

/-- The null root over the integers, and a second null vector that pairs with it to 1. -/
def deltaZ : Fin 10 → ℤ := ![2, 2, 2, 1, 1, 1, 1, 2, 2, 1]
def dual : Fin 10 → ℤ := ![-1, -2, -2, -1, -1, -1, -1, -1, -1, -1]

/-- The pairing on integral walls. -/
def pairZ (a b : Fin 10 → ℤ) : ℚ := pair (fun i => a i) (fun i => b i)

/-- **The Gram matrix is `E₈ ⊕ U`**, with the record's Cartan matrix. -/
theorem split_gram : (∀ i j, pairZ (simple i) (simple j) = RH.Connect.Octavians.cartanE8 i j) ∧
    (∀ i, pairZ deltaZ (simple i) = 0 ∧ pairZ dual (simple i) = 0) ∧
    pairZ deltaZ deltaZ = 0 ∧ pairZ dual dual = 0 ∧ pairZ deltaZ dual = 1 := by
  decide +kernel

/-- The ten vectors are in the lattice of walls, the integral vectors whose sum is a multiple of 3. -/
theorem split_mem : (∀ i, (3 : ℤ) ∣ ∑ j, simple i j) ∧ (3 : ℤ) ∣ ∑ j, deltaZ j ∧ (3 : ℤ) ∣ ∑ j, dual j := by
  decide +kernel

/-- **The ten vectors span the lattice of walls.** -/
theorem split_span (w : Fin 10 → ℤ) (h : (3 : ℤ) ∣ ∑ i, w i) : ∃ (c : Fin 8 → ℤ) (a b : ℤ),
    ∀ j, w j = ∑ i, c i * simple i j + a * deltaZ j + b * dual j := by
  obtain ⟨k, hk⟩ := h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hk
  simp at hk
  refine ⟨![(4) * w 0 + (5) * w 1 + (5) * w 2 + (2) * w 3 + (2) * w 4 + (2) * w 5 + (2) * w 6 + (3) * w 7 + (3) * w 8 + (2) * w 9 + (-10) * k,
    (5) * w 0 + (7) * w 1 + (8) * w 2 + (3) * w 3 + (3) * w 4 + (3) * w 5 + (3) * w 6 + (5) * w 7 + (5) * w 8 + (3) * w 9 + (-15) * k,
    (7) * w 0 + (10) * w 1 + (10) * w 2 + (4) * w 3 + (4) * w 4 + (4) * w 5 + (4) * w 6 + (7) * w 7 + (6) * w 8 + (4) * w 9 + (-20) * k,
    (10) * w 0 + (15) * w 1 + (15) * w 2 + (6) * w 3 + (6) * w 4 + (6) * w 5 + (6) * w 6 + (10) * w 7 + (10) * w 8 + (6) * w 9 + (-30) * k,
    (8) * w 0 + (12) * w 1 + (12) * w 2 + (5) * w 3 + (5) * w 4 + (4) * w 5 + (5) * w 6 + (8) * w 7 + (8) * w 8 + (5) * w 9 + (-24) * k,
    (6) * w 0 + (9) * w 1 + (9) * w 2 + (3) * w 3 + (4) * w 4 + (3) * w 5 + (4) * w 6 + (6) * w 7 + (6) * w 8 + (4) * w 9 + (-18) * k,
    (4) * w 0 + (6) * w 1 + (6) * w 2 + (2) * w 3 + (3) * w 4 + (2) * w 5 + (3) * w 6 + (4) * w 7 + (4) * w 8 + (2) * w 9 + (-12) * k,
    (2) * w 0 + (3) * w 1 + (3) * w 2 + (1) * w 3 + (2) * w 4 + (1) * w 5 + (1) * w 6 + (2) * w 7 + (2) * w 8 + (1) * w 9 + (-6) * k],
    (-1) * w 0 + (-2) * w 1 + (-2) * w 2 + (-1) * w 3 + (-1) * w 4 + (-1) * w 5 + (-1) * w 6 + (-1) * w 7 + (-1) * w 8 + (-1) * w 9 + (4) * k,
    (2) * w 0 + (2) * w 1 + (2) * w 2 + (1) * w 3 + (1) * w 4 + (1) * w 5 + (1) * w 6 + (2) * w 7 + (2) * w 8 + (1) * w 9 + (-5) * k, ?_⟩
  intro j
  fin_cases j <;> simp [Fin.sum_univ_succ, simple, deltaZ, dual] <;> omega

/-- The classical walls are in that lattice, and pair integrally there with even norms. -/
theorem walls_in_lattice : ∀ i, ∃ w : Fin 10 → ℤ, (∀ j, wall i j = w j) ∧ (3 : ℤ) ∣ ∑ j, w j := by
  intro i
  refine ⟨(![![1, 1, 1, 0, 0, 1, 1, 2, 1, 1], ![1, 1, 1, 1, 1, 0, 0, 0, 1, 0], ![1, 1, 1, 0, 1, 1, 0, 1, 0, 0],
    ![1, 1, 1, 1, 0, 0, 1, 1, 0, 0], ![1, 1, 1, 0, 0, 1, 1, 0, 1, 0]] : Fin 5 → Fin 10 → ℤ) i, ?_⟩
  revert i
  decide +kernel

/-- **The four fluxes are roots of that `E₈`**: integral combinations of the simple roots, with no part in `U`. The curvature
is the null root minus the sourced flux. -/
theorem fluxes_in_E8 :
    (∀ j, wFlux j = ∑ i, ((![1, 1, 1, 2, 2, 1, 1, 1] : Fin 8 → ℤ) i : ℚ) * simple i j) ∧
    (∀ j, wOne j = ∑ i, ((![1, 1, 2, 2, 1, 1, 1, 1] : Fin 8 → ℤ) i : ℚ) * simple i j) ∧
    (∀ j, wTwo j = ∑ i, ((![1, 1, 2, 2, 2, 1, 1, 0] : Fin 8 → ℤ) i : ℚ) * simple i j) ∧
    (∀ j, wThree j = ∑ i, ((![1, 1, 1, 2, 1, 1, 1, 0] : Fin 8 → ℤ) i : ℚ) * simple i j) ∧
    ∀ j, wCurv j = delta j - wFlux j := by
  decide +kernel

/-! ## 5. The fluxes are words of the record's code -/

/-- The points of the 3-bit cube as directions: `space, F, X, V, Y, U, W, Z`. -/
def cube : Fin 8 → Fin 10 := ![0, 7, 3, 6, 4, 5, 8, 9]

/-- The four fluxes, in the order sourced, `n₁`, `n₂`, `g`. -/
def fluxZ : Fin 4 → Fin 10 → ℤ :=
  ![![1, 1, 1, 1, 1, 0, 0, 0, 1, 0], ![1, 1, 1, 0, 1, 1, 0, 1, 0, 0], ![1, 1, 1, 1, 0, 0, 1, 1, 0, 0],
    ![1, 1, 1, 0, 0, 1, 1, 0, 1, 0]]

/-- The affine functions of the four fluxes on the cube: `1 + a`, `1 + b`, `1 + c`, `1 + a + b + c`. -/
def affine : Fin 4 → (Fin 3 → ZMod 2) × ZMod 2 := ![(![1, 0, 0], 1), (![0, 1, 0], 1), (![0, 0, 1], 1), (![1, 1, 1], 1)]

/-- **The fluxes are words of `RM(1, 3)`**, the extended Hamming code: on the cube each flux wall is the word of an affine
function, and it takes the value 1 at four points. -/
theorem flux_words : (∀ i x, ((fluxZ i (cube x) : ℤ) : ZMod 2) = RH.OpenAIERH.Tensor.rmWord (affine i) x) ∧
    ∀ i, ∑ x, fluxZ i (cube x) = 4 := by
  decide +kernel

/-- They span the words that vanish at `Z`: every flux threads the interval. -/
theorem flux_words_span : ∀ p : (Fin 3 → ZMod 2) × ZMod 2, RH.OpenAIERH.Tensor.rmWord p 7 = 0 ↔
    ∃ c : Fin 4 → ZMod 2, ∀ x, RH.OpenAIERH.Tensor.rmWord p x = ∑ i, c i * RH.OpenAIERH.Tensor.rmWord (affine i) x := by
  decide +kernel

/-- **The pairs of the paper's glides are antipodes of the cube**: `(X, U)`, `(Y, V)`, `(F, W)`, and space with `Z`. -/
theorem glide_pairs : (cube 2, cube (7 - 2)) = (3, 5) ∧ (cube 4, cube (7 - 4)) = (4, 6) ∧ (cube 1, cube (7 - 1)) = (7, 8) ∧
    (cube 0, cube (7 - 0)) = (0, 9) := by
  decide

/-! ## 6. The certified minimum -/

/-- **The stiffest direction of the certified minimum is the difference of the two roots**: the logarithm of curvature scale
over flux density, `RH.ReferenceWell.sV`, is the curvature wall minus the sourced-flux wall. -/
theorem stiff_direction : ∀ i : Fin 7, RH.ReferenceWell.sV i.castSucc = wCurv (i.natAdd 3) - wFlux (i.natAdd 3) := by
  decide +kernel

end RH.WallLattice
