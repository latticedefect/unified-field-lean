import Mathlib
import Vendor.Whole.Dec24.D16Rung.D16Neighbour

/-!
# The rank-16 neighbours at `p = 2`, from the lattices

Tom, 2026-12-24 (the next piece of the rank-16 rung after "Define the counts from the lattices, find a D16⁺-neighbour per
odd p"): the model `RH.GluedGenus.rank16` takes its table at `p = 2` from a measurement (`nbr16Two`). This file builds the
2-neighbours of `E8 ⊕ E8` and `D16⁺` from the lattices.

* **Quadratic forms over `𝔽₂`** (`quad_eq_char2`): `w ⬝ A w` depends only on the diagonal of `A` and on `A + Aᵀ`.
* **Certified bases** (`Cert`, `certH`, `certD`): for each lattice a basis `B` with Gram `G` (`B Bᵀ = 2G`, unimodular, even),
  checked in the kernel as in `RH.OpenAIERH.Tensor.constrA_iso`, so `L = ℤ¹⁶ B` and `L/2L = 𝔽₂¹⁶`, with the form
  `q(c) = ½ cᵀ G c mod 2` (`qbar`), and a change of basis `P` over `𝔽₂` carrying `q` to the hyperbolic form `u · v`.
* **Kneser's count at 2** (`card_lines2`): each lattice has `32895 = photonCount 16 2 = d16Neighbours 2` singular lines in
  `L/2L`, by `RH.ShtukaFamily.photonCount_isotropic` at `p = 2`.
* **The 2-neighbour of a line** (`Lv2`, `nbr2`, `IsLift2`): `L_v = {y ∈ L : 4 ∣ y · v}` (that is `½ y · v` even) and
  `L_v + ℤ v/2`, for a lift `v` of the line with `16 ∣ v · v`. Every singular line has one (`exists_lift2`), and the
  lattice does not depend on it (`nbr2_eq_of_lift`).
* **The counts at 2** (`count2`, `count2_row`): the singular lines of `L/2L` by whether their 2-neighbour is isometric to
  `E8 ⊕ E8`, with row sums `32895` for both lattices.
* **A `D16⁺` 2-neighbour of `E8 ⊕ E8`** (`d16_two_neighbour`): Hamming ⊕ Hamming and `d₁₆⁺` share a 7-dimensional subcode,
  so along `v = 2g`, `g` the `0/1` lift of the `d₁₆⁺` word `(0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0)`, the 2-neighbour of
  `E8 ⊕ E8` is Construction A of `d₁₆⁺` itself. So `count2 certH 1 ≥ 1`.
* **The walk at every prime, from the lattices** (`massGap_lattices_every_prime`): with the lattices' own counts at `2` and
  at every odd prime (`RH.D16Rung.genusNbr`), the rank-16 walk has the constants as its only vacuum and a positive gap at
  every prime, with no hypothesis.

The exact table at 2, `14670, 18225, 12870, 20025`, is `RH.D16Rung.TwoTable` (first row) and `RH.D16Rung.TwoTableD`
(second row, in the frame basis `certD` of `D16⁺`: rows `2f₀, s, f₀ + f₂, …, f₀ + f₁₅`). Not here: reciprocity.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.D16Rung

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.GluedGenus RH.Rank16Holonomy RH.ShtukaFamily

/-! ## 1. Quadratic forms over `𝔽₂` -/

/-- **Over `𝔽₂`, `w ⬝ A w` depends only on the diagonal of `A` and on `A + Aᵀ`.** -/
theorem quad_eq_char2 {n : ℕ} (A A' : Matrix (Fin n) (Fin n) (ZMod 2)) (hd : ∀ i, A i i = A' i i)
    (hs : A + Aᵀ = A' + A'ᵀ) (w : Fin n → ZMod 2) : w ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A' *ᵥ w) := by
  have key : ∀ a b c d : ZMod 2, a + b = c + d → a - c = b - d := by decide
  have hsym : ∀ i j, A i j - A' i j = A j i - A' j i := fun i j =>
    key _ _ _ _ (by simpa [Matrix.add_apply, Matrix.transpose_apply] using congrFun (congrFun hs i) j)
  set f : Fin n × Fin n → ZMod 2 := fun q => w q.1 * ((A q.1 q.2 - A' q.1 q.2) * w q.2) with hf
  have hz : ∑ q, f q = 0 := by
    refine Finset.sum_ninvolution Prod.swap (fun q => ?_) (fun q hq => ?_) (fun q => Finset.mem_univ _)
      (fun q => Prod.swap_swap q)
    · have : f q.swap = f q := by
        simp only [hf, Prod.fst_swap, Prod.snd_swap]
        rw [hsym q.2 q.1]
        ring
      rw [this]
      exact CharTwo.add_self_eq_zero _
    · intro heq
      apply hq
      have h12 : q.1 = q.2 := by
        have := congrArg Prod.fst heq
        simpa using this.symm
      simp only [hf, h12, hd, sub_self, zero_mul, mul_zero]
  have hdiff : w ⬝ᵥ (A *ᵥ w) - w ⬝ᵥ (A' *ᵥ w) = ∑ q, f q := by
    rw [Fintype.sum_prod_type]
    simp only [hf, dotProduct, mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  exact sub_eq_zero.1 (hdiff.trans hz)

/-! ## 2. The mod-2 form of a Gram matrix, and the hyperbolic form -/

/-- The upper half of a Gram matrix: `G = upZ G + (upZ G)ᵀ` for `G` symmetric with even diagonal. -/
def upZ (G : Matrix (Fin 16) (Fin 16) ℤ) : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j => if i < j then G i j else if i = j then G i i / 2 else 0

/-- `upZ G` mod 2. -/
def up2 (G : Matrix (Fin 16) (Fin 16) ℤ) : Matrix (Fin 16) (Fin 16) (ZMod 2) := (upZ G).map (Int.cast : ℤ → ZMod 2)

/-- The quadratic form `q(c) = ½ cᵀ G c mod 2` on `L/2L = 𝔽₂¹⁶`. -/
def qbar (G : Matrix (Fin 16) (Fin 16) ℤ) (c : Fin 16 → ZMod 2) : ZMod 2 := c ⬝ᵥ (up2 G *ᵥ c)

/-- The hyperbolic form `u · v` on `𝔽₂⁸ × 𝔽₂⁸`, as a matrix. -/
def Hm : Matrix (Fin 16) (Fin 16) (ZMod 2) := fun i j => if (j : ℕ) = i + 8 then 1 else 0

/-- The singular lines of `L/2L`: nonzero `c` with `q(c) = 0`. -/
def lines2 (G : Matrix (Fin 16) (Fin 16) ℤ) : Finset (Fin 16 → ZMod 2) := univ.filter fun c => c ≠ 0 ∧ qbar G c = 0

/-! ## 3. Certified bases -/


def BH : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0]

def GH : Matrix (Fin 16) (Fin 16) ℤ :=
  !![2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 1, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 2, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 2]

def GiH : Matrix (Fin 16) (Fin 16) ℤ :=
  !![2, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 2, -2, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -2, 4, 2, -3, -1, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 2, 2, -2, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, -3, -2, 4, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, -1, -1, 2, 2, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, -2, -1, 2, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 2, 1, -2, -1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -1, 1, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 4, 2, -3, -1, -2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 2, -2, -1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -3, -2, 4, 2, 2, -2;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 2, 2, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -2, -1, 2, 1, 2, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 1, -2, -1, -1, 2]

def WH : Matrix (Fin 16) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 1]

def PH : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0;
    0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]

def PiH : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1]

def BD : Matrix (Fin 16) (Fin 16) ℤ :=
  !![2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0;
    1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

def GD : Matrix (Fin 16) (Fin 16) ℤ :=
  !![4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2;
    1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1;
    2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1;
    2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1;
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1;
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1;
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1;
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1;
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1;
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]

def GiD : Matrix (Fin 16) (Fin 16) ℤ :=
  !![46, 13, -7, -7, -7, -7, -7, -7, -7, -7, -7, -7, -7, -7, -7, -7;
    13, 4, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2;
    -7, -2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    -7, -2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    -7, -2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    -7, -2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    -7, -2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    -7, -2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1;
    -7, -2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1;
    -7, -2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1;
    -7, -2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1;
    -7, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1;
    -7, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1;
    -7, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1;
    -7, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1;
    -7, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]

def WD : Matrix (Fin 16) (Fin 8) (ZMod 2) :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 1, 0, 1, 0, 1, 1;
    1, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 0, 0, 0, 0, 0;
    1, 1, 1, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 0, 0, 0;
    1, 1, 1, 1, 1, 0, 0, 0;
    1, 1, 1, 1, 1, 0, 0, 0;
    1, 1, 1, 1, 1, 1, 0, 0;
    1, 1, 1, 1, 1, 1, 0, 0;
    1, 1, 1, 1, 1, 1, 1, 0;
    1, 1, 1, 1, 1, 1, 1, 0]

def PD : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0;
    0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0;
    0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0;
    0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0;
    0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0]

def PiD : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  !![1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0;
    0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0;
    0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1;
    0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0]


/-- A certified basis of Construction A of `gen`: `L = ℤ¹⁶ B`, Gram `G` (`B Bᵀ = 2G`), and a change of basis `P` over `𝔽₂`
carrying `q(c) = ½ cᵀ G c` to the hyperbolic form. -/
structure Cert (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) where
  B : Matrix (Fin 16) (Fin 16) ℤ
  G : Matrix (Fin 16) (Fin 16) ℤ
  Gi : Matrix (Fin 16) (Fin 16) ℤ
  W : Matrix (Fin 16) (Fin 8) (ZMod 2)
  P : Matrix (Fin 16) (Fin 16) (ZMod 2)
  Pi : Matrix (Fin 16) (Fin 16) (ZMod 2)
  horth : gen * genᵀ = 0
  hW : B.map (Int.cast : ℤ → ZMod 2) = W * gen
  hgram : B * Bᵀ = (2 : ℤ) • G
  hinv : Gi * G = 1
  hrecon : Bᵀ * Gi * B = (2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)
  hU : G = upZ G + (upZ G)ᵀ
  hPPi : P * Pi = 1
  hPiP : Pi * P = 1
  hdiag : ∀ i, (Pᵀ * up2 G * P) i i = Hm i i
  hsym : Pᵀ * up2 G * P + (Pᵀ * up2 G * P)ᵀ = Hm + Hmᵀ
  hdbl : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y

namespace Cert

variable {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen)

theorem row_mem (i : Fin 16) : C.B i ∈ constrA gen := by
  show redN 16 (C.B i) ∈ rowCode gen
  refine mem_rowCode.2 ⟨C.W i, ?_⟩
  funext x
  have h := congrFun (congrFun C.hW i) x
  show (C.W * gen) i x = redN 16 (C.B i) x
  rw [← h]
  simp [redN]

theorem mem (c : Fin 16 → ℤ) : c ᵥ* C.B ∈ constrA gen := by
  have h : c ᵥ* C.B = ∑ i, c i • C.B i := by
    funext x
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [h]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (C.row_mem i) _

theorem dot (c c' : Fin 16 → ℤ) : (c ᵥ* C.B) ⬝ᵥ (c' ᵥ* C.B) = 2 * (c ⬝ᵥ (C.G *ᵥ c')) := by
  rw [← Matrix.mulVec_transpose C.B c', ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, C.hgram,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem surj {y : Fin 16 → ℤ} (hy : y ∈ constrA gen) : ∃ c : Fin 16 → ℤ, c ᵥ* C.B = y := by
  have hev : ∀ i, (2 : ℤ) ∣ (C.B *ᵥ y) i := fun i => constrA_even_dot gen C.horth (C.row_mem i) hy
  choose d hd using hev
  refine ⟨C.Gi *ᵥ d, ?_⟩
  have h2d : (2 : ℤ) • d = C.B *ᵥ y := by
    funext i
    simp [hd i]
  have key : (2 : ℤ) • (C.Bᵀ *ᵥ (C.Gi *ᵥ d)) = (2 : ℤ) • y := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, h2d, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      C.hrecon, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.mulVec_transpose]
  exact smul_right_injective (Fin 16 → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) key

theorem ev (C : Cert gen) {y y' : Fin 16 → ℤ} (hy : y ∈ constrA gen) (hy' : y' ∈ constrA gen) :
    (2 : ℤ) ∣ y ⬝ᵥ y' :=
  constrA_even_dot gen C.horth hy hy'

theorem G_symm : C.Gᵀ = C.G := by
  conv_rhs => rw [C.hU]
  conv_lhs => rw [C.hU]
  rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem form_two (c : Fin 16 → ℤ) : c ⬝ᵥ (C.G *ᵥ c) = 2 * (c ⬝ᵥ (upZ C.G *ᵥ c)) := by
  have h : c ⬝ᵥ ((upZ C.G)ᵀ *ᵥ c) = c ⬝ᵥ (upZ C.G *ᵥ c) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  conv_lhs => rw [C.hU]
  rw [Matrix.add_mulVec, dotProduct_add, h]
  ring

theorem qbar_cast (c : Fin 16 → ℤ) : ((c ⬝ᵥ (upZ C.G *ᵥ c) : ℤ) : ZMod 2) = qbar C.G (fun i => (c i : ZMod 2)) := by
  unfold qbar up2
  simp only [dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rfl

end Cert

/-- `(P w) ⬝ U (P w) = w ⬝ (Pᵀ U P) w`. -/
theorem pull_form (P U : Matrix (Fin 16) (Fin 16) (ZMod 2)) (w : Fin 16 → ZMod 2) :
    (P *ᵥ w) ⬝ᵥ (U *ᵥ (P *ᵥ w)) = w ⬝ᵥ ((Pᵀ * U * P) *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w Pᵀ (U *ᵥ (P *ᵥ w)),
    Matrix.vecMul_transpose]

theorem Hm_mulVec_castAdd (w : Fin 16 → ZMod 2) (i : Fin 8) : (Hm *ᵥ w) (Fin.castAdd 8 i) = w (Fin.natAdd 8 i) := by
  simp only [Hm, mulVec, dotProduct, Fin.val_castAdd]
  rw [Finset.sum_eq_single (Fin.natAdd 8 i)]
  · simp
  · intro j _ hj
    rw [if_neg, zero_mul]
    intro h
    apply hj
    ext
    simp only [Fin.val_natAdd]
    omega
  · simp

theorem Hm_mulVec_natAdd (w : Fin 16 → ZMod 2) (i : Fin 8) : (Hm *ᵥ w) (Fin.natAdd 8 i) = 0 := by
  simp only [Hm, mulVec, dotProduct, Fin.val_natAdd]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg, zero_mul]
  have := j.isLt
  omega

/-- `𝔽₂¹⁶ = 𝔽₂⁸ × 𝔽₂⁸`. -/
def splitE : (Fin 16 → ZMod 2) ≃ (Fin (7 + 1) → ZMod 2) × (Fin (7 + 1) → ZMod 2) where
  toFun w := (fun i => w (Fin.castAdd 8 i), fun i => w (Fin.natAdd 8 i))
  invFun uv := Fin.append uv.1 uv.2
  left_inv w := Fin.append_castAdd_natAdd
  right_inv uv := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Fin.append_left uv.1 uv.2 i
    · exact Fin.append_right uv.1 uv.2 i

theorem Hm_form (w : Fin 16 → ZMod 2) : w ⬝ᵥ (Hm *ᵥ w) = (splitE w).1 ⬝ᵥ (splitE w).2 := by
  show ∑ i : Fin (8 + 8), w i * (Hm *ᵥ w) i = _
  rw [Fin.sum_univ_add]
  simp only [Hm_mulVec_castAdd, Hm_mulVec_natAdd, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

/-- **The singular vectors of `q` number `32896`** for every certified basis. -/
theorem Cert.card_qbar {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) :
    ((univ : Finset (Fin 16 → ZMod 2)).filter fun c => qbar C.G c = 0).card = 32896 := by
  have hP : ∀ w, qbar C.G (C.P *ᵥ w) = w ⬝ᵥ (Hm *ᵥ w) := fun w => by
    rw [qbar, pull_form, quad_eq_char2 _ _ C.hdiag C.hsym]
  let e : (Fin 16 → ZMod 2) ≃ (Fin 16 → ZMod 2) :=
    { toFun := fun w => C.P *ᵥ w
      invFun := fun c => C.Pi *ᵥ c
      left_inv := fun w => by
        show C.Pi *ᵥ (C.P *ᵥ w) = w
        rw [Matrix.mulVec_mulVec, C.hPiP, Matrix.one_mulVec]
      right_inv := fun c => by
        show C.P *ᵥ (C.Pi *ᵥ c) = c
        rw [Matrix.mulVec_mulVec, C.hPPi, Matrix.one_mulVec] }
  have h1 : ((univ : Finset (Fin 16 → ZMod 2)).filter fun w => w ⬝ᵥ (Hm *ᵥ w) = 0).card =
      ((univ : Finset (Fin 16 → ZMod 2)).filter fun c => qbar C.G c = 0).card := by
    refine Finset.card_equiv e fun w => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show e w = C.P *ᵥ w from rfl, hP]
  have h2 : ((univ : Finset (Fin 16 → ZMod 2)).filter fun w => w ⬝ᵥ (Hm *ᵥ w) = 0).card =
      ((univ : Finset ((Fin (7 + 1) → ZMod 2) × (Fin (7 + 1) → ZMod 2))).filter fun v => v.1 ⬝ᵥ v.2 = 0).card := by
    refine Finset.card_equiv splitE fun w => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Hm_form]
  have h3 := photonCount_isotropic 2 7
  have h4 : photonCount (2 * (7 + 1)) 2 = 32895 := by decide
  rw [h4] at h3
  rw [← h1, h2]
  omega

/-- **Kneser's count at 2**: `32895 = d16Neighbours 2` singular lines in `L/2L`. -/
theorem Cert.card_lines2 {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) : (lines2 C.G).card = 32895 := by
  have he : lines2 C.G = ((univ : Finset (Fin 16 → ZMod 2)).filter fun c => qbar C.G c = 0).erase 0 := by
    ext x
    simp [lines2, and_comm]
  have h0 : (0 : Fin 16 → ZMod 2) ∈ (univ : Finset (Fin 16 → ZMod 2)).filter fun c => qbar C.G c = 0 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [qbar]⟩
  rw [he, Finset.card_erase_of_mem h0, C.card_qbar]

theorem d16Neighbours_two : d16Neighbours 2 = 32895 := by decide

/-! ## 4. The 2-neighbour of a line -/

/-- The `0/1` lift of a vector over `𝔽₂`. -/
def liftZ (c : Fin 16 → ZMod 2) : Fin 16 → ℤ := fun i => ((c i).val : ℤ)

theorem liftZ_mod (c : Fin 16 → ZMod 2) : (fun i => (liftZ c i : ZMod 2)) = c := by
  funext i
  simp [liftZ]

/-- `L_v = {y ∈ L : 4 ∣ y · v}`: `½ y · v` even. -/
def Lv2 (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) (v : Fin 16 → ℤ) : AddSubgroup (Fin 16 → ℤ) where
  carrier := {y | y ∈ constrA gen ∧ (4 : ℤ) ∣ y ⬝ᵥ v}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [add_dotProduct]; exact dvd_add ha' hb'⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [neg_dotProduct]; exact (dvd_neg).2 ha'⟩

/-- **The 2-neighbour along `v`**: `L_v + ℤ · v/2`. -/
def nbr2 (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) (v : Fin 16 → ℤ) : AddSubgroup (Fin 16 → ℚ) :=
  (Lv2 gen v).map (toQ 16) ⊔ AddSubgroup.zmultiples ((2 : ℚ)⁻¹ • toQ 16 v)

/-- `v` is an admissible lift of the line `c` of `L/2L`: `v ≡ c B mod 2L` and `16 ∣ v · v` (`½ v · v ≡ 0 mod 8`). -/
def IsLift2 {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (c : Fin 16 → ZMod 2) (v : Fin 16 → ℤ) : Prop :=
  (∃ z ∈ constrA gen, v = liftZ c ᵥ* C.B + (2 : ℤ) • z) ∧ (16 : ℤ) ∣ v ⬝ᵥ v

theorem IsLift2.mem {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} {C : Cert gen} {c : Fin 16 → ZMod 2}
    {v : Fin 16 → ℤ} (h : IsLift2 C c v) : v ∈ constrA gen := by
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := h
  exact add_mem (C.mem _) (AddSubgroup.zsmul_mem _ hz 2)

/-- **The 2-neighbour depends only on the line.** -/
theorem nbr2_le_of_lift {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} {C : Cert gen} {c : Fin 16 → ZMod 2}
    {v v' : Fin 16 → ℤ} (h : IsLift2 C c v) (h' : IsLift2 C c v') : nbr2 gen v' ≤ nbr2 gen v := by
  obtain ⟨⟨z, hz, hv⟩, hvv⟩ := h
  obtain ⟨⟨z', hz', hv'⟩, hvv'⟩ := h'
  set t := z' - z with ht
  have htm : t ∈ constrA gen := sub_mem hz' hz
  have hvt : v' = v + (2 : ℤ) • t := by rw [hv', hv, ht, smul_sub]; abel
  have hvL : v ∈ constrA gen := by rw [hv]; exact add_mem (C.mem _) (AddSubgroup.zsmul_mem _ hz 2)
  have hLv : Lv2 gen v' = Lv2 gen v := by
    ext y
    show (y ∈ constrA gen ∧ (4 : ℤ) ∣ y ⬝ᵥ v') ↔ (y ∈ constrA gen ∧ (4 : ℤ) ∣ y ⬝ᵥ v)
    refine and_congr_right fun hy => ?_
    rw [hvt, dotProduct_add, dotProduct_smul, smul_eq_mul]
    obtain ⟨s, hs⟩ := C.ev hy htm
    rw [hs, show (2 : ℤ) * (2 * s) = 4 * s by ring]
    exact ⟨fun h => by simpa using (dvd_sub h (dvd_mul_right 4 s)), fun h => dvd_add h (dvd_mul_right 4 s)⟩
  have htv : (4 : ℤ) ∣ t ⬝ᵥ v := by
    obtain ⟨a, ha⟩ := hvv
    obtain ⟨b, hb⟩ := hvv'
    obtain ⟨d, hd⟩ := C.hdbl t htm
    have hexp : v' ⬝ᵥ v' = v ⬝ᵥ v + 4 * (t ⬝ᵥ v) + 4 * (t ⬝ᵥ t) := by
      rw [hvt]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v t]
      ring
    have : 4 * (t ⬝ᵥ v) = 16 * b - 16 * a - 16 * d := by linear_combination hexp.symm + hb - ha - 4 * hd
    exact ⟨b - a - d, by linarith⟩
  refine sup_le ?_ ?_
  · rw [hLv]
    exact le_sup_left
  · rw [AddSubgroup.zmultiples_le]
    have hw : (2 : ℚ)⁻¹ • toQ 16 v' = (2 : ℚ)⁻¹ • toQ 16 v + toQ 16 t := by
      rw [hvt, map_add, map_zsmul, smul_add, ← Int.cast_smul_eq_zsmul ℚ (2 : ℤ), smul_smul]
      norm_num
    rw [hw]
    exact add_mem (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ ⟨htm, htv⟩))

theorem nbr2_eq_of_lift {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} {C : Cert gen} {c : Fin 16 → ZMod 2}
    {v v' : Fin 16 → ℤ} (h : IsLift2 C c v) (h' : IsLift2 C c v') : nbr2 gen v = nbr2 gen v' :=
  le_antisymm (nbr2_le_of_lift h' h) (nbr2_le_of_lift h h')



/-- **Every singular line of `L/2L` has an admissible lift.** -/
theorem Cert.exists_lift2 {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) {c : Fin 16 → ZMod 2}
    (hc : c ∈ lines2 C.G) : ∃ v, IsLift2 C c v := by
  simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  set ch := liftZ c with hch
  have hq : ((ch ⬝ᵥ (upZ C.G *ᵥ ch) : ℤ) : ZMod 2) = 0 := by rw [C.qbar_cast, hch, liftZ_mod]; exact hc.2
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hq
  have hx : (ch ᵥ* C.B) ⬝ᵥ (ch ᵥ* C.B) = 8 * m := by
    rw [C.dot, C.form_two]; push_cast at hm ⊢; rw [hm]; ring
  by_cases hm2 : (2 : ℤ) ∣ m
  · obtain ⟨a, ha⟩ := hm2
    exact ⟨ch ᵥ* C.B, ⟨0, zero_mem _, by simp [hch]⟩, ⟨a, by rw [hx, ha]; ring⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j, ¬ (2 : ℤ) ∣ (C.G *ᵥ ch) j := by
      by_contra hall
      push Not at hall
      choose d hd using hall
      have hGd : C.G *ᵥ ch = (2 : ℤ) • d := funext fun i => by rw [hd i]; rfl
      have hcd : ch = (2 : ℤ) • (C.Gi *ᵥ d) := by
        rw [← Matrix.mulVec_smul, ← hGd, Matrix.mulVec_mulVec, C.hinv, Matrix.one_mulVec]
      apply hc.1
      rw [← liftZ_mod c, ← hch, hcd]
      funext i
      simp [show (2 : ZMod 2) = 0 from rfl]
    set e : Fin 16 → ℤ := Pi.single j 1 with he
    refine ⟨ch ᵥ* C.B + (2 : ℤ) • (e ᵥ* C.B), ⟨e ᵥ* C.B, C.mem e, rfl⟩, ?_⟩
    have hxe : (ch ᵥ* C.B) ⬝ᵥ (e ᵥ* C.B) = 2 * (C.G *ᵥ ch) j := by
      rw [C.dot, he, Matrix.dotProduct_mulVec, dotProduct_single, mul_one, ← Matrix.vecMul_transpose, C.G_symm]
    have hee : (e ᵥ* C.B) ⬝ᵥ (e ᵥ* C.B) = 4 * (e ⬝ᵥ (upZ C.G *ᵥ e)) := by rw [C.dot, C.form_two]; ring
    have hexp : (ch ᵥ* C.B + (2 : ℤ) • (e ᵥ* C.B)) ⬝ᵥ (ch ᵥ* C.B + (2 : ℤ) • (e ᵥ* C.B)) =
        (ch ᵥ* C.B) ⬝ᵥ (ch ᵥ* C.B) + 4 * ((ch ᵥ* C.B) ⬝ᵥ (e ᵥ* C.B)) + 4 * ((e ᵥ* C.B) ⬝ᵥ (e ᵥ* C.B)) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (e ᵥ* C.B) (ch ᵥ* C.B)]
      ring
    rw [hexp, hx, hxe, hee]
    obtain ⟨a, ha⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, (C.G *ᵥ ch) j = 2 * b + 1 := ⟨(C.G *ᵥ ch) j / 2, by omega⟩
    exact ⟨a + b + 1 + e ⬝ᵥ (upZ C.G *ᵥ e), by rw [ha, hb]; ring⟩

/-! ## 5. The counts at 2 -/

/-- The 2-neighbour of the line `c` is isometric to `E8 ⊕ E8` (class `0`). -/
def Class2 {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (c : Fin 16 → ZMod 2) : Prop :=
  ∃ v, IsLift2 C c v ∧ IsIsom (nbr2 gen v) (latA H2)

/-- Class `j` at 2: `0` is `E8 ⊕ E8`, `1` not. -/
def InClass2 {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (c : Fin 16 → ZMod 2) (j : Fin 2) : Prop :=
  if j = 0 then Class2 C c else ¬ Class2 C c

open Classical in
/-- **The 2-neighbour counts from the lattice**: singular lines of `L/2L` by the class of their 2-neighbour. -/
noncomputable def count2 {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (j : Fin 2) : ℕ :=
  ((lines2 C.G).filter fun c => InClass2 C c j).card

/-- **Kneser's count at 2 for the lattices' own counts**: each row sums to `32895 = d16Neighbours 2`. -/
theorem count2_row {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) :
    count2 C 0 + count2 C 1 = d16Neighbours 2 := by
  classical
  rw [d16Neighbours_two, ← C.card_lines2]
  simp only [count2, InClass2, show (1 : Fin 2) ≠ 0 by decide, if_false]
  convert Finset.card_filter_add_card_filter_not (s := lines2 C.G) (fun c => Class2 C c) using 3
  simp


/-! ## 6. The two lattices, certified -/

theorem hW_H : BH.map (Int.cast : ℤ → ZMod 2) = WH * H2 := by decide +kernel
theorem hgram_H : BH * BHᵀ = (2 : ℤ) • GH := by decide +kernel
theorem hinv_H : GiH * GH = 1 := by decide +kernel
theorem hrecon_H : BHᵀ * GiH * BH = (2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by decide +kernel
theorem hU_H : GH = upZ GH + (upZ GH)ᵀ := by decide +kernel
theorem hPPi_H : PH * PiH = 1 := by decide +kernel
theorem hPiP_H : PiH * PH = 1 := by decide +kernel
theorem hdiag_H : ∀ i, (PHᵀ * up2 GH * PH) i i = Hm i i := by decide +kernel
theorem hsym_H : PHᵀ * up2 GH * PH + (PHᵀ * up2 GH * PH)ᵀ = Hm + Hmᵀ := by decide +kernel

theorem hW_D : BD.map (Int.cast : ℤ → ZMod 2) = WD * d16Gen := by decide +kernel
theorem hgram_D : BD * BDᵀ = (2 : ℤ) • GD := by decide +kernel
theorem hinv_D : GiD * GD = 1 := by decide +kernel
theorem hrecon_D : BDᵀ * GiD * BD = (2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by decide +kernel
theorem hU_D : GD = upZ GD + (upZ GD)ᵀ := by decide +kernel
theorem hPPi_D : PD * PiD = 1 := by decide +kernel
theorem hPiP_D : PiD * PD = 1 := by decide +kernel
theorem hdiag_D : ∀ i, (PDᵀ * up2 GD * PD) i i = Hm i i := by decide +kernel
theorem hsym_D : PDᵀ * up2 GD * PD + (PDᵀ * up2 GD * PD)ᵀ = Hm + Hmᵀ := by decide +kernel

/-- **`E8 ⊕ E8`, certified.** -/
def certH : Cert H2 where
  B := BH
  G := GH
  Gi := GiH
  W := WH
  P := PH
  Pi := PiH
  horth := hamPow_orth 2
  hW := hW_H
  hgram := hgram_H
  hinv := hinv_H
  hrecon := hrecon_H
  hU := hU_H
  hPPi := hPPi_H
  hPiP := hPiP_H
  hdiag := hdiag_H
  hsym := hsym_H
  hdbl := (hamPow_even_unimodular 2).2.1

/-- **`D16⁺`, certified.** -/
def certD : Cert d16Gen where
  B := BD
  G := GD
  Gi := GiD
  W := WD
  P := PD
  Pi := PiD
  horth := d16_orth
  hW := hW_D
  hgram := hgram_D
  hinv := hinv_D
  hrecon := hrecon_D
  hU := hU_D
  hPPi := hPPi_D
  hPiP := hPiP_D
  hdiag := hdiag_D
  hsym := hsym_D
  hdbl := d16_even_unimodular.2.1

/-! ## 7. A `D16⁺` 2-neighbour of `E8 ⊕ E8` -/

/-- The `0/1` lift of the `d₁₆⁺` word `(0,0,0,0,0,0,1,1,1,1,0,…,0)`, which is not a Hamming ⊕ Hamming word. -/
def g2 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]

/-- The lift `v = 2g`. -/
def v2 : Fin 16 → ℤ := (2 : ℤ) • g2

/-- Its line in `L/2L`, in the basis `BH`. -/
def c2 : Fin 16 → ZMod 2 := ![0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]

def d2 : Fin 16 → ℤ := ![0, 0, 1, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, -1, 0, -1]

theorem v2_eq : v2 = liftZ c2 ᵥ* BH + (2 : ℤ) • (d2 ᵥ* BH) := by decide +kernel

theorem c2_mem : c2 ∈ lines2 GH := by
  simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel

theorem lift_c2 : IsLift2 certH c2 v2 := ⟨⟨d2 ᵥ* BH, certH.mem d2, v2_eq⟩, ⟨1, by decide +kernel⟩⟩

/-- Hamming ⊕ Hamming in a basis adapted to `g`: the 7 common words with `d₁₆⁺`, then a word `h` with `h · g = 1`. -/
def KH : Matrix (Fin 8) (Fin 16) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1;
     0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1;
     0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `d₁₆⁺` in the adapted basis: the same 7 words, then `g`. -/
def KG : Matrix (Fin 8) (Fin 16) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1;
     0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1;
     0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]

def A4 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 0; 0, 1, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0]
def A5 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 1, 0, 1, 0, 0; 0, 1, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, 0, 0]
def A6 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 0, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0]
def A7 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 1; 0, 1, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 0; 0, 0, 0, 0, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 1, 0, 0, 0, 0]

theorem hKH : H2 = A4 * KH := by decide +kernel
theorem hKH' : KH = A5 * H2 := by decide +kernel
theorem hKG : d16Gen = A6 * KG := by decide +kernel
theorem hKG' : KG = A7 * d16Gen := by decide +kernel
theorem redN_g2 : redN 16 g2 = d16Gen 3 := by decide +kernel
theorem KH_g : KH *ᵥ d16Gen 3 = Pi.single 7 1 := by decide +kernel
theorem KG_g : KG *ᵥ d16Gen 3 = 0 := by decide +kernel
theorem KG_eq : KG = KH + vecMulVec (Pi.single 7 1) (KG 7 - KH 7) := by decide +kernel
theorem single7_KG : (Pi.single 7 1 : Fin 8 → ZMod 2) ᵥ* KG = d16Gen 3 := by decide +kernel
theorem single3_d16 : (Pi.single 3 1 : Fin 8 → ZMod 2) ᵥ* d16Gen = d16Gen 3 := by decide +kernel

theorem vecMul_KH_KG (b : Fin 8 → ZMod 2) (hb : b 7 = 0) : b ᵥ* KH = b ᵥ* KG := by
  rw [KG_eq, vecMul_add, vecMul_vecMulVec, dotProduct_single, hb, zero_mul, zero_smul, add_zero]

theorem dot_v2 (y : Fin 16 → ℤ) : y ⬝ᵥ v2 = 2 * (y ⬝ᵥ g2) := by
  rw [v2, dotProduct_smul, smul_eq_mul]

theorem two_dvd_g2_iff (y : Fin 16 → ℤ) : (2 : ℤ) ∣ y ⬝ᵥ g2 ↔ redN 16 y ⬝ᵥ d16Gen 3 = 0 := by
  rw [← redN_g2, ← redN_dot]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm

theorem half_v2 : (2 : ℚ)⁻¹ • toQ 16 v2 = toQ 16 g2 := by
  rw [v2, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  norm_num

theorem mem_Lv2_v2 {y : Fin 16 → ℤ} (h : ∃ b : Fin 8 → ZMod 2, b 7 = 0 ∧ redN 16 y = b ᵥ* KG) : y ∈ Lv2 H2 v2 := by
  obtain ⟨b, hb7, hb⟩ := h
  refine ⟨redN_toQ_mem.2 ?_, ?_⟩
  · rw [hb, ← vecMul_KH_KG b hb7, hKH', ← vecMul_vecMul]
    exact mem_rowCode.2 ⟨_, rfl⟩
  · rw [dot_v2]
    obtain ⟨t, ht⟩ := (two_dvd_g2_iff y).2 (by rw [hb, ← Matrix.dotProduct_mulVec, KG_g, dotProduct_zero])
    exact ⟨t, by rw [ht]; ring⟩

/-- **The 2-neighbour of `E8 ⊕ E8` along `v = 2g` is `D16⁺` itself.** -/
theorem nbr2_v2 : nbr2 H2 v2 = latA d16Gen := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, ⟨hy, hyv⟩, rfl⟩
      refine AddSubgroup.mem_map_of_mem _ (redN_toQ_mem.2 ?_)
      obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hy)
      have hb : redN 16 y = (a ᵥ* A4) ᵥ* KH := by rw [← ha, hKH, ← vecMul_vecMul]
      have h2 : (2 : ℤ) ∣ y ⬝ᵥ g2 := by
        obtain ⟨t, ht⟩ := hyv
        rw [dot_v2] at ht
        exact ⟨t, by linarith⟩
      have hb7 : (a ᵥ* A4) 7 = 0 := by
        have := (two_dvd_g2_iff y).1 h2
        rw [hb, ← Matrix.dotProduct_mulVec, KH_g, dotProduct_single, mul_one] at this
        exact this
      rw [hb, vecMul_KH_KG _ hb7, hKG', ← vecMul_vecMul]
      exact mem_rowCode.2 ⟨_, rfl⟩
    · rw [AddSubgroup.zmultiples_le, half_v2]
      refine AddSubgroup.mem_map_of_mem _ (redN_toQ_mem.2 ?_)
      rw [redN_g2]
      exact mem_rowCode.2 ⟨_, single3_d16⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hy)
    have hb : redN 16 y = (a ᵥ* A6) ᵥ* KG := by rw [← ha, hKG, ← vecMul_vecMul]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) ((a ᵥ* A6) 7) with h7 | h7
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ (mem_Lv2_v2 ⟨_, h7, hb⟩))
    · have hy' : y - g2 ∈ Lv2 H2 v2 := by
        refine mem_Lv2_v2 ⟨a ᵥ* A6 - Pi.single 7 1, by simp [h7], ?_⟩
        rw [map_sub, hb, redN_g2, sub_vecMul, single7_KG]
      have hsplit : toQ 16 y = toQ 16 (y - g2) + (2 : ℚ)⁻¹ • toQ 16 v2 := by
        rw [half_v2, ← map_add, sub_add_cancel]
      rw [hsplit]
      exact add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ hy'))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))

/-- **A `D16⁺` 2-neighbour of `E8 ⊕ E8`, from the lattices**: the line `c2` of `L/2L` is singular, `v = 2g` is a lift,
its 2-neighbour is Construction A of `d₁₆⁺`, and so the line is in class `1`. -/
theorem d16_two_neighbour :
    c2 ∈ lines2 certH.G ∧ IsLift2 certH c2 v2 ∧ nbr2 H2 v2 = latA d16Gen ∧ ¬ Class2 certH c2 := by
  refine ⟨c2_mem, lift_c2, nbr2_v2, ?_⟩
  rintro ⟨v', hv', hiso⟩
  rw [← nbr2_eq_of_lift lift_c2 hv', nbr2_v2] at hiso
  exact d16_not_e8e8 hiso

theorem count2_pos : 0 < count2 certH 1 := by
  classical
  obtain ⟨hc, -, -, hnot⟩ := d16_two_neighbour
  refine Finset.card_pos.2 ⟨c2, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨hc, ?_⟩
  simp only [InClass2, show (1 : Fin 2) ≠ 0 by decide, if_false]
  exact hnot

/-! ## 8. The walk at every prime -/

/-- The walk `H = N − T` of a `2 × 2` table. -/
def walkH (T : Fin 2 → Fin 2 → ℕ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (N : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) - Matrix.of fun i j => (T i j : ℚ)

/-- **The spectrum of a `2 × 2` walk with row sums `N`**: vacuum the constants, spectrum `{0, T₀₁ + T₁₀}`, the vacuum unique
once `T₀₁ + T₁₀ ≠ 0`. -/
theorem walk2 (T : Fin 2 → Fin 2 → ℕ) (N : ℕ) (h0 : T 0 0 + T 0 1 = N) (h1 : T 1 0 + T 1 1 = N) :
    (walkH T N) *ᵥ ![1, 1] = 0 ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (walkH T N) *ᵥ w = E • w → E = 0 ∨ E = (T 0 1 : ℚ) + T 1 0) ∧
    ((T 0 1 : ℚ) + T 1 0 ≠ 0 → ∀ w, (walkH T N) *ᵥ w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) := by
  have h0' : ((T 0 0 : ℕ) : ℚ) + T 0 1 = N := by exact_mod_cast h0
  have h1' : ((T 1 0 : ℕ) : ℚ) + T 1 1 = N := by exact_mod_cast h1
  have e00 : walkH T N 0 0 = T 0 1 := by simp [walkH]; linarith
  have e01 : walkH T N 0 1 = -(T 0 1 : ℚ) := by simp [walkH]
  have e10 : walkH T N 1 0 = -(T 1 0 : ℚ) := by simp [walkH]
  have e11 : walkH T N 1 1 = T 1 0 := by simp [walkH]; linarith
  refine ⟨?_, fun w hne E hE => ?_, fun hgap w => ⟨fun hH => ?_, ?_⟩⟩
  · funext i
    fin_cases i <;> simp [mulVec_fin2, e00, e01, e10, e11]
  · have f0 := congrFun hE 0
    have f1 := congrFun hE 1
    rw [mulVec_fin2, Pi.smul_apply, smul_eq_mul, e00, e01] at f0
    rw [mulVec_fin2, Pi.smul_apply, smul_eq_mul, e10, e11] at f1
    by_cases hd : w 0 = w 1
    · left
      have hw0 : w 0 ≠ 0 := by
        intro h
        apply hne
        funext i
        fin_cases i
        · simpa using h
        · simpa [← hd] using h
      have : E * w 0 = 0 := by rw [← hd] at f0; linarith
      exact (mul_eq_zero.1 this).resolve_right hw0
    · right
      have : (E - ((T 0 1 : ℚ) + T 1 0)) * (w 0 - w 1) = 0 := by linear_combination -f0 + f1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hd))
  · have f0 := congrFun hH 0
    have f1 := congrFun hH 1
    rw [mulVec_fin2, Pi.zero_apply, e00, e01] at f0
    rw [mulVec_fin2, Pi.zero_apply, e10, e11] at f1
    have : ((T 0 1 : ℚ) + T 1 0) * (w 0 - w 1) = 0 := by linear_combination f0 - f1
    have hd : w 0 = w 1 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hgap)
    refine ⟨w 0, funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp [hd]
  · rintro ⟨c, rfl⟩
    funext i
    fin_cases i <;> simp [mulVec_fin2, e00, e01, e10, e11]

/-- **The rank-16 neighbour table of the lattices at every prime**: at `2` the counts `count2` of `certH` and `certD`, at an
odd prime `RH.D16Rung.genusNbr`. -/
noncomputable def latNbr (p : ℕ) : Fin 2 → Fin 2 → ℕ :=
  if p = 2 then ![![count2 certH 0, count2 certH 1], ![count2 certD 0, count2 certD 1]] else genusNbr p

theorem latNbr_rows (p : ℕ) (hp : p.Prime) :
    latNbr p 0 0 + latNbr p 0 1 = d16Neighbours p ∧ latNbr p 1 0 + latNbr p 1 1 = d16Neighbours p := by
  by_cases h2 : p = 2
  · subst h2
    simp only [latNbr]
    exact ⟨count2_row certH, count2_row certD⟩
  · have : Fact p.Prime := ⟨hp⟩
    simp only [latNbr, if_neg h2]
    exact ⟨genusNbr_row p h2 0, genusNbr_row p h2 1⟩

theorem latNbr_pos (p : ℕ) (hp : p.Prime) : 0 < latNbr p 0 1 := by
  by_cases h2 : p = 2
  · subst h2
    simp only [latNbr]
    exact count2_pos
  · have : Fact p.Prime := ⟨hp⟩
    simp only [latNbr, if_neg h2]
    exact genusNbr_pos p h2

/-- **The mass gap of the rank-16 walk of the lattices, at every prime, with no hypothesis.** With the neighbour counts of
`E8 ⊕ E8` and `D16⁺` themselves at `p` (`latNbr p`), the walk `H_p = d16Neighbours p − T_p` has the constants as its only
vacuum, every other eigenvalue is the gap `a + b`, and the gap is positive. -/
theorem massGap_lattices_every_prime (p : ℕ) (hp : p.Prime) :
    (walkH (latNbr p) (d16Neighbours p)) *ᵥ ![1, 1] = 0 ∧
    (∀ w, (walkH (latNbr p) (d16Neighbours p)) *ᵥ w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (walkH (latNbr p) (d16Neighbours p)) *ᵥ w = E • w →
      E = 0 ∨ E = (latNbr p 0 1 : ℚ) + latNbr p 1 0) ∧
    0 < (latNbr p 0 1 : ℚ) + latNbr p 1 0 := by
  obtain ⟨h0, h1⟩ := latNbr_rows p hp
  obtain ⟨hv, hs, hk⟩ := walk2 (latNbr p) (d16Neighbours p) h0 h1
  have hpos : 0 < (latNbr p 0 1 : ℚ) + latNbr p 1 0 := by
    have : (0 : ℚ) < latNbr p 0 1 := by exact_mod_cast latNbr_pos p hp
    positivity
  exact ⟨hv, hk hpos.ne', hs, hpos⟩

end RH.D16Rung

#print axioms RH.D16Rung.quad_eq_char2
#print axioms RH.D16Rung.Cert.row_mem
#print axioms RH.D16Rung.Cert.mem
#print axioms RH.D16Rung.Cert.dot
#print axioms RH.D16Rung.Cert.surj
#print axioms RH.D16Rung.Cert.ev
#print axioms RH.D16Rung.Cert.G_symm
#print axioms RH.D16Rung.Cert.form_two
#print axioms RH.D16Rung.Cert.qbar_cast
#print axioms RH.D16Rung.pull_form
#print axioms RH.D16Rung.Hm_mulVec_castAdd
#print axioms RH.D16Rung.Hm_mulVec_natAdd
#print axioms RH.D16Rung.Hm_form
#print axioms RH.D16Rung.Cert.card_qbar
#print axioms RH.D16Rung.Cert.card_lines2
#print axioms RH.D16Rung.d16Neighbours_two
#print axioms RH.D16Rung.liftZ_mod
#print axioms RH.D16Rung.IsLift2.mem
#print axioms RH.D16Rung.nbr2_le_of_lift
#print axioms RH.D16Rung.nbr2_eq_of_lift
#print axioms RH.D16Rung.Cert.exists_lift2
#print axioms RH.D16Rung.count2_row
#print axioms RH.D16Rung.hW_H
#print axioms RH.D16Rung.hgram_H
#print axioms RH.D16Rung.hinv_H
#print axioms RH.D16Rung.hrecon_H
#print axioms RH.D16Rung.hU_H
#print axioms RH.D16Rung.hPPi_H
#print axioms RH.D16Rung.hPiP_H
#print axioms RH.D16Rung.hdiag_H
#print axioms RH.D16Rung.hsym_H
#print axioms RH.D16Rung.hW_D
#print axioms RH.D16Rung.hgram_D
#print axioms RH.D16Rung.hinv_D
#print axioms RH.D16Rung.hrecon_D
#print axioms RH.D16Rung.hU_D
#print axioms RH.D16Rung.hPPi_D
#print axioms RH.D16Rung.hPiP_D
#print axioms RH.D16Rung.hdiag_D
#print axioms RH.D16Rung.hsym_D
#print axioms RH.D16Rung.v2_eq
#print axioms RH.D16Rung.c2_mem
#print axioms RH.D16Rung.lift_c2
#print axioms RH.D16Rung.hKH
#print axioms RH.D16Rung.hKH
#print axioms RH.D16Rung.hKG
#print axioms RH.D16Rung.hKG
#print axioms RH.D16Rung.redN_g2
#print axioms RH.D16Rung.KH_g
#print axioms RH.D16Rung.KG_g
#print axioms RH.D16Rung.KG_eq
#print axioms RH.D16Rung.single7_KG
#print axioms RH.D16Rung.single3_d16
#print axioms RH.D16Rung.vecMul_KH_KG
#print axioms RH.D16Rung.dot_v2
#print axioms RH.D16Rung.two_dvd_g2_iff
#print axioms RH.D16Rung.half_v2
#print axioms RH.D16Rung.mem_Lv2_v2
#print axioms RH.D16Rung.nbr2_v2
#print axioms RH.D16Rung.d16_two_neighbour
#print axioms RH.D16Rung.count2_pos
#print axioms RH.D16Rung.walk2
#print axioms RH.D16Rung.latNbr_rows
#print axioms RH.D16Rung.latNbr_pos
#print axioms RH.D16Rung.massGap_lattices_every_prime
