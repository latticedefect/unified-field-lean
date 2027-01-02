import Vendor.Whole.Dec31.ThesisCh5.GraphTriple

/-!
# The network with something inside: the squares of the two Dirac operators add

Tom's chapter 5, §5.5.10: the network of supersingular curves is a finite geometry with a Dirac operator `𝒟` and a grading `γ`; its product with a second finite geometry of Dirac operator `F`, the one that is to carry the particles, has `D = 𝒟 ⊗ 1 + γ ⊗ F`.

**What the tree had**, used by name. The network's operator, its grading and its square (`RH.ThesisCh5.Triple.dirac`, `grading`, `grading_sq`, `grading_anticomm`, `dirac_sq`, `dstar_mul_incid`).

* **`product_sq`**: `D² = 𝒟² ⊗ 1 + 1 ⊗ F²`, for any `F`: the cross terms cancel because `𝒟` changes the sign of `γ`. `product_odd`: with a grading `χ` inside that `F` changes, `D` changes the sign of `γ ⊗ χ`.
* **`squares_add`**: a wave made of one of `𝒟²` at `s` and one of `F²` at `t` has `D²` at `s + t`.
* **`network_mass`**: a wave of the network with the Hecke value `λ`, and inside a wave with the mass squared `t`, has the energy squared `(q − λ) + t`. **`light_inside`**: for the wave that is the same everywhere, `λ = q`, nothing is left but `t`.

**What it teaches.** It is `E² = p² + m²` for the network: what a wave has from its place in the network and what it has from inside stand at right angles, and the grading is what makes them so. The network gives light nothing; any mass of it would have to come from inside.

**What it is not.** The Standard Model: no algebra, no representation and no `F` is chosen here. The chapter says itself that none follows from the network.

**Triviality check.** Two lines of algebra, and known for products of spectral triples (Connes).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.ProductTriple

open Matrix RH.ThesisCh5.Triple
open scoped Kronecker

section Product

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- **The Dirac operator of a product of two geometries.** -/
def product (D γ : Matrix m m R) (F : Matrix n n R) : Matrix (m × n) (m × n) R := D ⊗ₖ (1 : Matrix n n R) + γ ⊗ₖ F

/-- **Its square is the sum of the two squares.** -/
theorem product_sq {D γ : Matrix m m R} (F : Matrix n n R) (h1 : γ * γ = 1) (h2 : γ * D = -(D * γ)) :
    product D γ F * product D γ F = (D * D) ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ (F * F) := by
  have c : (D * γ) ⊗ₖ F + (γ * D) ⊗ₖ F = 0 := by rw [← add_kronecker, h2, add_neg_cancel, zero_kronecker]
  rw [product, add_mul, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, h1]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [show (D * D) ⊗ₖ (1 : Matrix n n R) + (D * γ) ⊗ₖ F + ((γ * D) ⊗ₖ F + (1 : Matrix m m R) ⊗ₖ (F * F)) =
    (D * D) ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ (F * F) + ((D * γ) ⊗ₖ F + (γ * D) ⊗ₖ F) by abel, c, add_zero]

/-- With a grading inside that `F` changes, the product changes the product of the gradings. -/
theorem product_odd {D γ : Matrix m m R} {F χ : Matrix n n R} (h2 : γ * D = -(D * γ)) (h3 : χ * F = -(F * χ)) :
    (γ ⊗ₖ χ) * product D γ F = -(product D γ F * (γ ⊗ₖ χ)) := by
  rw [product, mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, h2, h3]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kroneckerMap_apply]; ring

/-- A wave made of two. -/
def both (v : m → R) (w : n → R) : m × n → R := fun p => v p.1 * w p.2

theorem kron_both (A : Matrix m m R) (C : Matrix n n R) (v : m → R) (w : n → R) : (A ⊗ₖ C) *ᵥ both v w = both (A *ᵥ v) (C *ᵥ w) := by
  ext ⟨i, k⟩
  simp only [mulVec, dotProduct, both, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- **The two squares add.** -/
theorem squares_add {D γ : Matrix m m R} {F : Matrix n n R} (h1 : γ * γ = 1) (h2 : γ * D = -(D * γ)) {s t : R} {v : m → R} {w : n → R}
    (hv : (D * D) *ᵥ v = s • v) (hw : (F * F) *ᵥ w = t • w) : (product D γ F * product D γ F) *ᵥ both v w = (s + t) • both v w := by
  rw [product_sq F h1 h2, add_mulVec, kron_both, kron_both, hv, hw, one_mulVec, one_mulVec]
  ext p
  simp [both]; ring

end Product

/-! ## The network -/

section Network

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **A wave of the network with something inside**: with the Hecke value `lam` at a place of `q` ways and the mass squared `t` inside, its energy squared is `(q − lam) + t`. -/
theorem network_mass {B : Matrix V V K} {m : V → K} {q lam t : K} (hm : ∀ i, m i ≠ 0) (hbal : ∀ i j, m i * B i j = m j * B j i) (hrow : ∀ i, ∑ j, B i j = q)
    {f : V → K} (hf : B *ᵥ f = lam • f) {F : Matrix n n K} {w : n → K} (hw : (F * F) *ᵥ w = t • w) :
    (product (dirac m B) grading F * product (dirac m B) grading F) *ᵥ both (Sum.elim f 0) w = ((q - lam) + t) • both (Sum.elim f 0) w := by
  refine squares_add grading_sq (grading_anticomm m B) ?_ hw
  rw [dirac_sq, dstar_mul_incid B m q hm hbal hrow, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, mulVec_zero, add_zero, sub_mulVec, smul_mulVec, one_mulVec, hf]
  ext (i | e)
  · simp [sub_mul]
  · simp

/-- **The wave that is the same everywhere has only what is inside.** -/
theorem light_inside {B : Matrix V V K} {m : V → K} {q t : K} (hm : ∀ i, m i ≠ 0) (hbal : ∀ i j, m i * B i j = m j * B j i) (hrow : ∀ i, ∑ j, B i j = q)
    {F : Matrix n n K} {w : n → K} (hw : (F * F) *ᵥ w = t • w) :
    (product (dirac m B) grading F * product (dirac m B) grading F) *ᵥ both (Sum.elim (fun _ => 1) 0) w = t • both (Sum.elim (fun _ => 1) 0) w := by
  have hf : B *ᵥ (fun _ => 1) = q • fun _ => 1 := by
    ext i; simp [mulVec, dotProduct, hrow]
  have h := network_mass hm hbal hrow hf hw
  rwa [sub_self, zero_add] at h

end Network

end RH.NightLight.ProductTriple

#print axioms RH.NightLight.ProductTriple.product_sq
#print axioms RH.NightLight.ProductTriple.product_odd
#print axioms RH.NightLight.ProductTriple.squares_add
#print axioms RH.NightLight.ProductTriple.network_mass
#print axioms RH.NightLight.ProductTriple.light_inside
