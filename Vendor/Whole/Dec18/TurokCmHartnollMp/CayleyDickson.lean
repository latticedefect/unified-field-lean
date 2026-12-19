import Vendor.Whole.Nov17.YmGapNewer.E8Block
import Vendor.Whole.Dec18.TurokCmHartnollMp.RungSeries

/-!
# The rungs as Cayley–Dickson doublings: the rules that change, and the tensor on the Galois side

The ladder `ℤ[i] ⊂` Hurwitz `⊂` octavians `⊂ …` doubles at each rung, `𝔸 ↦ 𝔸 ⊕ 𝔸ℓ`, and the gluing of the two copies
changes the algebra's rules. On the record's octavians (`YangMills.E8Block.Oct`, the product in eight coordinates):
* **Rank 4, Hurwitz quaternions**: the subalgebra on `1, e₁, e₂, e₃` is associative (`quat_assoc`) and not commutative,
  `e₁e₂ = e₃ = −e₂e₁` (`quat_not_comm`).
* **Rank 8, octavians**: alternative, `x(xy) = (xx)y` (`oct_alternative`), and not associative, `(e₁e₂)e₄ = e₇` while
  `e₁(e₂e₄) = −e₇` (`oct_not_assoc`).
* **Rank 16, the next doubling** (`Sed`, `sedMul`, the Cayley–Dickson double of `Oct`): not alternative
  (`sed_not_alternative`). This is the rung where the gluing breaks alternativity.

**The Galois side of a doubling is a tensor product.**
* The photon of rank `2m` is `[m]_p·(1 + p^{m−1})` (`photon_double`): the block `[m]` tensored with the two-dimensional
  Eisenstein block `1 ⊕ χ^{m−1}`, the weight of the theta series (`RH.Doubling`'s `ζ(w)ζ(w − m + 1)`). So its
  representation is a Kronecker product (`repAt_doubling`).
* Doubling again tensors with one more two-dimensional block: `[2ᵏ]_p = ∏_{j<k}(1 + p^{2ʲ})` (`bracket_two_pow`), and the
  photon of rank `2^{k+1}` is the tensor tower `(1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊗ ⋯ ⊗ (1 ⊕ χ^{2^{k−1}}) ⊗ (1 ⊕ χ^{2ᵏ−1})`
  (`repAt_tower`, `repAt_photon_tower`).
* Rank 4 is `(1 ⊕ χ) ⊗ (1 ⊕ χ)`, the quaternions' left and right actions. Rank 8 is
  `(1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊗ (1 ⊕ χ³)` (`photon_four`, `photon_eight`).
* At rank 16 the first cusp form enters, tensored with the quaternion rung's block: the rank-16 matter is
  `τ(p)(1 + p)(1 + p²) + p⁴[7]_p + p⁷`, i.e. `Δ ⊗ (1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊕ [7] ⊕ [1]` (`mu16_tensor`).
-/

set_option autoImplicit false

namespace RH.CayleyDickson

open YangMills.E8Block RH.GaloisBlocks RH.GluedGenus RH.ShtukaFamily RH.Rank24Ladder Finset

attribute [local instance 10000] instDecidableEqFin instDecidableEqProd

/-! ## 1. The rules: quaternions, octavians, and the next doubling -/

/-- The unit `eₖ` of the octavians. -/
def e (k : Fin 8) : Oct ℤ :=
  ⟨if k = 0 then 1 else 0, if k = 1 then 1 else 0, if k = 2 then 1 else 0, if k = 3 then 1 else 0,
    if k = 4 then 1 else 0, if k = 5 then 1 else 0, if k = 6 then 1 else 0, if k = 7 then 1 else 0⟩

/-- A quaternion inside the octavians: `a + b e₁ + c e₂ + d e₃`. -/
def quat {R : Type*} [CommRing R] (a b c d : R) : Oct R := ⟨a, b, c, d, 0, 0, 0, 0⟩

/-- **The Hurwitz rung is associative**: the quaternion subalgebra satisfies `(xy)z = x(yz)`. -/
theorem quat_assoc {R : Type*} [CommRing R] (a b c d a' b' c' d' a'' b'' c'' d'' : R) :
    Oct.mul (Oct.mul (quat a b c d) (quat a' b' c' d')) (quat a'' b'' c'' d'') =
      Oct.mul (quat a b c d) (Oct.mul (quat a' b' c' d') (quat a'' b'' c'' d'')) := by
  ext <;> simp only [Oct.mul, quat] <;> ring

/-- **The Hurwitz rung is not commutative**: `e₁e₂ = e₃ = −e₂e₁`. -/
theorem quat_not_comm : Oct.mul (e 1) (e 2) = e 3 ∧ Oct.mul (e 2) (e 1) = Oct.smul (-1) (e 3) := by
  constructor <;> ext <;> simp [Oct.mul, Oct.smul, e]

/-- **The octavian rung is alternative**: `x(xy) = (xx)y`. -/
theorem oct_alternative {R : Type*} [CommRing R] (x y : Oct R) :
    Oct.mul x (Oct.mul x y) = Oct.mul (Oct.mul x x) y := by
  ext <;> simp only [Oct.mul] <;> ring

/-- **The octavian rung is not associative**: `(e₁e₂)e₄ = e₇` and `e₁(e₂e₄) = −e₇`. -/
theorem oct_not_assoc : Oct.mul (Oct.mul (e 1) (e 2)) (e 4) = e 7 ∧
    Oct.mul (e 1) (Oct.mul (e 2) (e 4)) = Oct.smul (-1) (e 7) := by
  constructor <;> ext <;> simp [Oct.mul, Oct.smul, e]

/-- The next doubling: pairs of octavians. -/
structure Sed where
  a : Oct ℤ
  b : Oct ℤ

/-- Componentwise sum and difference of octavians. -/
def oadd (x y : Oct ℤ) : Oct ℤ :=
  ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3, x.x4 + y.x4, x.x5 + y.x5, x.x6 + y.x6, x.x7 + y.x7⟩

def osub (x y : Oct ℤ) : Oct ℤ :=
  ⟨x.x0 - y.x0, x.x1 - y.x1, x.x2 - y.x2, x.x3 - y.x3, x.x4 - y.x4, x.x5 - y.x5, x.x6 - y.x6, x.x7 - y.x7⟩

/-- **The Cayley–Dickson product** `(a, b)(c, d) = (ac − d̄b, da + bc̄)`. -/
def sedMul (x y : Sed) : Sed :=
  ⟨osub (Oct.mul x.a y.a) (Oct.mul (Oct.conj y.b) x.b), oadd (Oct.mul y.b x.a) (Oct.mul x.b (Oct.conj y.a))⟩

/-- **The doubling of the octavians is not alternative**: `x = (e₁, e₂)`, `y = (e₄, 0)` give `x(xy) ≠ (xx)y`. -/
theorem sed_not_alternative :
    sedMul ⟨e 1, e 2⟩ (sedMul ⟨e 1, e 2⟩ ⟨e 4, e 0⟩) ≠ sedMul (sedMul ⟨e 1, e 2⟩ ⟨e 1, e 2⟩) ⟨e 4, e 0⟩ := by
  intro h
  have hb := congrArg (fun s : Sed => s.b.x7) h
  simp [sedMul, oadd, osub, Oct.mul, Oct.conj, e] at hb

/-! ## 2. The Galois side: each doubling is a tensor product -/

/-- **The photon of rank `2(k + 1)` is `[k + 1]·(1 + x^k)`.** -/
theorem photon_double {R : Type*} [CommSemiring R] (k : ℕ) (x : R) :
    photonPoly (2 * (k + 1)) x = bracket (k + 1) x * (1 + x ^ k) := by
  have h1 : 2 * (k + 1) - 1 = (k + 1) + k := by omega
  have h2 : 2 * (k + 1) / 2 - 1 = k := by omega
  rw [photonPoly, h1, h2, sum_range_add, bracket, mul_add, mul_one, sum_mul,
    sum_range_succ' (fun j => x ^ j * x ^ k)]
  have hs : ∑ j ∈ range k, x ^ (k + 1 + j) = ∑ j ∈ range k, x ^ (j + 1) * x ^ k :=
    sum_congr rfl fun j _ => by rw [← pow_add]; ring_nf
  rw [hs, pow_zero, one_mul]
  ring

/-- **Doubling the bracket**: `[2ᵏ] = ∏_{j<k}(1 + x^{2ʲ})`. -/
theorem bracket_two_pow {R : Type*} [CommSemiring R] (x : R) :
    ∀ k : ℕ, bracket (2 ^ k) x = ∏ j ∈ range k, (1 + x ^ 2 ^ j)
  | 0 => by simp [bracket]
  | k + 1 => by
    rw [prod_range_succ, ← bracket_two_pow x k, bracket, bracket, pow_succ, mul_two, sum_range_add, mul_add,
      mul_one, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [← pow_add]; ring_nf

/-- **The doubling representation**: the photon of rank `2(k + 1)` as `diagCyc(0, …, k) ⊗ diagCyc(0, k)`. -/
theorem repAt_doubling (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    RepAt ℓ (Fin (k + 1) × Fin 2) (fun p => (photonCount (2 * (k + 1)) p : ℚ)) := by
  have h := repAt_kron ℓ (repAt_diagCyc ℓ (fun i : Fin (k + 1) => (i : ℕ))) (repAt_diagCyc ℓ ![0, k])
  refine repAt_congr ℓ h ∅ fun p _ _ => ?_
  rw [← photonPoly_natCast, photon_double, bracket, Fin.sum_univ_two, Fin.sum_univ_eq_sum_range (fun i => (p : ℚ) ^ i)]
  simp

/-- **The tensor tower**: `(1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊗ ⋯ ⊗ (1 ⊕ χ^{2^{k−1}})` on `Fin (2ᵏ)`, traces `∏_{j<k}(1 + p^{2ʲ})`. -/
theorem repAt_tower (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ k : ℕ, RepAt ℓ (Fin (2 ^ k)) (fun p => ∏ j ∈ range k, (1 + (p : ℚ) ^ 2 ^ j))
  | 0 => by
    simpa using repAt_trivial ℓ
  | k + 1 => by
    have h := repAt_kron ℓ (repAt_tower ℓ k) (repAt_diagCyc ℓ ![0, 2 ^ k])
    have h' := repAt_reindex ℓ (finProdFinEquiv.trans (finCongr (pow_succ 2 k).symm)) h
    refine repAt_congr ℓ h' ∅ fun p _ _ => ?_
    rw [prod_range_succ, Fin.sum_univ_two]
    simp

/-- **The photon of rank `2^{k+1}` is the tensor tower**, the last factor `1 ⊕ χ^{2ᵏ−1}`. -/
theorem repAt_photon_tower (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    RepAt ℓ (Fin (2 ^ k) × Fin 2) (fun p => (photonCount (2 ^ (k + 1)) p : ℚ)) := by
  have h := repAt_kron ℓ (repAt_tower ℓ k) (repAt_diagCyc ℓ ![0, 2 ^ k - 1])
  refine repAt_congr ℓ h ∅ fun p _ _ => ?_
  have hk : 2 ^ (k + 1) = 2 * (2 ^ k - 1 + 1) := by
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ]
    omega
  rw [← photonPoly_natCast, hk, photon_double, show 2 ^ k - 1 + 1 = 2 ^ k by
    have := Nat.one_le_two_pow (n := k); omega, bracket_two_pow, Fin.sum_univ_two]
  simp

/-- **Rank 4 is `(1 ⊕ χ) ⊗ (1 ⊕ χ)`**: the photon `(1 + p)²`, the quaternions' left and right actions. -/
theorem photon_four (p : ℕ) : (photonCount 4 p : ℚ) = (1 + p) * (1 + p) := by
  rw [← photonPoly_natCast, show 4 = 2 * (1 + 1) by norm_num, photon_double]
  simp [bracket, sum_range_succ]

/-- **Rank 8 is `(1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊗ (1 ⊕ χ³)`**: the octavian photon `(1 + p)(1 + p²)(1 + p³)`. -/
theorem photon_eight (p : ℕ) : (photonCount 8 p : ℚ) = (1 + p) * (1 + p ^ 2) * (1 + p ^ 3) := by
  rw [← photonPoly_natCast, show 8 = 2 * (3 + 1) by norm_num, photon_double]
  simp only [bracket, sum_range_succ, sum_range_zero]
  ring

/-- **At rank 16 the first cusp form enters tensored with the quaternion block**: the rank-16 matter is
`τ(p)(1 + p)(1 + p²) + p⁴[7] + p⁷`, i.e. `Δ ⊗ (1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊕ [7] ⊕ [1]`. -/
theorem mu16_tensor (p : ℕ) :
    RH.Rank16Holonomy.mu16 p = (RH.Rank16Holonomy.tau p : ℚ) * ((1 + p) * (1 + p ^ 2)) +
      (p : ℚ) ^ 4 * bracket 7 (p : ℚ) + (p : ℚ) ^ 7 := by
  simp only [RH.Rank16Holonomy.mu16, bracket, sum_range_succ, sum_range_zero]
  ring

/-! ## 3. The seam -/

/-- **The ladder as Cayley–Dickson doublings.**
- Hurwitz: associative, not commutative. Octavians: alternative, not associative. Their double: not alternative.
- On the Galois side each doubling is a tensor product with a two-dimensional block: the photon of rank `2(k + 1)` is
  `[k + 1] ⊗ (1 ⊕ χᵏ)`, `[2ᵏ]` is the tower `⊗_{j<k}(1 ⊕ χ^{2ʲ})`, and the rank-16 matter is
  `Δ ⊗ (1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊕ [7] ⊕ [1]`. -/
theorem cayley_dickson_ladder :
    (∀ (a b c d a' b' c' d' a'' b'' c'' d'' : ℤ),
      Oct.mul (Oct.mul (quat a b c d) (quat a' b' c' d')) (quat a'' b'' c'' d'') =
        Oct.mul (quat a b c d) (Oct.mul (quat a' b' c' d') (quat a'' b'' c'' d''))) ∧
      (Oct.mul (e 1) (e 2) = e 3 ∧ Oct.mul (e 2) (e 1) = Oct.smul (-1) (e 3)) ∧
      (∀ x y : Oct ℤ, Oct.mul x (Oct.mul x y) = Oct.mul (Oct.mul x x) y) ∧
      (Oct.mul (Oct.mul (e 1) (e 2)) (e 4) = e 7 ∧ Oct.mul (e 1) (Oct.mul (e 2) (e 4)) = Oct.smul (-1) (e 7)) ∧
      sedMul ⟨e 1, e 2⟩ (sedMul ⟨e 1, e 2⟩ ⟨e 4, e 0⟩) ≠ sedMul (sedMul ⟨e 1, e 2⟩ ⟨e 1, e 2⟩) ⟨e 4, e 0⟩ ∧
      (∀ (k : ℕ) (x : ℚ), photonPoly (2 * (k + 1)) x = bracket (k + 1) x * (1 + x ^ k)) ∧
      (∀ (x : ℚ) (k : ℕ), bracket (2 ^ k) x = ∏ j ∈ range k, (1 + x ^ 2 ^ j)) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ),
        RepAt ℓ (Fin (2 ^ k) × Fin 2) (fun p => (photonCount (2 ^ (k + 1)) p : ℚ))) :=
  ⟨fun a b c d a' b' c' d' a'' b'' c'' d'' => quat_assoc a b c d a' b' c' d' a'' b'' c'' d'', quat_not_comm,
    fun x y => oct_alternative x y, oct_not_assoc, sed_not_alternative, fun k x => photon_double k x,
    fun x k => bracket_two_pow x k, fun ℓ _ k => repAt_photon_tower ℓ k⟩

end RH.CayleyDickson
