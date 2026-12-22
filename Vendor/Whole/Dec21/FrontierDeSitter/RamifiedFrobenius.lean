import Vendor.Oct31.FLTAtkinLehner
import Vendor.Whole.Nov06.FltLaws.Order167
import Vendor.Whole.Dec18.TurokCmHartnollMp.SupersingularJ
import Mathlib.FieldTheory.Finite.Basic
import Vendor.Whole.Dec15.CdData.Families
import Vendor.Whole.Nov07.MaximalLam0

/-!
# The sheet swap is Frobenius at every ramified prime, and at 167 it is the Frobenius of `frob167`

`RH.FluxQuaternion.swap_frobenius` proves at the prime 2, on the Hurwitz order, that quaternion conjugation (the sheet
swap) and conjugation by `1 + i` (Atkin–Lehner) are both `q ↦ q²` modulo `1 + i`. Here the same statement is proved at
every prime.

* **Every order, every prime** (`star_frobenius`). Let `O` be a subring of a quaternion algebra `ℍ[ℚ, c₁, c₂]` with integral
  traces and norms, and `ρ : O → K` a ring map to a field of characteristic `p` whose kernel has traces in `pℤ`. Then
  `ρ(x̄) = ρ(x)^p` for every `x ∈ O`. The proof: `ρ x` is a root of `X² − tr(x) X + N(x)`, Frobenius permutes the roots
  (`frob_root`), and a root fixed by Frobenius lies in the prime field (`fixed_intCast`), where the trace condition gives
  `ρ x̄ = ρ x`.
* **The family `p = 4m + 3`** (`O1`, `resid`). On the tree's order `Λ₁ = ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` of
  `ℍ[ℚ, −1, −p]` (`RH.Thesis.Ricci.CMOrders.Lam1`), `resid` is a ring map onto `𝔽_p[i] = 𝔽_{p²}`
  (`resid_surjective`) whose kernel is FLT's ideal of norms divisible by `p`, the prime `jΛ₁` (`ker_resid`). The sheet swap
  is Frobenius (`family_star`), and so is Atkin–Lehner, conjugation by `j` with `j² = −p`: `j x = y j` with
  `ρ y = ρ x^p` (`family_atkinLehner`).
* **At 167** (`frob167_frobenius`). For `m = 41` the order is maximal (`RH.Order167.isMaximalOrder_Lam1_41`), its residue
  field at the prime above 167 is the field `𝔽₁₆₇[i]` of the record's fifteen supersingular `j`-invariants
  (`RH.SupersingularJ.F`), and the sheet swap and Atkin–Lehner act on it by `z ↦ z¹⁶⁷`, the map that is `frob167` on those
  `j`-invariants (`RH.SupersingularJ.frob_pow`).
* **The family `p = 3m + 2`, `p` odd** (`O0`, `resid0`). On the tree's order
  `Λ₀ = ℤ⟨1, (1 + i)/2, (j + k)/2, (i + k)/3⟩` of `ℍ[ℚ, −3, −p]` (`RH.Thesis.Ricci.CMOrders.Lam0`), `resid0` is a ring map onto
  `𝔽_p[√−3] = 𝔽_{p²}` (`resid0_surjective`) with kernel FLT's `normIdeal Λ₀ p` (`ker_resid0`); the sheet swap and Atkin–Lehner
  are Frobenius (`family0_star`, `family0_atkinLehner`).
* **Coverage.** Both algebras are definite and ramified exactly at `p`, and both orders are maximal (`ramified1`,
  `ramified0`, `maximal1`, `maximal0`, from the record's `RH.CdData` and `RH.MaximalLam1`, `RH.MaximalLam0`). With the Hurwitz order at 2
  (`RH.FluxQuaternion.swap_frobenius`), the two families reach every prime `p` with `p % 12 ≠ 1` (`covers`).

Why it is here: it is the sheet swap of `RH.SheetSwap` and the corner swap of `RH.FluxQuaternion` read at every ramified
prime, and at 167 on the field where `frob167` acts. That the fifteen cells are the fifteen ideal classes of the order,
with Atkin–Lehner on classes equal to `frob167`, is Deuring's correspondence, the open input of `RH.Thesis.Bridge167`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RamifiedFrobenius

open scoped Quaternion
open Polynomial

/-! ## 1. Frobenius in a field of characteristic `p` -/

section Field

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- **The elements fixed by Frobenius are the prime field**: `z^p = z` only for the `p` images of the integers. -/
theorem fixed_intCast {z : K} (h : z ^ p = z) : ∃ a : ℤ, (a : K) = z := by
  classical
  by_contra hz
  simp only [not_exists] at hz
  have h1 : 1 < p := hp.out.one_lt
  set φ := ZMod.castHom (dvd_refl p) K
  have hroot : ∀ y : K, y ^ p = y → y ∈ (X ^ p - X : K[X]).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h1)]
    simp [hy]
  have hsub : insert z (Finset.univ.image φ) ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hroot _ h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
      exact hroot _ (by rw [← map_pow, ZMod.pow_card])
  have hz' : z ∉ Finset.univ.image φ := by
    intro hm
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hm
    exact hz (a.val : ℤ) (by rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast])
  have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [Finset.card_insert_of_notMem hz', Finset.card_image_of_injective _ φ.injective, Finset.card_univ, ZMod.card,
    FiniteField.X_pow_card_sub_X_natDegree_eq K h1] at hc
  omega

/-- **Frobenius permutes the roots of an integral quadratic**: if `z² − m z + n = 0`, then `z^p = z` or `z^p = m − z`. -/
theorem frob_root {z : K} {m n : ℤ} (h : z ^ 2 - m * z + n = 0) : z ^ p = z ∨ z ^ p = m - z := by
  have h' : (z ^ p) ^ 2 - m * z ^ p + n = 0 := by
    have e := congrArg (frobenius K p) h
    rw [map_add, map_sub, map_mul, map_pow, map_intCast, map_intCast, map_zero, frobenius_def] at e
    exact e
  have : (z ^ p - z) * (z ^ p - (m - z)) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

end Field

/-! ## 2. Every order, every prime -/

section General

variable {c₁ c₂ : ℚ}

/-- Conjugation keeps a subring with integral traces. -/
theorem star_mem (O : Subring ℍ[ℚ, c₁, c₂]) (htr : ∀ x ∈ O, ∃ m : ℤ, 2 * x.re = m) {x : ℍ[ℚ, c₁, c₂]}
    (hx : x ∈ O) : star x ∈ O := by
  obtain ⟨m, hm⟩ := htr x hx
  have : star x = (m : ℍ[ℚ, c₁, c₂]) - x := by
    ext <;> simp <;> linarith
  rw [this]
  exact O.sub_mem (intCast_mem O m) hx

/-- Conjugation on the subring. -/
def starO (O : Subring ℍ[ℚ, c₁, c₂]) (htr : ∀ x ∈ O, ∃ m : ℤ, 2 * x.re = m) (x : O) : O :=
  ⟨star (x : ℍ[ℚ, c₁, c₂]), star_mem O htr x.2⟩

/-- **The sheet swap is Frobenius at every prime.** For a subring `O` of a quaternion algebra over `ℚ` with integral traces
and norms, and a ring map `ρ` from `O` to a field of characteristic `p` whose kernel has traces in `pℤ`,
`ρ(x̄) = ρ(x)^p`. -/
theorem star_frobenius {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (O : Subring ℍ[ℚ, c₁, c₂])
    (htr : ∀ x ∈ O, ∃ m : ℤ, 2 * x.re = m) (hnrd : ∀ x ∈ O, ∃ n : ℤ, x * star x = n) (ρ : O →+* K)
    (hker : ∀ y : O, ρ y = 0 → ∃ k : ℤ, 2 * (y : ℍ[ℚ, c₁, c₂]).re = p * k) (x : O) :
    ρ (starO O htr x) = ρ x ^ p := by
  obtain ⟨m, hm⟩ := htr x x.2
  obtain ⟨n, hn⟩ := hnrd x x.2
  have hs : starO O htr x = (m : O) - x := by
    apply Subtype.ext
    simp only [starO, AddSubgroupClass.coe_sub, SubringClass.coe_intCast]
    ext <;> simp <;> linarith
  have hq : x * x - (m : O) * x + (n : O) = 0 := by
    apply Subtype.ext
    have e : (x : ℍ[ℚ, c₁, c₂]) * x - (m : ℍ[ℚ, c₁, c₂]) * x + (n : ℍ[ℚ, c₁, c₂]) = 0 := by
      rw [← hn]
      have hm' : ((m : ℤ) : ℚ) = 2 * (x : ℍ[ℚ, c₁, c₂]).re := hm.symm
      ext <;> simp [hm'] <;> ring
    simpa using e
  have hz : ρ x ^ 2 - (m : K) * ρ x + (n : K) = 0 := by
    have := congrArg ρ hq
    simpa [sq, map_sub, map_add, map_mul, map_intCast] using this
  rw [hs, map_sub, map_intCast]
  rcases frob_root p hz with h | h
  · obtain ⟨a, ha⟩ := fixed_intCast p h
    have hy : ρ (x - (a : O)) = 0 := by rw [map_sub, map_intCast, ha, sub_self]
    obtain ⟨k, hk⟩ := hker _ hy
    have hq' : (m : ℚ) - 2 * a = p * k := by
      have e : 2 * ((x : ℍ[ℚ, c₁, c₂]).re - a) = p * k := by simpa using hk
      linarith
    have hint : (m : ℤ) - 2 * a = p * k := by exact_mod_cast hq'
    have hK : (m : K) = 2 * a := by
      have e := congrArg (Int.cast : ℤ → K) hint
      push_cast at e
      rw [CharP.cast_eq_zero K p, zero_mul, sub_eq_zero] at e
      exact e
    rw [h, hK, ← ha]
    ring
  · rw [h]

end General

/-! ## 3. The family `p = 4m + 3` -/

section Family

open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders RH.Thesis.Ricci.FLTAtkinLehner

variable (m : ℤ)

/-- The order `Λ₁ = ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` of `ℍ[ℚ, −1, −(4m + 3)]` as a subring. -/
def O1 : Subring (BB m) where
  carrier := Lam1 m
  mul_mem' hx hy := (isOrder_Lam1_vendored m).mul_mem hx hy
  one_mem' := (isOrder_Lam1_vendored m).one_mem
  add_mem' hx hy := (Lam1 m).add_mem hx hy
  zero_mem' := (Lam1 m).zero_mem
  neg_mem' hx := (Lam1 m).neg_mem hx

theorem mem_O1 {x : BB m} : x ∈ O1 m ↔ x ∈ Lam1 m := Iff.rfl

/-- The doubled coordinates of an element of the order are integers. -/
theorem coords {x : BB m} (hx : x ∈ Lam1 m) : (∃ k : ℤ, 2 * x.re = k) ∧ (∃ k : ℤ, 2 * x.imI = k) ∧
    (∃ k : ℤ, 2 * x.imJ = k) ∧ ∃ k : ℤ, 2 * x.imK = k := by
  obtain ⟨a, b, c, d, rfl⟩ := mem_Lam1_vendored.1 hx
  refine ⟨⟨2 * a + c, ?_⟩, ⟨2 * b + d, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩ <;> simp [f0, f1, f2, f3] <;> ring

theorem htr : ∀ x ∈ O1 m, ∃ k : ℤ, 2 * x.re = k := fun _ hx => (coords m hx).1

/-- **The norms are integers**: `N(a + b i + c (1 + j)/2 + d (i + k)/2) = a² + ac + (m + 1)c² + b² + bd + (m + 1)d²`. -/
theorem hnrd : ∀ x ∈ O1 m, ∃ n : ℤ, x * star x = n := by
  intro x hx
  obtain ⟨a, b, c, d, rfl⟩ := mem_Lam1_vendored.1 hx
  refine ⟨a ^ 2 + a * c + (m + 1) * c ^ 2 + b ^ 2 + b * d + (m + 1) * d ^ 2, ?_⟩
  ext
  · rw [QuaternionAlgebra.re_intCast]; simp [f0, f1, f2, f3]; ring
  · rw [QuaternionAlgebra.imI_intCast]; simp [f0, f1, f2, f3]; ring
  · rw [QuaternionAlgebra.imJ_intCast]; simp [f0, f1, f2, f3]; ring
  · rw [QuaternionAlgebra.imK_intCast]; simp [f0, f1, f2, f3]; ring

/-- Twice a coordinate, as an integer. -/
def twice (q : ℚ) : ℤ := (2 * q).num

theorem twice_cast {q : ℚ} (h : ∃ k : ℤ, 2 * q = k) : (twice q : ℚ) = 2 * q := by
  obtain ⟨k, hk⟩ := h
  rw [twice, hk, Rat.num_intCast]

variable (p : ℕ) [Fact p.Prime]

/-- `𝔽_p[i]`, `i² = −1`. -/
abbrev Res := QuadraticAlgebra (ZMod p) (-1) 0

/-- The residue of `x`: `(2 re x + 2 imI x · i)/2`. -/
def redFun (x : BB m) : Res p :=
  ⟨(twice x.re : ZMod p) * (2 : ZMod p)⁻¹, (twice x.imI : ZMod p) * (2 : ZMod p)⁻¹⟩

variable {m p}

theorem two_mul_inv (hpm : (p : ℤ) = 4 * m + 3) : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
  apply mul_inv_cancel₀
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h2
  have := Nat.le_of_dvd two_pos hd
  have := (Fact.out : p.Prime).two_le
  omega

theorem p_zero (hpm : (p : ℤ) = 4 * m + 3) : 4 * (m : ZMod p) + 3 = 0 := by
  have : ((4 * m + 3 : ℤ) : ZMod p) = 0 := by rw [← hpm]; simp
  exact_mod_cast this

/-- **The residue map** `Λ₁ → 𝔽_p[i]`, a ring map. -/
def resid (hpm : (p : ℤ) = 4 * m + 3) : O1 m →+* Res p where
  toFun x := redFun m p x
  map_one' := by
    have h1 : twice (1 : BB m).re = 2 := by simp [twice]
    have h2 : twice (1 : BB m).imI = 0 := by simp [twice]
    ext
    · simp only [redFun, OneMemClass.coe_one, h1]; push_cast; rw [two_mul_inv hpm]; rfl
    · simp only [redFun, OneMemClass.coe_one, h2]; simp; rfl
  map_mul' x y := by
    obtain ⟨hx0, hx1, hx2, hx3⟩ := coords m x.2
    obtain ⟨hy0, hy1, hy2, hy3⟩ := coords m y.2
    obtain ⟨hz0, hz1, -, -⟩ := coords m (x * y).2
    have hxy : ((x * y : O1 m) : BB m) = (x : BB m) * y := rfl
    rw [hxy] at hz0 hz1
    have r0 : (2 * twice ((x : BB m) * y).re : ℤ) = twice (x : BB m).re * twice (y : BB m).re -
        twice (x : BB m).imI * twice (y : BB m).imI -
        (4 * m + 3) * (twice (x : BB m).imJ * twice (y : BB m).imJ + twice (x : BB m).imK * twice (y : BB m).imK) := by
      have : (2 * twice ((x : BB m) * y).re : ℚ) = twice (x : BB m).re * twice (y : BB m).re -
          twice (x : BB m).imI * twice (y : BB m).imI -
          (4 * m + 3) * (twice (x : BB m).imJ * twice (y : BB m).imJ + twice (x : BB m).imK * twice (y : BB m).imK) := by
        rw [twice_cast hz0, twice_cast hx0, twice_cast hx1, twice_cast hx2, twice_cast hx3, twice_cast hy0,
          twice_cast hy1, twice_cast hy2, twice_cast hy3]
        simp [re_mul]
        ring
      exact_mod_cast this
    have r1 : (2 * twice ((x : BB m) * y).imI : ℤ) = twice (x : BB m).re * twice (y : BB m).imI +
        twice (x : BB m).imI * twice (y : BB m).re +
        (4 * m + 3) * (twice (x : BB m).imJ * twice (y : BB m).imK - twice (x : BB m).imK * twice (y : BB m).imJ) := by
      have : (2 * twice ((x : BB m) * y).imI : ℚ) = twice (x : BB m).re * twice (y : BB m).imI +
          twice (x : BB m).imI * twice (y : BB m).re +
          (4 * m + 3) * (twice (x : BB m).imJ * twice (y : BB m).imK - twice (x : BB m).imK * twice (y : BB m).imJ) := by
        rw [twice_cast hz1, twice_cast hx0, twice_cast hx1, twice_cast hx2, twice_cast hx3, twice_cast hy0,
          twice_cast hy1, twice_cast hy2, twice_cast hy3]
        simp [imI_mul]
        ring
      exact_mod_cast this
    have s0 := congrArg (Int.cast : ℤ → ZMod p) r0
    have s1 := congrArg (Int.cast : ℤ → ZMod p) r1
    push_cast at s0 s1
    rw [p_zero hpm, zero_mul, sub_zero] at s0
    rw [p_zero hpm, zero_mul, add_zero] at s1
    have t := two_mul_inv hpm
    show redFun m p ((x : BB m) * y) = redFun m p x * redFun m p y
    ext
    · simp only [redFun, QuadraticAlgebra.re_mul]
      linear_combination ((2 : ZMod p)⁻¹) ^ 2 * s0 - (twice ((x : BB m) * y).re : ZMod p) * (2 : ZMod p)⁻¹ * t
    · simp only [redFun, QuadraticAlgebra.im_mul]
      linear_combination ((2 : ZMod p)⁻¹) ^ 2 * s1 - (twice ((x : BB m) * y).imI : ZMod p) * (2 : ZMod p)⁻¹ * t
  map_zero' := by
    ext <;> simp [redFun, twice]
  map_add' x y := by
    obtain ⟨hx0, hx1, -, -⟩ := coords m x.2
    obtain ⟨hy0, hy1, -, -⟩ := coords m y.2
    obtain ⟨hz0, hz1, -, -⟩ := coords m (x + y).2
    have hxy : ((x + y : O1 m) : BB m) = (x : BB m) + y := rfl
    rw [hxy] at hz0 hz1
    have r0 : twice ((x : BB m) + y).re = twice (x : BB m).re + twice (y : BB m).re := by
      have : (twice ((x : BB m) + y).re : ℚ) = twice (x : BB m).re + twice (y : BB m).re := by
        rw [twice_cast hz0, twice_cast hx0, twice_cast hy0]; simp; ring
      exact_mod_cast this
    have r1 : twice ((x : BB m) + y).imI = twice (x : BB m).imI + twice (y : BB m).imI := by
      have : (twice ((x : BB m) + y).imI : ℚ) = twice (x : BB m).imI + twice (y : BB m).imI := by
        rw [twice_cast hz1, twice_cast hx1, twice_cast hy1]; simp; ring
      exact_mod_cast this
    show redFun m p ((x : BB m) + y) = redFun m p x + redFun m p y
    ext
    · simp only [redFun, QuadraticAlgebra.re_add, r0]; push_cast; ring
    · simp only [redFun, QuadraticAlgebra.im_add, r1]; push_cast; ring

theorem resid_apply (hpm : (p : ℤ) = 4 * m + 3) (x : O1 m) : resid hpm x = redFun m p x := rfl

/-- `−1` is not a square mod `p`, so `𝔽_p[i]` is a field. -/
theorem not_sq (hpm : (p : ℤ) = 4 * m + 3) : ∀ r : ZMod p, r ^ 2 ≠ -1 + 0 * r := by
  intro r hr
  have hsq : IsSquare (-1 : ZMod p) := ⟨r, by rw [← sq]; simpa using hr.symm⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.1 hsq) (by omega)

/-- **The residue field is all of `𝔽_{p²}`.** -/
theorem resid_surjective (hpm : (p : ℤ) = 4 * m + 3) : Function.Surjective (resid hpm) := by
  intro w
  have hmem : ((w.re.val : ℤ) • f0 m + (w.im.val : ℤ) • f1 m + (0 : ℤ) • f2 m + (0 : ℤ) • f3 m) ∈ Lam1 m :=
    mem_Lam1_vendored.2 ⟨_, _, _, _, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h0 : twice ((w.re.val : ℤ) • f0 m + (w.im.val : ℤ) • f1 m + (0 : ℤ) • f2 m + (0 : ℤ) • f3 m).re =
      2 * (w.re.val : ℤ) := by
    apply Rat.intCast_injective
    rw [twice_cast (coords m hmem).1]
    simp [f0, f1, f2, f3]
  have h1 : twice ((w.re.val : ℤ) • f0 m + (w.im.val : ℤ) • f1 m + (0 : ℤ) • f2 m + (0 : ℤ) • f3 m).imI =
      2 * (w.im.val : ℤ) := by
    apply Rat.intCast_injective
    rw [twice_cast (coords m hmem).2.1]
    simp [f0, f1, f2, f3]
  have t := two_mul_inv hpm
  rw [resid_apply]
  ext
  · simp only [redFun, h0]; push_cast; rw [ZMod.natCast_zmod_val]; linear_combination w.re * t
  · simp only [redFun, h1]; push_cast; rw [ZMod.natCast_zmod_val]; linear_combination w.im * t

/-- The kernel's traces are in `pℤ`. -/
theorem hker (hpm : (p : ℤ) = 4 * m + 3) (y : O1 m) (h : resid hpm y = 0) :
    ∃ k : ℤ, 2 * (y : BB m).re = p * k := by
  have h0 := congrArg QuadraticAlgebra.re h
  rw [resid_apply] at h0
  simp only [redFun, QuadraticAlgebra.re_zero] at h0
  have hinv : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (left_ne_zero_of_mul_eq_one (two_mul_inv hpm))
  have hz : ((twice (y : BB m).re : ℤ) : ZMod p) = 0 := (mul_eq_zero.1 h0).resolve_right hinv
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz
  refine ⟨k, ?_⟩
  rw [← twice_cast (coords m y.2).1, hk]
  push_cast
  ring

/-- **The sheet swap is Frobenius at `p = 4m + 3`**: `ρ(x̄) = ρ(x)^p` on `Λ₁`. -/
theorem family_star (hpm : (p : ℤ) = 4 * m + 3) (x : O1 m) :
    resid hpm (starO (O1 m) (htr m) x) = resid hpm x ^ p := by
  haveI : Fact (∀ r : ZMod p, r ^ 2 ≠ -1 + 0 * r) := ⟨not_sq hpm⟩
  haveI : CharP (Res p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (Res p)).injective p
  exact star_frobenius p (O1 m) (htr m) (hnrd m) (resid hpm) (hker hpm) x

/-- **Atkin–Lehner is Frobenius at `p = 4m + 3`**: for `j` with `j² = −p`, `j x = y j` with `ρ y = ρ(x)^p`. -/
theorem family_atkinLehner (hpm : (p : ℤ) = 4 * m + 3) (x : O1 m) :
    ∃ y : O1 m, jB m * x = y * jB m ∧ resid hpm y = resid hpm x ^ p := by
  obtain ⟨a, b, c, d, hx⟩ := mem_Lam1_vendored.1 x.2
  have hmem : (a • f0 m + (-b) • f1 m + c • f2 m + (-d) • f3 m) ∈ Lam1 m := mem_Lam1_vendored.2 ⟨_, _, _, _, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · show jB m * (x : BB m) = _ * jB m
    rw [hx]
    ext <;> simp [jB, f0, f1, f2, f3] <;> ring
  · rw [← family_star hpm x, resid_apply, resid_apply]
    have e0 : (a • f0 m + (-b) • f1 m + c • f2 m + (-d) • f3 m).re = (starO (O1 m) (htr m) x : BB m).re := by
      simp only [starO]; rw [hx]; simp [f0, f1, f2, f3]
    have e1 : (a • f0 m + (-b) • f1 m + c • f2 m + (-d) • f3 m).imI = (starO (O1 m) (htr m) x : BB m).imI := by
      simp only [starO]; rw [hx]; simp [f0, f1, f2, f3]; ring
    simp only [redFun, e0, e1]

/-- `j` generates the prime above `p`: it has norm `p`, square `−p`, and residue 0. -/
theorem jB_prime (hpm : (p : ℤ) = 4 * m + 3) :
    nrd (jB m) = (p : ℚ) ∧ jB m * jB m = -(p : BB m) ∧ resid hpm ⟨jB m, jB_mem_Lam1_vendored m⟩ = 0 := by
  have hq : (p : ℚ) = 4 * m + 3 := by exact_mod_cast hpm
  refine ⟨nrd_jB_nat m p hpm, ?_, ?_⟩
  · ext <;> simp [jB, hq]
  · rw [resid_apply]
    ext <;> simp [redFun, twice, jB]

/-- **The kernel of the residue map is FLT's ideal of norms divisible by `p`**, the prime `jΛ₁`. -/
theorem ker_resid (hpm : (p : ℤ) = 4 * m + 3) (y : O1 m) :
    resid hpm y = 0 ↔ (y : BB m) ∈ normIdeal (Lam1 m) p := by
  have hpp : p.Prime := Fact.out
  rw [normIdeal_Lam1_vendored m p hpm hpp]
  constructor
  · intro h
    obtain ⟨a, b, c, d, hy⟩ := mem_Lam1_vendored.1 y.2
    have hr := congrArg QuadraticAlgebra.re h
    have hi := congrArg QuadraticAlgebra.im h
    rw [resid_apply] at hr hi
    simp only [redFun, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hr hi
    have hinv : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (left_ne_zero_of_mul_eq_one (two_mul_inv hpm))
    have e0 : twice (y : BB m).re = 2 * a + c := by
      apply Rat.intCast_injective; rw [twice_cast (coords m y.2).1, hy]; simp [f0, f1, f2, f3]; ring
    have e1 : twice (y : BB m).imI = 2 * b + d := by
      apply Rat.intCast_injective; rw [twice_cast (coords m y.2).2.1, hy]; simp [f0, f1, f2, f3]; ring
    rw [e0] at hr
    rw [e1] at hi
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_eq_zero.1 hr).resolve_right hinv)
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_eq_zero.1 hi).resolve_right hinv)
    set N : ℤ := a ^ 2 + a * c + (m + 1) * c ^ 2 + b ^ 2 + b * d + (m + 1) * d ^ 2 with hN
    have h4 : 4 * N = p * (p * u ^ 2 + p * v ^ 2 + c ^ 2 + d ^ 2) := by
      have : 4 * N = (2 * a + c) ^ 2 + (2 * b + d) ^ 2 + (4 * m + 3) * (c ^ 2 + d ^ 2) := by rw [hN]; ring
      rw [this, hu, hv, ← hpm]; ring
    have hdvd : (p : ℤ) ∣ N := by
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
      rcases hpr.dvd_or_dvd ⟨_, h4⟩ with h | h
      · exfalso
        have h4' : (p : ℤ) ≤ 4 := Int.le_of_dvd (by norm_num) h
        have : p ≤ 4 := by exact_mod_cast h4'
        have := hpp.two_le
        interval_cases p <;> omega
      · exact h
    obtain ⟨k, hk⟩ := hdvd
    apply mem_leftIdeal_Lam1 m p hpm hpp (y : BB m) y.2 k
    have hq : (p : ℚ) = 4 * m + 3 := by exact_mod_cast hpm
    have hNq : (N : ℚ) = p * k := by exact_mod_cast hk
    rw [hy, ← hNq, hN]
    simp [nrd, f0, f1, f2, f3]
    push_cast
    ring
  · intro h
    rw [mem_leftIdeal_vendored] at h
    obtain ⟨z, hz, hzy⟩ := h
    have e : y = ⟨jB m, jB_mem_Lam1_vendored m⟩ * ⟨z, hz⟩ := Subtype.ext hzy.symm
    rw [e, map_mul, (jB_prime hpm).2.2, zero_mul]

end Family

/-! ## 4. At 167 -/

section At167

open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders RH.Thesis.Ricci.FLTAtkinLehner RH.Connect.BrandtGolden

instance : Fact (Nat.Prime 167) := ⟨by norm_num⟩

theorem p167 : ((167 : ℕ) : ℤ) = 4 * 41 + 3 := by norm_num

/-- **At 167 the sheet swap and Atkin–Lehner are the Frobenius that `frob167` is.** The order `Λ₁` of `ℍ[ℚ, −1, −167]` is
maximal; its residue map at the prime above 167 lands in `𝔽₁₆₇[i]`, the field of the fifteen supersingular `j`-invariants
(`RH.SupersingularJ.F`), onto it, with kernel FLT's ideal of norms divisible by 167; on it the sheet swap and Atkin–Lehner
are `z ↦ z¹⁶⁷`; and `z ↦ z¹⁶⁷` permutes the fifteen `j`-invariants as `frob167`. -/
theorem frob167_frobenius :
    IsMaximalOrder (Lam1 41) ∧ Function.Surjective (resid p167 : O1 41 →+* RH.SupersingularJ.F) ∧
      (∀ y : O1 41, resid p167 y = 0 ↔ (y : BB 41) ∈ normIdeal (Lam1 41) 167) ∧
      (∀ x : O1 41, resid p167 (starO (O1 41) (htr 41) x) = resid p167 x ^ 167) ∧
      (∀ x : O1 41, ∃ y : O1 41, jB 41 * x = y * jB 41 ∧ resid p167 y = resid p167 x ^ 167) ∧
      ∀ i, RH.SupersingularJ.jss (frob167 i) = RH.SupersingularJ.jss i ^ 167 :=
  ⟨RH.Order167.isMaximalOrder_Lam1_41, resid_surjective p167, ker_resid p167, family_star p167,
    family_atkinLehner p167, fun i => (RH.SupersingularJ.frob_pow i).symm⟩

end At167

/-! ## 5. The family `p = 3m + 2` -/

section Family0

open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders RH.Thesis.Ricci.FLTAtkinLehner

variable (m : ℤ)

/-- The order `Λ₀ = ℤ⟨1, (1 + i)/2, (j + k)/2, (i + k)/3⟩` of `ℍ[ℚ, −3, −(3m + 2)]` as a subring. -/
def O0 : Subring (BA m) where
  carrier := Lam0 m
  mul_mem' hx hy := (isOrder_Lam0_vendored m).mul_mem hx hy
  one_mem' := (isOrder_Lam0_vendored m).one_mem
  add_mem' hx hy := (Lam0 m).add_mem hx hy
  zero_mem' := (Lam0 m).zero_mem
  neg_mem' hx := (Lam0 m).neg_mem hx

/-- The coordinates of an element of `Λ₀`, doubled or multiplied by six, are integers. -/
theorem coords0 {x : BA m} (hx : x ∈ Lam0 m) : (∃ k : ℤ, 2 * x.re = k) ∧ (∃ k : ℤ, 6 * x.imI = k) ∧
    (∃ k : ℤ, 2 * x.imJ = k) ∧ ∃ k : ℤ, 6 * x.imK = k := by
  obtain ⟨a, b, c, d, rfl⟩ := mem_Lam0_vendored.1 hx
  refine ⟨⟨2 * a + b, ?_⟩, ⟨3 * b + 2 * d, ?_⟩, ⟨c, ?_⟩, ⟨3 * c + 2 * d, ?_⟩⟩ <;> simp [e0, e1, e2, e3] <;> ring

theorem htr0 : ∀ x ∈ O0 m, ∃ k : ℤ, 2 * x.re = k := fun _ hx => (coords0 m hx).1

/-- **The norms are integers**: `N = a² + ab + b² + bd + (3m + 2)(c² + cd) + (m + 1)d²`. -/
theorem hnrd0 : ∀ x ∈ O0 m, ∃ n : ℤ, x * star x = n := by
  intro x hx
  obtain ⟨a, b, c, d, rfl⟩ := mem_Lam0_vendored.1 hx
  refine ⟨a ^ 2 + a * b + b ^ 2 + b * d + (3 * m + 2) * (c ^ 2 + c * d) + (m + 1) * d ^ 2, ?_⟩
  ext
  · rw [QuaternionAlgebra.re_intCast]; simp [e0, e1, e2, e3]; ring
  · rw [QuaternionAlgebra.imI_intCast]; simp [e0, e1, e2, e3]; ring
  · rw [QuaternionAlgebra.imJ_intCast]; simp [e0, e1, e2, e3]; ring
  · rw [QuaternionAlgebra.imK_intCast]; simp [e0, e1, e2, e3]; ring

/-- Six times a coordinate, as an integer. -/
def sixfold (q : ℚ) : ℤ := (6 * q).num

theorem sixfold_cast {q : ℚ} (h : ∃ k : ℤ, 6 * q = k) : (sixfold q : ℚ) = 6 * q := by
  obtain ⟨k, hk⟩ := h
  rw [sixfold, hk, Rat.num_intCast]

variable (p : ℕ) [Fact p.Prime]

/-- `𝔽_p[√−3]`. -/
abbrev Res0 := QuadraticAlgebra (ZMod p) (-3) 0

/-- The residue of `x`: `re x + imI x · √−3`, the coordinates read mod `p`. -/
def redFun0 (x : BA m) : Res0 p :=
  ⟨(twice x.re : ZMod p) * (2 : ZMod p)⁻¹, (sixfold x.imI : ZMod p) * ((2 : ZMod p)⁻¹ * (3 : ZMod p)⁻¹)⟩

variable {m p}

theorem two_three_inv (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) :
    (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 ∧ (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := by
  have hpp : p.Prime := Fact.out
  constructor <;> apply mul_inv_cancel₀ <;> intro h
  · have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 hd)
  · have h3 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 3).1 h3
    have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).1 hd
    omega

theorem p_zero0 (hpm : (p : ℤ) = 3 * m + 2) : 3 * (m : ZMod p) + 2 = 0 := by
  have : ((3 * m + 2 : ℤ) : ZMod p) = 0 := by rw [← hpm]; simp
  exact_mod_cast this

/-- **The residue map** `Λ₀ → 𝔽_p[√−3]`, a ring map. -/
def resid0 (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) : O0 m →+* Res0 p where
  toFun x := redFun0 m p x
  map_one' := by
    have h1 : twice (1 : BA m).re = 2 := by simp [twice]
    have h2 : sixfold (1 : BA m).imI = 0 := by simp [sixfold]
    ext
    · simp only [redFun0, OneMemClass.coe_one, h1]; push_cast; rw [(two_three_inv hpm hp2).1]; rfl
    · simp only [redFun0, OneMemClass.coe_one, h2]; simp; rfl
  map_mul' x y := by
    obtain ⟨hx0, hx1, hx2, hx3⟩ := coords0 m x.2
    obtain ⟨hy0, hy1, hy2, hy3⟩ := coords0 m y.2
    obtain ⟨hz0, hz1, -, -⟩ := coords0 m (x * y).2
    have hxy : ((x * y : O0 m) : BA m) = (x : BA m) * y := rfl
    rw [hxy] at hz0 hz1
    have r0 : (6 * twice ((x : BA m) * y).re : ℤ) = 3 * twice (x : BA m).re * twice (y : BA m).re -
        sixfold (x : BA m).imI * sixfold (y : BA m).imI -
        (3 * m + 2) * (3 * twice (x : BA m).imJ * twice (y : BA m).imJ + sixfold (x : BA m).imK * sixfold (y : BA m).imK) := by
      have : (6 * twice ((x : BA m) * y).re : ℚ) = 3 * twice (x : BA m).re * twice (y : BA m).re -
          sixfold (x : BA m).imI * sixfold (y : BA m).imI -
          (3 * m + 2) * (3 * twice (x : BA m).imJ * twice (y : BA m).imJ +
            sixfold (x : BA m).imK * sixfold (y : BA m).imK) := by
        rw [twice_cast hz0, twice_cast hx0, sixfold_cast hx1, twice_cast hx2, sixfold_cast hx3, twice_cast hy0,
          sixfold_cast hy1, twice_cast hy2, sixfold_cast hy3]
        simp [re_mul]
        ring
      exact_mod_cast this
    have r1 : (2 * sixfold ((x : BA m) * y).imI : ℤ) = twice (x : BA m).re * sixfold (y : BA m).imI +
        sixfold (x : BA m).imI * twice (y : BA m).re +
        (3 * m + 2) * (twice (x : BA m).imJ * sixfold (y : BA m).imK - sixfold (x : BA m).imK * twice (y : BA m).imJ) := by
      have : (2 * sixfold ((x : BA m) * y).imI : ℚ) = twice (x : BA m).re * sixfold (y : BA m).imI +
          sixfold (x : BA m).imI * twice (y : BA m).re +
          (3 * m + 2) * (twice (x : BA m).imJ * sixfold (y : BA m).imK -
            sixfold (x : BA m).imK * twice (y : BA m).imJ) := by
        rw [sixfold_cast hz1, twice_cast hx0, sixfold_cast hx1, twice_cast hx2, sixfold_cast hx3, twice_cast hy0,
          sixfold_cast hy1, twice_cast hy2, sixfold_cast hy3]
        simp [imI_mul]
        ring
      exact_mod_cast this
    have s0 := congrArg (Int.cast : ℤ → ZMod p) r0
    have s1 := congrArg (Int.cast : ℤ → ZMod p) r1
    push_cast at s0 s1
    rw [p_zero0 hpm, zero_mul, sub_zero] at s0
    rw [p_zero0 hpm, zero_mul, add_zero] at s1
    obtain ⟨t2, t3⟩ := two_three_inv hpm hp2
    show redFun0 m p ((x : BA m) * y) = redFun0 m p x * redFun0 m p y
    set h2 := (2 : ZMod p)⁻¹
    set h3 := (3 : ZMod p)⁻¹
    set R := (twice ((x : BA m) * y).re : ZMod p)
    set S := (sixfold ((x : BA m) * y).imI : ZMod p)
    ext
    · simp only [redFun0, QuadraticAlgebra.re_mul]
      linear_combination 3 * h2 ^ 2 * h3 ^ 2 * s0 - R * h2 * t2 +
        (-2 * R * h2 ^ 2 * (3 * h3 + 1) + (twice (x : BA m).re : ZMod p) * (twice (y : BA m).re : ZMod p) * h2 ^ 2 *
          (3 * h3 + 1)) * t3
    · simp only [redFun0, QuadraticAlgebra.im_mul]
      linear_combination h2 ^ 2 * h3 * s1 - S * h2 * h3 * t2
  map_zero' := by
    ext <;> simp [redFun0, twice, sixfold]
  map_add' x y := by
    obtain ⟨hx0, hx1, -, -⟩ := coords0 m x.2
    obtain ⟨hy0, hy1, -, -⟩ := coords0 m y.2
    obtain ⟨hz0, hz1, -, -⟩ := coords0 m (x + y).2
    have hxy : ((x + y : O0 m) : BA m) = (x : BA m) + y := rfl
    rw [hxy] at hz0 hz1
    have r0 : twice ((x : BA m) + y).re = twice (x : BA m).re + twice (y : BA m).re := by
      have : (twice ((x : BA m) + y).re : ℚ) = twice (x : BA m).re + twice (y : BA m).re := by
        rw [twice_cast hz0, twice_cast hx0, twice_cast hy0]; simp; ring
      exact_mod_cast this
    have r1 : sixfold ((x : BA m) + y).imI = sixfold (x : BA m).imI + sixfold (y : BA m).imI := by
      have : (sixfold ((x : BA m) + y).imI : ℚ) = sixfold (x : BA m).imI + sixfold (y : BA m).imI := by
        rw [sixfold_cast hz1, sixfold_cast hx1, sixfold_cast hy1]; simp; ring
      exact_mod_cast this
    show redFun0 m p ((x : BA m) + y) = redFun0 m p x + redFun0 m p y
    ext
    · simp only [redFun0, QuadraticAlgebra.re_add, r0]; push_cast; ring
    · simp only [redFun0, QuadraticAlgebra.im_add, r1]; push_cast; ring

theorem resid0_apply (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) (x : O0 m) : resid0 hpm hp2 x = redFun0 m p x := rfl

/-- `−3` is not a square mod `p`, so `𝔽_p[√−3]` is a field. -/
theorem not_sq0 (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) : ∀ r : ZMod p, r ^ 2 ≠ -3 + 0 * r := by
  intro r hr
  have hpp : p.Prime := Fact.out
  have h : (((3 * 1 ^ 2 + (r.val : ℤ) ^ 2 : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, hr]
    ring
  have := prime_dvd_of_dvd_three_mul_sq_add_sq p hpp (by omega) hp2 1 _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h)
  have h1 := Int.le_of_dvd one_pos this.1
  have := hpp.two_le
  omega

/-- **The residue field is all of `𝔽_{p²}`.** -/
theorem resid0_surjective (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) : Function.Surjective (resid0 hpm hp2) := by
  intro w
  have hmem : ((w.re.val : ℤ) • e0 m + (0 : ℤ) • e1 m + (0 : ℤ) • e2 m + (3 * (w.im.val : ℤ)) • e3 m) ∈ Lam0 m :=
    mem_Lam0_vendored.2 ⟨_, _, _, _, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h0 : twice ((w.re.val : ℤ) • e0 m + (0 : ℤ) • e1 m + (0 : ℤ) • e2 m + (3 * (w.im.val : ℤ)) • e3 m).re =
      2 * (w.re.val : ℤ) := by
    apply Rat.intCast_injective
    rw [twice_cast (coords0 m hmem).1]
    simp [e0, e1, e2, e3]
  have h1 : sixfold ((w.re.val : ℤ) • e0 m + (0 : ℤ) • e1 m + (0 : ℤ) • e2 m + (3 * (w.im.val : ℤ)) • e3 m).imI =
      6 * (w.im.val : ℤ) := by
    apply Rat.intCast_injective
    rw [sixfold_cast (coords0 m hmem).2.1]
    simp [e0, e1, e2, e3]
    ring
  obtain ⟨t2, t3⟩ := two_three_inv hpm hp2
  rw [resid0_apply]
  ext
  · simp only [redFun0, h0]; push_cast; rw [ZMod.natCast_zmod_val]; linear_combination w.re * t2
  · simp only [redFun0, h1]; push_cast; rw [ZMod.natCast_zmod_val]
    linear_combination w.im * (3 * (3 : ZMod p)⁻¹ * t2 + t3)

/-- The kernel's traces are in `pℤ`. -/
theorem hker0 (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) (y : O0 m) (h : resid0 hpm hp2 y = 0) :
    ∃ k : ℤ, 2 * (y : BA m).re = p * k := by
  have h0 := congrArg QuadraticAlgebra.re h
  rw [resid0_apply] at h0
  simp only [redFun0, QuadraticAlgebra.re_zero] at h0
  have hinv : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (left_ne_zero_of_mul_eq_one (two_three_inv hpm hp2).1)
  have hz : ((twice (y : BA m).re : ℤ) : ZMod p) = 0 := (mul_eq_zero.1 h0).resolve_right hinv
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz
  refine ⟨k, ?_⟩
  rw [← twice_cast (coords0 m y.2).1, hk]
  push_cast
  ring

/-- **The sheet swap is Frobenius at `p = 3m + 2`**: `ρ(x̄) = ρ(x)^p` on `Λ₀`. -/
theorem family0_star (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) (x : O0 m) :
    resid0 hpm hp2 (starO (O0 m) (htr0 m) x) = resid0 hpm hp2 x ^ p := by
  haveI : Fact (∀ r : ZMod p, r ^ 2 ≠ -3 + 0 * r) := ⟨not_sq0 hpm hp2⟩
  haveI : CharP (Res0 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (Res0 p)).injective p
  exact star_frobenius p (O0 m) (htr0 m) (hnrd0 m) (resid0 hpm hp2) (hker0 hpm hp2) x

/-- **Atkin–Lehner is Frobenius at `p = 3m + 2`**: for `j` with `j² = −p`, `j x = y j` with `ρ y = ρ(x)^p`. -/
theorem family0_atkinLehner (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) (x : O0 m) :
    ∃ y : O0 m, jA m * x = y * jA m ∧ resid0 hpm hp2 y = resid0 hpm hp2 x ^ p := by
  obtain ⟨a, b, c, d, hx⟩ := mem_Lam0_vendored.1 x.2
  have hmem : ((a + b - c) • e0 m + (2 * c - b) • e1 m + c • e2 m + (-3 * c - d) • e3 m) ∈ Lam0 m :=
    mem_Lam0_vendored.2 ⟨_, _, _, _, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · show jA m * (x : BA m) = _ * jA m
    rw [hx]
    ext <;> simp [jA, e0, e1, e2, e3] <;> ring
  · rw [← family0_star hpm hp2 x, resid0_apply, resid0_apply]
    have e0' : ((a + b - c) • e0 m + (2 * c - b) • e1 m + c • e2 m + (-3 * c - d) • e3 m).re =
        (starO (O0 m) (htr0 m) x : BA m).re := by
      simp only [starO]; rw [hx]; simp [e0, e1, e2, e3]; ring
    have e1' : ((a + b - c) • e0 m + (2 * c - b) • e1 m + c • e2 m + (-3 * c - d) • e3 m).imI =
        (starO (O0 m) (htr0 m) x : BA m).imI := by
      simp only [starO]; rw [hx]; simp [e0, e1, e2, e3]; ring
    simp only [redFun0, e0', e1']

/-- `j` generates the prime above `p`: it has norm `p`, square `−p`, and residue 0. -/
theorem jA_prime (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) :
    nrd (jA m) = (p : ℚ) ∧ jA m * jA m = -(p : BA m) ∧ resid0 hpm hp2 ⟨jA m, jA_mem_Lam0_vendored m⟩ = 0 := by
  have hq : (p : ℚ) = 3 * m + 2 := by exact_mod_cast hpm
  refine ⟨nrd_jA_nat m p hpm, ?_, ?_⟩
  · ext <;> simp [jA, hq]
  · rw [resid0_apply]
    ext <;> simp [redFun0, twice, sixfold, jA]

/-- **The kernel of the residue map is FLT's ideal of norms divisible by `p`**, the prime `jΛ₀`. -/
theorem ker_resid0 (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) (y : O0 m) :
    resid0 hpm hp2 y = 0 ↔ (y : BA m) ∈ normIdeal (Lam0 m) p := by
  have hpp : p.Prime := Fact.out
  rw [normIdeal_Lam0_vendored m p hpm hpp hp2]
  constructor
  · intro h
    obtain ⟨a, b, c, d, hy⟩ := mem_Lam0_vendored.1 y.2
    have hr := congrArg QuadraticAlgebra.re h
    have hi := congrArg QuadraticAlgebra.im h
    rw [resid0_apply] at hr hi
    simp only [redFun0, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hr hi
    obtain ⟨t2, t3⟩ := two_three_inv hpm hp2
    have hinv2 : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (left_ne_zero_of_mul_eq_one t2)
    have hinv6 : (2 : ZMod p)⁻¹ * (3 : ZMod p)⁻¹ ≠ 0 :=
      mul_ne_zero hinv2 (inv_ne_zero (left_ne_zero_of_mul_eq_one t3))
    have e0' : twice (y : BA m).re = 2 * a + b := by
      apply Rat.intCast_injective; rw [twice_cast (coords0 m y.2).1, hy]; simp [e0, e1, e2, e3]; ring
    have e1' : sixfold (y : BA m).imI = 3 * b + 2 * d := by
      apply Rat.intCast_injective; rw [sixfold_cast (coords0 m y.2).2.1, hy]; simp [e0, e1, e2, e3]; ring
    rw [e0'] at hr
    rw [e1'] at hi
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_eq_zero.1 hr).resolve_right hinv2)
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_eq_zero.1 hi).resolve_right hinv6)
    set N : ℤ := a ^ 2 + a * b + b ^ 2 + b * d + (3 * m + 2) * (c ^ 2 + c * d) + (m + 1) * d ^ 2 with hN
    have h36 : 36 * N = p * (9 * p * u ^ 2 + 3 * p * v ^ 2 + 9 * c ^ 2 + 3 * (3 * c + 2 * d) ^ 2) := by
      have : 36 * N = 9 * (2 * a + b) ^ 2 + 3 * (3 * b + 2 * d) ^ 2 + (3 * m + 2) * (9 * c ^ 2 + 3 * (3 * c + 2 * d) ^ 2) := by
        rw [hN]; ring
      rw [this, hu, hv, ← hpm]; ring
    have hdvd : (p : ℤ) ∣ N := by
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
      rcases hpr.dvd_or_dvd ⟨_, h36⟩ with h | h
      · exfalso
        have h4' : (p : ℤ) ≤ 36 := Int.le_of_dvd (by norm_num) h
        have : p ≤ 36 := by exact_mod_cast h4'
        interval_cases p <;> omega
      · exact h
    obtain ⟨k, hk⟩ := hdvd
    apply mem_leftIdeal_Lam0 m p hpm hpp hp2 (y : BA m) y.2 k
    have hq : (p : ℚ) = 3 * m + 2 := by exact_mod_cast hpm
    have hNq : (N : ℚ) = p * k := by exact_mod_cast hk
    rw [hy, ← hNq, hN]
    simp [nrd, e0, e1, e2, e3]
    push_cast
    ring
  · intro h
    rw [mem_leftIdeal_vendored] at h
    obtain ⟨z, hz, hzy⟩ := h
    have e : y = ⟨jA m, jA_mem_Lam0_vendored m⟩ * ⟨z, hz⟩ := Subtype.ext hzy.symm
    rw [e, map_mul, (jA_prime hpm hp2).2.2, zero_mul]

end Family0

/-! ## 6. Which primes -/

section Coverage

open _root_.QuaternionAlgebra RH.CdData

/-- `ℍ[ℚ, −1, −(4m + 3)]` is definite and ramified exactly at `p = 4m + 3`. -/
theorem ramified1 (m : ℤ) (p : ℕ) (hp : p.Prime) (hpm : (p : ℤ) = 4 * m + 3) :
    IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-(4 * (m : ℚ) + 3)) p := by
  have hq : (p : ℚ) = 4 * m + 3 := by exact_mod_cast hpm
  rw [← hq]
  exact isDefiniteRamifiedExactlyAt_neg_one_family p hp (by omega)

/-- `ℍ[ℚ, −3, −(3m + 2)]` is definite and ramified exactly at `p = 3m + 2`, `p` odd. -/
theorem ramified0 (m : ℤ) (p : ℕ) (hp : p.Prime) (hpm : (p : ℤ) = 3 * m + 2) (hp2 : p ≠ 2) :
    IsDefiniteRamifiedExactlyAt (-3 : ℚ) (-(3 * (m : ℚ) + 2)) p := by
  have hq : (p : ℚ) = 3 * m + 2 := by exact_mod_cast hpm
  rw [← hq]
  exact isDefiniteRamifiedExactlyAt_neg_three_family p hp (by omega) hp2

/-- `Λ₁` is a maximal order at every prime `p = 4m + 3`. -/
theorem maximal1 (m : ℤ) (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3) :
    IsMaximalOrder (RH.Thesis.Ricci.CMOrders.Lam1 m) :=
  RH.MaximalLam1.isMaximalOrder_Lam1_vendored m p hpm

/-- `Λ₀` is a maximal order at every odd prime `p = 3m + 2`. -/
theorem maximal0 (m : ℤ) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpm : (p : ℤ) = 3 * m + 2) :
    IsMaximalOrder (RH.Thesis.Ricci.CMOrders.Lam0 m) :=
  RH.MaximalLam0.isMaximalOrder_Lam0 m p hp2 hpm

/-- **Every prime outside `1 mod 12`** is 2, or `4m + 3`, or an odd `3m + 2`: the Hurwitz order, `Λ₁` or `Λ₀`. -/
theorem covers (p : ℕ) (hp : p.Prime) (h12 : p % 12 ≠ 1) :
    p = 2 ∨ (∃ m : ℤ, (p : ℤ) = 4 * m + 3) ∨ ∃ m : ℤ, (p : ℤ) = 3 * m + 2 ∧ p ≠ 2 := by
  have h2 := hp.two_le
  rcases Nat.even_or_odd p with he | ho
  · left; exact ((Nat.Prime.even_iff hp).1 he)
  · obtain ⟨k, hk⟩ := ho
    by_cases h4 : p % 4 = 3
    · exact Or.inr (Or.inl ⟨((p / 4 : ℕ) : ℤ), by push_cast; omega⟩)
    · by_cases h3 : p % 3 = 2
      · have hne : p ≠ 2 := by omega
        exact Or.inr (Or.inr ⟨((p / 3 : ℕ) : ℤ), by push_cast; omega, hne⟩)
      · exfalso
        have h3' : p % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this
          omega
        omega

end Coverage

end RH.RamifiedFrobenius
