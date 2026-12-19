import Vendor.Whole.Dec18.TurokCmHartnollMp.CayleyDickson
import Vendor.Whole.Dec14.CodeDescent.CodeDescent
import Vendor.Whole.Dec14.PrimeLadder.PrimeLadder
import Vendor.Whole.Dec14.LeechLattice.LeechLattice
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder

/-!
# Past the doublings: the rootless rungs 24 and 32

The Cayley–Dickson ladder stops losing rules at rank 16, and from there the change moves into the lattice: the glue
kills the roots.

**The algebra stops at 16.**
* The doubling of the octavians has zero divisors, `(e₁ + e₁₀)(e₄ − e₁₅) = 0` (`sed_zero_divisor`). So the norm is no
  longer multiplicative, while at rank 8 it still is (`Oct.normSq_mul`): 8 is the last composition rung.
* It stays flexible, `(xy)x = x(yx)` (`sed_flexible`), and so power-associative (`sed_power_assoc`).

**Rank 32: the glue that kills the roots.** Let `A ⊆ ℤⁿ` be a lattice that is self-dual and doubly even for the form
`½ x·y`, with no roots other than the frame `±2eᵢ` (`SelfDualEven`, `FrameRoots`). Put `Λ₀ = {y ∈ A : 4 ∣ Σy}`
(`sumFour`). Then `L = 2Λ₀ ∪ (𝟙 + 2Λ₀)`, with the form `⅛ x·y` (`glueL`), is:
* an additive group;
* integral (`glueL_int`) and even (`glueL_even`) for `16 ∣ n`;
* its own dual (`glueL_dual`);
* rootless, with minimum norm 4 (`glueL_min`) for `n ≥ 32`.

The glue vector `𝟙/(2√2)` has norm `n/8 = 4` at `n = 32`. `L` and `2A` are 2-neighbours: they share `2Λ₀`
(`glueL_neighbour`), the 64 frame roots of `A` are cut away, and no root is added. This is the rank-32 analogue of
`RH.LeechLattice`: there, the 2-neighbour of the Golay lattice `A₁²⁴` has glue `(−3, 1²³)/√8`.

The two rank-32 codes of the record give two such lattices: `RM(2, 5)` (`rootless32_rm`) and `QR(31)`
(`rootless32_qr`). They are rootless even unimodular rank-32 lattices built from the record's codes.

**The Galois side at the rootless rungs.** The Eisenstein block `1 ⊕ χ^{k−1}` of a doubling (`photon_double`) stops
being a summand. It is glued into the cusp form modulo the Bernoulli prime:
* at rank 24, `τ(p) ≡ 1 + p¹¹ mod 691` follows from integral Leech coefficients
  (`RH.Rank24Ladder.ramanujan_of_leech_int`);
* at rank 32, `a₁₆(p) ≡ 1 + p¹⁵ mod 3617` follows from integral `Θ_BW` (`RH.Rank24Ladder.eisenstein3617_of_bw_int`);
* `Θ_BW` is the only weight-16 form `1 + 0·q + ⋯` (`RH.LeechLock.bw_theta_unique`), and its `q²` coefficient is
  146880 (`thetaBW_coeff_two`);
* the seam is `rootless_rungs`.

Cited, not proved here: that the theta series of `L` is a level-one modular form of weight 16 (the theta
transformation). With it, `bw_theta_unique` makes it `Θ_BW`.
-/

set_option autoImplicit false

namespace RH.RootlessRungs

open Matrix Finset RH.OpenAIERH.Tensor
open RH.CayleyDickson YangMills.E8Block

attribute [local instance 10000] instDecidableEqFin

/-! ## 1. The algebra stops losing rules at 16 -/

/-- The zero octavian. -/
def oZero : Oct ℤ := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **The doubling of the octavians has zero divisors**: `(e₁ + e₁₀)(e₄ − e₁₅) = 0`, with `e₈₊ⱼ = (0, eⱼ)`. -/
theorem sed_zero_divisor : sedMul ⟨e 1, e 2⟩ ⟨e 4, Oct.smul (-1) (e 7)⟩ = ⟨oZero, oZero⟩ := by
  simp [sedMul, oadd, osub, Oct.mul, Oct.conj, Oct.smul, e, oZero]

/-- **The doubling of the octavians is flexible**: `(xy)x = x(yx)`. -/
theorem sed_flexible (x y : Sed) : sedMul (sedMul x y) x = sedMul x (sedMul y x) := by
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩⟩ := x
  obtain ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7⟩, ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩⟩ := y
  simp only [sedMul, oadd, osub, Oct.mul, Oct.conj, Sed.mk.injEq, Oct.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> ring

/-- **Power-associative**: `(xx)x = x(xx)`. -/
theorem sed_power_assoc (x : Sed) : sedMul (sedMul x x) x = sedMul x (sedMul x x) :=
  sed_flexible x x

/-! ## 2. The glue that kills the roots -/

section Glue

variable {n : ℕ}

/-- The all-ones vector. -/
def onesV (n : ℕ) : Fin n → ℤ := fun _ => 1

/-- The doubled vector `2y`. -/
def dblV (y : Fin n → ℤ) : Fin n → ℤ := fun i => 2 * y i

/-- The glued vector `𝟙 + 2y`. -/
def glV (y : Fin n → ℤ) : Fin n → ℤ := fun i => 1 + 2 * y i

/-- `A` is self-dual and doubly even for the form `½ x·y`, written over `ℤ`. -/
structure SelfDualEven (A : AddSubgroup (Fin n → ℤ)) : Prop where
  dot : ∀ y ∈ A, ∀ y' ∈ A, (2 : ℤ) ∣ y ⬝ᵥ y'
  even : ∀ y ∈ A, (4 : ℤ) ∣ y ⬝ᵥ y
  dual : ∀ w : Fin n → ℤ, (∀ y ∈ A, (2 : ℤ) ∣ w ⬝ᵥ y) → w ∈ A

/-- The only roots of `A` (vectors with `y·y = 4`) are the frame `±2eᵢ`: their coordinates are even. -/
def FrameRoots (A : AddSubgroup (Fin n → ℤ)) : Prop :=
  ∀ y ∈ A, y ⬝ᵥ y = 4 → ∀ i, (2 : ℤ) ∣ y i

/-- `Λ₀`: the vectors of `A` whose coordinate sum is divisible by 4. -/
def sumFour (A : AddSubgroup (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {y | y ∈ A ∧ (4 : ℤ) ∣ ∑ i, y i}
  add_mem' := by
    rintro y y' ⟨hy, h⟩ ⟨hy', h'⟩
    refine ⟨A.add_mem hy hy', ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add h h'
  zero_mem' := ⟨A.zero_mem, by simp⟩
  neg_mem' := by
    rintro y ⟨hy, h⟩
    refine ⟨A.neg_mem hy, ?_⟩
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    exact (dvd_neg).2 h

theorem mem_sumFour {A : AddSubgroup (Fin n → ℤ)} {y : Fin n → ℤ} :
    y ∈ sumFour A ↔ y ∈ A ∧ (4 : ℤ) ∣ ∑ i, y i := Iff.rfl

/-- **The glued lattice** `2Λ₀ ∪ (𝟙 + 2Λ₀)`, with the form `⅛ x·y`. -/
def glueL (A : AddSubgroup (Fin n → ℤ)) (h1 : onesV n ∈ sumFour A) : AddSubgroup (Fin n → ℤ) where
  carrier := {z | ∃ y ∈ sumFour A, z = dblV y ∨ z = glV y}
  add_mem' := by
    rintro z z' ⟨y, hy, rfl | rfl⟩ ⟨y', hy', rfl | rfl⟩
    · exact ⟨y + y', (sumFour A).add_mem hy hy', Or.inl (funext fun i => by simp [dblV]; ring)⟩
    · exact ⟨y + y', (sumFour A).add_mem hy hy', Or.inr (funext fun i => by simp [dblV, glV]; ring)⟩
    · exact ⟨y + y', (sumFour A).add_mem hy hy', Or.inr (funext fun i => by simp [dblV, glV]; ring)⟩
    · exact ⟨onesV n + y + y', (sumFour A).add_mem ((sumFour A).add_mem h1 hy) hy',
        Or.inl (funext fun i => by simp [dblV, glV, onesV]; ring)⟩
  zero_mem' := ⟨0, (sumFour A).zero_mem, Or.inl (funext fun i => by simp [dblV])⟩
  neg_mem' := by
    rintro z ⟨y, hy, rfl | rfl⟩
    · exact ⟨-y, (sumFour A).neg_mem hy, Or.inl (funext fun i => by simp [dblV])⟩
    · exact ⟨-onesV n - y, (sumFour A).sub_mem ((sumFour A).neg_mem h1) hy,
        Or.inr (funext fun i => by simp [glV, onesV]; ring)⟩

theorem mem_glueL {A : AddSubgroup (Fin n → ℤ)} {h1 : onesV n ∈ sumFour A} {z : Fin n → ℤ} :
    z ∈ glueL A h1 ↔ ∃ y ∈ sumFour A, z = dblV y ∨ z = glV y := Iff.rfl

theorem dot_dblV (w y : Fin n → ℤ) : w ⬝ᵥ dblV y = 2 * (w ⬝ᵥ y) := by
  simp only [dblV, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_glV (w y : Fin n → ℤ) : w ⬝ᵥ glV y = (∑ i, w i) + 2 * (w ⬝ᵥ y) := by
  simp only [glV, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dblV_dot (y w : Fin n → ℤ) : dblV y ⬝ᵥ w = 2 * (y ⬝ᵥ w) := by
  rw [dotProduct_comm, dot_dblV, dotProduct_comm]

theorem glV_dot (y w : Fin n → ℤ) : glV y ⬝ᵥ w = (∑ i, w i) + 2 * (y ⬝ᵥ w) := by
  rw [dotProduct_comm, dot_glV, dotProduct_comm]

theorem sum_glV (y : Fin n → ℤ) : ∑ i, glV y i = n + 2 * ∑ i, y i := by
  simp only [glV, Finset.sum_add_distrib, Finset.mul_sum]
  simp

theorem sum_dblV (y : Fin n → ℤ) : ∑ i, dblV y i = 2 * ∑ i, y i := by
  simp only [dblV, Finset.mul_sum]

theorem onesV_dot (w : Fin n → ℤ) : onesV n ⬝ᵥ w = ∑ i, w i := by
  simp [onesV, dotProduct]

/-- `y_i − y_i²` is even, so `Σy ≡ y·y (mod 2)`. -/
theorem two_dvd_sum_sub_dot (y : Fin n → ℤ) : (2 : ℤ) ∣ (∑ i, y i) - y ⬝ᵥ y := by
  rw [dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self (y i - 1)
  exact ⟨-k, by linear_combination -hk⟩

/-- In a doubly-even self-dual `A`, the all-ones vector is in `A`, and in `Λ₀` when `4 ∣ n`. -/
theorem onesV_mem_sumFour {A : AddSubgroup (Fin n → ℤ)} (hA : SelfDualEven A) (hn : (4 : ℤ) ∣ n) :
    onesV n ∈ sumFour A := by
  refine ⟨hA.dual _ fun y hy => ?_, by simpa [onesV] using hn⟩
  rw [onesV_dot]
  have h1 := two_dvd_sum_sub_dot y
  have h2 := hA.even y hy
  omega

/-- `2eᵢ` is in a self-dual `A`. -/
theorem two_single_mem' {A : AddSubgroup (Fin n → ℤ)} (hA : SelfDualEven A) (i : Fin n) :
    (Pi.single i 2 : Fin n → ℤ) ∈ A := by
  refine hA.dual _ fun y _ => ⟨y i, ?_⟩
  rw [dotProduct_comm, dotProduct_single]
  ring

/-- `4eᵢ ∈ Λ₀`. -/
theorem four_single_mem {A : AddSubgroup (Fin n → ℤ)} (hA : SelfDualEven A) (i : Fin n) :
    (Pi.single i 4 : Fin n → ℤ) ∈ sumFour A := by
  have h : (Pi.single i 4 : Fin n → ℤ) = Pi.single i 2 + Pi.single i 2 := by
    rw [← Pi.single_add]; norm_num
  refine ⟨h ▸ A.add_mem (two_single_mem' hA i) (two_single_mem' hA i), ?_⟩
  simp

variable {A : AddSubgroup (Fin n → ℤ)} {h1 : onesV n ∈ sumFour A}

/-- **Integral**: `8 ∣ z·z'` on `L`, i.e. the form `⅛ x·y` is integral. -/
theorem glueL_int (hA : SelfDualEven A) (hn : (8 : ℤ) ∣ n) {z z' : Fin n → ℤ} (hz : z ∈ glueL A h1)
    (hz' : z' ∈ glueL A h1) : (8 : ℤ) ∣ z ⬝ᵥ z' := by
  obtain ⟨y, ⟨hyA, hy4⟩, rfl | rfl⟩ := hz <;> obtain ⟨y', ⟨hyA', hy4'⟩, rfl | rfl⟩ := hz' <;>
    have hd := hA.dot y hyA y' hyA'
  · rw [dblV_dot, dot_dblV]; omega
  · rw [dblV_dot, dot_glV]; omega
  · rw [glV_dot, sum_dblV, dot_dblV]; omega
  · rw [glV_dot, sum_glV, dot_glV]; omega

/-- **Even**: `16 ∣ z·z` on `L`, i.e. `⅛ z·z` is even. -/
theorem glueL_even (hA : SelfDualEven A) (hn : (16 : ℤ) ∣ n) {z : Fin n → ℤ} (hz : z ∈ glueL A h1) :
    (16 : ℤ) ∣ z ⬝ᵥ z := by
  obtain ⟨y, ⟨hyA, hy4⟩, rfl | rfl⟩ := hz <;> have he := hA.even y hyA
  · rw [dblV_dot, dot_dblV]; omega
  · rw [glV_dot, sum_glV, dot_glV]; omega

/-- **Rootless**: every nonzero vector of `L` has `z·z ≥ 32`, i.e. norm `⅛ z·z ≥ 4`. -/
theorem glueL_min (hA : SelfDualEven A) (hR : FrameRoots A) (hn : 32 ≤ n) {z : Fin n → ℤ}
    (hz : z ∈ glueL A h1) (h0 : z ≠ 0) : 32 ≤ z ⬝ᵥ z := by
  obtain ⟨y, ⟨hyA, hy4⟩, rfl | rfl⟩ := hz
  · have hy0 : y ≠ 0 := by
      rintro rfl
      exact h0 (funext fun i => by simp [dblV])
    have hpos : 0 < y ⬝ᵥ y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (fun h => hy0 (dotProduct_self_eq_zero.1 h.symm))
    have he := hA.even y hyA
    have hne : y ⬝ᵥ y ≠ 4 := by
      intro h4
      choose u hu using hR y hyA h4
      have hyu : y = fun i => 2 * u i := funext hu
      have hsum : ∑ i, y i = 2 * ∑ i, u i := by rw [hyu, Finset.mul_sum]
      have hdot : y ⬝ᵥ y = 4 * (u ⬝ᵥ u) := by
        rw [hyu]; simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hp := two_dvd_sum_sub_dot u
      omega
    rw [dblV_dot, dot_dblV]
    omega
  · calc (32 : ℤ) ≤ n := by exact_mod_cast hn
      _ = ∑ _i : Fin n, (1 : ℤ) := by simp
      _ ≤ glV y ⬝ᵥ glV y := Finset.sum_le_sum fun i _ => by
          simp only [glV]
          rcases le_or_gt 0 (y i) with h | h <;> nlinarith

/-- The integer core of self-duality: a vector pairing into `8ℤ` with all of `L` lies in `L`. -/
theorem glueL_dual_int (hA : SelfDualEven A) (hn : (8 : ℤ) ∣ n) (i0 : Fin n) (w : Fin n → ℤ)
    (hw : ∀ z ∈ glueL A h1, (8 : ℤ) ∣ w ⬝ᵥ z) : w ∈ glueL A h1 := by
  -- all coordinates of `w` have one parity
  have hpar : ∀ i, (2 : ℤ) ∣ w i - w i0 := by
    intro i
    have hmem : (Pi.single i 2 - Pi.single i0 2 : Fin n → ℤ) ∈ sumFour A :=
      ⟨A.sub_mem (two_single_mem' hA i) (two_single_mem' hA i0), by simp⟩
    have h := hw _ ⟨_, hmem, Or.inl rfl⟩
    rw [dot_dblV, dotProduct_sub, dotProduct_single, dotProduct_single] at h
    omega
  -- the even case
  have key : ∀ w' : Fin n → ℤ, (∀ i, (2 : ℤ) ∣ w' i) → (∀ z ∈ glueL A h1, (8 : ℤ) ∣ w' ⬝ᵥ z) →
      w' ∈ glueL A h1 := by
    intro w' hev hw'
    choose u hu using hev
    have hwu : w' = dblV u := funext hu
    rw [hwu] at hw' ⊢
    have huA : u ∈ A := by
      refine hA.dual u fun y hy => ?_
      have hs := hA.dot _ h1.1 y hy
      rw [onesV_dot] at hs
      by_cases h4 : (4 : ℤ) ∣ ∑ i, y i
      · have h := hw' _ ⟨y, ⟨hy, h4⟩, Or.inl rfl⟩
        rw [dblV_dot, dot_dblV] at h
        omega
      · have hmem : y + Pi.single i0 2 ∈ sumFour A := by
          refine ⟨A.add_mem hy (two_single_mem' hA i0), ?_⟩
          simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
          omega
        have h := hw' _ ⟨_, hmem, Or.inl rfl⟩
        rw [dblV_dot, dot_dblV, dotProduct_add, dotProduct_single] at h
        omega
    have hs := hw' _ ⟨0, (sumFour A).zero_mem, Or.inr rfl⟩
    rw [dblV_dot, dot_glV] at hs
    simp only [dotProduct_zero, mul_zero, add_zero] at hs
    exact ⟨u, ⟨huA, by omega⟩, Or.inl rfl⟩
  rcases Int.emod_two_eq_zero_or_one (w i0) with h | h
  · exact key w (fun i => by have := hpar i; omega) hw
  · have hone : onesV n ∈ glueL A h1 := ⟨0, (sumFour A).zero_mem, Or.inr (funext fun i => by simp [glV, onesV])⟩
    have hw1 : w - onesV n ∈ glueL A h1 := by
      refine key _ (fun i => ?_) fun z hz => ?_
      · have := hpar i; simp only [Pi.sub_apply, onesV]; omega
      · rw [sub_dotProduct]
        exact dvd_sub (hw z hz) (glueL_int hA hn hone hz)
    simpa using (glueL A h1).add_mem hw1 hone

theorem castDot (a b : Fin n → ℤ) :
    (fun i => (a i : ℚ)) ⬝ᵥ (fun i => (b i : ℚ)) = ((a ⬝ᵥ b : ℤ) : ℚ) := by
  simp [dotProduct]

/-- **Unimodular: `L` is its own dual.** A rational vector pairs integrally with `L` under `⅛ x·y` exactly when it is
in `L`. -/
theorem glueL_dual (hA : SelfDualEven A) (hn : (8 : ℤ) ∣ n) (i0 : Fin n) (v : Fin n → ℚ) :
    (∀ z ∈ glueL A h1, ∃ t : ℤ, v ⬝ᵥ (fun i => (z i : ℚ)) = 8 * t) ↔
      ∃ z ∈ glueL A h1, v = fun i => (z i : ℚ) := by
  constructor
  · intro hv
    have hint : ∀ i, ∃ m : ℤ, v i = m := by
      intro i
      obtain ⟨t, ht⟩ := hv _ ⟨_, four_single_mem hA i, Or.inl rfl⟩
      refine ⟨t, ?_⟩
      have hvec : (fun j => ((dblV (Pi.single i 4 : Fin n → ℤ) j : ℤ) : ℚ)) = Pi.single i (8 : ℚ) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [dblV]
        · simp [dblV, hj]
      rw [hvec, dotProduct_single] at ht
      linarith
    choose w hw using hint
    have hvw : v = fun i => (w i : ℚ) := funext hw
    refine ⟨w, glueL_dual_int hA hn i0 w fun z hz => ?_, hvw⟩
    obtain ⟨t, ht⟩ := hv z hz
    rw [hvw, castDot] at ht
    exact ⟨t, by exact_mod_cast ht⟩
  · rintro ⟨z0, hz0, rfl⟩ z hz
    obtain ⟨t, ht⟩ := glueL_int hA hn hz0 hz
    exact ⟨t, by rw [castDot, ht]; push_cast; ring⟩

/-- **`L` and `2A` are 2-neighbours**: the vectors of `L` with even coordinates are exactly `2Λ₀`; `𝟙 ∈ L` is not
even, and `2·2eᵢ ∈ 2A` is not in `L`. -/
theorem glueL_neighbour (hA : SelfDualEven A) (i0 : Fin n) :
    (∀ z : Fin n → ℤ, (z ∈ glueL A h1 ∧ ∀ i, (2 : ℤ) ∣ z i) ↔ ∃ y ∈ sumFour A, z = dblV y) ∧
      onesV n ∈ glueL A h1 ∧ ¬ (2 : ℤ) ∣ onesV n i0 ∧
      Pi.single i0 2 ∈ A ∧ dblV (Pi.single i0 2 : Fin n → ℤ) ∉ glueL A h1 := by
  refine ⟨fun z => ⟨?_, ?_⟩, ⟨0, (sumFour A).zero_mem, Or.inr (funext fun i => by simp [glV, onesV])⟩,
    by simp [onesV], two_single_mem' hA i0, ?_⟩
  · rintro ⟨⟨y, hy, rfl | rfl⟩, hev⟩
    · exact ⟨y, hy, rfl⟩
    · have := hev i0; simp only [glV] at this; omega
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy, Or.inl rfl⟩, fun i => ⟨y i, rfl⟩⟩
  · rintro ⟨y, ⟨_, hy4⟩, h | h⟩
    · have hy : y = Pi.single i0 2 := funext fun i => by
        have := congrFun h i; simp only [dblV] at this; omega
      rw [hy] at hy4
      simp at hy4
    · have := congrFun h i0; simp [dblV, glV] at this; omega

end Glue

/-! ## 3. The two rank-32 rungs of the record, glued rootless -/

section Rung32

theorem castDotQ {n : ℕ} (a b : Fin n → ℤ) :
    (fun i => (a i : ℚ)) ⬝ᵥ (fun i => (b i : ℚ)) = ((a ⬝ᵥ b : ℤ) : ℚ) := by
  simp [dotProduct]

/-- From the record's form of "even unimodular" (`RH.PrimeLadder.EvenUnimodular`, over `ℚ`) to `SelfDualEven`. -/
theorem selfDualEven_of {n : ℕ} {A : AddSubgroup (Fin n → ℤ)} (hdot : ∀ y ∈ A, ∀ y' ∈ A, (2 : ℤ) ∣ y ⬝ᵥ y')
    (hev : ∀ y ∈ A, (4 : ℤ) ∣ y ⬝ᵥ y)
    (hdual : ∀ v : Fin n → ℚ, (∀ y ∈ A, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
      ∃ y ∈ A, v = fun i => (y i : ℚ)) : SelfDualEven A := by
  refine ⟨hdot, hev, fun w hw => ?_⟩
  obtain ⟨y, hy, hwy⟩ := (hdual fun i => (w i : ℚ)).1 fun y hy => by
    obtain ⟨t, ht⟩ := hw y hy
    exact ⟨t, by rw [castDotQ, ht]; push_cast; ring⟩
  have : w = y := funext fun i => by exact_mod_cast congrFun hwy i
  exact this ▸ hy

theorem val_le_sq (a : ℤ) : ((((a : ℤ) : ZMod 2).val : ℕ) : ℤ) ≤ a * a := by
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · have h0 : ((a : ZMod 2)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).2 (Int.dvd_of_emod_eq_zero h)
    rw [h0, ZMod.val_zero]
    push_cast
    exact mul_self_nonneg a
  · have ha : a ≠ 0 := by rintro rfl; simp at h
    have hlt : ((a : ZMod 2)).val < 2 := ZMod.val_lt _
    have h1 : (1 : ℤ) ≤ a * a := by rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
    have : ((((a : ℤ) : ZMod 2).val : ℕ) : ℤ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
    linarith

/-- The weight of `y mod 2` is at most `y·y`. -/
theorem wt_le_dot {n : ℕ} (y : Fin n → ℤ) : (RH.CodeLadder.wt (redN n y) : ℤ) ≤ y ⬝ᵥ y := by
  rw [RH.CodeLadder.wt_eq_sum_val, dotProduct]
  push_cast
  exact Finset.sum_le_sum fun i _ => by rw [RH.CodeLadder.redN_apply]; exact val_le_sq (y i)

/-- A code with no nonzero word of weight below 5 has only the frame roots. -/
theorem frameRoots_of_minWeight {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2))
    (hmin : ∀ w ∈ rowCode gen, w ≠ 0 → 5 ≤ RH.CodeLadder.wt w) : FrameRoots (constrA gen) := by
  intro y hy h4 i
  have h0 : redN n y = 0 := by
    by_contra hne
    have h5 : (5 : ℤ) ≤ RH.CodeLadder.wt (redN n y) := by
      exact_mod_cast hmin _ (show redN n y ∈ rowCode gen from hy) hne
    have hle := wt_le_dot y
    omega
  have : (redN n y) i = 0 := by rw [h0]; rfl
  rw [RH.CodeLadder.redN_apply] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this

/-- Construction A of `RM(2, 5)` is self-dual and doubly even. -/
theorem rm_selfDualEven : SelfDualEven (constrA rmGenF) := by
  have h := RH.CodeDescent.rm_middle_even_unimodular 2 (by norm_num)
  rw [show 2 * 2 + 1 = 5 from rfl, RH.CodeDescent.constrA_monGen_two_five] at h
  exact selfDualEven_of h.1 h.2.1 h.2.2.1

/-- Construction A of `RM(2, 5)` has only the frame roots (minimum weight 8). -/
theorem rm_frameRoots : FrameRoots (constrA rmGenF) := by
  rw [← RH.CodeDescent.constrA_monGen_two_five]
  exact frameRoots_of_minWeight _ fun w hw h0 =>
    le_trans (by norm_num) (RH.CodeDescent.rm_minWeight 2 5 w hw h0)

/-- Construction A of `QR(31)` is self-dual and doubly even. -/
theorem qr_selfDualEven : SelfDualEven (constrA qrGenF) := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have h := (RH.PrimeLadder.qr_evenUnimodular 31 (by norm_num)).1
  unfold RH.PrimeLadder.EvenUnimodular at h
  rw [RH.PrimeLadder.constrA_qr31] at h
  exact selfDualEven_of h.1 h.2.1 h.2.2

/-- Construction A of `QR(31)` has only the frame roots (minimum weight 8). -/
theorem qr_frameRoots : FrameRoots (constrA qrGenF) := by
  rw [← RH.PrimeLadder.constrA_qr31]
  exact frameRoots_of_minWeight _ fun w hw h0 => le_trans (by norm_num) (RH.PrimeLadder.qr31_minWeight w hw h0)

/-- The rootless rank-32 lattice glued from `RM(2, 5)`. -/
def L32rm : AddSubgroup (Fin 32 → ℤ) := glueL (constrA rmGenF) (onesV_mem_sumFour rm_selfDualEven (by norm_num))

/-- The rootless rank-32 lattice glued from `QR(31)`. -/
def L32qr : AddSubgroup (Fin 32 → ℤ) := glueL (constrA qrGenF) (onesV_mem_sumFour qr_selfDualEven (by norm_num))

/-- The statement of "even unimodular rootless of rank 32" for the form `⅛ x·y` on `L ⊆ ℤ³²`. -/
def EvenUnimodularRootless (L : AddSubgroup (Fin 32 → ℤ)) : Prop :=
  (∀ z ∈ L, ∀ z' ∈ L, (8 : ℤ) ∣ z ⬝ᵥ z') ∧ (∀ z ∈ L, (16 : ℤ) ∣ z ⬝ᵥ z) ∧
    (∀ v : Fin 32 → ℚ, (∀ z ∈ L, ∃ t : ℤ, v ⬝ᵥ (fun i => (z i : ℚ)) = 8 * t) ↔ ∃ z ∈ L, v = fun i => (z i : ℚ)) ∧
    (∀ z ∈ L, z ≠ 0 → 32 ≤ z ⬝ᵥ z)

theorem evenUnimodularRootless_of {A : AddSubgroup (Fin 32 → ℤ)} (hA : SelfDualEven A) (hR : FrameRoots A)
    (h1 : onesV 32 ∈ sumFour A) : EvenUnimodularRootless (glueL A h1) :=
  ⟨fun _ hz _ hz' => glueL_int hA (by norm_num) hz hz', fun _ hz => glueL_even hA (by norm_num) hz,
    glueL_dual hA (by norm_num) 0, fun _ hz h0 => glueL_min hA hR le_rfl hz h0⟩

/-- **`RM(2, 5)` glued: an even unimodular rootless lattice of rank 32.** Construction A has the 64 roots `±2eᵢ`; the glue
has none. -/
theorem rootless32_rm : EvenUnimodularRootless L32rm ∧
    {y : Fin 32 → ℤ | y ∈ constrA rmGenF ∧ y ⬝ᵥ y = 4}.ncard = 64 ∧
    {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 16} = ∅ := by
  refine ⟨evenUnimodularRootless_of rm_selfDualEven rm_frameRoots _, ?_, ?_⟩
  · have h := RH.CodeDescent.roots_count (RH.CodeDescent.monGen 2 5) fun w hw h0 =>
      le_trans (by norm_num) (RH.CodeDescent.rm_minWeight 2 5 w hw h0)
    rw [RH.CodeDescent.constrA_monGen_two_five] at h
    exact h
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz h16
    by_cases h0 : z = 0
    · subst h0; simp at h16
    · have := (evenUnimodularRootless_of rm_selfDualEven rm_frameRoots _).2.2.2 z hz h0
      omega

/-- **`QR(31)` glued: an even unimodular rootless lattice of rank 32.** -/
theorem rootless32_qr : EvenUnimodularRootless L32qr ∧
    {y : Fin 32 → ℤ | y ∈ constrA qrGenF ∧ y ⬝ᵥ y = 4}.ncard = 64 ∧
    {z : Fin 32 → ℤ | z ∈ L32qr ∧ z ⬝ᵥ z = 16} = ∅ := by
  refine ⟨evenUnimodularRootless_of qr_selfDualEven qr_frameRoots _, ?_, ?_⟩
  · have h := RH.PrimeLadder.qr31_roots
    rw [RH.PrimeLadder.constrA_qr31] at h
    exact h
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz h16
    by_cases h0 : z = 0
    · subst h0; simp at h16
    · have := (evenUnimodularRootless_of qr_selfDualEven qr_frameRoots _).2.2.2 z hz h0
      omega

end Rung32

/-! ## 4. The Galois side at the rootless rungs -/

section Galois

open RH.LeechLock (tau ThetaLeech ThetaBW f16)

/-- `r_BW(2) = 146880`: the `q²` coefficient of `Θ_BW = E₁₆ − (16320/3617)E₄Δ`. -/
theorem thetaBW_coeff_two : (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 2 = 146880 := by
  have h := RH.Rank24Ladder.bw_coeff_prime Nat.prime_two
  rw [RH.Rank24Ladder.f16_coeff_two] at h
  push_cast at h
  linear_combination (16320 / 3617 : ℂ) * h

/-- **The Eisenstein block at the rootless rungs.** The photon of rank 24 is `[12]·(1 + p¹¹)` and of rank 32 is
`[16]·(1 + p¹⁵)` (`photon_double`); the cusp form is congruent to that block mod 691 and mod 3617. -/
theorem photon_rootless {R : Type*} [CommSemiring R] (x : R) :
    RH.ShtukaFamily.photonPoly 24 x = RH.Rank24Ladder.bracket 12 x * (1 + x ^ 11) ∧
      RH.ShtukaFamily.photonPoly 32 x = RH.Rank24Ladder.bracket 16 x * (1 + x ^ 15) :=
  ⟨photon_double 11 x, photon_double 15 x⟩

end Galois

/-! ## 5. The seam -/

open RH.LeechLock (tau ThetaLeech ThetaBW f16) in
/-- **Past the doublings.** Rank 16: the algebra's last loss, zero divisors, and the rules that stay (flexible).
Rank 24: Leech, rootless, 196560 minimal vectors, and `τ ≡ 1 + p¹¹ mod 691` from integrality. Rank 32: the record's
two codes glued rootless, `Θ_BW` with 146880 minimal vectors, and `a₁₆ ≡ 1 + p¹⁵ mod 3617` from integrality; at each
rootless rung the Eisenstein block of the doubling is the cusp form's reduction. -/
theorem rootless_rungs :
    -- rank 16
    (sedMul ⟨e 1, e 2⟩ ⟨e 4, Oct.smul (-1) (e 7)⟩ = ⟨oZero, oZero⟩ ∧
      ∀ x y : Sed, sedMul (sedMul x y) x = sedMul x (sedMul y x)) ∧
    -- rank 24
    ({v : EuclideanSpace ℝ (Fin 24) | v ∈ RH.LeechLattice.Λ ∧ ‖v‖ ^ 2 = 2} = ∅ ∧
      (UpperHalfPlane.qExpansion 1 ThetaLeech).coeff 2 = 196560 ∧
      (∀ {p : ℕ}, p.Prime → ∀ {r t : ℤ}, (UpperHalfPlane.qExpansion 1 ThetaLeech).coeff p = r → tau p = t →
        (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - t) ∧
      1 + (2 : ℂ) ^ 11 - tau 2 = 3 * 691) ∧
    -- rank 32
    (EvenUnimodularRootless L32rm ∧ EvenUnimodularRootless L32qr ∧
      (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 1 = 0 ∧
      (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 2 = 146880 ∧
      (∀ {p : ℕ}, p.Prime → ∀ {r a : ℤ}, (UpperHalfPlane.qExpansion 1 ThetaBW).coeff p = r →
        (UpperHalfPlane.qExpansion 1 f16).coeff p = a → (3617 : ℤ) ∣ 1 + (p : ℤ) ^ 15 - a) ∧
      1 + (2 : ℂ) ^ 15 - (UpperHalfPlane.qExpansion 1 f16).coeff 2 = 9 * 3617) ∧
    -- the Eisenstein blocks at 24 and 32
    (∀ x : ℂ, RH.ShtukaFamily.photonPoly 24 x = RH.Rank24Ladder.bracket 12 x * (1 + x ^ 11) ∧
      RH.ShtukaFamily.photonPoly 32 x = RH.Rank24Ladder.bracket 16 x * (1 + x ^ 15)) :=
  ⟨⟨sed_zero_divisor, sed_flexible⟩,
    ⟨RH.LeechLattice.leech_no_roots, RH.ZetaLadder.leech_two_ladder.1,
      fun hp _ _ hr ht => RH.Rank24Ladder.ramanujan_of_leech_int hp hr ht,
      RH.ZetaLadder.leech_two_ladder.2.2.2.1⟩,
    ⟨rootless32_rm.1, rootless32_qr.1, RH.LeechLock.bw_coeff_one, thetaBW_coeff_two,
      fun hp _ _ hr ha => RH.Rank24Ladder.eisenstein3617_of_bw_int hp hr ha,
      RH.ZetaLadder.breaks_eisenstein_two.2.2.2.1⟩,
    fun x => photon_rootless x⟩

end RH.RootlessRungs
