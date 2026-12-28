import Vendor.Whole.Dec27.Collatz.HolonomyGram
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka

/-!
# The eigenlattice modification of a loop: a cycle is a balanced modification of `ℤ²`

Tom, 2026-12-28: "Build it. Eigenlines of H span index G/gcd(G,S) in ℤ²; legs are the failing gap primes".

**What was there.** The tree's modifications of a lattice at a finite set of primes (`RH.AbsoluteShtuka.LegModification`,
`Vendor/Whole/Dec14/AbsoluteShtuka`): two subgroups `L`, `L'`, the steps `down = [L : L ⊓ L']`, `up = [L' : L ⊓ L']`, their
primes the legs, the change of degree `log up − log down` as a sum over the legs (`degChange_eq_sum`), and the degree condition
`Balanced` (`balanced_iff`: `down = up`; `balanced_iff_degChange`: zero change of degree). The Frey curve of `A + B = C` is one,
never balanced (`RH.AbsoluteShtuka.freyMod`, `freyMod_not_balanced`). For Collatz: the holonomy `H = (3^m S; 0 2^k)` of a pattern
(`holo_eq`), a cycle exactly when `H` is conjugate to its diagonal over `ℤ` (`cycle_iff_holo_lens`).

**The eigenlattices** (§1). For `M = (a S; 0 b)` with `a ≠ b`, `eigenSub a S b c` is the subgroup of `ℤ²` that `M` multiplies by
`c` (`mem_eigenSub_iff`: `M v = c v`). The eigenlattice `eigenLattice a S b` is the sum of the two, for `c = a` and `c = b`.
**`mem_eigenLattice_iff`**: it is `{v : d ∣ v₁}`, `d = (b − a)/gcd(b − a, S)`: the line of `a` is `ℤ × 0`, and the line of `b`
meets `ℤ²` in the multiples of `(S, b − a)/gcd`. **`index_eigenLattice`**: its index in `ℤ²` is `|d|`.

**The modification** (§2). `eigenMod a S b`: `L` the eigenlattice, `L' = ℤ²`, legs the primes of `|d|`. `down = 1`, `up = |d|`
(`eigenMod_down`, `eigenMod_up`). **`eigenMod_balanced_iff`**: balanced exactly when `b − a ∣ S`.
**`mem_legs_iff`**: a prime is a leg exactly when the full power of it in `b − a` does not divide `S`.

**The loop** (§3). `loopMod ε K`: the modification of the holonomy of a pattern, `a = 3^m`, `b = 2^K`, so `b − a = G`.
**`cycle_iff_balanced`**: a pattern with `3^m < 2^K` carries a whole-number cycle exactly when its modification is balanced,
equivalently its change of degree is zero (`cycle_iff_degChange`). **`mem_loop_legs_iff`**: the legs are the primes of the gap
at which the cycle test fails, the `p` with `p^{v_p(G)} ∤ S`; `loop_legs_subset`: they are primes of the gap.

**What it teaches.** In the tree's language a loop is a modification of `ℤ²` at the primes of its gap: the lattice of the two
eigenvectors of its holonomy against the whole lattice. Its change of degree, `log(G/gcd(G, S))`, is a sum of local terms over
the primes where the cycle test fails, and a cycle is exactly a loop whose modification satisfies the degree condition. The Frey
curve of the same triple is never balanced (`freyMod_not_balanced`); the loop's modification is balanced exactly on cycles.

**Triviality check.** The eigenvectors of a triangular `2 × 2` matrix, and an index computed as the kernel of `v ↦ v₁ mod |d|`;
balanced is `|d| = 1`, i.e. `G ∣ S`, which is `pattern_cycle_iff`. What is new is the object: the cycle condition as the degree
condition of a lattice modification whose legs are the failing primes. **Not here:** a bound on its change of degree that forces
it to be nonzero.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-! ## 1. The eigenlattices of `(a S; 0 b)` -/

/-- The vectors of `ℤ²` that `(a S; 0 b)` multiplies by `c`. -/
def eigenSub (a S b c : ℤ) : AddSubgroup (Fin 2 → ℤ) where
  carrier := {v | (a - c) * v 0 + S * v 1 = 0 ∧ (b - c) * v 1 = 0}
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply]
    exact ⟨by linear_combination h1 + h3, by linear_combination h2 + h4⟩
  zero_mem' := by simp
  neg_mem' := by
    rintro v ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩

/-- **`eigenSub a S b c` is the eigenspace of `c`**: `v` is in it exactly when `(a S; 0 b) v = c v`. -/
theorem mem_eigenSub_iff (a S b c : ℤ) (v : Fin 2 → ℤ) :
    v ∈ eigenSub a S b c ↔ (!![a, S; 0, b] : Matrix (Fin 2) (Fin 2) ℤ).mulVec v = c • v := by
  show ((a - c) * v 0 + S * v 1 = 0 ∧ (b - c) * v 1 = 0) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      linear_combination h1
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      linear_combination h2
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at h0 h1
    exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- The eigenlattice: the sum of the two eigen-sublattices. -/
def eigenLattice (a S b : ℤ) : AddSubgroup (Fin 2 → ℤ) := eigenSub a S b a ⊔ eigenSub a S b b

/-- The gcd of `b − a` and `S`. -/
def eigenGcd (a S b : ℤ) : ℤ := GCDMonoid.gcd (b - a) S

/-- `d = (b − a)/gcd(b − a, S)`. -/
def eigenD (a S b : ℤ) : ℤ := (b - a) / eigenGcd a S b

theorem eigenGcd_ne_zero {a S b : ℤ} (hab : a ≠ b) : eigenGcd a S b ≠ 0 := by
  unfold eigenGcd
  rw [Ne, _root_.gcd_eq_zero_iff]
  exact fun h => hab (by linarith [h.1])

theorem eigenD_mul {a S b : ℤ} (_hab : a ≠ b) : eigenD a S b * eigenGcd a S b = b - a :=
  Int.ediv_mul_cancel (gcd_dvd_left _ _)

theorem eigenS_mul (a S b : ℤ) : S / eigenGcd a S b * eigenGcd a S b = S :=
  Int.ediv_mul_cancel (gcd_dvd_right _ _)

theorem eigenD_coprime {a S b : ℤ} (hab : a ≠ b) : IsCoprime (eigenD a S b) (S / eigenGcd a S b) :=
  isCoprime_div_gcd_div_gcd_of_gcd_ne_zero (eigenGcd_ne_zero hab)

theorem eigenD_ne_zero {a S b : ℤ} (hab : a ≠ b) : eigenD a S b ≠ 0 := by
  intro h
  have := eigenD_mul (S := S) hab
  rw [h, zero_mul] at this
  exact hab (by linarith)

/-- **The eigenlattice is `{v : d ∣ v₁}`.** -/
theorem mem_eigenLattice_iff {a S b : ℤ} (hab : a ≠ b) (v : Fin 2 → ℤ) :
    v ∈ eigenLattice a S b ↔ eigenD a S b ∣ v 1 := by
  set g := eigenGcd a S b
  set d := eigenD a S b
  set s := S / g
  have hd : d * g = b - a := eigenD_mul hab
  have hs : s * g = S := eigenS_mul a S b
  have hg : g ≠ 0 := eigenGcd_ne_zero hab
  constructor
  · intro hv
    obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.1 hv
    obtain ⟨-, hy2⟩ : (a - a) * y 0 + S * y 1 = 0 ∧ (b - a) * y 1 = 0 := hy
    obtain ⟨hz1, -⟩ : (a - b) * z 0 + S * z 1 = 0 ∧ (b - b) * z 1 = 0 := hz
    have hy1 : y 1 = 0 := by
      rcases mul_eq_zero.1 hy2 with h | h
      · exact absurd (by linarith : a = b) hab
      · exact h
    have hv1 : v 1 = z 1 := by rw [← hyz, Pi.add_apply, hy1, zero_add]
    have h3 : g * (d * z 0) = g * (s * z 1) := by
      linear_combination (-1 : ℤ) * hz1 + z 0 * hd - z 1 * hs
    have h4 : d * z 0 = s * z 1 := mul_left_cancel₀ hg h3
    rw [hv1]
    exact (eigenD_coprime hab).dvd_of_dvd_mul_left ⟨z 0, by rw [← h4]⟩
  · rintro ⟨t, ht⟩
    refine AddSubgroup.mem_sup.2 ⟨![v 0 - s * t, 0], ?_, ![s * t, d * t], ?_, ?_⟩
    · show (a - a) * (v 0 - s * t) + S * 0 = 0 ∧ (b - a) * 0 = 0
      constructor <;> ring
    · show (a - b) * (s * t) + S * (d * t) = 0 ∧ (b - b) * (d * t) = 0
      constructor
      · linear_combination (s * t) * hd - (d * t) * hs
      · ring
    · funext i
      fin_cases i
      · simp
      · simp [ht]

/-- The index `|d|`. -/
def eigenIndex (a S b : ℤ) : ℕ := (eigenD a S b).natAbs

/-- **The index of the eigenlattice in `ℤ²` is `|d| = |b − a|/gcd(b − a, S)`.** -/
theorem index_eigenLattice {a S b : ℤ} (hab : a ≠ b) : (eigenLattice a S b).index = eigenIndex a S b := by
  let f : (Fin 2 → ℤ) →+ ZMod (eigenIndex a S b) :=
    { toFun := fun v => ((v 1 : ℤ) : ZMod (eigenIndex a S b))
      map_zero' := by simp
      map_add' := fun v w => by simp }
  have hn : ((eigenIndex a S b : ℕ) : ℤ) = |eigenD a S b| := Int.natCast_natAbs _
  have hker : eigenLattice a S b = f.ker := by
    ext v
    rw [mem_eigenLattice_iff hab, AddMonoidHom.mem_ker]
    show _ ↔ ((v 1 : ℤ) : ZMod (eigenIndex a S b)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn, abs_dvd]
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨![0, t], by simp [f]⟩
  rw [hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj]
  simp [Nat.card_zmod]

theorem eigenIndex_ne_zero {a S b : ℤ} (hab : a ≠ b) : eigenIndex a S b ≠ 0 :=
  Int.natAbs_ne_zero.2 (eigenD_ne_zero hab)

/-! ## 2. The modification -/

/-- **The eigenlattice modification**: `L` the eigenlattice, `L' = ℤ²`, legs the primes of `|d|`. -/
def eigenMod (a S b : ℤ) (hab : a ≠ b) : RH.AbsoluteShtuka.LegModification (Fin 2 → ℤ) where
  L := eigenLattice a S b
  L' := ⊤
  legs := (eigenIndex a S b).primeFactors
  legs_prime _ hp := Nat.prime_of_mem_primeFactors hp
  down_ne_zero := by rw [inf_top_eq, AddSubgroup.relIndex_self]; norm_num
  up_ne_zero := by
    rw [inf_top_eq, AddSubgroup.relIndex_top_right, index_eigenLattice hab]
    exact eigenIndex_ne_zero hab
  down_legs := by rw [inf_top_eq, AddSubgroup.relIndex_self]; simp
  up_legs := by rw [inf_top_eq, AddSubgroup.relIndex_top_right, index_eigenLattice hab]

theorem eigenMod_down {a S b : ℤ} (hab : a ≠ b) : (eigenMod a S b hab).down = 1 := by
  show (eigenLattice a S b ⊓ ⊤).relIndex (eigenLattice a S b) = 1
  rw [inf_top_eq, AddSubgroup.relIndex_self]

theorem eigenMod_up {a S b : ℤ} (hab : a ≠ b) : (eigenMod a S b hab).up = eigenIndex a S b := by
  show (eigenLattice a S b ⊓ ⊤).relIndex ⊤ = eigenIndex a S b
  rw [inf_top_eq, AddSubgroup.relIndex_top_right, index_eigenLattice hab]

/-- `|d| = 1` exactly when `b − a ∣ S`. -/
theorem eigenIndex_eq_one_iff {a S b : ℤ} (hab : a ≠ b) : eigenIndex a S b = 1 ↔ (b - a) ∣ S := by
  have hd := eigenD_mul (S := S) hab
  have hs := eigenS_mul a S b
  rw [eigenIndex, ← Int.isUnit_iff_natAbs_eq]
  constructor
  · intro hu
    obtain ⟨u, hu⟩ := hu
    refine ⟨(S / eigenGcd a S b) * ↑u⁻¹, ?_⟩
    rw [← hd, ← hu]
    calc S = S / eigenGcd a S b * eigenGcd a S b := hs.symm
      _ = ↑u * eigenGcd a S b * ((S / eigenGcd a S b) * ↑u⁻¹) := by
          rw [show (↑u : ℤ) * eigenGcd a S b * ((S / eigenGcd a S b) * ↑u⁻¹) =
            (↑u * ↑u⁻¹) * (S / eigenGcd a S b * eigenGcd a S b) by ring, Units.mul_inv, one_mul]
  · intro h
    have hg := eigenGcd_ne_zero (S := S) hab
    have h2 : eigenD a S b ∣ S / eigenGcd a S b := by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, mul_right_cancel₀ hg ?_⟩
      rw [hs, mul_right_comm, hd, hc]
    exact (eigenD_coprime hab).isUnit_of_dvd h2

/-- **The modification is balanced exactly when `b − a ∣ S`.** -/
theorem eigenMod_balanced_iff {a S b : ℤ} (hab : a ≠ b) : (eigenMod a S b hab).Balanced ↔ (b - a) ∣ S := by
  rw [RH.AbsoluteShtuka.LegModification.balanced_iff, eigenMod_down, eigenMod_up, eq_comm, eigenIndex_eq_one_iff hab]

/-- **The legs are the primes whose full power in `b − a` does not divide `S`.** -/
theorem mem_legs_iff {a S b : ℤ} (hab : a ≠ b) {p : ℕ} (hp : p.Prime) :
    p ∈ (eigenMod a S b hab).legs ↔ ¬ p ^ ((b - a).natAbs.factorization p) ∣ S.natAbs := by
  show p ∈ (eigenIndex a S b).primeFactors ↔ _
  set Gn := (b - a).natAbs
  set dn := eigenIndex a S b
  set gn := (eigenGcd a S b).natAbs
  have hGn : Gn = dn * gn := by
    show (b - a).natAbs = (eigenD a S b).natAbs * (eigenGcd a S b).natAbs
    rw [← Int.natAbs_mul, eigenD_mul hab]
  have hgn : gn = Nat.gcd Gn S.natAbs := by
    show (GCDMonoid.gcd (b - a) S).natAbs = _
    rw [← Int.coe_gcd, Int.natAbs_natCast]
    rfl
  have hdn0 : dn ≠ 0 := eigenIndex_ne_zero hab
  have hgn0 : gn ≠ 0 := Int.natAbs_ne_zero.2 (eigenGcd_ne_zero hab)
  have hfac : Gn.factorization p = dn.factorization p + gn.factorization p := by
    rw [hGn, Nat.factorization_mul hdn0 hgn0, Finsupp.add_apply]
  have hpow : p ^ Gn.factorization p ∣ S.natAbs ↔ p ^ Gn.factorization p ∣ gn := by
    rw [hgn, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨Nat.ordProj_dvd Gn p, h⟩, fun h => h.2⟩
  rw [Nat.mem_primeFactors, hpow, hp.pow_dvd_iff_le_factorization hgn0, hfac]
  constructor
  · rintro ⟨-, hd, -⟩ hle
    have := (hp.dvd_iff_one_le_factorization hdn0).1 hd
    omega
  · intro h
    refine ⟨hp, (hp.dvd_iff_one_le_factorization hdn0).2 (by omega), hdn0⟩

/-! ## 3. The loop -/

/-- The modification of the holonomy of the first `K` letters of `ε`: `a = 3^m`, `b = 2^K`. -/
def loopMod (ε : ℕ → Bool) (K : ℕ) (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) : RH.AbsoluteShtuka.LegModification (Fin 2 → ℤ) :=
  eigenMod ((3 : ℤ) ^ patOdd ε K) (patGap ε K) (2 ^ K) hne

/-- **Its lattice is the sums of an eigenvector of the holonomy for `3^m` and one for `2^K`.** -/
theorem mem_loopMod_L (ε : ℕ → Bool) (K : ℕ) (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) (v : Fin 2 → ℤ) :
    v ∈ (loopMod ε K hne).L ↔ ∃ y z : Fin 2 → ℤ, (holo ε K).mulVec y = (3 : ℤ) ^ patOdd ε K • y ∧
      (holo ε K).mulVec z = (2 : ℤ) ^ K • z ∧ y + z = v := by
  show v ∈ eigenSub _ _ _ _ ⊔ eigenSub _ _ _ _ ↔ _
  rw [AddSubgroup.mem_sup, holo_eq]
  simp only [mem_eigenSub_iff]
  constructor
  · rintro ⟨y, hy, z, hz, h⟩
    exact ⟨y, z, hy, hz, h⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨y, hy, z, hz, h⟩

theorem three_pow_ne_two_pow_of_lt {ε : ℕ → Bool} {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K := by
  have : ((3 ^ patOdd ε K : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast hlt
  push_cast at this
  exact this.ne

/-- **A pattern carries a whole-number cycle exactly when its modification is balanced.** -/
theorem cycle_iff_balanced (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      (loopMod ε K (three_pow_ne_two_pow_of_lt hlt)).Balanced := by
  rw [pattern_cycle_iff ε hlt]
  exact (eigenMod_balanced_iff _).symm

/-- **Equivalently, its change of degree is zero.** -/
theorem cycle_iff_degChange (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      (loopMod ε K (three_pow_ne_two_pow_of_lt hlt)).degChange = 0 := by
  rw [cycle_iff_balanced ε hlt, RH.AbsoluteShtuka.LegModification.balanced_iff_degChange]

/-- **The legs are the primes of the gap at which the cycle test fails**: the `p` with `p^{v_p(G)} ∤ S`. -/
theorem mem_loop_legs_iff (ε : ℕ → Bool) {K : ℕ} (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) {p : ℕ} (hp : p.Prime) :
    p ∈ (loopMod ε K hne).legs ↔ ¬ p ^ ((gapZ ε K).natAbs.factorization p) ∣ patGap ε K := by
  rw [loopMod, mem_legs_iff _ hp, Int.natAbs_natCast]
  rfl

/-- The legs are primes of the gap. -/
theorem loop_legs_subset (ε : ℕ → Bool) {K : ℕ} (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) :
    (loopMod ε K hne).legs ⊆ (gapZ ε K).natAbs.primeFactors := by
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ eigenIndex ((3 : ℤ) ^ patOdd ε K) (patGap ε K) (2 ^ K) := Nat.dvd_of_mem_primeFactors hp
  have h0 : (gapZ ε K).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero, gapZ]; exact sub_ne_zero.2 hne.symm
  refine Nat.mem_primeFactors.2 ⟨hp', dvd_trans hd ?_, h0⟩
  refine ⟨(eigenGcd ((3 : ℤ) ^ patOdd ε K) (patGap ε K) (2 ^ K)).natAbs, ?_⟩
  rw [eigenIndex, ← Int.natAbs_mul, eigenD_mul hne]
  rfl

end RH.Collatz
