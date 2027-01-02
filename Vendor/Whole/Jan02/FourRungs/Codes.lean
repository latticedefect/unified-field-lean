import Vendor.Whole.Dec24.PlaneJoins.CascadeCounts
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair
import Vendor.Whole.Dec24.ThetaEveryRank.Instances
import Vendor.Whole.Dec29.ThroatLattice.CodeDuality
import Vendor.Whole.Jan01.LightVortex.Shadow
import Vendor.Whole.Jan02.FourRungs.Steps

/-!
# A code is a pattern of signs, its dual is where the pattern is bright, and the bright points count the primes

Tom, 2027-01-02: "so is number theory like interference of the codes and relativistic compression really just hiding there deep", "Join the codes".

**What the tree had**, used by name. MacWilliams' identity for every binary code, with the sum of signs in its proof (`RH.ThroatLattice.macwilliams`, `sum_sg2`), and that a code on the throat at the width `1/s` is its dual code at `s` (`throat_code_duality`, 29 December). The theta function of every doubly-even self-dual code as a modular form (`RH.PlaneJoins.thetaMF`, 24 December).
Four dimensions, as a shadow of `E₈`, count the primes (`RH.LightVortex.prime_iff_shell`). Interference with its first rung, the signs (`RH.FourRungs`, join 1113). No theorem said that a code is a case of interference.

`amplitude G u`: every word of the code is a way, and at the place `u` it has the sign `(−1)^(word · u)`. All ways are added.

* **`bright_or_dark`**: at each place all the ways agree, or they cancel to nothing. **They agree exactly on the dual code.** There is nothing between.
* **`code_energy`**: what is left of staying against the sign of each way (`left`), added over the ways, is 0 on the dual code and `2 · 2ᵏ` at every other place. So a code is the places without energy, with a gap above them.
* **`ways_times_places`**: for `k` independent rows in length `n`, the number of bright places times the number `2ᵏ` of ways is `2ⁿ`: twice the ways, half the bright places.
* **`macwilliams_is_fringes`**: MacWilliams' identity is the weight of the code read off its pattern. **`squeezed_code`**: so a code squeezed to the width `1/s` is its own pattern at the width `s`.
* **`self_bright`**: a doubly-even self-dual code is its own pattern: the bright places are its words. **`lattice_is_bright`**: the lattice made from it is the whole points at which every way agrees.
* **`bright_shell`**: for every such code of length 8 there are `240 σ₃(m)` bright whole points of squared length `4m`. **`bright_counts_primes`**: so `n ≥ 2` is prime exactly if there are `240 (n³ + 1)` of squared length `4n`.
* **`hamming_counts_primes`**: this for Hamming's code: a whole point of eight numbers is bright when 16 signs agree. `hamming_units`: the first shell is as many as the units of the fourth rung, 240.

**What it teaches.** From sixteen ways with a sign each, adding and squaring gives the lattice `E₈`, and the lattice counts the primes. The first rung of the ladder makes the lattice of the last.

**Triviality check.** `bright_or_dark` is the orthogonality of characters, and `bright_shell` is that there is one modular form of weight 4. New is the one statement from the signs to the primes, and that the codes stand in the law of join 1113.

**What it is not.** That all of number theory is this. A way to find primes: to count the points is no easier than to divide. The width `s` is a scale of the cells; that it is a boost of space-time is Hecke's step (`RH.NightLight.HeckeBoost.hecke_is_boost`), and no theorem here joins the two.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open Matrix Finset RH.ThroatLattice RH.CodeLadder RH.PlaneJoins RH.OpenAIERH.Tensor

/-! ## 1. Any binary code -/

section Code

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] (G : Matrix κ ι (ZMod 2))

/-- All the ways of a code at a place: each word with its sign there. -/
def amplitude (u : ι → ZMod 2) : ℝ := ∑ v : κ → ZMod 2, sg2 ((v ᵥ* G) ⬝ᵥ u)

omit [DecidableEq ι] in
/-- **All the ways agree, or they cancel to nothing**: they agree exactly on the dual code. -/
theorem bright_or_dark (u : ι → ZMod 2) : amplitude G u = if G *ᵥ u = 0 then (2 : ℝ) ^ Fintype.card κ else 0 := by
  rw [amplitude, ← sum_sg2]
  exact sum_congr rfl fun v _ => by rw [dotProduct_mulVec]

omit [DecidableEq ι] in
theorem bright_iff (u : ι → ZMod 2) : amplitude G u = (2 : ℝ) ^ Fintype.card κ ↔ G *ᵥ u = 0 := by
  rw [bright_or_dark]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; exact (pow_pos two_pos _).ne

theorem left_sign (a : ZMod 2) : left ((sg2 a : ℝ) : ℂ) = 2 - 2 * sg2 a := by
  rw [left_eq, Complex.norm_real, Complex.ofReal_re, sg2]
  split_ifs <;> norm_num

omit [DecidableEq ι] in
/-- **A code is the places without energy**, and every other place has the same energy above them. -/
theorem code_energy (u : ι → ZMod 2) : ∑ v : κ → ZMod 2, left ((sg2 ((v ᵥ* G) ⬝ᵥ u) : ℝ) : ℂ) = if G *ᵥ u = 0 then 0 else 2 * (2 : ℝ) ^ Fintype.card κ := by
  have h := bright_or_dark G u
  rw [amplitude] at h
  simp only [left_sign, sum_sub_distrib, ← mul_sum, h]
  have c : ∑ _v : κ → ZMod 2, (2 : ℝ) = 2 * 2 ^ Fintype.card κ := by
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]; push_cast; ring
  rw [c]; split_ifs <;> ring

/-- **More ways, fewer bright places**: for independent rows their product is the number of all places. -/
theorem ways_times_places (hinj : Function.Injective fun v : κ → ZMod 2 => v ᵥ* G) :
    (univ.filter fun u : ι → ZMod 2 => G *ᵥ u = 0).card * 2 ^ Fintype.card κ = 2 ^ Fintype.card ι := by
  have h1 : ∑ u, amplitude G u = ((univ.filter fun u : ι → ZMod 2 => G *ᵥ u = 0).card : ℝ) * 2 ^ Fintype.card κ := by
    simp only [bright_or_dark, ← sum_filter, sum_const, nsmul_eq_mul]
  have h2 : ∑ u, amplitude G u = (2 : ℝ) ^ Fintype.card ι := by
    simp only [amplitude]
    rw [sum_comm]
    have e : ∀ v : κ → ZMod 2, ∑ u : ι → ZMod 2, sg2 ((v ᵥ* G) ⬝ᵥ u) = if v = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := fun v => by
      simp only [dotProduct_comm (v ᵥ* G), sum_sg2]
      refine if_congr ⟨fun h => hinj (by simpa using h), fun h => by rw [h, zero_vecMul]⟩ rfl rfl
    simp only [e, sum_ite_eq', mem_univ, if_true]
  rw [h1] at h2
  exact_mod_cast h2

/-- **MacWilliams' identity is the pattern read off**: the weight of the code is that of the places, each with its amplitude. -/
theorem macwilliams_is_fringes (x y : ℝ) : codeSum G (x + y) (x - y) = ∑ u : ι → ZMod 2, amplitude G u * ∏ i, if u i = 0 then x else y := by
  rw [macwilliams, dualSum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [bright_or_dark]; split_ifs <;> simp

/-- **A squeezed code is its own pattern**: at the width `1/s` it is its fringes at the width `s`. -/
theorem squeezed_code {s : ℝ} (hs : 0 < s) :
    codeSum G (cellE (1 / s)) (cellO (1 / s)) = √(s / 2) ^ Fintype.card ι * ∑ u : ι → ZMod 2, amplitude G u * ∏ i, if u i = 0 then cellE s else cellO s := by
  rw [throat_code_duality G hs, mul_assoc, ← macwilliams_is_fringes, macwilliams]

end Code

/-! ## 2. Codes that are their own pattern -/

variable {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ}

/-- **A doubly-even self-dual code is its own pattern**: the bright places are its words. -/
theorem self_bright (h : TypeII gen l) (u : Fin n → ZMod 2) : amplitude gen u = (2 : ℝ) ^ k ↔ u ∈ rowCode gen := by
  have b := bright_iff gen u
  rw [Fintype.card_fin] at b
  rw [b, h.ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- **Its lattice is the whole points at which every way agrees.** -/
theorem lattice_is_bright (h : TypeII gen l) (y : Fin n → ℤ) : y ∈ constrA gen ↔ amplitude gen (redN n y) = (2 : ℝ) ^ k := by
  rw [self_bright h]; exact Iff.rfl

/-- The bright whole points of squared length `4m`. -/
def brightShell (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) : Set (Fin n → ℤ) := {y | amplitude gen (redN n y) = (2 : ℝ) ^ k ∧ y ⬝ᵥ y = 4 * (m : ℤ)}

theorem brightShell_ncard (h : TypeII gen l) (m : ℕ) : (brightShell gen m).ncard = rA gen m := by
  rw [rA_eq_int, brightShell]
  simp only [lattice_is_bright h]

open UpperHalfPlane ModularForm in
/-- **The bright points of a code of length 8**: `240 σ₃(m)` of squared length `4m`. -/
theorem bright_shell (h : TypeII gen 1) {m : ℕ} (hm : 1 ≤ m) : (brightShell gen m).ncard = 240 * ArithmeticFunction.sigma 3 m := by
  have hw : (4 : ℤ) = 4 * ((1 : ℕ) : ℤ) := by norm_num
  have h1 : (qExpansion 1 (thetaMF h hw)).coeff 0 = 1 := by rw [thetaMF_coeff, rA_zero, Nat.cast_one]
  have e : thetaMF h hw = E₄ := by
    refine RH.CascadeBridge.D16Rung.eq_of_finrank_one (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one) _ _ (by rw [h1]; exact one_ne_zero) ?_
    rw [h1, EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩]
  have c := thetaMF_coeff h hw m
  rw [e, RH.ThetaEveryRank.E4_coeff m hm] at c
  rw [brightShell_ncard h]
  exact_mod_cast c.symm

/-- **The bright points count the primes**: for every doubly-even self-dual code of length 8, `n ≥ 2` is prime exactly if `240 (n³ + 1)` whole points of squared length `4n` are bright. -/
theorem bright_counts_primes (h : TypeII gen 1) {N : ℕ} (hN : 2 ≤ N) : N.Prime ↔ (brightShell gen N).ncard = 240 * (N ^ 3 + 1) := by
  rw [RH.LightVortex.prime_iff_shell hN, RH.LightVortex.shadow_shell (by omega), bright_shell h (by omega)]

/-! ## 3. Hamming's code -/

theorem typeII_ham : TypeII hamGen 1 := ⟨ham_orth, ⟨hamR, ham_R⟩, rfl, rfl, ham_rows⟩

/-- **Sixteen signs count the primes**: `n ≥ 2` is prime exactly if at `240 (n³ + 1)` points of eight whole numbers, of squared length `4n`, all sixteen signs of Hamming's code agree. -/
theorem hamming_counts_primes {N : ℕ} (hN : 2 ≤ N) :
    N.Prime ↔ {y : Fin 8 → ℤ | ∑ v : Fin 4 → ZMod 2, sg2 ((v ᵥ* hamGen) ⬝ᵥ redN 8 y) = 16 ∧ y ⬝ᵥ y = 4 * (N : ℤ)}.ncard = 240 * (N ^ 3 + 1) := by
  rw [bright_counts_primes typeII_ham hN]
  have e : (2 : ℝ) ^ 4 = 16 := by norm_num
  simp only [brightShell, amplitude, e]

/-- **The first shell** has 240 points, as many as the fourth rung has units. -/
theorem hamming_units : (brightShell hamGen 1).ncard = 240 := by
  rw [bright_shell typeII_ham le_rfl]; decide

end RH.FourRungs

#print axioms RH.FourRungs.bright_or_dark
#print axioms RH.FourRungs.code_energy
#print axioms RH.FourRungs.ways_times_places
#print axioms RH.FourRungs.macwilliams_is_fringes
#print axioms RH.FourRungs.squeezed_code
#print axioms RH.FourRungs.self_bright
#print axioms RH.FourRungs.lattice_is_bright
#print axioms RH.FourRungs.bright_shell
#print axioms RH.FourRungs.bright_counts_primes
#print axioms RH.FourRungs.hamming_counts_primes
#print axioms RH.FourRungs.hamming_units
