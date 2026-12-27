import Vendor.Whole.Dec18.TurokCmHartnollMp.RungSeries
import Vendor.Whole.Dec24.SixteenEuler.BarnesWallLock
import Vendor.Nov03.LadderRing
import Vendor.Whole.Dec27.BW32Clifford.Seam

/-!
# The Frobenius equation of the rank-32 genus, on every eigen-system its theta series sees

Tom, 2026-12-27: "Hecke/Arthur node. Build the rank-32 Frobenius equation from Kneser neighbours; Siegel side left for
later."

The Frobenius equation of a genus (`RH.GluedGenus.GlobalHolonomy`) asks that every eigen-system of Kneser's
neighbour operators be the Frobenius traces of a continuous `ℓ`-adic representation of dimension the rank. The tree has it
at ranks 8, 16, 24 (`RH.ArthurSeries`); at rank 32 it had the photon block only (`RH.RungSeries.photon32_blocks`). The
rank-32 genus has too many classes to list, so here it is any genus of rank 32 read through its theta series.

**Theta sees two eigen-systems.** Write `Θ(f) = Σᵢ f(i) θᵢ / |Aut i|`, and `θᵢ = E₁₆ + βᵢ E₄Δ` (weight 16, level 1,
`dim M₁₆ = 2`: `ThetaSixteen`). With Eichler's commutation relation in degree one (`EichlerOne`: for an odd prime `p ∤ m`,
the neighbours of a lattice together have `([2k − 2]_p − 1) r(m) + r(mp²)` vectors of norm `2m`) and reciprocity, an
eigen-system with eigenvalue `λ_p` satisfies `λ_p Θ(f)(m) = ([30]_p − 1) Θ(f)(m) + Θ(f)(mp²)` (`eichler_eigen`). Reading
this at `m = 1` and `m = 2` (`visible_eig`): if `Θ(f)` has an `E₁₆` part, `λ_p` is the photon's `[31]_p + p¹⁵`
(`photonEig`, the number of Kneser neighbours); if it has an `E₄Δ` part, `λ_p = a₁₆(p)² − p¹⁵ + p + ⋯ + p²⁹` (`symEig`), the
eigenvalue of the Arthur parameter `Sym² Δ₁₅ ⊕ [29]`.

**Both have Galois representations.** The photon's is the tree's (`photon_rep`). For the other, `ρ ⊗ ρ ⊕ (p¹ ⊕ ⋯ ⊕ p²⁹
without p¹⁵)` from Deligne's `ρ` for `E₄Δ` (a hypothesis, `RepAt ℓ (Fin 2) a16`, as `DeligneDelta` is at rank 16), by the
tree's block operations (`sym_rep`). So **every eigen-system that theta sees satisfies the Frobenius equation**
(`rank32_visible_holonomy`), and `GlobalHolonomy` of the rank-32 genus is reduced to the eigen-systems theta does not
see, those of the Siegel side (`globalHolonomy_rank32`, from `InvisibleHolonomy`).

**BW₃₂ counts the gap.** `λ⁰_p − λ¹_p = (1 + p¹⁵ − a₁₆(p))(1 + p¹⁵ + a₁₆(p))` (`gap_factor`), and `1 + p¹⁵ − a₁₆(p)` is
`3617/16320` times the number of vectors of norm `2p` of the tree's `L32rm`, which is BW₃₂ (`gap_bw`, from
`RH.Rank24Ladder.bw_coeff_prime` and `RH.ThetaEveryRank.rootless_theta`).

The coefficients of `E₄Δ` are rational (`a16`, `a16_cast`: `Δ = (E₄³ − E₆²)/1728` times `E₄`, from the tree's
`RH.LadderRing`). `EichlerOne` holds for the rank-8 genus (`eichlerOne_rank8`), so the hypothesis is not empty, and the
constant function is a visible eigen-system of any genus whose neighbour counts are Kneser's (`photon_eigen`).

**Checked against rank 24.** The same reading at rank 24 gives the eigen-system with `θ₁ ∝ Δ` the parameter `Sym² Δ₁₁ ⊕ [21]`
and `λ₂ = τ(2)² − 2¹¹ + 2(2²¹ − 1) = 4192830`, which is Nebe–Venkov's second eigenvalue of the Niemeier genus at 2 in the
tree (`RH.ShtukaMassLaw.nebeVenkovT2`), with gap `8390655 − 4192830 = (1 + 2¹¹ − τ(2))(1 + 2¹¹ + τ(2)) = 3⁵·5²·691`
(`RH.GrassmannLevels`, `ShtukaConnected`). At rank 32 the tree's mass law `RH.ShtukaMassLaw.shtuka32_breaks_law` puts `3617` in
the product of the cusp gaps; `gap_factor` shows a factor `1 + p¹⁵ − a₁₆(p)` of the visible cusp gap, which is `3617/16320`
times BW₃₂'s count (reading, not a proof that this is where the mass law's `3617` comes from).

Inputs, named: Eichler's commutation relation in degree one (classical: Eichler 1952; see Chenevier–Lannes, *Automorphic
forms and even unimodular lattices*, for the neighbour form), Deligne's representation for `E₄Δ`, and, for the rest of the
genus, the Siegel side.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Rank32Node

open Finset Matrix RH.GluedGenus RH.GaloisBlocks UpperHalfPlane ModularForm
open RH.LeechLock (f16 ThetaBW)
open scoped MatrixGroups

/- The grh-compact port makes `Classical.decEq` an instance; keep the computable ones, as `RH.GaloisBlocks` does. -/
attribute [local instance 10000] instDecidableEqFin instDecidableEqProd instDecidableEqSum

/-! ## 1. The coefficients of `E₄Δ` are rational -/

/-- `a₁₆(n)`, the coefficients of `E₄Δ`, with `Δ = (E₄³ − E₆²)/1728`. -/
def a16 (n : ℕ) : ℚ :=
  ∑ x ∈ antidiagonal n, ((RH.LadderRing.cube4 x.1 - RH.LadderRing.sq6 x.1 : ℤ) : ℚ) / 1728 *
    (RH.LadderRing.e4c x.2 : ℚ)

theorem a16_cast (n : ℕ) : ((a16 n : ℚ) : ℂ) = (qExpansion 1 f16).coeff n := by
  have hfun : (⇑f16 : ℍ → ℂ) = ⇑CuspForm.discriminant * ⇑(E₄ : ModularForm 𝒮ℒ (16 - 12)) := by
    funext z
    rfl
  have hE : ∀ j, (qExpansion 1 ⇑(E₄ : ModularForm 𝒮ℒ (16 - 12))).coeff j = (RH.LadderRing.e4c j : ℂ) :=
    RH.LadderRing.qExpansion_E4_coeff_vendored
  rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul, a16]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hE, CuspForm.coe_discriminant, RH.LadderRing.qExpansion_discriminant_coeff_vendored]
  push_cast
  ring

theorem a16_one : a16 1 = 1 := by
  have h := a16_cast 1
  rw [RH.LeechLock.f16_coeff_one] at h
  exact_mod_cast h

theorem a16_two : a16 2 = 216 := by
  have h := a16_cast 2
  rw [RH.Rank24Ladder.f16_coeff_two] at h
  exact_mod_cast h

theorem a16_mul {m n : ℕ} (h : m.Coprime n) : a16 (m * n) = a16 m * a16 n := by
  have h' := RH.SixteenEuler.f16_coeff_mul h
  rw [← a16_cast, ← a16_cast, ← a16_cast] at h'
  exact_mod_cast h'

theorem a16_sq {p : ℕ} (hp : p.Prime) : a16 (p ^ 2) = a16 p ^ 2 - (p : ℚ) ^ 15 := by
  have h' := RH.SixteenEuler.f16_coeff_sq hp
  rw [← a16_cast, ← a16_cast] at h'
  exact_mod_cast h'

/-! ## 2. The two eigen-systems theta sees, and their Galois representations -/

/-- **The photon's eigenvalue**: the number of Kneser `p`-neighbours, `[31]_p + p¹⁵` (`RH.ShtukaFamily.photonCount`). -/
def photonEig (p : ℕ) : ℚ := (RH.ShtukaFamily.photonCount 32 p : ℚ)

/-- **The eigenvalue of `Sym² Δ₁₅ ⊕ [29]`**: `a₁₆(p)² − p¹⁵ + p + ⋯ + p²⁹`. -/
def symEig (p : ℕ) : ℚ := a16 p ^ 2 - (p : ℚ) ^ 15 + ∑ j ∈ range 29, (p : ℚ) ^ (j + 1)

/-- The photon's representation: the tree's `photon32_blocks`. -/
theorem photon_rep : HasGaloisRep 32 photonEig := RH.RungSeries.photon32_blocks

/-- The exponents `1, …, 29` without `15`. -/
def symExp (i : Fin 28) : ℕ := if (i : ℕ) < 14 then (i : ℕ) + 1 else (i : ℕ) + 2

theorem sum_symExp (x : ℚ) : ∑ i : Fin 28, x ^ symExp i = ∑ j ∈ range 29, x ^ (j + 1) - x ^ 15 := by
  simp only [symExp]
  rw [Fin.sum_univ_eq_sum_range (fun i => x ^ (if i < 14 then i + 1 else i + 2)) 28]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- **The representation of `Sym² Δ₁₅ ⊕ [29]`**, from Deligne's `ρ` for `E₄Δ`: `ρ ⊗ ρ` (traces `a₁₆(p)²`) plus the
cyclotomic powers `p¹, …, p²⁹` without `p¹⁵`; dimension `4 + 28 = 32`. -/
theorem sym_rep (ℓ : ℕ) [Fact ℓ.Prime] (h : RepAt ℓ (Fin 2) a16) : HasGaloisRep 32 symEig := by
  have hs := repAt_sum ℓ (repAt_kron ℓ h h) (repAt_diagCyc ℓ symExp)
  have hcard : Fintype.card ((Fin 2 × Fin 2) ⊕ Fin 28) = 32 := by simp
  have hr := repAt_reindex ℓ (Fintype.equivFinOfCardEq hcard) hs
  refine hasGaloisRep_of_repAt ℓ (repAt_congr ℓ hr ∅ fun p _ _ => ?_)
  rw [sum_symExp]
  simp only [symEig]
  ring

/-- Changing the traces at finitely many primes. -/
theorem hasGaloisRep_congr {n : ℕ} {a b : ℕ → ℚ} (h : HasGaloisRep n a) (T : Finset ℕ)
    (hab : ∀ p, p.Prime → p ∉ T → a p = b p) : HasGaloisRep n b := by
  obtain ⟨ℓ, hℓ, ρ, S, hc, ht⟩ := h
  refine ⟨ℓ, hℓ, ρ, S ∪ T, hc, fun p hp hS σ hσ => ?_⟩
  rw [Finset.mem_union, not_or] at hS
  rw [ht p hp hS.1 σ hσ, hab p hp hS.2]

/-! ## 3. Eichler's commutation relation in degree one -/

/-- **Eichler's commutation relation in degree one**, read on the genus: for an odd prime `p` and `p ∤ m`, the
`p`-neighbours of a lattice of class `j` together have `([2k − 2]_p − 1) r_j(m) + r_j(mp²)` vectors of norm `2m` (rank
`2k`). The old vectors are those orthogonal to the isotropic line mod `p` (`[2k − 2]_p` lines for each), the new ones
`1/p` times the vectors of norm `2mp²` off `pL` (`RH.EichlerRelation`, vector by vector). -/
def EichlerOne (G : GluedGenus) (k : ℕ) : Prop :=
  ∀ p, p.Prime → p ≠ 2 → ∀ j m, 1 ≤ m → ¬ p ∣ m →
    ∑ i, (G.nbr p j i : ℚ) * G.theta i m =
      (∑ t ∈ range (2 * k - 2), (p : ℚ) ^ t - 1) * G.theta j m + G.theta j (m * p ^ 2)

theorem sigma_mul_prime_sq (k : ℕ) {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    ArithmeticFunction.sigma k (m * p ^ 2) =
      ArithmeticFunction.sigma k m * (1 + p ^ k + p ^ (2 * k)) := by
  have hcop : m.Coprime (p ^ 2) := Nat.Coprime.pow_right 2 ((Nat.coprime_comm.1 ((hp.coprime_iff_not_dvd).2 hpm)))
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **`EichlerOne` holds for the rank-8 genus** (`k = 4`): `E₈`'s `[7]_p + p³` neighbours have `240 σ₃(m)` vectors
each, and `([6]_p − 1)σ₃(m) + σ₃(mp²) = ([7]_p + p³)σ₃(m)`. -/
theorem eichlerOne_rank8 : EichlerOne rank8 4 := by
  intro p hp _ j m hm hpm
  have hm0 : m ≠ 0 := by omega
  have hmp0 : m * p ^ 2 ≠ 0 := mul_ne_zero hm0 (pow_ne_zero 2 hp.ne_zero)
  have hs := sigma_mul_prime_sq 3 hp hpm
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply] at hs
  simp only [rank8, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, e8Neighbours, if_neg hm0,
    if_neg hmp0]
  push_cast
  rw [show (∑ d ∈ (m * p ^ 2).divisors, (d : ℚ) ^ 3) = ((∑ d ∈ (m * p ^ 2).divisors, d ^ 3 : ℕ) : ℚ) by push_cast; rfl,
    hs]
  push_cast
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-! ## 4. The node -/

variable {G : GluedGenus}

/-- The theta series of a class function, `Θ(f)(m) = Σᵢ f(i) θᵢ(m) / |Aut i|`. -/
def thetaOf (G : GluedGenus) (f : G.ι → ℚ) (m : ℕ) : ℚ := ∑ i, f i * G.theta i m / G.aut i

/-- **An eigen-system read through `θ`**: `λ_p Θ(f)(m) = ([2k − 2]_p − 1) Θ(f)(m) + Θ(f)(mp²)`, for odd `p ∤ m`. -/
theorem eichler_eigen {k : ℕ} (hB : ∀ p, p.Prime → BalancedAt G p) (hE : EichlerOne G k) {f : G.ι → ℚ}
    {a : ℕ → ℚ} (hf : IsHeckeEigen G f a) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m : ℕ} (hm : 1 ≤ m)
    (hpm : ¬ p ∣ m) :
    a p * thetaOf G f m =
      (∑ t ∈ range (2 * k - 2), (p : ℚ) ^ t - 1) * thetaOf G f m + thetaOf G f (m * p ^ 2) := by
  have hev : ∀ i, ∑ j, (G.nbr p i j : ℚ) * f j = a p * f i := by
    intro i
    have := congrFun (hf.2 p hp) i
    simpa [heckeAt, Matrix.mulVec, dotProduct] using this
  have hrec : ∀ i j, (G.nbr p i j : ℚ) / G.aut i = (G.nbr p j i : ℚ) / G.aut j := by
    intro i j
    have h := hB p hp i j
    have hi : (G.aut i : ℚ) ≠ 0 := by exact_mod_cast (G.aut_pos i).ne'
    have hj : (G.aut j : ℚ) ≠ 0 := by exact_mod_cast (G.aut_pos j).ne'
    rw [div_eq_div_iff hi hj]
    exact_mod_cast h
  have step : a p * thetaOf G f m = ∑ j, f j / G.aut j * ∑ i, (G.nbr p j i : ℚ) * G.theta i m := by
    calc a p * thetaOf G f m = ∑ i, (∑ j, (G.nbr p i j : ℚ) * f j) * G.theta i m / G.aut i := by
          simp only [thetaOf, Finset.mul_sum, hev]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ j, f j * G.theta i m * ((G.nbr p i j : ℚ) / G.aut i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, f j * G.theta i m * ((G.nbr p j i : ℚ) / G.aut j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hrec i j]
      _ = ∑ j, f j / G.aut j * ∑ i, (G.nbr p j i : ℚ) * G.theta i m := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  rw [step]
  simp only [hE p hp hp2 _ m hm hpm, thetaOf, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

/-- **Theta of a genus of rank 32**: every class has theta series `E₁₆ + βᵢ E₄Δ` (`dim M₁₆ = 2`), so
`θᵢ(m) = (32640/3617) σ₁₅(m) + βᵢ a₁₆(m)` for `m ≥ 1`. -/
def ThetaSixteen (G : GluedGenus) (β : G.ι → ℚ) : Prop :=
  ∀ i m, 1 ≤ m → (G.theta i m : ℚ) = 32640 / 3617 * (ArithmeticFunction.sigma 15 m : ℚ) + β i * a16 m

/-- The `E₁₆` part of `Θ(f)`. -/
def cE (G : GluedGenus) (f : G.ι → ℚ) : ℚ := ∑ i, f i / G.aut i

/-- The `E₄Δ` part of `Θ(f)`. -/
def cF (G : GluedGenus) (β : G.ι → ℚ) (f : G.ι → ℚ) : ℚ := ∑ i, f i * β i / G.aut i

theorem thetaOf_eq {β : G.ι → ℚ} (hT : ThetaSixteen G β) (f : G.ι → ℚ) {m : ℕ} (hm : 1 ≤ m) :
    thetaOf G f m = cE G f * (32640 / 3617 * (ArithmeticFunction.sigma 15 m : ℚ)) + cF G β f * a16 m := by
  simp only [thetaOf, cE, cF, hT _ m hm, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem bracket_shift (x : ℚ) : ∑ t ∈ range 30, x ^ t - 1 = ∑ j ∈ range 29, x ^ (j + 1) := by
  rw [Finset.sum_range_succ']
  simp

/-- **The eigenvalue of a visible eigen-system.** If `Θ(f)` has an `E₁₆` part, `λ_p` is the photon's; if it has an
`E₄Δ` part, `λ_p` is that of `Sym² Δ₁₅ ⊕ [29]`; at every odd prime. -/
theorem visible_eig {β : G.ι → ℚ} (hB : ∀ p, p.Prime → BalancedAt G p) (hE : EichlerOne G 16)
    (hT : ThetaSixteen G β) {f : G.ι → ℚ} {a : ℕ → ℚ} (hf : IsHeckeEigen G f a) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : (cE G f ≠ 0 → a p = photonEig p) ∧ (cF G β f ≠ 0 → a p = symEig p) := by
  have hp1 : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)
  have hpd2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  have h1 := eichler_eigen hB hE hf hp hp2 le_rfl hp1
  have h2 := eichler_eigen hB hE hf hp hp2 (by norm_num) hpd2
  have hp2' : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  rw [thetaOf_eq hT f le_rfl, thetaOf_eq hT f (Nat.one_le_iff_ne_zero.2 (mul_ne_zero one_ne_zero hp2'))] at h1
  rw [thetaOf_eq hT f (by norm_num), thetaOf_eq hT f (Nat.one_le_iff_ne_zero.2 (mul_ne_zero two_ne_zero hp2'))] at h2
  have hcop : (2 : ℕ).Coprime (p ^ 2) := Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  -- the coefficients at `1, p², 2, 2p²`
  have s2n : ArithmeticFunction.sigma 15 2 = 32769 := by
    rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors Nat.prime_two]
    norm_num
  have s1 : (ArithmeticFunction.sigma 15 1 : ℚ) = 1 := by simp
  have s2 : (ArithmeticFunction.sigma 15 2 : ℚ) = 32769 := by exact_mod_cast s2n
  have sp : (ArithmeticFunction.sigma 15 (1 * p ^ 2) : ℚ) = 1 + (p : ℚ) ^ 15 + (p : ℚ) ^ 30 := by
    rw [sigma_mul_prime_sq 15 hp hp1]
    push_cast
    simp
  have s2p : (ArithmeticFunction.sigma 15 (2 * p ^ 2) : ℚ) = 32769 * (1 + (p : ℚ) ^ 15 + (p : ℚ) ^ 30) := by
    rw [sigma_mul_prime_sq 15 hp hpd2, Nat.cast_mul, s2]
    push_cast
    ring
  have ap : a16 (1 * p ^ 2) = a16 p ^ 2 - (p : ℚ) ^ 15 := by rw [one_mul, a16_sq hp]
  have a2p : a16 (2 * p ^ 2) = 216 * (a16 p ^ 2 - (p : ℚ) ^ 15) := by rw [a16_mul hcop, a16_two, a16_sq hp]
  rw [s1, a16_one, sp, ap] at h1
  rw [s2, a16_two, s2p, a2p] at h2
  have hct : ∑ t ∈ range (2 * 16 - 2), (p : ℚ) ^ t - 1 = ∑ j ∈ range 29, (p : ℚ) ^ (j + 1) := bracket_shift p
  rw [hct] at h1 h2
  have key1 : (32553 : ℚ) * cF G β f *
      (a p - ∑ j ∈ range 29, (p : ℚ) ^ (j + 1) - (a16 p ^ 2 - (p : ℚ) ^ 15)) = 0 := by
    linear_combination 32769 * h1 - h2
  have key2 : (32553 : ℚ) * (32640 / 3617) * cE G f *
      (a p - ∑ j ∈ range 29, (p : ℚ) ^ (j + 1) - (1 + (p : ℚ) ^ 15 + (p : ℚ) ^ 30)) = 0 := by
    linear_combination h2 - 216 * h1
  have h31 : ∑ j ∈ range 31, (p : ℚ) ^ j = 1 + ∑ j ∈ range 29, (p : ℚ) ^ (j + 1) + (p : ℚ) ^ 30 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [pow_zero]
    ring
  refine ⟨fun hA => ?_, fun hF => ?_⟩
  · have hne : (32553 : ℚ) * (32640 / 3617) * cE G f ≠ 0 := mul_ne_zero (by norm_num) hA
    have h := (mul_eq_zero.1 key2).resolve_left hne
    simp only [photonEig, RH.ShtukaFamily.photonCount]
    push_cast
    norm_num only
    rw [h31]
    linarith
  · have hne : (32553 : ℚ) * cF G β f ≠ 0 := mul_ne_zero (by norm_num) hF
    have h := (mul_eq_zero.1 key1).resolve_left hne
    simp only [symEig]
    linarith

/-- **The Frobenius equation of the rank-32 genus on every eigen-system its theta series sees**: from Eichler's relation,
reciprocity, theta in `M₁₆` and Deligne's `ρ` for `E₄Δ`, every eigen-system `f` with `Θ(f) ≠ 0` has a continuous
`ℓ`-adic representation of dimension 32 with its eigenvalues as Frobenius traces. -/
theorem rank32_visible_holonomy (ℓ : ℕ) [Fact ℓ.Prime] (hρ : RepAt ℓ (Fin 2) a16) {β : G.ι → ℚ} (hr : G.rank = 32)
    (hB : ∀ p, p.Prime → BalancedAt G p) (hE : EichlerOne G 16) (hT : ThetaSixteen G β) {f : G.ι → ℚ}
    {a : ℕ → ℚ} (hf : IsHeckeEigen G f a) (hvis : cE G f ≠ 0 ∨ cF G β f ≠ 0) : HasGaloisRep G.rank a := by
  rw [hr]
  rcases hvis with hA | hF
  · exact hasGaloisRep_congr photon_rep {2} fun p hp h2 =>
      ((visible_eig hB hE hT hf hp (by simpa using h2)).1 hA).symm
  · exact hasGaloisRep_congr (sym_rep ℓ hρ) {2} fun p hp h2 =>
      ((visible_eig hB hE hT hf hp (by simpa using h2)).2 hF).symm

/-- The eigen-systems theta does not see: the Siegel side, left open. -/
def InvisibleHolonomy (G : GluedGenus) (β : G.ι → ℚ) : Prop :=
  ∀ f a, IsHeckeEigen G f a → cE G f = 0 → cF G β f = 0 → HasGaloisRep G.rank a

/-- **`GlobalHolonomy` of a rank-32 genus from the theta-visible node and the invisible eigen-systems.** -/
theorem globalHolonomy_rank32 (ℓ : ℕ) [Fact ℓ.Prime] (hρ : RepAt ℓ (Fin 2) a16) {β : G.ι → ℚ} (hr : G.rank = 32)
    (hB : ∀ p, p.Prime → BalancedAt G p) (hE : EichlerOne G 16) (hT : ThetaSixteen G β)
    (hinv : InvisibleHolonomy G β) : GlobalHolonomy G := by
  intro f a hf
  by_cases h : cE G f ≠ 0 ∨ cF G β f ≠ 0
  · exact rank32_visible_holonomy ℓ hρ hr hB hE hT hf h
  · push Not at h
    exact hinv f a hf h.1 h.2

/-- **The photon is a visible eigen-system** of any genus whose neighbour counts are Kneser's (`photonCount`, the number
of isotropic lines, `RH.ShtukaFamily.photonCount_isotropic`): the constant function, with `Θ = mass · E₁₆`. -/
theorem photon_eigen [Nonempty G.ι]
    (hN : ∀ p, p.Prime → ∀ i, ∑ j, G.nbr p i j = RH.ShtukaFamily.photonCount 32 p) :
    IsHeckeEigen G (fun _ => 1) photonEig ∧ cE G (fun _ => 1) ≠ 0 := by
  refine ⟨⟨fun h => ?_, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty G.ι›
    have := congrFun h i
    simp at this
  · funext i
    simp only [heckeAt, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul, photonEig]
    exact_mod_cast hN p hp i
  · apply ne_of_gt
    obtain ⟨i⟩ := ‹Nonempty G.ι›
    exact Finset.sum_pos (fun j _ => by have := G.aut_pos j; positivity) ⟨i, Finset.mem_univ i⟩

/-! ## 5. BW₃₂ counts the gap between the two -/

/-- `λ⁰_p − λ¹_p = (1 + p¹⁵)² − a₁₆(p)²`. -/
theorem gap_factor (p : ℕ) :
    photonEig p - symEig p = (1 + (p : ℚ) ^ 15 - a16 p) * (1 + (p : ℚ) ^ 15 + a16 p) := by
  simp only [photonEig, symEig, RH.ShtukaFamily.photonCount]
  push_cast
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **`1 + p¹⁵ − a₁₆(p)` is `3617/16320` times the number of vectors of norm `2p` of BW₃₂** (the tree's `L32rm`). -/
theorem gap_bw {p : ℕ} (hp : p.Prime) :
    (((1 + (p : ℚ) ^ 15 - a16 p : ℚ)) : ℂ) =
      3617 / 16320 * (({z : Fin 32 → ℤ | z ∈ RH.RootlessRungs.L32rm ∧ z ⬝ᵥ z = 16 * (p : ℤ)}.ncard : ℕ) : ℂ) := by
  rw [(RH.ThetaEveryRank.rootless_theta RH.RootlessRungs.rootless32_rm.1).2 p, RH.Rank24Ladder.bw_coeff_prime hp]
  push_cast
  rw [a16_cast]

/-- **BW₃₂ counts the gap between the photon and `Sym² Δ₁₅ ⊕ [29]`** at every prime. -/
theorem bw32_counts_gap {p : ℕ} (hp : p.Prime) :
    ((photonEig p - symEig p : ℚ) : ℂ) =
      3617 / 16320 * (({z : Fin 32 → ℤ | z ∈ RH.RootlessRungs.L32rm ∧ z ⬝ᵥ z = 16 * (p : ℤ)}.ncard : ℕ) : ℂ) *
        ((1 + (p : ℚ) ^ 15 + a16 p : ℚ) : ℂ) := by
  rw [gap_factor, Rat.cast_mul, gap_bw hp]

/-- **The rank-32 node.** -/
theorem rank32_node :
    -- the rational coefficients of `E₄Δ`
    (∀ n, ((a16 n : ℚ) : ℂ) = (qExpansion 1 f16).coeff n) ∧
    -- the two visible eigen-systems have representations (the second from Deligne's `ρ` for `E₄Δ`)
    HasGaloisRep 32 photonEig ∧ (∀ (ℓ : ℕ) [Fact ℓ.Prime], RepAt ℓ (Fin 2) a16 → HasGaloisRep 32 symEig) ∧
    -- Eichler's relation is not empty: it holds at rank 8
    EichlerOne rank8 4 ∧
    -- the node: every visible eigen-system of a rank-32 genus, and `GlobalHolonomy` from the invisible ones
    (∀ (G : GluedGenus) (ℓ : ℕ) [Fact ℓ.Prime] (β : G.ι → ℚ), RepAt ℓ (Fin 2) a16 → G.rank = 32 →
      (∀ p, p.Prime → BalancedAt G p) → EichlerOne G 16 → ThetaSixteen G β →
      (∀ f a, IsHeckeEigen G f a → (cE G f ≠ 0 ∨ cF G β f ≠ 0) → HasGaloisRep G.rank a) ∧
      (InvisibleHolonomy G β → GlobalHolonomy G)) ∧
    -- BW₃₂ counts the gap
    (∀ p, p.Prime → ((photonEig p - symEig p : ℚ) : ℂ) =
      3617 / 16320 * (({z : Fin 32 → ℤ | z ∈ RH.RootlessRungs.L32rm ∧ z ⬝ᵥ z = 16 * (p : ℤ)}.ncard : ℕ) : ℂ) *
        ((1 + (p : ℚ) ^ 15 + a16 p : ℚ) : ℂ)) :=
  ⟨a16_cast, photon_rep, fun ℓ _ h => sym_rep ℓ h, eichlerOne_rank8,
    fun G ℓ _ β hρ hr hB hE hT => ⟨fun _ _ hf hvis => rank32_visible_holonomy ℓ hρ hr hB hE hT hf hvis,
      fun hinv => globalHolonomy_rank32 ℓ hρ hr hB hE hT hinv⟩,
    fun _ hp => bw32_counts_gap hp⟩

end RH.Rank32Node

#print axioms RH.Rank32Node.rank32_node
#print axioms RH.Rank32Node.visible_eig
#print axioms RH.Rank32Node.eichlerOne_rank8
#print axioms RH.Rank32Node.a16_cast
#print axioms RH.Rank32Node.bw32_counts_gap
