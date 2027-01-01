import Vendor.Whole.Dec31.MeetIntegers.Arakelov
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# constantterm/gln's `Degrees` on the tree's lattices

Tom, 2026-12-31: "keep chasing arakelov".

constantterm/gln's `GaussianFoundations.Degrees` (`Challenge.lean` line 10603) is the Arakelov theory of hermitian bundles written as a
list of rules: a degree `deg D X = vol D X − ht X`, twisting by a divisor `E` adds `rk · deg E` (`vol_add`), the degree along a short
exact sequence (`exact`), the slope condition of Stuhler and Grayson (`SlopesLe`, line 10635), and, in `Places` (line 11103), the
orders of a divisor at the places integrate to its degree (`integral_order`), the product formula. Here the same rules are theorems
for the tree's degree of lattices `arDeg L = −log covol L` (`RH.MeetIntegers.ArakelovTime.arDeg`), read by hand from their file:

* **`arDeg_twist`** (their `vol_add`): the lattice `L ⊂ ℝⁿ` twisted by the Arakelov divisor `E` of `Spec ℤ̄` supported at `∞`, that is,
  with its metric multiplied by `e^{−E}`, is the scaled lattice `s·L` with `E = −log |s|`, and
  `arDeg (s·L) = arDeg L + n · E`: twisting adds `rk · deg E`.
* **`slope_twist`**: the slope `μ = arDeg / n` moves by exactly `E`.
* **`arDeg_sub`** (their `exact` for a quotient of rank 0): a sublattice `M ≤ L` of the same rank has
  `arDeg M = arDeg L − log [L : M]`. The quotient `L/M` is a torsion module whose Arakelov degree is `log #(L/M)`.
* **`slopesLe_sub`** (their `SlopesLe` in equal rank): `arDeg M − arDeg L ≤ a · (rk M − rk L)` for every `a`, since the ranks are
  equal and a sublattice has smaller degree. This is the easy half of semistability; there is no rank drop here.
* **`integral_order_nat`** (their `integral_order` for a principal divisor): the finite orders of `n ≥ 1`, weighted by the degree `log p`
  of each place, sum to `log n`: `Σ_{d ∣ n} Λ(d) = log n`. So the Arakelov divisor of `n`, with its part `−log n` at `∞`, has degree 0.
* **`principal_twist`**: twisting a lattice by the principal divisor of `n` moves its degree by `n_rk · (Σ_{d∣n} Λ(d) − log n) = 0`
  through the finite places and then back through `∞`: `arDeg (n·L) = arDeg L − rk · Σ_{d ∣ n} Λ(d)`.
* **`degree_cocycle`** (Alpöge's relative degree in `P/Framework/SubmoduleSystems/LatticeSystemsAndDegrees`): for `D ≤ A, B`,
  `arDeg A − arDeg B = log [A : D] − log [B : D]`.
* **`arDeg_modification`**: the tree's modification `E` (`RH.CdBalance.InfModification`) has `arDeg L' − arDeg L = degChange E`. The
  shtuka's change of degree (`RH.AbsoluteShtuka.LegModification.degChange`) *is* the change of Arakelov degree.
* **`seat_prime_pow`**: on the loop of `p`, the seat of `pᵏ·L` is the seat of `L`. Scaling by `pᵏ` is `k · n` whole turns: gln's
  `frobenius` clause (scale `s ↦ pʲ s` is conjugation by `Fʲ`) seen on the seat.

And Riemann–Roch along the flow (`arakelov_rr`, `rr_chain`, Nov01 and Nov08, read on the loop):

* **`rr_flow`**: at time `t` the lattice `e^t ℤ` and its dual `e^{−t} ℤ` have `h⁰ − h⁰(dual) = −t`. The time of the flow is minus the
  Euler characteristic, at every time.
* **`rr_seat`**: the rank-one lattice `covol(L) ℤ` carrying the seat of `L` has `h⁰ − h⁰(dual) = arDeg L`.

**Triviality check.** `arDeg_sub` needs Mathlib's `covolume_div_covolume_eq_relIndex` (the covolume of a sublattice is the index times
the covolume), and `integral_order_nat` is von Mangoldt's `Σ_{d∣n} Λ(d) = log n`, which is unique factorisation. `seat_prime_pow` uses the
period of the closed orbit (`closed_away`), not only the scaling. `slopesLe_sub` is the equal-rank case and says no more than
`arDeg M ≤ arDeg L`: it is stated so, not as more.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.ArakelovDegrees

open RH.MeetIntegers RH.MeetIntegers.OrbitSystem RH.MeetIntegers.ArakelovTime RH.CdBalance RH.JacobianSpecZ RH.RiemannRochAttack ArithmeticFunction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **gln's `vol_add` on lattices.** Scaling `L` by `s ≠ 0` is twisting by the divisor `E = −log |s|` at `∞`; the degree moves by
`rk · E`. -/
theorem arDeg_twist (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (hs : s ≠ 0) :
    arDeg (scaleLattice L s hs) = arDeg L + Fintype.card ι * (-Real.log |s|) := by
  rw [arDeg, arDeg, covolume_scaleLattice L s hs,
    Real.log_mul (pow_ne_zero _ (abs_ne_zero.2 hs)) (ZLattice.covolume_ne_zero L _), Real.log_pow]
  ring

/-- The slope of a lattice: its Arakelov degree per unit rank. -/
def slope (L : Submodule ℤ (ι → ℝ)) : ℝ := arDeg L / Fintype.card ι

/-- **The slope moves by the twist.** -/
theorem slope_twist [Nonempty ι] (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (hs : s ≠ 0) :
    slope (scaleLattice L s hs) = slope L - Real.log |s| := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [slope, slope, arDeg_twist L hs]
  field_simp
  ring

omit [DecidableEq ι] in
/-- **gln's `exact` with a torsion quotient.** A sublattice of the same rank has degree lowered by the log of its index, the
Arakelov degree `log #(L/M)` of the torsion module `L/M`. -/
theorem arDeg_sub (M L : Submodule ℤ (ι → ℝ)) [DiscreteTopology M] [IsZLattice ℝ M] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : M ≤ L) : arDeg M = arDeg L - Real.log (M.toAddSubgroup.relIndex L.toAddSubgroup) := by
  have e := ZLattice.covolume_div_covolume_eq_relIndex M L h
  have hL := ZLattice.covolume_pos L (MeasureTheory.volume)
  have hM := ZLattice.covolume_pos M (MeasureTheory.volume)
  rw [← e, Real.log_div hM.ne' hL.ne', arDeg, arDeg]
  ring

omit [DecidableEq ι] in
theorem relIndex_pos (M L : Submodule ℤ (ι → ℝ)) [DiscreteTopology M] [IsZLattice ℝ M] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : M ≤ L) : (0 : ℝ) < M.toAddSubgroup.relIndex L.toAddSubgroup := by
  have e := ZLattice.covolume_div_covolume_eq_relIndex M L h
  rw [← e]
  exact div_pos (ZLattice.covolume_pos M _) (ZLattice.covolume_pos L _)

omit [DecidableEq ι] in
/-- A sublattice of the same rank has smaller degree. -/
theorem arDeg_sub_le (M L : Submodule ℤ (ι → ℝ)) [DiscreteTopology M] [IsZLattice ℝ M] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : M ≤ L) : arDeg M ≤ arDeg L := by
  rw [arDeg_sub M L h, sub_le_self_iff]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => by
    have := relIndex_pos M L h; rw [h0] at this; simp at this))

omit [DecidableEq ι] in
/-- **gln's `SlopesLe` in equal rank.** For `M ≤ L` of the same rank `n`, `arDeg M − arDeg L ≤ a · (n − n)` for every slope bound `a`. -/
theorem slopesLe_sub (M L : Submodule ℤ (ι → ℝ)) [DiscreteTopology M] [IsZLattice ℝ M] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : M ≤ L) (a : ℝ) :
    arDeg M - arDeg L ≤ a * ((Fintype.card ι : ℝ) - Fintype.card ι) := by
  rw [sub_self, mul_zero, sub_nonpos]; exact arDeg_sub_le M L h

/-- **gln's `integral_order` for the divisor of an integer.** The orders of `n ≥ 1` at the finite places, each weighted by the
place's degree `log p`, add up to `log n`: `Σ_{d ∣ n} Λ(d) = log n`. With its part `−log n` at `∞`, the divisor of `n` has degree 0:
the product formula. -/
theorem integral_order_nat (n : ℕ) : ∑ d ∈ n.divisors, Λ d - Real.log n = 0 := by
  rw [vonMangoldt_sum, sub_self]

/-- **The principal divisor on a lattice.** Scaling by `n ≥ 1` lowers the degree by `rk · Σ_{d ∣ n} Λ(d)`: the finite places'
orders, which is also `rk · log n`, what the place at `∞` sees. -/
theorem principal_twist (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] {n : ℕ} (hn : n ≠ 0) :
    arDeg (scaleLattice L (n : ℝ) (by exact_mod_cast hn)) = arDeg L - Fintype.card ι * ∑ d ∈ n.divisors, Λ d := by
  rw [arDeg_twist, vonMangoldt_sum, abs_of_nonneg (Nat.cast_nonneg n)]; ring

omit [DecidableEq ι] in
/-- **The degree difference through a common sublattice** (Alpöge's relative degree, `LatticeSystemsAndDegrees`: `rel A B − rel B A =
rel A D − rel B D` for `D ≤ A, B`). With `rel X D = log [X : D]`, the tree's degrees obey it:
`arDeg A − arDeg B = log [A : D] − log [B : D]`. -/
theorem degree_cocycle (A B D : Submodule ℤ (ι → ℝ)) [DiscreteTopology A] [IsZLattice ℝ A] [DiscreteTopology B] [IsZLattice ℝ B]
    [DiscreteTopology D] [IsZLattice ℝ D] (hA : D ≤ A) (hB : D ≤ B) :
    arDeg A - arDeg B = Real.log (D.toAddSubgroup.relIndex A.toAddSubgroup) - Real.log (D.toAddSubgroup.relIndex B.toAddSubgroup) := by
  have a := arDeg_sub D A hA
  have b := arDeg_sub D B hB
  linarith

/-- **The shtuka's change of degree is the change of Arakelov degree.** For the tree's modification `E` (lattices `L`, `L'`, legs at
the primes of `[L : L ∩ L']` and `[L' : L ∩ L']`), `arDeg L' − arDeg L = degChange E = log [L' : M] − log [L : M]`. So the
`degChange` of `RH.AbsoluteShtuka` is Alpöge's and gln's degree of the pair, through `M = L ∩ L'`. -/
theorem arDeg_modification (E : InfModification ι) :
    arDeg E.L'z - arDeg E.Lz = E.toLegModification.degChange := by
  rw [degree_cocycle E.L'z E.Lz (common E) inf_le_right inf_le_left, ArakelovTime.up_eq_relIndex, down_eq_relIndex,
    RH.AbsoluteShtuka.LegModification.degChange]

/-- **Scaling by `pᵏ` is whole turns on the loop of `p`.** The seat of `pᵏ·L` on the loop of `p` is the seat of `L`. -/
theorem seat_prime_pow {p : ℕ} (hp : p.Prime) (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (k : ℕ) :
    seat p hp (scaleLattice L ((p : ℝ) ^ k) (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))) = seat p hp L := by
  rw [seat_scale]
  have h := (flow_eq_iff (H := seat p hp L) (s := Fintype.card ι * Real.log |(p : ℝ) ^ k|) (t := 0)).2 ?_
  · rwa [flow_zero] at h
  rw [sub_zero, seat, (closed_away hp (ZLattice.covolume_pos L MeasureTheory.volume).ne').2,
    abs_of_nonneg (by positivity), Real.log_pow]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨(Fintype.card ι * k : ℕ), ?_⟩
  rw [zsmul_eq_mul]; push_cast; ring

/-- **Riemann–Roch along the flow.** At time `t` the lattice `e^t ℤ` has `h⁰ = log θ(e^{2t})`, its dual `e^{−t} ℤ` has
`h⁰ = log θ(e^{−2t})`, and `h⁰ − h⁰(dual) = −t`, its Arakelov degree: Riemann–Roch on `Spec ℤ̄` (`arakelov_rr`, with `K = 0`) read at
every time of the scaling flow. -/
theorem rr_flow (t : ℝ) :
    Real.log (thetaR (Real.exp t ^ 2)) - Real.log (thetaR (Real.exp (-t) ^ 2)) = -t := by
  rw [RH.JacobianSpecZ.h0_scale (Real.exp_pos t), RH.JacobianSpecZ.h0_scale (Real.exp_pos (-t)), Real.log_exp, Real.log_exp, neg_neg]
  simpa using RH.RiemannRochAttack.arakelov_rr (-t)

omit [DecidableEq ι] in
/-- **Riemann–Roch at the seat.** The rank-one lattice `covol(L) ℤ` that carries the seat of `L` and its dual `covol(L)⁻¹ ℤ` have
`h⁰ − h⁰(dual) = arDeg L`. -/
theorem rr_seat (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Real.log (thetaR (ZLattice.covolume L ^ 2)) - Real.log (thetaR ((ZLattice.covolume L)⁻¹ ^ 2)) = arDeg L := by
  have hc := ZLattice.covolume_pos L MeasureTheory.volume
  have := rr_flow (Real.log (ZLattice.covolume L))
  rwa [Real.exp_log hc, Real.exp_neg, Real.exp_log hc, ← arDeg] at this

end RH.MeetIntegers.ArakelovDegrees
