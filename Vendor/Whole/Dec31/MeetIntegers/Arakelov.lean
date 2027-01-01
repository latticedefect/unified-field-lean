import Vendor.Whole.Dec31.MeetIntegers.Map
import Vendor.Whole.Nov08.ThetaOrbits

/-!
# The Arakelov degree is the time of the scaling flow

Tom, 2026-12-31: "chase arekelov theory".

An Arakelov divisor on `Spec ℤ̄` of degree `d` is the lattice `ℤ` with the metric `e^{−d}|·|`, that is, the lattice `cℤ ⊂ ℝ` with
`c = e^{−d}`, and its `h⁰` is `log θ(c²) = h0Ar (−log c)` (`RH.JacobianSpecZ.h0_scale`; Riemann–Roch `h⁰(d) − h⁰(−d) = d` is
`RH.RiemannRochAttack.arakelov_rr`). The point `cℤ[1/p]` of the scaling flow is the union of the chain `J_k = (c/pᵏ)ℤ`, of degrees
`−log c + k log p`, and its renormalised degree `lim (h⁰(J_k) − k log p)` is `−log c` (`RH.JacobianSpecZ.renormalized_moves`). The same
file shows that this is not a function of the point: `c` and `pc` give the same subgroup and limits `log p` apart.

Here the two are put together with the period of the point (`closed_iff`, `flow_eq_iff`):

* **`degree_mod_period`**: two representatives `c, c' > 0` of one point `cℤ[1/p]` have `log c' − log c` a whole multiple of `log p`.
  So the renormalised Arakelov degree *is* a function of the point, with values in `ℝ / (log p) ℤ`: the circle of the closed orbit.
* **`degree_is_time`**: on the loop of `p`, the point at time `t` of the flow, `flow t ℤ[1/p] = e^t ℤ[1/p]`, has renormalised Arakelov
  degree `−t`, and every representative of it gives `−t` up to a whole multiple of `log p`. **The time of the scaling flow is minus the
  Arakelov degree**, and one turn round the loop of `p` is a change of degree by `log p`, the degree of the prime `p` as an Arakelov divisor.

This is what constantterm/gln's shtuka world asks of its heights at a place of characteristic `p` (`Scaling.TheoremC`, `ShtukaOf.frobenius`:
scale `s ↦ p s` is the Frobenius there), read on the generic fibre of `Spec ℤ̄`: scaling by `p` moves the degree by `log p`, one turn.

And for lattices, whose Arakelov degree is `−log covol` (the degree of `L ⊂ ℝⁿ` with the standard metric; the tree's
`RH.CdBalance` reads `degChangeInf` as its change):

* **`seat_degree`**: the seat of a lattice `L` on the loop of `p` (`seat`, `covol(L) ℤ[1/p]`) has renormalised Arakelov degree the degree
  of `L` itself, modulo `log p`. The seat map keeps the degree.
* **`rung_degree`**: the tree's shtuka with legs at the loops `V` (`rungAll`) lowers the Arakelov degree by `Σ_{v ∈ V} ℓ(v)`, the total
  length of its loops: each leg lowers it by the degree `log p` of its prime, one turn.

And the leg at `∞`. The tree's shtuka with `∞` as a leg (`RH.CdBalance.InfModification`) scales the form on `L'` by `c > 0`, which
multiplies its covolume by `c^{n/2}`. Its change of degree with `∞` as a leg is `degChangeInf = log [L' : M] − log [L : M] − (n/2) log c`.

* **`seat_scale`**: scaling a lattice by `s` moves its seat by the time `n log |s|` on every loop. The leg at `∞` *is* the scaling flow.
* **`seat_inf`**: the seat of `√c·L'` is the seat of `L` moved by the time `−degChangeInf`. **The change of Arakelov degree, with `∞` as a
  leg, is minus the time the seat is moved**, on every loop at once.
* **`balancedInf_seat`**: so a modification balanced with `∞` (`BalancedInf`, the product formula) leaves the seat where it was: the
  turns of the finite legs are undone by the flow at `∞`.

**Triviality check.** `renormalized_moves` says the degree is *not* a function on the point; `degree_mod_period` says it is one modulo
`log p` and no finer, which needs `closed_iff`'s period, not only the chain.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.ArakelovTime

open Filter Topology RH.MeetIntegers RH.MeetIntegers.OrbitSystem RH.JacobianSpecZ RH.RiemannRochAttack RH.EveryLeg RH.CdBalance

/-- **The renormalised degree is a function of the point modulo `log p`.** Two positive representatives of one point `cℤ[1/p]` of the
scaling flow differ in `log` by a whole multiple of `log p`. -/
theorem degree_mod_period {p : ℕ} (hp : p.Prime) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : gen c' (away p hp) = gen c (away p hp)) : ∃ n : ℤ, Real.log c' = Real.log c + n * Real.log p := by
  rw [gen_eq_flow hc'.ne' , gen_eq_flow hc.ne', abs_of_pos hc, abs_of_pos hc'] at h
  have hm := flow_eq_iff.1 h
  rw [(closed_away hp one_ne_zero).2] at hm
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hm
  exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith⟩

/-- **The Arakelov degree is minus the time.** On the loop of `p`, the point at time `t`, `flow t ℤ[1/p]`, is `e^t ℤ[1/p]`; along its chain
`J_k = (e^t/pᵏ)ℤ` the renormalised `h⁰` tends to `−t`; and every positive representative `c'` of the same point has renormalised
degree `−log c' = −t` up to a whole multiple of `log p`. -/
theorem degree_is_time {p : ℕ} (hp : p.Prime) (t : ℝ) :
    flow t (gen 1 (away p hp)) = gen (Real.exp t) (away p hp) ∧
      Tendsto (fun k : ℕ => Real.log (thetaR ((Real.exp t / (p : ℝ) ^ k) ^ 2)) - k * Real.log p) atTop (𝓝 (-t)) ∧
      ∀ c' : ℝ, 0 < c' → gen c' (away p hp) = flow t (gen 1 (away p hp)) →
        ∃ n : ℤ, -Real.log c' = -t + n * Real.log p := by
  have hf : flow t (gen 1 (away p hp)) = gen (Real.exp t) (away p hp) := by rw [flow_gen, mul_one]
  refine ⟨hf, ?_, fun c' hc' h => ?_⟩
  · have := (renormalized_moves (Real.exp_pos t) hp).2.1
    rwa [Real.log_exp] at this
  · rw [hf] at h
    obtain ⟨n, hn⟩ := degree_mod_period hp (Real.exp_pos t) hc' h
    refine ⟨-n, ?_⟩
    rw [hn, Real.log_exp]; push_cast; ring

section
variable {ι : Type*} [Fintype ι]

/-- The Arakelov degree of a lattice `L ⊂ ℝⁿ` with the standard metric: `−log covol L`. -/
def arDeg (L : Submodule ℤ (ι → ℝ)) : ℝ := -Real.log (ZLattice.covolume L)

/-- **The seat keeps the degree.** On the loop of `p`, the seat of `L` has renormalised Arakelov degree `arDeg L`, and every positive
representative of the seat gives `arDeg L` up to a whole multiple of `log p`. -/
theorem seat_degree {p : ℕ} (hp : p.Prime) (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Tendsto (fun k : ℕ => Real.log (thetaR ((ZLattice.covolume L / (p : ℝ) ^ k) ^ 2)) - k * Real.log p) atTop (𝓝 (arDeg L)) ∧
      ∀ c' : ℝ, 0 < c' → gen c' (away p hp) = seat p hp L → ∃ n : ℤ, -Real.log c' = arDeg L + n * Real.log p := by
  have hc : 0 < ZLattice.covolume L := ZLattice.covolume_pos L _
  refine ⟨(renormalized_moves hc hp).2.1, fun c' hc' h => ?_⟩
  obtain ⟨n, hn⟩ := degree_mod_period hp hc hc' h
  exact ⟨-n, by rw [arDeg, hn]; push_cast; ring⟩

end

/-- **Each leg lowers the degree by one turn.** The tree's shtuka with legs at the loops `V` of an orbit system: the lattice `L ∩ L'` has
Arakelov degree that of `L` less the total length of the loops, `Σ_{v ∈ V} ℓ(v) = Σ log p`. -/
theorem rung_degree (O : OrbitSystem) (V : Finset O.Orbit) (k : ℕ) :
    arDeg (common (rungAll k (O.legs V) (O.legs_prime V))) = arDeg (rungAll k (O.legs V) (O.legs_prime V)).Lz - ∑ v ∈ V, O.len v := by
  rw [arDeg, arDeg, log_covolume_common, degree_eq_length]; ring

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The leg at `∞` is the flow.** Scaling `L` by `s ≠ 0` moves its seat on the loop of `p` by the time `n log |s|`. -/
theorem seat_scale {p : ℕ} (hp : p.Prime) (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (hs : s ≠ 0) :
    seat p hp (scaleLattice L s hs) = flow (Fintype.card ι * Real.log |s|) (seat p hp L) := by
  have h0 : ZLattice.covolume L ≠ 0 := ZLattice.covolume_ne_zero L _
  rw [seat_eq, seat_eq, ← flow_add, covolume_scaleLattice L s hs,
    Real.log_mul (pow_ne_zero _ (abs_ne_zero.2 hs)) h0, Real.log_pow]

variable (E : InfModification ι)

theorem up_eq_relIndex : (common E).toAddSubgroup.relIndex E.L'z.toAddSubgroup = E.up := by
  show (E.Lz.toAddSubgroup ⊓ E.L'z.toAddSubgroup).relIndex E.L'z.toAddSubgroup = E.up
  rw [RH.AbsoluteShtuka.LegModification.up, E.L_eq, E.L'_eq]

theorem up_pos : (0 : ℝ) < E.up := by exact_mod_cast Nat.pos_of_ne_zero E.up_ne_zero

theorem covolume_common' : ZLattice.covolume (common E) = E.up * ZLattice.covolume E.L'z := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex (common E) E.L'z inf_le_right
  have h0 : ZLattice.covolume E.L'z ≠ 0 := ZLattice.covolume_ne_zero _ _
  rw [up_eq_relIndex, div_eq_iff h0] at h
  exact h

/-- **The degree with `∞` as a leg is minus the time of the seat.** On every loop, the seat of `√c·L'` is the seat of `L` moved by
`−degChangeInf`. -/
theorem seat_inf {p : ℕ} (hp : p.Prime) :
    seat p hp (scaleLattice E.L'z (Real.sqrt E.scale) (Real.sqrt_pos.mpr E.scale_pos).ne') =
      flow (-degChangeInf E.toLegModification (Fintype.card ι) E.scale) (seat p hp E.Lz) := by
  have hs := (Real.sqrt_pos.mpr E.scale_pos).ne'
  have h1 : Real.log (ZLattice.covolume E.L'z) = Real.log (ZLattice.covolume (common E)) - Real.log E.up := by
    rw [covolume_common', Real.log_mul (up_pos E).ne' (ZLattice.covolume_ne_zero _ _)]; ring
  rw [seat_scale hp E.L'z hs, seat_eq, seat_eq, ← flow_add, ← flow_add, abs_of_pos (Real.sqrt_pos.mpr E.scale_pos),
    Real.log_sqrt E.scale_pos.le, h1, log_covolume_common, degChangeInf, RH.AbsoluteShtuka.LegModification.degChange]
  congr 1; ring

/-- **The product formula leaves the seat in place.** A modification balanced with `∞` as a leg has the seat of `√c·L'` equal to the
seat of `L` on every loop: the finite legs' turns are undone by the flow at `∞`. -/
theorem balancedInf_seat (h : E.BalancedInf) {p : ℕ} (hp : p.Prime) :
    seat p hp (scaleLattice E.L'z (Real.sqrt E.scale) (Real.sqrt_pos.mpr E.scale_pos).ne') = seat p hp E.Lz := by
  rw [seat_inf, (E.balancedInf_iff).1 h, neg_zero, flow_zero]

end

end RH.MeetIntegers.ArakelovTime
