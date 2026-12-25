import Vendor.Whole.Dec25.TorusJoins.BrandtLattice
import Vendor.Whole.Dec25.EichlerHurwitz.Hecke

/-!
# The Hecke operator of spin `n/2` at `ℓ` as a sum over the `ℓ + 1` lines, and the join with the covers

The quaternion side of the join C3 (`dag/plans/2026-12-25_big_picture.md` §5, part C) on the same index set and the same lattices
as the wave side.

**Used by name.**
* `RH.EichlerHurwitz.ρ` (the Hurwitz order on binary forms of degree `n`), `ρ_mul`, `B n m = Σ_{N x = m} ρ n x`
  (`Vendor/Whole/Dec25/EichlerHurwitz/HurwitzRep.lean`), `T n m = B n m / 24` with `trace_T` (`tr T n m = heckeTr n m / 24`) and
  `T_one` (`T n 1 = P n`, the projection on the unit invariants) (`Vendor/Whole/Dec25/EichlerHurwitz/Hecke.lean`).
* `RH.TorusJoins.qline`, `qline_eq_iff`, `qline_surj`, `coverPt`, `sum_coverPt` (`CoverQuaternion.lean`); `lineVec`, `vecOf`,
  `coverScale`, `kernel_lattice`, `leftIdeal_eq_ann` (`BrandtLattice.lean`).
* `RH.GravityLaw.HoleLattice.coverOp`, `wave_coverOp` (`Vendor/Whole/Dec24/GravityLaw/CoverSum.lean`); `card_S_one`, `S`, `mem_S`,
  `nrm_mul`, `Phi`, `two_ne_zero_zmod` (`Vendor/Nov02/DLadderFour.lean`); Mathlib's `ZMod.sq_add_sq`.

**New here.**
* **`B_prime_lines`**, **`T_prime_lines`**: for any choice `r o` of a quaternion of norm `ℓ` on each line `o`,
  `B n ℓ = Σ_{o ∈ ℙ¹(𝔽_ℓ)} B n 1 · ρ n (r o)` and `T n ℓ = Σ_o P n · ρ n (r o)`: the Hecke operator of spin `n/2` at `ℓ` is the sum
  over the `ℓ + 1` lines of the unit-averaged representation matrix of the quaternion of that line. The fibre of `qline` over
  `o` is the left unit orbit of `r o` (`fibre_eq_orbit`), which is what a relabelling does not have.
* **`brandt_cover_join`**: for every odd prime `ℓ` there are a splitting `Φ` and quaternions `r o` of norm `ℓ`, one on each point
  `o` of `ℙ¹(𝔽_ℓ)`, such that for every `o`: the left ideal `ℌ r_o` is the annihilator of the line `o` (the `o`-th loop of the
  Brandt graph), the periods killed by `Φ(r_o)` are the lattice of the cover `coverPt ℓ o z` (up to `coverScale`); and over the
  same `ℓ + 1` points, `Σ_o F(coverPt ℓ o z) = coverOp ℓ F z` (for a Hecke wave, `λ_ℓ ψ(z)`) while `Σ_o P n ρ n (r o) = T n ℓ`.

**Triviality check** (corrected after an independent check, 2026-12-25). `T_prime_lines` and the `coverOp` clause of the
join stay true when the `ℓ + 1` lines are permuted arbitrarily: as sums they do not see which line is which. What carries
structure is the kernel and annihilator clauses (`kernel_onLine`, `kernel_lattice`, `leftIdeal_eq_ann`): any labelling that
satisfies them equals `qline`. The cover attached to a quaternion depends on the chosen splitting `σ, τ` (at `ℓ = 3` the
quaternion `1 + i + j` lands on each of the four covers as the splitting varies). `brandt_wave` assumes a `HeckeWave`, whose
`hecke` field is its conclusion reindexed. The
join theorem's sums are the two Hecke operators over one index set; what ties the summands to each other is the lattice
clause: the `o`-th term on the wave side is evaluated at the cover whose lattice is the kernel of the quaternion of the `o`-th
term on the quaternion side. It does not prove an identity between `ψ` and `ρ`: that is the Jacquet–Langlands/Eichler step
(`RH.EichlerLink.eichler_link`), not attempted here.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.TorusJoins

open RH.DLadder.Four RH.EichlerHurwitz Finset

variable {p : ℕ} [hpf : Fact p.Prime]
variable (h2 : (2 : ZMod p) ≠ 0) (σ τ : ZMod p) (hst : σ ^ 2 + τ ^ 2 = -1)

/-- **The fibre of `qline` over the line of `x₀` is the left unit orbit of `x₀`.** -/
theorem fibre_eq_orbit {x₀ : ℌ} (hx₀ : nrm x₀ = p) :
    (S p).filter (fun x => qline h2 σ τ hst x = qline h2 σ τ hst x₀) = (S 1).image (fun c => c * x₀) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx, hxo⟩
    obtain ⟨c, hc, hcx⟩ := (qline_eq_iff h2 σ τ hst hx₀ (mem_S.1 hx)).1 hxo.symm
    exact ⟨c, mem_S.2 hc, hcx.symm⟩
  · rintro ⟨c, hc, rfl⟩
    have hcx : nrm (c * x₀) = p := by rw [nrm_mul, mem_S.1 hc, hx₀, one_mul]
    exact ⟨mem_S.2 hcx, ((qline_eq_iff h2 σ τ hst hx₀ hcx).2 ⟨c, mem_S.1 hc, rfl⟩).symm⟩

/-- **`B n ℓ` is the sum over the lines of `B n 1 · ρ n` of the quaternion of the line.** -/
theorem B_prime_lines (n : ℕ) (r : Option (ZMod p) → ℌ) (hr : ∀ o, nrm (r o) = p ∧ qline h2 σ τ hst (r o) = o) :
    B n p = ∑ o : Option (ZMod p), B n 1 * ρ n (r o) := by
  rw [B, ← Finset.sum_fiberwise_of_maps_to (s := S p) (t := Finset.univ) (g := qline h2 σ τ hst)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨hn, ho⟩ := hr o
  have e := fibre_eq_orbit h2 σ τ hst hn
  rw [ho] at e
  rw [e, Finset.sum_image (fun c _ c' _ h => mul_right_cancel₀ (ne_zero_of_nrm hn) h), B, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ρ_mul]

/-- **The Hecke operator of spin `n/2` at `ℓ` is the sum over the `ℓ + 1` lines** of `P n · ρ n (r o)`, `r o` any quaternion of
norm `ℓ` on the line `o`. -/
theorem T_prime_lines (n : ℕ) (r : Option (ZMod p) → ℌ) (hr : ∀ o, nrm (r o) = p ∧ qline h2 σ τ hst (r o) = o) :
    T n p = ∑ o : Option (ZMod p), T n 1 * ρ n (r o) := by
  rw [T, B_prime_lines h2 σ τ hst n r hr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [T, smul_mul_assoc]

/-- **The join over the `ℓ + 1` lines.** For every odd prime `ℓ`: a splitting `Φ` and, on each point `o` of `ℙ¹(𝔽_ℓ)`, a Hurwitz
quaternion `r o` of norm `ℓ`, such that `ℌ r_o` is the annihilator of `o`, the periods killed by `Φ(r_o)` are the lattice of the
cover `coverPt ℓ o z`, the sum of `F` over those covers is `coverOp ℓ F z`, and the sum of `P n ρ n (r o)` is `T n ℓ`. -/
theorem brandt_cover_join (hp2 : p ≠ 2) (n : ℕ) :
    ∃ (Φ : ℌ →+* Matrix (Fin 2) (Fin 2) (ZMod p)) (r : Option (ZMod p) → ℌ),
      (∀ x : ℌ, (Φ x).det = ((nrm x : ℕ) : ZMod p)) ∧
      (∀ o, nrm (r o) = p) ∧
      (∀ o (y : ℌ), (∃ a : ℌ, y = a * r o) ↔ (Φ y).mulVec (lineVec o) = 0) ∧
      (∀ o (z : ℂ), {u : ℂ | ∃ a b : ℤ, u = a * z + b ∧ (Φ (r o)).mulVec (vecOf p a b) = 0} =
        {u | ∃ m k : ℤ, u = coverScale p o * (m + k * coverPt p o z)}) ∧
      (∀ (F : ℂ → ℂ) (z : ℂ), ∑ o : Option (ZMod p), F (coverPt p o z) = RH.GravityLaw.HoleLattice.coverOp p F z) ∧
      T n p = ∑ o : Option (ZMod p), T n 1 * ρ n (r o) := by
  obtain ⟨σ, τ, hst⟩ := ZMod.sq_add_sq p (-1)
  have h2 := two_ne_zero_zmod (p := p) hp2
  choose r hrS hro using qline_surj h2 σ τ hst
  have hr : ∀ o, nrm (r o) = p ∧ qline h2 σ τ hst (r o) = o := fun o => ⟨mem_S.1 (hrS o), hro o⟩
  refine ⟨Phi h2 σ τ hst, r, Phi_det h2 σ τ hst, fun o => (hr o).1, fun o y => ?_, fun o z => ?_,
    sum_coverPt, T_prime_lines h2 σ τ hst n r hr⟩
  · rw [leftIdeal_eq_ann h2 σ τ hst (hr o).1, (hr o).2]
  · rw [kernel_lattice h2 σ τ hst (hrS o), hro o]

open RH.BilliardBound in
/-- **The wave side of the join**: for an odd Hecke wave, the sum over the same `ℓ + 1` covers is `λ_ℓ ψ`. -/
theorem brandt_wave {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {z : ℂ} (hz : 0 < z.im) :
    ∑ o : Option (ZMod p), ψ (coverPt p o z) = lam p * ψ z := by
  rw [sum_coverPt, RH.GravityLaw.HoleLattice.wave_coverOp h hpf.out hz]

end RH.TorusJoins

#print axioms RH.TorusJoins.fibre_eq_orbit
#print axioms RH.TorusJoins.B_prime_lines
#print axioms RH.TorusJoins.T_prime_lines
#print axioms RH.TorusJoins.brandt_cover_join
#print axioms RH.TorusJoins.brandt_wave
