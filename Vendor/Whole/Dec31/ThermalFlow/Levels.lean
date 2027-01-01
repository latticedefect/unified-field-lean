import Vendor.Whole.Dec31.ThermalFlow.Thermal
import Vendor.Whole.Nov01.BCPartition
import Vendor.Whole.Dec25.RootIILimit.GibbsLattice

/-!
# The flow fixes the thermal state of the primon gas, and of the quantum lattice of gravity

* **`primes_kms`**: for the energies `log n`, `n = 1, 2, 3, …`: a state in heat balance with the clock exists iff `β > 1`; then it is the one thermal state, and its partition function is `ζ(β)`. `RH.LatticeWork.one_clock` says that this clock is that of gravity's light cone.
* **`gravity_kms`**: for the levels of the quantum lattice of gravity at any coupling, on its own eigenvectors: at every temperature there is exactly one state in heat balance with the clock, and its weights are the thermal weights `thermW` of the tree, those of largest entropy (`gibbs_eq_iff`).

**What it teaches.** The tree had the thermal law as the one of most entropy. Here it is the one that the flow allows. The two agree, for the gas whose sum is `ζ` and for gravity; what differs is where it exists: gravity has its warm state at every temperature, the primes only below the temperature `1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThermalFlow

open Set Filter RH.BostConnes RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace

/-- The energies of the primon gas. -/
def logE (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1)

theorem wt_logE (β : ℝ) : wt logE β = bcWeight β := funext fun n => by rw [wt, bcWeight, logE, neg_mul]

/-- **The primon gas**: heat balance exists exactly for `β > 1`, in one state, and its sum is `ζ(β)`. -/
theorem primes_kms {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : HilbertBasis ℕ ℂ H} {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : Clock e logE U) {β : ℝ} (hβ : 0 < β) :
    ((∃ φ, NState e φ ∧ Kms U β φ) ↔ 1 < β) ∧ (1 < β → (∃! φ, NState e φ ∧ Kms U β φ) ∧ ((part logE β : ℝ) : ℂ) = riemannZeta β) := by
  have h1 : Summable (wt logE β) ↔ 1 < β := by rw [wt_logE]; exact bcZ_summable_iff β
  refine ⟨(exists_kms_iff hU hβ).trans h1, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := (exists_kms_iff hU hβ).2 (h1.2 h)
    exact ⟨φ, hφ, fun ψ hψ => kms_unique hU hβ hψ.1 hφ.1 hψ.2 hφ.2⟩
  · rw [part, wt_logE]; exact bcZ_eq_zeta h

/-- **The quantum lattice of gravity**: at every temperature one state is in heat balance with the clock of the levels, and its weights are the thermal ones. -/
theorem gravity_kms {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {U : ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hU : Clock (eigB T (n + 1) hε) (levN T n ε) U) {β : ℝ} (hβ : 0 < β) :
    (∃! φ, NState (eigB T (n + 1) hε) φ ∧ Kms U β φ) ∧ ∀ φ, NState (eigB T (n + 1) hε) φ → Kms U β φ → ∀ k, φ (jump (eigB T (n + 1) hε) k k) = (thermW T n ε β k : ℂ) := by
  have hZ : Summable (wt (levN T n ε) β) := (levels_lattice T n hε).summable β hβ
  refine ⟨?_, fun φ h1 h2 k => ?_⟩
  · obtain ⟨φ, hφ⟩ := (exists_kms_iff hU hβ).2 hZ
    exact ⟨φ, hφ, fun ψ hψ => kms_unique hU hβ hψ.1 hφ.1 hψ.2 hφ.2⟩
  · obtain ⟨hZ', rfl⟩ := (kms_iff hU hβ h1).1 h2
    rw [therm_jump]; rfl

/-- And it has such a clock. -/
theorem gravity_clock {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : ∃ U, Clock (eigB T (n + 1) hε) (levN T n ε) U := exists_clock _ _

end RH.ThermalFlow

#print axioms RH.ThermalFlow.primes_kms
#print axioms RH.ThermalFlow.gravity_kms
