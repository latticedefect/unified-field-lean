import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.SU2QuaternionLinear
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkBetaZero

/-!
# The Wilson weight as a function of one link

PORT: rebuilt here. Seth Wilson's `YMCentre/StrongCoupling/FourDStapleCollapse.lean` is not on disk; the
statement of `fourD_link_boltzmann_collapse` is the one quoted in full in his `LossAudit.lean`, the other
names are the ones his scratch modules apply, and the proofs were written for this tree.

On a periodic four-dimensional lattice of side at least two, exactly six plaquettes contain a given link.
Their sum is a nonnegative multiple `r ≤ 6` of one SU(2) element, so as a function of that link the Wilson
weight is a constant times the one-plaquette weight at coupling `β r`. The volume-independent comparison
`R35.wilson_link_density_le` applies this.
-/

set_option autoImplicit false

noncomputable section

namespace YMCentre.StrongCoupling

open StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)

variable {L : ℕ}

/-- The configuration with the link `(x, ρ)` replaced by `g`. -/
def updateLink (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (g : SUN 2) :
    LatticeConfig 2 L :=
  linkUpdate U x ρ g

/-- Unit backward lattice step `x - e_μ`. -/
def shiftBack (x : LatticeSite L) (μ : Fin 4) : LatticeSite L :=
  x - Pi.single μ 1

theorem latticeShift_shiftBack (x : LatticeSite L) (μ : Fin 4) :
    latticeShift (shiftBack x μ) μ = x := by
  simp [latticeShift, shiftBack]

theorem shiftBack_latticeShift (x : LatticeSite L) (μ : Fin 4) :
    shiftBack (latticeShift x μ) μ = x := by
  simp [latticeShift, shiftBack]

theorem shiftBack_ne_self (hL : 2 ≤ L) (x : LatticeSite L) (μ : Fin 4) : shiftBack x μ ≠ x := by
  intro h
  have := latticeShift_ne_self hL (shiftBack x μ) μ
  rw [latticeShift_shiftBack] at this
  exact this h.symm

/-- The three directions other than `ρ`. -/
def otherDir (ρ : Fin 4) (j : Fin 3) : Fin 4 := ρ.succAbove j

theorem otherDir_ne (ρ : Fin 4) (j : Fin 3) : otherDir ρ j ≠ ρ := Fin.succAbove_ne ρ j

theorem otherDir_injective (ρ : Fin 4) : Function.Injective (otherDir ρ) :=
  Fin.succAbove_right_injective

theorem exists_otherDir {ρ σ : Fin 4} (h : σ ≠ ρ) : ∃ j, otherDir ρ j = σ :=
  Fin.exists_succAbove_eq h

/-- The three links completing `(x, ρ)` to the plaquette at `x` in directions `ρ, σ`. -/
def forwardStaple (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ σ : Fin 4) : SUN 2 :=
  U (latticeShift x ρ) σ * (U (latticeShift x σ) ρ)⁻¹ * (U x σ)⁻¹

/-- The three links completing `(x, ρ)` to the plaquette at `x - e_σ` in directions `ρ, σ`. -/
def backwardStaple (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ σ : Fin 4) : SUN 2 :=
  (U (latticeShift (shiftBack x σ) ρ) σ)⁻¹ * (U (shiftBack x σ) ρ)⁻¹ * U (shiftBack x σ) σ

/-- The six staples of a link: three forward, then three backward. -/
def staple (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) : Fin 6 → SUN 2 :=
  ![forwardStaple U x ρ (otherDir ρ 0), forwardStaple U x ρ (otherDir ρ 1),
    forwardStaple U x ρ (otherDir ρ 2), backwardStaple U x ρ (otherDir ρ 0),
    backwardStaple U x ρ (otherDir ρ 1), backwardStaple U x ρ (otherDir ρ 2)]

/-- The plaquette at `y` in directions `a, b`, with the smaller direction first. -/
def orderedPlaq (y : LatticeSite L) (a b : Fin 4) : LatticeSite L × Fin 4 × Fin 4 :=
  if a < b then (y, a, b) else (y, b, a)

/-- The six plaquettes containing the link `(x, ρ)`, in the order of `staple`. -/
def incidentPlaq (x : LatticeSite L) (ρ : Fin 4) : Fin 6 → LatticeSite L × Fin 4 × Fin 4 :=
  ![orderedPlaq x ρ (otherDir ρ 0), orderedPlaq x ρ (otherDir ρ 1),
    orderedPlaq x ρ (otherDir ρ 2), orderedPlaq (shiftBack x (otherDir ρ 0)) ρ (otherDir ρ 0),
    orderedPlaq (shiftBack x (otherDir ρ 1)) ρ (otherDir ρ 1),
    orderedPlaq (shiftBack x (otherDir ρ 2)) ρ (otherDir ρ 2)]

private theorem staple_fwd (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (j : Fin 3) :
    staple U x ρ (Fin.castAdd 3 j) = forwardStaple U x ρ (otherDir ρ j) := by
  fin_cases j <;> rfl

private theorem staple_bwd (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (j : Fin 3) :
    staple U x ρ (Fin.natAdd 3 j) = backwardStaple U x ρ (otherDir ρ j) := by
  fin_cases j <;> rfl

private theorem incident_fwd (x : LatticeSite L) (ρ : Fin 4) (j : Fin 3) :
    incidentPlaq x ρ (Fin.castAdd 3 j) = orderedPlaq x ρ (otherDir ρ j) := by
  fin_cases j <;> rfl

private theorem incident_bwd (x : LatticeSite L) (ρ : Fin 4) (j : Fin 3) :
    incidentPlaq x ρ (Fin.natAdd 3 j) =
      orderedPlaq (shiftBack x (otherDir ρ j)) ρ (otherDir ρ j) := by
  fin_cases j <;> rfl

private theorem ordered_inj {y z : LatticeSite L} {ρ σ τ : Fin 4} (hσ : σ ≠ ρ)
    (h : orderedPlaq y ρ σ = orderedPlaq z ρ τ) : y = z ∧ σ = τ := by
  unfold orderedPlaq at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h
  · exact ⟨h.1, h.2.2⟩
  · exact absurd h.2.2 hσ
  · exact absurd h.2.1 hσ
  · exact ⟨h.1, h.2.1⟩

private theorem fin_six (j : Fin 6) :
    (∃ k : Fin 3, j = Fin.castAdd 3 k) ∨ ∃ k : Fin 3, j = Fin.natAdd 3 k := by
  revert j; decide

/-- The six plaquettes containing a link are distinct, already at side two. -/
theorem incidentPlaq_injective (hL : 2 ≤ L) (x : LatticeSite L) (ρ : Fin 4) :
    Function.Injective (incidentPlaq x ρ) := by
  intro i j h
  rcases fin_six i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases fin_six j with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [incident_fwd, incident_bwd] at h <;>
    obtain ⟨h1, h2⟩ := ordered_inj (otherDir_ne ρ _) h
  · rw [otherDir_injective ρ h2]
  · exact absurd h1.symm (shiftBack_ne_self hL x _)
  · exact absurd h1 (shiftBack_ne_self hL x _)
  · rw [otherDir_injective ρ h2]

/-- A plaquette containing the link `(y, j)` is one of its six incident plaquettes. -/
theorem mem_incidentPlaq_of_mem_plaqLinks (y x : LatticeSite L) (j : Fin 4) {a b : Fin 4}
    (hab : a < b) (h : (y, j) ∈ plaqLinks x a b) : ∃ r, (x, a, b) = incidentPlaq y j r := by
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ := exists_otherDir hab.ne'
    exact ⟨Fin.castAdd 3 k, by rw [incident_fwd, orderedPlaq, if_pos hab]⟩
  · obtain ⟨k, rfl⟩ := exists_otherDir hab.ne
    exact ⟨Fin.natAdd 3 k, by
      rw [incident_bwd, orderedPlaq, if_neg hab.le.not_gt, shiftBack_latticeShift]⟩
  · obtain ⟨k, rfl⟩ := exists_otherDir hab.ne'
    exact ⟨Fin.natAdd 3 k, by rw [incident_bwd, orderedPlaq, if_pos hab, shiftBack_latticeShift]⟩
  · obtain ⟨k, rfl⟩ := exists_otherDir hab.ne
    exact ⟨Fin.castAdd 3 k, by rw [incident_fwd, orderedPlaq, if_neg hab.le.not_gt]⟩

/-- The summand `1 - ½ Re tr` of the Wilson action at one plaquette. -/
def plaqCost (U : LatticeConfig 2 L) (p : LatticeSite L × Fin 4 × Fin 4) : ℝ :=
  1 - halfReTr (plaquetteHolonomy U p.1 p.2.1 p.2.2)

private theorem cost_ordered (U : LatticeConfig 2 L) (y : LatticeSite L) (a b : Fin 4) :
    plaqCost U (orderedPlaq y a b) = 1 - halfReTr (plaquetteHolonomy U y a b) := by
  unfold orderedPlaq
  split_ifs with h
  · rfl
  · have he : plaquetteHolonomy U y b a = (plaquetteHolonomy U y a b)⁻¹ := by
      simp only [plaquetteHolonomy]; group
    change 1 - halfReTr (plaquetteHolonomy U y b a) = _
    rw [he, halfReTr_inv]

private theorem cost_incident (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4)
    (g : SUN 2) (j : Fin 6) :
    plaqCost (updateLink U x ρ g) (incidentPlaq x ρ j) = 1 - halfReTr (g * staple U x ρ j) := by
  unfold updateLink
  rcases fin_six j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [incident_fwd, staple_fwd, cost_ordered,
      plaquetteHolonomy_linkUpdate_base hL U x (otherDir_ne ρ k).symm]
    rfl
  · rw [incident_bwd, staple_bwd, cost_ordered]
    have hd := otherDir_ne ρ k
    have hs := shiftBack_ne_self hL x (otherDir ρ k)
    generalize otherDir ρ k = σ at hd hs ⊢
    have he : plaquetteHolonomy (linkUpdate U x ρ g) (shiftBack x σ) ρ σ =
        ((U (shiftBack x σ) σ) * (g * backwardStaple U x ρ σ) * (U (shiftBack x σ) σ)⁻¹)⁻¹ := by
      unfold plaquetteHolonomy backwardStaple
      rw [latticeShift_shiftBack, linkUpdate_same,
        linkUpdate_of_ne U g (by simp [Prod.ext_iff, hs]),
        linkUpdate_of_ne U g (by simp [Prod.ext_iff, hd]),
        linkUpdate_of_ne U g (by simp [Prod.ext_iff, hs])]
      group
    rw [he, halfReTr_inv, halfReTr_conj]

variable [NeZero L]

/-- All plaquettes, each once, with the smaller direction first. -/
def orderedPlaqs (L : ℕ) [NeZero L] : Finset (LatticeSite L × Fin 4 × Fin 4) :=
  Finset.univ.filter fun p => p.2.1 < p.2.2

private theorem action_eq (β : ℝ) (U : LatticeConfig 2 L) :
    wilsonAction 2 L β U = β * ∑ p ∈ orderedPlaqs L, plaqCost U p := by
  unfold wilsonAction localWilsonDensity orderedPlaqs
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_filter]
  rfl

/-- The part of the Wilson action from the plaquettes that do not contain the link `(x, ρ)`. -/
def linkRestAction (L : ℕ) [NeZero L] (β : ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (ρ : Fin 4) : ℝ :=
  β * ∑ p ∈ orderedPlaqs L \ Finset.univ.image (incidentPlaq x ρ), plaqCost U p

private theorem incident_subset (x : LatticeSite L) (ρ : Fin 4) :
    Finset.univ.image (incidentPlaq x ρ) ⊆ orderedPlaqs L := by
  have ho (y : LatticeSite L) (σ : Fin 4) (h : σ ≠ ρ) : orderedPlaq y ρ σ ∈ orderedPlaqs L := by
    unfold orderedPlaq orderedPlaqs
    split_ifs with hl
    · simpa using hl
    · simpa using lt_of_le_of_ne (not_lt.mp hl) h
  intro p hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
  rcases fin_six j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [incident_fwd]; exact ho _ _ (otherDir_ne ρ k)
  · rw [incident_bwd]; exact ho _ _ (otherDir_ne ρ k)

private theorem action_split (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (ρ : Fin 4) (g : SUN 2) :
    wilsonAction 2 L β (updateLink U x ρ g) =
      linkRestAction L β U x ρ + β * ∑ j : Fin 6, (1 - halfReTr (g * staple U x ρ j)) := by
  have h1 : (∑ p ∈ orderedPlaqs L \ Finset.univ.image (incidentPlaq x ρ),
      plaqCost (updateLink U x ρ g) p) =
      ∑ p ∈ orderedPlaqs L \ Finset.univ.image (incidentPlaq x ρ), plaqCost U p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨y, a, b⟩ := p
    have hn : (x, ρ) ∉ plaqLinks y a b := fun hm => hp2 <| by
      obtain ⟨r, hr⟩ := mem_incidentPlaq_of_mem_plaqLinks x y ρ (Finset.mem_filter.mp hp1).2 hm
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr.symm⟩
    simp only [plaqCost, updateLink, plaquetteHolonomy_linkUpdate_of_notMem U g hn]
  have h2 : (∑ p ∈ Finset.univ.image (incidentPlaq x ρ), plaqCost (updateLink U x ρ g) p) =
      ∑ j : Fin 6, (1 - halfReTr (g * staple U x ρ j)) := by
    rw [Finset.sum_image fun i _ j _ h => incidentPlaq_injective hL x ρ h]
    exact Finset.sum_congr rfl fun j _ => cost_incident hL U x ρ g j
  rw [action_eq, ← Finset.sum_sdiff (incident_subset x ρ), h1, h2, mul_add, linkRestAction]

/-- As a function of one link, the Wilson weight is a constant times the one-plaquette weight at
coupling `β r`, where `r W` with `0 ≤ r ≤ 6` and `W ∈ SU(2)` is the sum of the six staples. -/
theorem fourD_link_boltzmann_collapse (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) :
    ∃ (r : ℝ) (W : SUN 2), 0 ≤ r ∧ r ≤ 6 ∧
      (∑ j : Fin 6, (staple U x ρ j : Matrix (Fin 2) (Fin 2) ℂ)) =
        (r : ℂ) • (W : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ g : SUN 2, wilsonAction 2 L β (updateLink U x ρ g) =
        linkRestAction L β U x ρ + 6 * β -
          (β * r / 2) * (Matrix.trace ((g * W : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re) ∧
      (∀ g : SUN 2, Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) =
        Real.exp (-linkRestAction L β U x ρ - 6 * β) * plaqWeight (β * r) (g * W)) := by
  obtain ⟨r, W, hr, hr6, hs⟩ := sum_sun2_eq_smul_sun2 Finset.univ (staple U x ρ)
  have ha (g : SUN 2) : wilsonAction 2 L β (updateLink U x ρ g) =
      linkRestAction L β U x ρ + 6 * β -
        (β * r / 2) * (Matrix.trace ((g * W : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re := by
    have ht : (∑ j : Fin 6, halfReTr (g * staple U x ρ j)) =
        r * (Matrix.trace ((g * W : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 := by
      rw [← sum_re_trace_mul_eq Finset.univ (staple U x ρ) r W hs g, Finset.sum_div]
      rfl
    rw [action_split hL, Finset.sum_sub_distrib, ht]
    simp
    ring
  refine ⟨r, W, hr, by simpa using hr6, hs, ha, fun g => ?_⟩
  rw [ha g, plaqWeight, halfReTr, ← Real.exp_add]
  congr 1
  ring

end YMCentre.StrongCoupling
