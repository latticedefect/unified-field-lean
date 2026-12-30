import Mathlib
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.LPBound
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.EqualityCaseCommute
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.EqualityCaseVanishing

/-!
# The energy of a periodic configuration, and its linear-programming bound

Tom, 2026-12-30: "M1 + M2: Energy LP bound, then universal optimality from Lemma 6.2 as a named statement, with
twinZ and Epstein" (scope: `dag/plans/2026-12-30_fourier_interpolation_scope.md`).

A periodic configuration is a `SPPort.PeriodicSpherePacking d` (Math Inc's periodic packings, as ported): a set of
centers invariant under a lattice `Λ`, with finitely many orbits. A pair potential is a function `q` of distance with
values in `[0, ∞]`. The energy per point (Cohn–Kumar–Miller–Radchenko–Viazovska, formula (1.1) for periodic
configurations, pairs counted twice; that it equals the liminf over balls of their Def. 1.1 is not proved here) is the
average over the orbits of what one center feels from all the others:

`E_q(P) = (1/N) Σ_{orbits c} Σ_{x ∈ centers, x ≠ y_c} q(‖x − y_c‖)`,   `N` = number of orbits.

* **`energy_ge`** (Cohn–Kumar Prop. 9.3 = CKMRV Prop. 1.6, periodic case): if `f` is Schwartz with `Re f(x) ≤ p(‖x‖)`
  for `x ≠ 0` and `Re 𝓕f ≥ 0` (with `𝓕f` real), then `E_p(P) ≥ ρ·Re 𝓕f(0) − Re f(0)`, `ρ = N / covol Λ`. The potential
  enters as `ofReal ∘ p`, so for `p ≥ 0` (the case of Prop. 1.6) this is `E_p`; for a signed `p` it bounds the energy of
  `max(p, 0)`.
* **`pair_eq_of_energy_eq`**: if the bound is attained and `p > 0`, then `Re f = p` at every difference of two
  distinct centers. This is what turns equality of energy into a statement about the distances.
* **`energy_lattice`**: for a lattice configuration the energy is `Σ_{v ∈ Λ, v ≠ 0} q(‖v‖)`.

The proof is the Cohn–Elkies computation read the other way round. Over a fundamental domain `D` the energy is a
finite double sum of lattice sums; `f ≤ p` bounds it below by the real triple sum of `f`, which Poisson summation turns
into `(1/covol) Σ_{m ∈ Λ*} Re 𝓕f(m) |Σ_x e(⟨x, m⟩)|²` (the port's
`tripleSum_re_eq_one_div_covol_mul_tsum_fourier_re_mul_norm_expSum_sq`), at least its `m = 0` term `N² Re 𝓕f(0)/covol`
(the port's `term0_le_tsum_fourier_re_mul_norm_expSum_sq`). The diagonal `x = y, ℓ = 0` is the `f(0)` that is taken
away.

**Used by name.** `SPPort.PeriodicSpherePacking.addActionOrbitRelEquiv`, `numReps_eq_numReps'`, `numReps_eq_one`,
`defaultBasis`, `fundamental_domain_unique_covers`, `instFintypeNumReps'`;
`SPPort.SpherePacking.CohnElkies.centersInterProdEquiv`,
`tripleSum_re_eq_one_div_covol_mul_tsum_fourier_re_mul_norm_expSum_sq`, `term0_le_tsum_fourier_re_mul_norm_expSum_sq`,
`LPBoundSummability.summable_lattice_translate_re`.
-/

set_option autoImplicit false

noncomputable section

open scoped ENNReal FourierTransform SchwartzMap
open MeasureTheory Bornology

namespace RH.EnergyLP

open SPPort

variable {d : ℕ}

/-- What a point `y` feels from every center of `P` other than itself, under the pair potential `q`. -/
def pairSum (P : PeriodicSpherePacking d) (q : ℝ → ℝ≥0∞) (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑' x : P.centers, if (x : EuclideanSpace ℝ (Fin d)) = y then 0 else q ‖(x : EuclideanSpace ℝ (Fin d)) - y‖

/-- **Energy per point** of the periodic configuration `P` under the pair potential `q`: the average over the lattice
orbits of what one center of the orbit feels from all the others (pairs counted twice, as in CKMRV Def. 1.1). -/
def energy (P : PeriodicSpherePacking d) (q : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (P.numReps : ℝ≥0∞)⁻¹ *
    ∑ c : Quotient P.addAction.orbitRel, pairSum P q ((c.out : P.centers) : EuclideanSpace ℝ (Fin d))

/-- Translating by the lattice changes nothing. -/
theorem pairSum_lattice_add (P : PeriodicSpherePacking d) (q : ℝ → ℝ≥0∞) {ℓ : EuclideanSpace ℝ (Fin d)}
    (hℓ : ℓ ∈ P.lattice) (y : EuclideanSpace ℝ (Fin d)) : pairSum P q (ℓ + y) = pairSum P q y := by
  let e : Equiv.Perm P.centers := AddAction.toPerm (⟨ℓ, hℓ⟩ : P.lattice)
  have h := e.tsum_eq (fun x : P.centers =>
    if (x : EuclideanSpace ℝ (Fin d)) = ℓ + y then 0 else q ‖(x : EuclideanSpace ℝ (Fin d)) - (ℓ + y)‖)
  unfold pairSum
  rw [← h]
  refine tsum_congr fun x => ?_
  have hx : ((e x : P.centers) : EuclideanSpace ℝ (Fin d)) = ℓ + x := rfl
  simp only [hx, add_right_inj, add_sub_add_left_eq_sub]

/-- Only distances of distinct centers enter: potentials that agree on `(0, ∞)` give the same energy. -/
theorem energy_congr (P : PeriodicSpherePacking d) {q q' : ℝ → ℝ≥0∞} (h : ∀ r, 0 < r → q r = q' r) :
    energy P q = energy P q' := by
  unfold energy pairSum
  congr 1
  refine Finset.sum_congr rfl fun c _ => tsum_congr fun x => ?_
  split_ifs with hx
  · rfl
  · exact h _ (norm_pos_iff.2 (sub_ne_zero.2 hx))

/-- The energy as an average over the centers in a fundamental domain. -/
theorem energy_eq_sum_inter (P : PeriodicSpherePacking d) (q : ℝ → ℝ≥0∞) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) [Fintype ↑(P.centers ∩ D)] :
    energy P q = (P.numReps : ℝ≥0∞)⁻¹ *
      ∑ y : ↑(P.centers ∩ D), pairSum P q (y : EuclideanSpace ℝ (Fin d)) := by
  unfold energy
  congr 1
  rw [← (P.addActionOrbitRelEquiv D hD).symm.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨y, hy⟩ := y
  have hsymm : (P.addActionOrbitRelEquiv D hD).symm ⟨y, hy⟩ =
      (⟦⟨y, Set.mem_of_mem_inter_left hy⟩⟧ : Quotient P.addAction.orbitRel) := rfl
  rw [hsymm]
  have hrel : ((⟦⟨y, Set.mem_of_mem_inter_left hy⟩⟧ : Quotient P.addAction.orbitRel).out : P.centers) ∈
      AddAction.orbit P.lattice (⟨y, Set.mem_of_mem_inter_left hy⟩ : P.centers) :=
    Quotient.mk_out (s := P.addAction.orbitRel) _
  obtain ⟨g, hg⟩ := hrel
  have hcoe : ((((⟦⟨y, Set.mem_of_mem_inter_left hy⟩⟧ : Quotient P.addAction.orbitRel).out : P.centers)) :
      EuclideanSpace ℝ (Fin d)) = (g : EuclideanSpace ℝ (Fin d)) + y := by
    rw [← hg]; rfl
  rw [hcoe, pairSum_lattice_add P q g.2]

/-- The pair sum of a point, reindexed over the centers in a fundamental domain and the lattice. -/
theorem pairSum_eq_sum_inter (P : PeriodicSpherePacking d) [Nonempty P.centers] (q : ℝ → ℝ≥0∞)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) [Fintype ↑(P.centers ∩ D)]
    (y : EuclideanSpace ℝ (Fin d)) :
    pairSum P q y = ∑ x : ↑(P.centers ∩ D), ∑' ℓ : P.lattice,
      if (ℓ : EuclideanSpace ℝ (Fin d)) + x = y then 0
      else q ‖(ℓ : EuclideanSpace ℝ (Fin d)) + x - y‖ := by
  let e := SPPort.SpherePacking.CohnElkies.centersInterProdEquiv P hD
  have he : ∀ p, ((e p : P.centers) : EuclideanSpace ℝ (Fin d)) =
      (p.2 : EuclideanSpace ℝ (Fin d)) + p.1 := fun p => rfl
  unfold pairSum
  rw [← e.tsum_eq, ENNReal.tsum_prod', tsum_fintype]
  simp only [he]

/-- Two centers of a fundamental domain differ by a lattice vector only when they are equal. -/
theorem sub_add_eq_zero_iff (P : PeriodicSpherePacking d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) (x y : ↑(P.centers ∩ D)) (ℓ : P.lattice) :
    (x : EuclideanSpace ℝ (Fin d)) - y + ℓ = 0 ↔ x = y ∧ ℓ = 0 := by
  constructor
  · intro h
    have hxy : (x : EuclideanSpace ℝ (Fin d)) = y - ℓ := by
      rw [← sub_eq_zero, ← h]; abel
    obtain ⟨g0, -, hg0⟩ := hD (y : EuclideanSpace ℝ (Fin d))
    have hy0 : (0 : P.lattice) +ᵥ (y : EuclideanSpace ℝ (Fin d)) ∈ D := by
      simpa [Submodule.vadd_def] using y.property.2
    have hyℓ : (-ℓ : P.lattice) +ᵥ (y : EuclideanSpace ℝ (Fin d)) ∈ D := by
      have hEq : (-ℓ : P.lattice) +ᵥ (y : EuclideanSpace ℝ (Fin d)) = x := by
        rw [Submodule.vadd_def, vadd_eq_add, hxy]; push_cast; abel
      rw [hEq]; exact x.property.2
    have hℓ : ℓ = 0 := by
      have := (hg0 (-ℓ) hyℓ).trans (hg0 0 hy0).symm
      simpa using this
    subst hℓ
    exact ⟨Subtype.ext (by simpa using hxy), rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- `ofReal` of a convergent real series is at most the series of `ofReal`s (negative terms only lower the left
side). -/
theorem ofReal_tsum_le {ι : Type*} {g : ι → ℝ} (hg : Summable g) :
    ENNReal.ofReal (∑' i, g i) ≤ ∑' i, ENNReal.ofReal (g i) := by
  have hg' : Summable fun i => max (g i) 0 :=
    hg.abs.of_nonneg_of_le (fun _ => le_max_right _ _) (fun i => max_le (le_abs_self _) (abs_nonneg _))
  calc ENNReal.ofReal (∑' i, g i) ≤ ENNReal.ofReal (∑' i, max (g i) 0) :=
        ENNReal.ofReal_le_ofReal (hg.tsum_le_tsum (fun _ => le_max_left _ _) hg')
    _ = ∑' i, ENNReal.ofReal (max (g i) 0) := ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) hg'
    _ = ∑' i, ENNReal.ofReal (g i) := by
        refine tsum_congr fun i => ?_
        rcases le_total 0 (g i) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- `ofReal` of a finite sum is at most the sum of `ofReal`s. -/
theorem ofReal_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, g i) ≤ ∑ i ∈ s, ENNReal.ofReal (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.ofReal_add_le).trans (add_le_add le_rfl ih)

variable (P : PeriodicSpherePacking d) {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The lattice sum of `Re f` over `x − y + Λ` with the diagonal term removed. -/
theorem tsum_ite_re (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (x y : ↑(P.centers ∩ D)) :
    ∑' ℓ : P.lattice, (if (x : EuclideanSpace ℝ (Fin d)) - y + ℓ = 0 then 0
        else (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re) =
      (∑' ℓ : P.lattice, (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re) - if x = y then (f 0).re else 0 := by
  classical
  have hs : Summable fun ℓ : P.lattice => (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re :=
    SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate_re P.lattice f _
  by_cases hxy : x = y
  · subst hxy
    have hsplit := hs.tsum_eq_add_tsum_ite (0 : P.lattice)
    rw [if_pos rfl, hsplit]
    simp only [sub_self, zero_add, Submodule.coe_zero, Submodule.coe_eq_zero]
    ring
  · rw [if_neg hxy, sub_zero]
    refine tsum_congr fun ℓ => ?_
    rw [if_neg]
    intro h
    exact hxy ((sub_add_eq_zero_iff P hD x y ℓ).1 h).1

variable {P}

/-- **The real lower bound.** The real double sum over a fundamental domain of the off-diagonal lattice sums of `Re f`
is at least `N (N/covol · Re 𝓕f(0) − Re f(0))`. -/
theorem sum_inter_re_ge [Nonempty P.centers] (hd : 0 < d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hRF : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x) (hF : ∀ x, 0 ≤ (𝓕 f x).re)
    (hDb : IsBounded D) (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) [Fintype ↑(P.centers ∩ D)] :
    (P.numReps : ℝ) * ((P.numReps : ℝ) / ZLattice.covolume P.lattice volume * (𝓕 f 0).re - (f 0).re) ≤
      ∑ y : ↑(P.centers ∩ D), ∑ x : ↑(P.centers ∩ D), ∑' ℓ : P.lattice,
        (if (x : EuclideanSpace ℝ (Fin d)) - y + ℓ = 0 then 0
          else (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re) := by
  classical
  have hN : (P.numReps : ℝ) = (P.numReps' hd hDb : ℝ) := by
    rw [PeriodicSpherePacking.numReps_eq_numReps' P hd hDb hD]
  have hcard : (Fintype.card ↑(P.centers ∩ D) : ℝ) = (P.numReps' hd hDb : ℝ) := by
    simp only [PeriodicSpherePacking.numReps', Fintype.card_eq_nat_card]
  have hcov : 0 < ZLattice.covolume P.lattice volume := ZLattice.covolume_pos P.lattice volume
  -- the triple sum, by Poisson summation, is at least its zero-frequency term
  have hid := SPPort.SpherePacking.CohnElkies.tripleSum_re_eq_one_div_covol_mul_tsum_fourier_re_mul_norm_expSum_sq
    (f := f) (P := P) (D := D) hRF hDb hd
  have h0 := SPPort.SpherePacking.CohnElkies.term0_le_tsum_fourier_re_mul_norm_expSum_sq
    (f := f) (P := P) (D := D) hDb hF hd
  have htriple : (P.numReps' hd hDb : ℝ) ^ 2 * (𝓕 f 0).re / ZLattice.covolume P.lattice volume ≤
      ∑ y : ↑(P.centers ∩ D), ∑ x : ↑(P.centers ∩ D), ∑' ℓ : P.lattice,
        (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re := by
    rw [Finset.sum_comm]
    simp only [tsum_fintype] at hid
    rw [hid]
    have hre : (P.numReps' hd hDb : ℝ) ^ 2 * (𝓕 f 0).re / ZLattice.covolume P.lattice volume =
        (1 / ZLattice.covolume P.lattice volume) * ((𝓕 f 0).re * (P.numReps' hd hDb : ℝ) ^ 2) := by
      ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left h0 (one_div_pos.2 hcov).le
  have hsplit : ∀ y : ↑(P.centers ∩ D), ∑ x : ↑(P.centers ∩ D), ∑' ℓ : P.lattice,
      (if (x : EuclideanSpace ℝ (Fin d)) - y + ℓ = 0 then 0
        else (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re) =
      (∑ x : ↑(P.centers ∩ D), ∑' ℓ : P.lattice, (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re) - (f 0).re := by
    intro y
    rw [Finset.sum_congr rfl fun x _ => tsum_ite_re P f hD x y, Finset.sum_sub_distrib]
    congr 1
    simp
  rw [Finset.sum_congr rfl fun y _ => hsplit y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, hN]
  have hkey : (P.numReps' hd hDb : ℝ) * ((P.numReps' hd hDb : ℝ) / ZLattice.covolume P.lattice volume *
      (𝓕 f 0).re - (f 0).re) = (P.numReps' hd hDb : ℝ) ^ 2 * (𝓕 f 0).re / ZLattice.covolume P.lattice volume -
      (P.numReps' hd hDb : ℝ) * (f 0).re := by
    ring
  rw [hkey]
  linarith

/-- The potential dominates `f` term by term. -/
theorem term_le (p : ℝ → ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hfp : ∀ x, x ≠ 0 → (f x).re ≤ p ‖x‖)
    (x y ℓ : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (if x - y + ℓ = 0 then 0 else (f (x - y + ℓ)).re) ≤
      if ℓ + x = y then 0 else ENNReal.ofReal (p ‖ℓ + x - y‖) := by
  have hiff : (ℓ + x = y) ↔ (x - y + ℓ = 0) := by
    constructor <;> intro h
    · rw [← h]; abel
    · rw [← sub_eq_zero, ← h]; abel
  have hnorm : ℓ + x - y = x - y + ℓ := by abel
  by_cases h : x - y + ℓ = 0
  · rw [if_pos h, if_pos (hiff.2 h), ENNReal.ofReal_zero]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), hnorm]
    exact ENNReal.ofReal_le_ofReal (hfp _ h)

/-- `N⁻¹ · ofReal (N · B) = ofReal B`. -/
theorem inv_mul_ofReal_mul {N : ℕ} (hN : N ≠ 0) (B : ℝ) :
    (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((N : ℝ) * B) = ENNReal.ofReal B := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N), one_mul]

theorem numReps_ne_zero (P : PeriodicSpherePacking d) [Nonempty P.centers] : P.numReps ≠ 0 := by
  unfold PeriodicSpherePacking.numReps
  have : Nonempty (Quotient P.addAction.orbitRel) := by
    rw [nonempty_quotient_iff]; assumption
  exact Fintype.card_ne_zero

/-- The chain shared by the bound and by its equality case: `ofReal (N · B)` sits below the double sum of the lattice
sums of `ofReal (Re f)` over a fundamental domain. -/
theorem ofReal_le_sum_inter [Nonempty P.centers] (hd : 0 < d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hRF : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x) (hF : ∀ x, 0 ≤ (𝓕 f x).re)
    (hDb : IsBounded D) (hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) [Fintype ↑(P.centers ∩ D)] :
    ENNReal.ofReal ((P.numReps : ℝ) *
        ((P.numReps : ℝ) / ZLattice.covolume P.lattice volume * (𝓕 f 0).re - (f 0).re)) ≤
      ∑ y : ↑(P.centers ∩ D), ∑ x : ↑(P.centers ∩ D), ∑' ℓ : P.lattice,
        ENNReal.ofReal (if (x : EuclideanSpace ℝ (Fin d)) - y + ℓ = 0 then 0
          else (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re) := by
  refine (ENNReal.ofReal_le_ofReal (sum_inter_re_ge hd f hRF hF hDb hD)).trans ?_
  refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine ofReal_tsum_le ?_
  have hs := SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate_re
    P.lattice f ((x : EuclideanSpace ℝ (Fin d)) - y)
  refine Summable.of_norm_bounded (g := fun ℓ : P.lattice =>
    ‖(f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re‖) hs.norm fun ℓ => ?_
  split_ifs <;> simp

/-- **The linear-programming bound for energy** (Cohn–Kumar Prop. 9.3; CKMRV Prop. 1.6, periodic case). If `f` is a
Schwartz function with `Re f(x) ≤ p(‖x‖)` for `x ≠ 0`, `𝓕f` real and `Re 𝓕f ≥ 0`, then every periodic configuration
has energy per point at least `ρ · Re 𝓕f(0) − Re f(0)`, where `ρ = N / covol Λ` is its density of points. (The energy
is that of `ofReal ∘ p`: exactly `E_p` when `p ≥ 0`, the case of the paper.) -/
theorem energy_ge (P : PeriodicSpherePacking d) [Nonempty P.centers] (hd : 0 < d) (p : ℝ → ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hRF : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x)
    (hfp : ∀ x, x ≠ 0 → (f x).re ≤ p ‖x‖) (hF : ∀ x, 0 ≤ (𝓕 f x).re) :
    ENNReal.ofReal ((P.numReps : ℝ) / ZLattice.covolume P.lattice volume * (𝓕 f 0).re - (f 0).re) ≤
      energy P (fun r => ENNReal.ofReal (p r)) := by
  classical
  let b := P.defaultBasis
  set D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ P.lattice) with hDdef
  have hDb : IsBounded D := ZSpan.fundamentalDomain_isBounded _
  have hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D := PeriodicSpherePacking.fundamental_domain_unique_covers (S := P) b
  let _ := P.instFintypeNumReps' hd hDb
  rw [energy_eq_sum_inter P _ hD]
  simp_rw [pairSum_eq_sum_inter P _ hD]
  rw [← inv_mul_ofReal_mul (numReps_ne_zero P)]
  refine mul_le_mul_of_nonneg_left ((ofReal_le_sum_inter hd f hRF hF hDb hD).trans ?_) zero_le
  exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ =>
    ENNReal.tsum_le_tsum fun ℓ => term_le p f hfp _ _ _

/-- Finite sums in `[0, ∞]`: termwise `≤` and equal finite totals force termwise equality. -/
theorem eq_of_sum_eq {ι : Type*} [Fintype ι] {u v : ι → ℝ≥0∞} (hle : ∀ i, u i ≤ v i)
    (hfin : ∑ i, v i ≠ ∞) (heq : ∑ i, u i = ∑ i, v i) (i : ι) : u i = v i := by
  classical
  by_contra hne
  have hlt : u i < v i := lt_of_le_of_ne (hle i) hne
  have hsplit : ∀ w : ι → ℝ≥0∞, ∑ j, w j = w i + ∑ j ∈ Finset.univ.erase i, w j := fun w =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hrest : ∑ j ∈ Finset.univ.erase i, u j ≤ ∑ j ∈ Finset.univ.erase i, v j :=
    Finset.sum_le_sum fun j _ => hle j
  have hrest_fin : ∑ j ∈ Finset.univ.erase i, u j ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin (hrest.trans ?_)
    rw [hsplit v]
    exact le_add_self
  have hlt' : ∑ j, u j < ∑ j, v j := by
    rw [hsplit u, hsplit v]
    exact ENNReal.add_lt_add_of_lt_of_le hrest_fin hlt hrest
  exact hlt'.ne heq

/-- Series in `[0, ∞]`: termwise `≤` and equal finite totals force termwise equality. -/
theorem eq_of_tsum_eq {ι : Type*} {u v : ι → ℝ≥0∞} (hle : ∀ i, u i ≤ v i)
    (hfin : ∑' i, v i ≠ ∞) (heq : ∑' i, u i = ∑' i, v i) (i : ι) : u i = v i := by
  by_contra hne
  have hlt : u i < v i := lt_of_le_of_ne (hle i) hne
  have hufin : ∑' i, u i ≠ ∞ := heq ▸ hfin
  exact (ENNReal.tsum_lt_tsum hufin hle hlt).ne heq

/-- **The equality case.** If the bound of `energy_ge` is attained for a potential `p > 0`, then `Re f = p` at the
difference of every two distinct centers. -/
theorem pair_eq_of_energy_eq (P : PeriodicSpherePacking d) [Nonempty P.centers] (hd : 0 < d) (p : ℝ → ℝ)
    (hp : ∀ r, 0 < r → 0 < p r) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hRF : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x)
    (hfp : ∀ x, x ≠ 0 → (f x).re ≤ p ‖x‖) (hF : ∀ x, 0 ≤ (𝓕 f x).re)
    (heq : energy P (fun r => ENNReal.ofReal (p r)) =
      ENNReal.ofReal ((P.numReps : ℝ) / ZLattice.covolume P.lattice volume * (𝓕 f 0).re - (f 0).re))
    {u w : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.centers) (hw : w ∈ P.centers) (huw : u ≠ w) :
    (f (u - w)).re = p ‖u - w‖ := by
  classical
  let b := P.defaultBasis
  set D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ P.lattice) with hDdef
  have hDb : IsBounded D := ZSpan.fundamentalDomain_isBounded _
  have hD : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D := PeriodicSpherePacking.fundamental_domain_unique_covers (S := P) b
  let _ := P.instFintypeNumReps' hd hDb
  set B := (P.numReps : ℝ) / ZLattice.covolume P.lattice volume * (𝓕 f 0).re - (f 0).re with hB
  let A : ↑(P.centers ∩ D) → ↑(P.centers ∩ D) → P.lattice → ℝ≥0∞ := fun y x ℓ =>
    if (ℓ : EuclideanSpace ℝ (Fin d)) + x = y then 0
    else ENNReal.ofReal (p ‖(ℓ : EuclideanSpace ℝ (Fin d)) + x - y‖)
  let F : ↑(P.centers ∩ D) → ↑(P.centers ∩ D) → P.lattice → ℝ≥0∞ := fun y x ℓ =>
    ENNReal.ofReal (if (x : EuclideanSpace ℝ (Fin d)) - y + ℓ = 0 then 0
      else (f ((x : EuclideanSpace ℝ (Fin d)) - y + ℓ)).re)
  have hle : ∀ y x ℓ, F y x ℓ ≤ A y x ℓ := fun y x ℓ => term_le p f hfp _ _ _
  have hE : energy P (fun r => ENNReal.ofReal (p r)) =
      (P.numReps : ℝ≥0∞)⁻¹ * ∑ y, ∑ x, ∑' ℓ, A y x ℓ := by
    rw [energy_eq_sum_inter P _ hD]
    simp_rw [pairSum_eq_sum_inter P _ hD]
    rfl
  have hlow : ENNReal.ofReal ((P.numReps : ℝ) * B) ≤ ∑ y, ∑ x, ∑' ℓ, F y x ℓ :=
    ofReal_le_sum_inter hd f hRF hF hDb hD
  have hN0 := numReps_ne_zero P
  have hS1 : ∑ y, ∑ x, ∑' ℓ, A y x ℓ = ENNReal.ofReal ((P.numReps : ℝ) * B) := by
    have h := heq
    rw [hE, ← inv_mul_ofReal_mul hN0 B] at h
    exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.2 (by exact_mod_cast hN0))).1 h
  have hS2le : ∑ y, ∑ x, ∑' ℓ, F y x ℓ ≤ ∑ y, ∑ x, ∑' ℓ, A y x ℓ :=
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ENNReal.tsum_le_tsum fun ℓ => hle y x ℓ
  have hS : ∑ y, ∑ x, ∑' ℓ, F y x ℓ = ∑ y, ∑ x, ∑' ℓ, A y x ℓ := le_antisymm hS2le (hS1 ▸ hlow)
  have hfin : ∑ y, ∑ x, ∑' ℓ, A y x ℓ ≠ ∞ := by
    rw [hS1]; exact ENNReal.ofReal_ne_top
  have h1 : ∀ y, ∑ x, ∑' ℓ, F y x ℓ = ∑ x, ∑' ℓ, A y x ℓ :=
    eq_of_sum_eq (fun y => Finset.sum_le_sum fun x _ => ENNReal.tsum_le_tsum fun ℓ => hle y x ℓ) hfin hS
  have hfin1 : ∀ y, ∑ x, ∑' ℓ, A y x ℓ ≠ ∞ := fun y =>
    ne_top_of_le_ne_top hfin
      (Finset.single_le_sum (f := fun y => ∑ x, ∑' ℓ, A y x ℓ) (fun _ _ => zero_le) (Finset.mem_univ y))
  have h2 : ∀ y x, ∑' ℓ, F y x ℓ = ∑' ℓ, A y x ℓ := fun y =>
    eq_of_sum_eq (fun x => ENNReal.tsum_le_tsum fun ℓ => hle y x ℓ) (hfin1 y) (h1 y)
  have hfin2 : ∀ y x, ∑' ℓ, A y x ℓ ≠ ∞ := fun y x =>
    ne_top_of_le_ne_top (hfin1 y)
      (Finset.single_le_sum (f := fun x => ∑' ℓ, A y x ℓ) (fun _ _ => zero_le) (Finset.mem_univ x))
  have h3 : ∀ y x ℓ, F y x ℓ = A y x ℓ := fun y x => eq_of_tsum_eq (hle y x) (hfin2 y x) (h2 y x)
  -- put `u` and `w` into the fundamental domain
  obtain ⟨gu, hgu, -⟩ := hD u
  obtain ⟨gw, hgw, -⟩ := hD w
  have hxu : (gu : EuclideanSpace ℝ (Fin d)) + u ∈ P.centers ∩ D :=
    ⟨P.lattice_action gu.2 hu, by simpa [Submodule.vadd_def] using hgu⟩
  have hyw : (gw : EuclideanSpace ℝ (Fin d)) + w ∈ P.centers ∩ D :=
    ⟨P.lattice_action gw.2 hw, by simpa [Submodule.vadd_def] using hgw⟩
  have key := h3 ⟨_, hyw⟩ ⟨_, hxu⟩ (gw - gu)
  have hz : (gu : EuclideanSpace ℝ (Fin d)) + u - (gw + w) + ((gw - gu : P.lattice) : EuclideanSpace ℝ (Fin d)) =
      u - w := by
    push_cast; abel
  have hz0 : u - w ≠ 0 := sub_ne_zero.2 huw
  have hcond : ¬ (((gw - gu : P.lattice) : EuclideanSpace ℝ (Fin d)) + ((gu : EuclideanSpace ℝ (Fin d)) + u) =
      (gw : EuclideanSpace ℝ (Fin d)) + w) := by
    intro h
    apply hz0
    rw [← hz, ← h]
    abel
  have hnorm : ((gw - gu : P.lattice) : EuclideanSpace ℝ (Fin d)) + ((gu : EuclideanSpace ℝ (Fin d)) + u) -
      ((gw : EuclideanSpace ℝ (Fin d)) + w) = u - w := by
    push_cast; abel
  simp only [F, A] at key
  rw [hz, if_neg hz0, if_neg hcond, hnorm] at key
  have hpu : 0 < p ‖u - w‖ := hp _ (norm_pos_iff.2 hz0)
  have hpos : 0 < (f (u - w)).re := by
    have h' : 0 < ENNReal.ofReal (f (u - w)).re := by
      rw [key]; exact ENNReal.ofReal_pos.2 hpu
    exact ENNReal.ofReal_pos.1 h'
  exact (ENNReal.ofReal_eq_ofReal_iff hpos.le hpu.le).1 key

/-- **Lattice configurations.** When the centers are the lattice itself, the energy per point is the lattice sum
`Σ_{v ∈ Λ, v ≠ 0} q(‖v‖)`. -/
theorem energy_lattice (P : PeriodicSpherePacking d) (hP : P.centers = (P.lattice : Set (EuclideanSpace ℝ (Fin d))))
    (q : ℝ → ℝ≥0∞) :
    energy P q = ∑' v : P.lattice, if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else q ‖(v : EuclideanSpace ℝ (Fin d))‖ := by
  have h1 := PeriodicSpherePacking.numReps_eq_one P hP
  unfold energy
  rw [h1, Nat.cast_one, inv_one, one_mul]
  have : Subsingleton (Quotient P.addAction.orbitRel) := by
    rw [← Fintype.card_le_one_iff_subsingleton]
    exact (show P.numReps = 1 from h1).le
  have hc : ∀ c : Quotient P.addAction.orbitRel, pairSum P q ((c.out : P.centers) : EuclideanSpace ℝ (Fin d)) =
      pairSum P q 0 := by
    intro c
    have hmem : ((c.out : P.centers) : EuclideanSpace ℝ (Fin d)) ∈ P.lattice := by
      exact (Set.ext_iff.1 hP ((c.out : P.centers) : EuclideanSpace ℝ (Fin d))).1 (c.out : P.centers).2
    simpa using pairSum_lattice_add P q hmem 0
  obtain ⟨c0⟩ : Nonempty (Quotient P.addAction.orbitRel) := by
    rw [nonempty_quotient_iff]
    exact ⟨⟨0, by rw [hP]; exact P.lattice.zero_mem⟩⟩
  rw [Fintype.sum_subsingleton _ c0, hc c0]
  unfold pairSum
  let e : P.lattice ≃ P.centers := Equiv.subtypeEquivRight (fun x => by rw [hP]; rfl)
  rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  simp [e]

end RH.EnergyLP
