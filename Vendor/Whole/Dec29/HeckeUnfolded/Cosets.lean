import Vendor.Whole.Dec21.BilliardBound.HeckeSymm
import Vendor.Whole.Dec24.GravityLaw.UnfoldedLattice

/-!
# The cosets of `T_p` on configurations of points: one integral identity

A configuration is `z : Fin M → ℍ`, a relabelling `g ∈ W` acts on all its points at once, and `gset j` (the point `j` in the open table) is a
fundamental domain (`RH.GravityLaw.UnfoldedLattice.isFundamentalDomain_gset`). `mapN p k` applies the `k`-th map of `T_p` to every point.

* `reidx_bijective`: `(k, g) ↦ (k', h)` with `α_k⁻¹ g = h α_{k'}` is a bijection of `{0, …, p} × W`, and `χ(h) = χ(g)` (`chi_reidx`). It is the
  reindexing inside `RH.BilliardBound.coset_sum`, stated with no point of the table in it, from the same normal form (`hnf_exists`, `hnf_unique`).
* **`coset_lintegral`**: for `Θ ≥ 0` on pairs of configurations with `Θ(g w, h z) = Θ(w, z)` whenever `χ(g) = χ(h)`,
  `∑_k ∫ Θ(α_k z, z) dz = ∑_k ∫ Θ(z, α_k z) dz` over the gauge.
* `lintegral_mapN`: so `∑_k ∫ f(α_k z) dz = (p + 1) ∫ f` for an invariant `f ≥ 0`.

Used by name: `RH.BilliardBound.{hnf_exists, hnf_unique, cmat, cidx, cB, cmat_eq, cmat_act, cB_det, adj_cmat, rho_eq_rho, eq_of_rep}`,
`RH.GravityLaw.UnfoldedLattice.{gset, volN, isFundamentalDomain_gset, ae_exists_unique}`.

On the proof path: the boundedness and the symmetry of the Hecke operators on the states of the unfolded lattice (`Operator.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `UnfoldedLattice.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.HeckeUnfolded

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.UnfoldedLattice

open scoped Topology ENNReal MatrixGroups

variable (p : ℕ) [hp : Fact p.Prime] {M : ℕ}

/-! ## 1. The reindexing -/

theorem fin_mem (k : Fin (p + 1)) : (k : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.2 k.2

/-- `(k, g) ↦ (k', h)` with `α_k⁻¹ g = h α_{k'}`. -/
def reidx (x : Fin (p + 1) × W) : Fin (p + 1) × W :=
  (⟨cidx p x.1 x.2, Finset.mem_range.1 (cidx_mem p x.1 x.2)⟩, wel (cB p x.1 x.2))

theorem chi_reidx (x : Fin (p + 1) × W) : chi (reidx p x).2 = chi x.2 := by
  rw [reidx, chi_wel, chi_eq (rho_rep x.2), cB_det p x.1 x.2]

theorem reidx_injective : Function.Injective (reidx p) := by
  rintro ⟨k1, g1⟩ ⟨k2, g2⟩ h
  have hxy : cidx p k1 g1 = cidx p k2 g2 := congrArg (fun x : Fin (p + 1) × W => (x.1 : ℕ)) h
  have hw : wel (cB p k1 g1) = wel (cB p k2 g2) := congrArg Prod.snd h
  have hB := rho_eq_rho (congrArg Subtype.val hw)
  have hc : cmat p k2 g2 = cmat p k1 g1 ∨ cmat p k2 g2 = -cmat p k1 g1 := by
    rw [cmat_eq p k2 g2, cmat_eq p k1 g1, ← hxy]
    rcases hB with h | h <;> rw [h] <;> simp
  have hadj : (adjU (rep g2)).val * rmat p k2 = (adjU (rep g1)).val * rmat p k1 ∨
      (adjU (rep g2)).val * rmat p k2 = (-adjU (rep g1)).val * rmat p k1 := by
    rw [← adj_cmat, ← adj_cmat]
    rcases hc with h | h
    · left; rw [h]
    · right; rw [h, adj_neg, adj_cmat, Units.val_neg, neg_mul]
  have hk : (k2 : ℕ) = k1 ∧ (adjU (rep g2) = adjU (rep g1) ∨ adjU (rep g2) = -adjU (rep g1)) := by
    rcases hadj with h | h
    · obtain ⟨a, b⟩ := hnf_unique p (fin_mem p k2) (fin_mem p k1) h; exact ⟨a, Or.inl b⟩
    · obtain ⟨a, b⟩ := hnf_unique p (fin_mem p k2) (fin_mem p k1) h; exact ⟨a, Or.inr b⟩
  have hrep : rep g2 = rep g1 ∨ rep g2 = -rep g1 := by
    rcases hk.2 with h | h
    · left
      apply Units.ext
      have := congrArg (fun A : GL (Fin 2) ℤ => A.val.adjugate) h
      simpa only [adjU_val, adj_adj] using this
    · right
      apply Units.ext
      have := congrArg (fun A : GL (Fin 2) ℤ => A.val.adjugate) h
      simpa only [adjU_val, adj_adj, Units.val_neg, adj_neg] using this
  exact Prod.ext (Fin.ext hk.1.symm) (eq_of_rep hrep).symm

theorem reidx_surjective : Function.Surjective (reidx p) := by
  rintro ⟨k', h⟩
  set N : Matrix (Fin 2) (Fin 2) ℤ := (rep h).val * rmat p k' with hN
  have hdet : N.adjugate.det = p ∨ N.adjugate.det = -p := by
    rw [det_adj, hN, Matrix.det_mul, rmat_det]
    rcases det_cases (rep h) with e | e <;> rw [e] <;> simp
  obtain ⟨C, k, hk, hC⟩ := hnf_exists p _ hdet
  have hN2 : N = (rmat p k).adjugate * (adjU C).val := by
    rw [← adj_adj N, hC, Matrix.adjugate_mul_distrib, adjU_val]
  set g : W := wel (adjU C) with hg
  have hrg : rep g = adjU C ∨ rep g = -adjU C := rho_eq_rho (by rw [rho_rep]; rfl)
  have hcm : cmat p k g = (rep h).val * rmat p k' ∨ cmat p k g = (-rep h).val * rmat p k' := by
    rw [cmat]
    rcases hrg with e | e
    · left; rw [e, ← hN2]
    · right; rw [e, Units.val_neg, Matrix.mul_neg, ← hN2, hN, Units.val_neg, neg_mul]
  have key : cidx p k g = k' ∧ wel (cB p k g) = h := by
    rcases hcm with e | e
    · rw [cmat_eq] at e
      obtain ⟨a, b⟩ := hnf_unique p (cidx_mem p k g) (fin_mem p k') e
      refine ⟨a, Subtype.ext ?_⟩
      rw [b]; exact rho_rep h
    · rw [cmat_eq] at e
      obtain ⟨a, b⟩ := hnf_unique p (cidx_mem p k g) (fin_mem p k') e
      refine ⟨a, Subtype.ext ?_⟩
      rw [b]; show rho (-rep h) = _
      rw [rho_neg]; exact rho_rep h
  exact ⟨(⟨k, Finset.mem_range.1 hk⟩, g), Prod.ext (Fin.ext key.1) key.2⟩

/-- **The reindexing of the cosets is a bijection.** -/
theorem reidx_bijective : Function.Bijective (reidx p) := ⟨reidx_injective p, reidx_surjective p⟩

/-! ## 2. The maps on configurations -/

/-- The `k`-th map of `T_p` applied to every point. -/
def mapN (k : ℕ) (z : Fin M → ℍ) : Fin M → ℍ := fun i => rgen p k (z i)

/-- Its inverse. -/
def invN (k : ℕ) (z : Fin M → ℍ) : Fin M → ℍ := fun i => nact (rmat p k).adjugate (z i)

variable {p}

theorem mapN_invN {k : ℕ} (hk : k ∈ Finset.range (p + 1)) (z : Fin M → ℍ) : mapN p k (invN p k z) = z :=
  funext fun i => by
    show rgen p k (nact (rmat p k).adjugate (z i)) = z i
    rw [← nact_rmat p hk, nact_adj (rmat_det_ne p k)]

theorem invN_mapN {k : ℕ} (hk : k ∈ Finset.range (p + 1)) (z : Fin M → ℍ) : invN p k (mapN p k z) = z :=
  funext fun i => by
    show nact (rmat p k).adjugate (rgen p k (z i)) = z i
    rw [← nact_rmat p hk, nact_adj' (rmat_det_ne p k)]

theorem continuous_mapN {k : ℕ} (hk : k ∈ Finset.range (p + 1)) : Continuous (mapN p k : (Fin M → ℍ) → Fin M → ℍ) :=
  continuous_pi fun i => (continuous_rgen p hk).comp (continuous_apply i)

theorem continuous_invN (k : ℕ) : Continuous (invN p k : (Fin M → ℍ) → Fin M → ℍ) :=
  continuous_pi fun i => (continuous_nact _).comp (continuous_apply i)

theorem mp_mapN {k : ℕ} (hk : k ∈ Finset.range (p + 1)) : MeasurePreserving (mapN p k) (volN M) (volN M) := by
  have h1 : MeasurePreserving (rgen p k) (volume : Measure ℍ) volume := by
    have e : rgen p k = fun z => agk p k • z := funext fun z => (agk_smul p hk z).symm
    rw [e]; exact measurePreserving_smul (agk p k) (volume : Measure ℍ)
  exact measurePreserving_pi _ _ fun _ => h1

/-- **`α_k⁻¹ g = h α_{k'}` on configurations.** -/
theorem invN_smul (k : Fin (p + 1)) (g : W) (u : Fin M → ℍ) :
    invN p k (g • u) = (reidx p (k, g)).2 • mapN p (reidx p (k, g)).1 u := funext fun i => cmat_act p k g (u i)

/-! ## 3. The identity -/

/-- **The cosets on pairs of configurations.** For `Θ ≥ 0` with `Θ(g w, h z) = Θ(w, z)` whenever `χ(g) = χ(h)`, the sum over the maps of `T_p` applied to
the first configuration is the sum over the maps applied to the second, integrated over the gauge. -/
theorem coset_lintegral (j : Fin M) {Θ : (Fin M → ℍ) → (Fin M → ℍ) → ℝ≥0∞} (hm : Measurable (Function.uncurry Θ))
    (hΘ : ∀ (g h : W) (w z : Fin M → ℍ), chi g = chi h → Θ (g • w) (h • z) = Θ w z) :
    ∑ k ∈ Finset.range (p + 1), ∫⁻ z, Θ (mapN p k z) z ∂muG j = ∑ k ∈ Finset.range (p + 1), ∫⁻ z, Θ z (mapN p k z) ∂muG j := by
  classical
  have hD : MeasurableSet (gset j) := (isOpen_gset j).measurableSet
  have hfd := isFundamentalDomain_gset j
  -- the integrand after `w = α_k z`
  let Φ : Fin (p + 1) → (Fin M → ℍ) → ℝ≥0∞ := fun k w => (gset j).indicator (fun z => Θ (mapN p k z) z) (invN p k w)
  have hin : ∀ k : Fin (p + 1), Measurable ((gset j).indicator fun z => Θ (mapN p k z) z) := fun k =>
    (hm.comp ((continuous_mapN (fin_mem p k)).measurable.prodMk measurable_id)).indicator hD
  have hΦ : ∀ k, Measurable (Φ k) := fun k => (hin k).comp (continuous_invN (k : ℕ)).measurable
  have hΦg : ∀ (k : Fin (p + 1)) (g : W), Measurable fun u : Fin M → ℍ => Φ k (g • u) := fun k g => (hΦ k).comp (measurable_const_smul g)
  have e1 : ∀ k : Fin (p + 1), ∫⁻ z, Θ (mapN p k z) z ∂muG j = ∫⁻ u, ∑' g : W, Φ k (g • u) ∂muG j := fun k => by
    have h1 := (mp_mapN (M := M) (fin_mem p k)).lintegral_comp (hΦ k)
    simp only [Φ, invN_mapN (fin_mem p k)] at h1
    rw [lintegral_indicator hD] at h1
    rw [h1, hfd.lintegral_eq_tsum'']
    exact (lintegral_tsum fun g => (hΦg k g).aemeasurable).symm
  -- almost every configuration sees every coset exactly once
  have hcov : ∀ᵐ u ∂muG j, ∀ k : Fin (p + 1), ∃! h : W, h • mapN p k u ∈ gset j :=
    ae_restrict_of_ae (ae_all_iff.2 fun k => (mp_mapN (M := M) (fin_mem p k)).quasiMeasurePreserving.ae (ae_exists_unique j))
  have e2 : ∀ᵐ u ∂muG j, ∑ k : Fin (p + 1), ∑' g : W, Φ k (g • u) = ∑ k : Fin (p + 1), Θ u (mapN p k u) := by
    filter_upwards [hcov] with u hu
    let Ψ : Fin (p + 1) × W → ℝ≥0∞ := fun x => if x.2 • mapN p x.1 u ∈ gset j then Θ u (mapN p x.1 u) else 0
    have h1 : ∀ x : Fin (p + 1) × W, Φ x.1 (x.2 • u) = Ψ (reidx p x) := fun x => by
      have h2 := invN_smul x.1 x.2 u
      have h3 := mapN_invN (fin_mem p x.1) (x.2 • u)
      show (gset j).indicator _ (invN p x.1 (x.2 • u)) = _
      by_cases h : invN p x.1 (x.2 • u) ∈ gset j
      · rw [indicator_of_mem h, h3, h2, hΘ _ _ _ _ (chi_reidx p x).symm]
        rw [h2] at h
        exact (if_pos h).symm
      · rw [indicator_of_notMem h]
        rw [h2] at h
        exact (if_neg h).symm
    have h4 : ∑' x : Fin (p + 1) × W, Φ x.1 (x.2 • u) = ∑' x, Ψ x := by
      rw [← (Equiv.ofBijective _ (reidx_bijective p)).tsum_eq Ψ]
      exact tsum_congr h1
    rw [ENNReal.tsum_prod (f := fun (k : Fin (p + 1)) (g : W) => Φ k (g • u)), tsum_fintype] at h4
    rw [h4, ENNReal.tsum_prod (f := fun (k : Fin (p + 1)) (g : W) => Ψ (k, g)), tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨h, hh, huq⟩ := hu k
    rw [tsum_eq_single h fun g hg => if_neg fun h' => hg (huq g h')]
    exact if_pos hh
  have hm2 : ∀ k : Fin (p + 1), Measurable fun u => Θ u (mapN p k u) := fun k =>
    hm.comp (measurable_id.prodMk (continuous_mapN (fin_mem p k)).measurable)
  rw [Finset.sum_range, Finset.sum_range, Finset.sum_congr rfl fun k _ => e1 k,
    ← lintegral_finsetSum _ fun k _ => Measurable.tsum fun g => hΦg k g,
    ← lintegral_finsetSum _ fun k _ => hm2 k]
  exact lintegral_congr_ae e2

/-- **An invariant function over the cosets**: `∑_k ∫ f(α_k z) dz = (p + 1) ∫ f`. -/
theorem lintegral_mapN (j : Fin M) {f : (Fin M → ℍ) → ℝ≥0∞} (hm : Measurable f) (hf : ∀ (g : W) (z : Fin M → ℍ), f (g • z) = f z) :
    ∑ k ∈ Finset.range (p + 1), ∫⁻ z, f (mapN p k z) ∂muG j = (p + 1) * ∫⁻ z, f z ∂muG j := by
  rw [coset_lintegral j (Θ := fun w _ => f w) (hm.comp measurable_fst) fun g h w z _ => hf g w, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  push_cast
  rfl

end RH.HeckeUnfolded
