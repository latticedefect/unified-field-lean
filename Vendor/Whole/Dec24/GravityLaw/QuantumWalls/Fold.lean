import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Potential
import Vendor.Whole.Dec21.BilliardBound.Fold

/-!
# The big table is six copies of the tile

The six relabellings of the axes carry the tile onto the six parts of the big table in which the exponents `βᵢ` have a given
order (`parts`). A function invariant under them has `∫_{bigTable} F = 6 ∫_{tile} F` (`fold`), and one that is odd under them
(`RelOdd`) and zero on the tile is zero on the big table (`zero_of_tile`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter Topology UpperHalfPlane
open RH.GravityLaw.BianchiNine RH.BilliardBound

/-- The tile is the part of the half-plane with `0 < β₁ < β₂ < β₃`. -/
theorem mem_tile_iff (z : ℍ) : z ∈ tile ↔ 0 < betaOf 1 z 0 ∧ betaOf 1 z 0 < betaOf 1 z 1 ∧ betaOf 1 z 1 < betaOf 1 z 2 := by
  have hy := z.im_pos
  rw [beta_zero, beta_one, beta_two, div_lt_div_iff_of_pos_right hy, div_lt_div_iff_of_pos_right hy, div_pos_iff_of_pos_right hy]
  show (0 < z.re ∧ z.re < 1 / 2 ∧ 1 < Complex.normSq z) ↔ _
  rw [Complex.normSq_apply]
  simp only [coe_re, coe_im]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by nlinarith⟩

/-- Odd under the relabellings of the axes, almost everywhere. -/
def RelOdd (u : ℍ → ℂ) : Prop :=
  ∀ g : W, (g : Equiv.Perm ℍ) ∈ relabelGroup → (fun z => u (g • z)) =ᵐ[volume] fun z => (chi g : ℂ) * u z

theorem relOdd_of_odd {F : ℍ → ℂ} (h : BilliardBound.Odd F) : RelOdd F := fun g _ => ae_of_all _ fun z => h g z

/-- The relabelling of the half-plane that permutes the exponents by `σ`. -/
theorem exists_relW (σ : Equiv.Perm (Fin 3)) :
    ∃ g : W, (g : Equiv.Perm ℍ) ∈ relabelGroup ∧ ∀ (z : ℍ) i, betaOf 1 (g • z) i = betaOf 1 z (σ i) := by
  obtain ⟨g, hg, h⟩ := exists_relabel σ
  exact ⟨⟨g, relabelGroup_le hg⟩, hg, fun z i => congrFun (h 1 z) i⟩

def relW (σ : Equiv.Perm (Fin 3)) : W := (exists_relW σ).choose

theorem relW_mem (σ : Equiv.Perm (Fin 3)) : (relW σ : Equiv.Perm ℍ) ∈ relabelGroup := (exists_relW σ).choose_spec.1

theorem beta_relW (σ : Equiv.Perm (Fin 3)) (z : ℍ) (i : Fin 3) : betaOf 1 (relW σ • z) i = betaOf 1 z (σ i) :=
  (exists_relW σ).choose_spec.2 z i

/-- The part of the big table that `relW σ` carries into the tile. -/
def part (σ : Equiv.Perm (Fin 3)) : Set ℍ := (fun z => relW σ • z) ⁻¹' tile

theorem mem_part (σ : Equiv.Perm (Fin 3)) (z : ℍ) : z ∈ part σ ↔ 0 < betaOf 1 z (σ 0) ∧ betaOf 1 z (σ 0) < betaOf 1 z (σ 1) ∧
    betaOf 1 z (σ 1) < betaOf 1 z (σ 2) := by
  show relW σ • z ∈ tile ↔ _
  rw [mem_tile_iff, beta_relW, beta_relW, beta_relW]

theorem measurableSet_part (σ : Equiv.Perm (Fin 3)) : MeasurableSet (part σ) :=
  measurableSet_tile.preimage (measurable_const_smul (relW σ))

theorem strictMono_part {σ : Equiv.Perm (Fin 3)} {z : ℍ} (h : z ∈ part σ) : StrictMono fun i => betaOf 1 z (σ i) := by
  obtain ⟨-, h1, h2⟩ := (mem_part σ z).1 h
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  · exact h1
  · exact h2

theorem part_subset (σ : Equiv.Perm (Fin 3)) : part σ ⊆ bigTable := fun z h => by
  rw [mem_bigTable_iff one_pos]
  intro i
  have h1 := (strictMono_part h).monotone (Fin.zero_le (σ.symm i))
  simp only [Equiv.apply_symm_apply] at h1
  exact ((mem_part σ z).1 h).1.trans_le h1

theorem disjoint_part {σ τ : Equiv.Perm (Fin 3)} (h : σ ≠ τ) : Disjoint (part σ) (part τ) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  refine h (Equiv.ext fun i => ?_)
  have hinj : Function.Injective (betaOf 1 z) := fun a b hab => by
    have := (strictMono_part h1).injective (a₁ := σ.symm a) (a₂ := σ.symm b) (by simpa using hab)
    exact σ.symm.injective this
  have hr : range (fun i => betaOf 1 z (σ i)) = range fun i => betaOf 1 z (τ i) := by
    have e := fun ρ : Equiv.Perm (Fin 3) => ρ.surjective.range_comp (betaOf 1 z)
    exact (e σ).trans (e τ).symm
  exact hinj (congrFun ((strictMono_part h1).range_inj (strictMono_part h2) |>.1 hr) i)

theorem volume_eq_zero_of_relabel {t : Set ℍ} (g : W) (h : volume ((fun z : ℍ => g • z) ⁻¹' t) = 0) : volume t = 0 := by
  rwa [measure_preimage_smul] at h

/-- The points at which two exponents agree are a null set. -/
theorem volume_beta_eq {i j : Fin 3} (hij : i ≠ j) : volume {z : ℍ | betaOf 1 z i = betaOf 1 z j} = 0 := by
  have h01 : volume {z : ℍ | betaOf 1 z 0 = betaOf 1 z 1} = 0 := by
    refine measure_mono_null (fun z hz => ?_) volume_wallSet
    have hz : betaOf 1 z 0 = betaOf 1 z 1 := hz
    rw [beta_zero, beta_one, div_left_inj' z.im_pos.ne'] at hz
    exact Or.inr (Or.inl (by linarith))
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ i = 0 ∧ σ j = 1 := by
    revert i j; decide
  have e : (fun z : ℍ => relW σ⁻¹ • z) ⁻¹' {z : ℍ | betaOf 1 z 0 = betaOf 1 z 1} = {z : ℍ | betaOf 1 z i = betaOf 1 z j} := by
    ext z
    show betaOf 1 (relW σ⁻¹ • z) 0 = betaOf 1 (relW σ⁻¹ • z) 1 ↔ _
    have hi : σ⁻¹ 0 = i := by rw [← h0]; simp
    have hj : σ⁻¹ 1 = j := by rw [← h1]; simp
    rw [beta_relW, beta_relW, hi, hj]
    rfl
  rw [← e, measure_preimage_smul]
  exact h01

/-- The walls of the big table are a null set. -/
theorem volume_beta_zero (i : Fin 3) : volume {z : ℍ | betaOf 1 z i = 0} = 0 := by
  have h0 : volume {z : ℍ | betaOf 1 z 0 = 0} = 0 := by
    refine measure_mono_null (fun z hz => ?_) volume_wallSet
    have hz : betaOf 1 z 0 = 0 := hz
    rw [beta_zero, div_eq_zero_iff] at hz
    exact Or.inl (hz.resolve_right z.im_pos.ne')
  obtain ⟨σ, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i := ⟨Equiv.swap 0 i, Equiv.swap_apply_left 0 i⟩
  have e : (fun z : ℍ => relW σ • z) ⁻¹' {z : ℍ | betaOf 1 z 0 = 0} = {z : ℍ | betaOf 1 z i = 0} := by
    ext z
    show betaOf 1 (relW σ • z) 0 = 0 ↔ _
    rw [beta_relW, h1]
    rfl
  rw [← e, measure_preimage_smul]
  exact h0

/-- The six parts cover the big table up to a null set. -/
theorem parts : (⋃ σ : Equiv.Perm (Fin 3), part σ) =ᵐ[volume] bigTable := by
  refine (iUnion_subset part_subset).eventuallyLE.antisymm ?_
  have hn : volume (⋃ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, {z : ℍ | betaOf 1 z p.1.1 = betaOf 1 z p.1.2}) = 0 :=
    measure_iUnion_null fun p => volume_beta_eq p.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn] with z hz hzb
  have hinj : Function.Injective (betaOf 1 z) := fun a b hab => by
    by_contra hne
    exact hz (mem_iUnion.2 ⟨⟨(a, b), hne⟩, hab⟩)
  have hpos := (mem_bigTable_iff one_pos z).1 hzb
  set σ := Tuple.sort (betaOf 1 z)
  have hm : StrictMono (betaOf 1 z ∘ σ) :=
    (Tuple.monotone_sort (betaOf 1 z)).strictMono_of_injective (hinj.comp σ.injective)
  exact mem_iUnion.2 ⟨σ, (mem_part σ z).2 ⟨hpos _, hm (by decide : (0 : Fin 3) < 1), hm (by decide : (1 : Fin 3) < 2)⟩⟩

/-- **Six copies.** -/
theorem fold {F : ℍ → ℂ} (hF : ∀ g : W, (g : Equiv.Perm ℍ) ∈ relabelGroup → (fun z => F (g • z)) =ᵐ[volume] F)
    (hi : IntegrableOn F bigTable) : ∫ z in bigTable, F z = 6 * ∫ z in tile, F z := by
  rw [← setIntegral_congr_set parts, integral_iUnion_fintype measurableSet_part (fun σ τ h => disjoint_part h)
    fun σ => hi.mono_set (part_subset σ)]
  have h1 : ∀ σ : Equiv.Perm (Fin 3), ∫ z in part σ, F z = ∫ z in tile, F z := fun σ => by
    have hp : MeasurePreserving (fun z : ℍ => relW σ • z) volume volume := measurePreserving_smul (relW σ) volume
    rw [← hp.setIntegral_preimage_emb (MeasurableEquiv.smul (relW σ)).measurableEmbedding F tile]
    exact integral_congr_ae (ae_restrict_of_ae (hF _ (relW_mem σ)).symm)
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

theorem zero_of_tile {u : ℍ → ℂ} (h : RelOdd u) (h0 : u =ᵐ[volume.restrict tile] 0) : u =ᵐ[volume.restrict bigTable] 0 := by
  rw [← Measure.restrict_congr_set parts, Filter.EventuallyEq, ae_restrict_iUnion_iff]
  intro σ
  have hp : MeasurePreserving (fun z : ℍ => relW σ • z) volume volume := measurePreserving_smul (relW σ) volume
  have h1 := (hp.restrict_preimage_emb (MeasurableEquiv.smul (relW σ)).measurableEmbedding tile).quasiMeasurePreserving.ae h0
  filter_upwards [h1, ae_restrict_of_ae (h _ (relW_mem σ))] with z h2 h3
  have h2 : u (relW σ • z) = 0 := h2
  rw [h3] at h2
  refine (mul_eq_zero.1 h2).resolve_left fun h4 => ?_
  have := norm_chi (relW σ)
  rw [h4, norm_zero] at this
  exact zero_ne_one this

end RH.GravityLaw.QuantumWalls
