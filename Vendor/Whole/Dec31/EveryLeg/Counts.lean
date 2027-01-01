import Vendor.Whole.Dec31.EveryLeg.Unimodular
import Vendor.Whole.Dec24.PlaneJoins.NeighbourGenus16
import Vendor.Whole.Dec24.WittEight.Nbr8

/-!
# Every leg put on any configuration is one of the counted neighbours

Tom, 2026-12-31: "Rank 16 legs".

`EveryLayer` (`Global.lean`) asks that a leg `q` put on a configuration `S` of legs be counted by the genus. Here it is a theorem wherever the genus is the lattices' own.

* **`real_evenUnimodular`**: the configuration `S`, read in `ℝⁿ`, is an even unimodular lattice (`RH.GlobalShtuka.IsEvenUnimodular`), at every rank `8(k + 1)`.
* **`real_neighbour`**: the configurations `S` and `S ∪ {q}` are `q`-neighbours: both indices are `q`.
* `finite_neighbours`: such a lattice has finitely many `q`-neighbours.
* **`counted_of_lattices`**: so for every class map whose table counts the actual neighbours, the entry of a leg put on a configuration is positive. At every rank.
* **`counted_eight`**, **`counted_sixteen`**: at ranks 8 and 16 the tree has proved that the table is the lattices' own (`RH.WittEight.isGenusOfLattices_rank8`, `RH.PlaneJoins.isGenusOfLattices_rank16`), so the count has no hypothesis.
* **`everyLayer16`**: the layer at rank 16. What it still asks is the Frobenius equation's two inputs, `CountCL` for the lattices' own table and `DeligneDelta`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EveryLeg

open RH.AbsoluteShtuka RH.CdBalance RH.GluedGenus RH.ShtukaFamily RH.GlobalShtuka RH.Rank16Holonomy Finset

attribute [local instance high] instDecidableEqFin

variable (k : ℕ) {S : Finset ℕ}

/-- The configuration `S` in `ℝⁿ`. -/
def realMany (S : Finset ℕ) : AddSubgroup (Fin (8 * (k + 1)) → ℝ) := (rungMany k S).map (castR _)

theorem rungAll_L' (hS : ∀ p ∈ S, p.Prime) : (rungAll k S hS).L' = realMany k S := rfl

theorem castR_dot {n : ℕ} (x y : Fin n → ℚ) : castR n x ⬝ᵥ castR n y = ((x ⬝ᵥ y : ℚ) : ℝ) := by
  simp only [dotProduct, castR_apply]; push_cast; rfl

/-- **The configuration is an even unimodular lattice of `ℝⁿ`.** -/
theorem real_evenUnimodular (hS : ∀ p ∈ S, p.Prime) : IsEvenUnimodular (realMany k S) := by
  obtain ⟨h1, h2, h3⟩ := rungMany_evenUnimodular k hS
  have hf := fam_rung k hS
  refine ⟨?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := h2 y hy
    refine ⟨t, ?_⟩
    rw [halfDot_apply] at ht
    rw [castR_dot, show y ⬝ᵥ y = 4 * t by linarith]; push_cast; ring
  · -- a multiple of `2eᵢ` is in the configuration, so `x` is rational
    set N := (e8Rung k ⊓ rungMany k S).relIndex (e8Rung k) with hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (everyLeg hf).down_ne_zero
    have hm : ∀ i, N • ((2 : ℚ) • (Pi.single i 1 : Fin (8 * (k + 1)) → ℚ)) ∈ rungMany k S := fun i => (AddSubgroup.nsmul_relIndex_mem (e8Rung k ⊓ rungMany k S) (e8Rung_twoSpans k i)).2
    have hr : ∀ i, ∃ z : ℤ, x i = z / N := fun i => by
      obtain ⟨z, hz⟩ := hx _ (AddSubgroup.mem_map_of_mem (castR _) (hm i))
      refine ⟨z, ?_⟩
      have e : x ⬝ᵥ castR _ (N • ((2 : ℚ) • (Pi.single i 1 : Fin (8 * (k + 1)) → ℚ))) = 2 * (N * x i) := by
        rw [map_nsmul, dotProduct_smul, nsmul_eq_mul]
        have : castR _ ((2 : ℚ) • (Pi.single i 1 : Fin (8 * (k + 1)) → ℚ)) = Pi.single i 2 := by
          funext j; rw [castR_apply, Pi.smul_apply]
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij]
        rw [this, dotProduct_single]; ring
      rw [e] at hz
      rw [eq_div_iff hN0]; linarith
    choose z hz using hr
    have hxq : x = castR _ fun i => (z i : ℚ) / N := by funext i; rw [castR_apply, hz i]; push_cast; rfl
    rw [hxq]
    refine AddSubgroup.mem_map_of_mem _ (h3 _ fun y hy => ?_)
    obtain ⟨t, ht⟩ := hx _ (AddSubgroup.mem_map_of_mem (castR _) hy)
    refine ⟨t, ?_⟩
    rw [hxq, castR_dot] at ht
    have ht' : (fun i => (z i : ℚ) / N) ⬝ᵥ y = 2 * t := by exact_mod_cast ht
    rw [halfDot_apply, ht']; ring
  · rintro ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    obtain ⟨t, ht⟩ := h1 y hy y' hy'
    refine ⟨t, ?_⟩
    rw [halfDot_apply] at ht
    rw [castR_dot, show y ⬝ᵥ y' = 2 * t by linarith]; push_cast; ring

/-- **A leg `q` put on the configuration `S` gives a `q`-neighbour of it.** -/
theorem real_neighbour {q : ℕ} (hqS : q ∉ S) (hS : ∀ p ∈ insert q S, p.Prime) : IsNeighbour q (realMany k S) (realMany k (insert q S)) := by
  have hf := fam_rung k hS
  have hq := hS q (mem_insert_self q S)
  unfold IsNeighbour realMany
  rw [relIndex_map_inf_left _ _ _ (castR_injective _), relIndex_map_inf_right _ _ _ (castR_injective _), step_down hf hqS, step_up hf hqS]
  exact ⟨rung_down k hq, rung_up k hq⟩

/-- **A lattice has finitely many `q`-neighbours.** -/
theorem finite_neighbours {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) (hL : L.FG) {q : ℕ} (hq : q ≠ 0) : {L' : AddSubgroup (Fin n → ℝ) | IsNeighbour q L L'}.Finite := by
  -- `L' ↦ q L'`, a subgroup of `L` that contains `q² L`
  set N : AddSubgroup L := (nsmulAddMonoidHom (α := L) (q * q)).range with hN
  have : AddGroup.FG L := (AddGroup.fg_iff_addSubgroup_fg L).2 hL
  have hfin : Finite (L ⧸ N) := by
    have h1 : Module.Finite ℤ (L ⧸ N) := Module.Finite.iff_addGroup_fg.2 inferInstance
    refine Module.finite_of_fg_torsion _ fun {x} => ?_
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨⟨((q * q : ℕ) : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast mul_ne_zero hq hq)⟩, ?_⟩
    show ((q * q : ℕ) : ℤ) • (QuotientAddGroup.mk y : L ⧸ N) = 0
    rw [natCast_zsmul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨y, rfl⟩
  have hsub : {K : AddSubgroup L | N ≤ K}.Finite := by
    have h1 : Finite (AddSubgroup (L ⧸ N)) := inferInstance
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ (QuotientAddGroup.comapMk'OrderIso N).toEquiv)
  refine Set.Finite.of_finite_image (f := fun L' : AddSubgroup (Fin n → ℝ) => (L'.map (nsmulAddMonoidHom q)).comap L.subtype) (hsub.subset ?_) ?_
  · rintro _ ⟨L', h, rfl⟩ _ ⟨y, rfl⟩
    have h1 : q • (y : Fin n → ℝ) ∈ L' := (h.1 ▸ AddSubgroup.nsmul_relIndex_mem (L ⊓ L') y.2 : q • (y : Fin n → ℝ) ∈ L ⊓ L').2
    exact ⟨_, h1, by show q • q • (y : Fin n → ℝ) = ((q * q) • y : L); rw [mul_smul]; rfl⟩
  · intro L₁ h₁ L₂ h₂ e
    have key : ∀ {L₁ L₂ : AddSubgroup (Fin n → ℝ)}, IsNeighbour q L L₁ → (L₁.map (nsmulAddMonoidHom q)).comap L.subtype = (L₂.map (nsmulAddMonoidHom q)).comap L.subtype → L₁ ≤ L₂ := fun {L₁ L₂} h e x hx => by
      have h1 : q • x ∈ L := (h.2 ▸ AddSubgroup.nsmul_relIndex_mem (L ⊓ L₁) hx : q • x ∈ L ⊓ L₁).1
      have h2 : (⟨q • x, h1⟩ : L) ∈ (L₁.map (nsmulAddMonoidHom q)).comap L.subtype := ⟨x, hx, rfl⟩
      rw [e] at h2
      obtain ⟨y, hy, hyx⟩ := h2
      have h3 : q • y = q • x := hyx
      have h4 : y = x := smul_right_injective (Fin n → ℝ) hq h3
      rwa [← h4]
    exact le_antisymm (key h₁ e) (key h₂ e.symm)

theorem realMany_fg (hS : ∀ p ∈ S, p.Prime) : (realMany k S).FG := by
  have h1 := many_disc k hS
  have h2 : @IsZLattice ℝ _ _ _ _ (realLat _ (rungMany k S)) h1 := @IsZLattice.mk ℝ _ _ _ _ _ h1 (many_span k hS)
  have h3 : (realLat _ (rungMany k S)).FG := ZLattice.FG ℝ _
  have h4 := (Submodule.fg_iff_addSubgroup_fg _).1 h3
  rwa [realLat, AddSubgroup.toIntSubmodule_toAddSubgroup] at h4

/-- **Every leg put on any configuration is counted**, at every rank, by any class map whose table counts the actual neighbours. -/
theorem counted_of_lattices {G : GluedGenus} {cls : AddSubgroup (Fin (8 * (k + 1)) → ℝ) → G.ι}
    (hn : ∀ p, p.Prime → ∀ L, IsEvenUnimodular L → ∀ j, G.nbr p (cls L) j = Set.ncard {L' | IsEvenUnimodular L' ∧ IsNeighbour p L L' ∧ cls L' = j})
    {q : ℕ} (hqS : q ∉ S) (hS : ∀ p ∈ insert q S, p.Prime) : 0 < G.nbr q (cls (realMany k S)) (cls (realMany k (insert q S))) := by
  have hq := hS q (mem_insert_self q S)
  have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
  rw [hn q hq _ (real_evenUnimodular k hS')]
  exact (Set.ncard_pos ((finite_neighbours _ (realMany_fg k hS') hq.ne_zero).subset fun L' h => h.2.1)).2 ⟨_, real_evenUnimodular k hS, real_neighbour k hqS hS, rfl⟩

/-! ## Ranks 8 and 16 -/

/-- **Rank 8**: the entry is the number of lattices, and it is positive. -/
theorem counted_eight {q : ℕ} (hqS : q ∉ S) (hS : ∀ p ∈ insert q S, p.Prime) : 0 < e8Layer.genus.G.nbr q (e8Layer.cls (realMany 0 S)) (e8Layer.cls (realMany 0 (insert q S))) :=
  counted_of_lattices 0 RH.WittEight.isGenusOfLattices_rank8.2.2.2.2.2 hqS hS

/-- **Rank 16, with no hypothesis**: every leg put on any configuration of legs on `E8 ⊕ E8` is counted in the lattices' own table. -/
theorem counted_sixteen {q : ℕ} (hqS : q ∉ S) (hS : ∀ p ∈ insert q S, p.Prime) :
    0 < (rank16 RH.D16Rung.genusNbr).nbr q (RH.WittRoots.cls16 (realMany 1 S)) (RH.WittRoots.cls16 (realMany 1 (insert q S))) :=
  counted_of_lattices 1 RH.PlaneJoins.isGenusOfLattices_rank16.2.2.2.2.2 hqS hS

/-- The class map at rank 16 does not see isometries. -/
theorem cls16_isometric (L₁ L₂ : AddSubgroup (Fin 16 → ℝ)) (h : Isometric L₁ L₂) : RH.WittRoots.cls16 L₁ = RH.WittRoots.cls16 L₂ := by
  have h' : RH.WittRoots.IsometricR L₁ L₂ := h
  by_cases h1 : RH.WittRoots.IsometricR L₁ RH.WittRoots.e8e8R
  · rw [RH.WittRoots.cls16_of_isometric h1, RH.WittRoots.cls16_of_isometric (h'.symm.trans h1)]
  · rw [RH.WittRoots.cls16_of_not_isometric h1, RH.WittRoots.cls16_of_not_isometric fun h2 => h1 (h'.trans h2)]

/-- **The layer at rank 16 with every prime available as a leg.** Its legs, its moduli, its class map and all its counts are the lattices'; the Frobenius equation asks `CountCL` and `DeligneDelta`. -/
def everyLayer16 (hC : CountCL RH.D16Rung.genusNbr) (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) : EveryLayer 1 where
  toLayer := (RungNodes.ofCount16 RH.D16Rung.genusNbr RH.WittSixteen.wardBalanced16 hC ℓ hD RH.WittRoots.cls16 cls16_isometric fun p hp => by
    have h := counted_sixteen (S := ∅) (q := p) (notMem_empty p) fun r hr => by rw [mem_singleton.1 hr]; exact hp
    have hf := fam_rung 1 (S := {p}) fun r hr => by rw [mem_singleton.1 hr]; exact hp
    have e1 : (rungInf 1 p hp).L = realMany 1 ∅ := by
      rw [realMany, rungMany, many_empty, (rungInf 1 p hp).L_eq, rungInf_Lz]; exact AddSubgroup.toIntSubmodule_toAddSubgroup _
    have e2 : (rungInf 1 p hp).L' = realMany 1 {p} := by
      rw [realMany, rungMany, many_singleton hf, rungLeg_eq 1 hp, (rungInf 1 p hp).L'_eq, rungInf_L'z]; exact AddSubgroup.toIntSubmodule_toAddSubgroup _
    rw [e1, e2]; exact h).toLayer
  counted_every _ _ _ _ hqS hS' := counted_sixteen hqS hS'

end RH.EveryLeg

end

#print axioms RH.EveryLeg.real_evenUnimodular
#print axioms RH.EveryLeg.real_neighbour
#print axioms RH.EveryLeg.finite_neighbours
#print axioms RH.EveryLeg.counted_of_lattices
#print axioms RH.EveryLeg.counted_sixteen
#print axioms RH.EveryLeg.everyLayer16
