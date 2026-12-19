import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka
import Vendor.Whole.Dec18.TurokCmHartnollMp.GaloisBlocks
import Vendor.Whole.Dec18.TurokCmHartnollMp.Glue
import Theorems.Thm_RH_Rank16Holonomy_eigen_cases

/-!
# The Frobenius equation on the infinite series: one node, every rung

The global shtuka (`RH.GlobalShtuka.GlobalShtuka`) has a layer at every rung `k`, rank `8(k + 1)`. Each layer's
Frobenius equation is `GlobalHolonomy` of its genus: every eigen-system of the gluing is the system of Frobenius traces
of a continuous `ℓ`-adic representation of dimension the rank.

**The uniform node** (`ArthurBlocks ℓ G`). Every eigen-system of `G`, off a finite set of primes, is the trace of a list of
blocks `π[d]` whose forms have representations at `ℓ`, of total dimension the rank. This is the Galois side of Arthur's
parameters, `ψ = ⊕ πᵢ[dᵢ]`: Arthur's classification gives the blocks, and the representations of the forms are
published theorems (Deligne, Weissauer, Harris–Taylor, Shin, Chenevier–Harris).

**The theorem** (`globalHolonomy_of_arthurBlocks`): `ArthurBlocks ℓ G → GlobalHolonomy G`, at every rank, by the block
lemma (`RH.GaloisBlocks`).

**The node holds where the record knows the genus:**
* rank 8, with no hypothesis, at every `ℓ`: the only eigen-system is `E₈`'s count, the blocks `[7] ⊕ [1]`
  (`arthurBlocks_rank8`);
* rank 16, from `CLSpectrum` and `DeligneDelta ℓ`: the photon `[15] ⊕ [1]` and the cusp `Δ₁₁[4] ⊕ [7] ⊕ [1]`
  (`arthurBlocks_rank16`);
* rank 24, from the eleven constituents' representations at `ℓ` and Chenevier–Lannes' identification: every
  eigenvector is a multiple of some `eₖ`, whose system is the parameter `ψₖ` (`arthurBlocks_rank24`).

**The global shtuka from the node** (`ArthurRung`, `ArthurNodes`, `globalShtuka_of_arthur`). At every rung, the layer's
other fields (genus, reciprocity, Siegel's mass, class map, counted leg) and `ArthurBlocks` at some `ℓ` give the layer,
so the global shtuka over the whole series exists from one node per rung.
-/

set_option autoImplicit false

namespace RH.ArthurSeries

attribute [local instance 10000] instDecidableEqFin

open RH.GluedGenus RH.GaloisBlocks RH.ShtukaFamily RH.Rank24Ladder

/-! ## 1. The node and the theorem, every rank -/

/-- **The Arthur block node at `ℓ`.** Every eigen-system of `G` is, off a finite set of primes, the trace of a list of
blocks whose forms have representations at `ℓ`, of total dimension the rank. -/
def ArthurBlocks (ℓ : ℕ) [Fact ℓ.Prime] (G : GluedGenus) : Prop :=
  ∀ f a, IsHeckeEigen G f a → ∃ L : List Block, blocksDim L = G.rank ∧ (∀ b ∈ L, RepAt ℓ (Fin b.dim) b.tr) ∧
    ∃ T : Finset ℕ, ∀ p, p.Prime → p ∉ T → a p = blocksTrace L p

/-- **The Frobenius equation from the node, at every rank.** -/
theorem globalHolonomy_of_arthurBlocks {ℓ : ℕ} [Fact ℓ.Prime] {G : GluedGenus} (h : ArthurBlocks ℓ G) :
    GlobalHolonomy G := by
  intro f a ha
  obtain ⟨L, hdim, hrep, T, hT⟩ := h f a ha
  have hr := repAt_reindex ℓ (finCongr hdim) (repAt_blocks ℓ L hrep)
  exact hasGaloisRep_of_repAt ℓ (repAt_congr ℓ hr T fun p hp hpT => (hT p hp hpT).symm)

/-- The node discharges the record's Frobenius-equation node of a rung. -/
theorem holonomyNode_of_arthurBlocks {k : ℕ} {S : Shtuka k} {ℓ : ℕ} [Fact ℓ.Prime] (h : ArthurBlocks ℓ S.G) :
    RH.GlobalShtuka.HolonomyNode S :=
  .direct (globalHolonomy_of_arthurBlocks h)

/-! ## 2. The trivial blocks -/

/-- `[d]` shifted by `e`: the trivial form's block. -/
def triv (e d : ℕ) : Block := ⟨1, fun _ => 1, e, d⟩

theorem triv_rep (ℓ : ℕ) [Fact ℓ.Prime] (e d : ℕ) : RepAt ℓ (Fin (triv e d).dim) (triv e d).tr :=
  repAt_trivial ℓ

/-! ## 3. Rank 8: no hypothesis -/

/-- **Rank 8**: every eigen-system is `E₈`'s count `1 + ⋯ + p⁶ + p³`, the blocks `[7] ⊕ [1]`. -/
theorem arthurBlocks_rank8 (ℓ : ℕ) [Fact ℓ.Prime] : ArthurBlocks ℓ rank8 := by
  intro f a ha
  refine ⟨[triv 0 7, triv 3 1], rfl, ?_, ∅, fun p hp _ => ?_⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact triv_rep ℓ _ _
  · rw [eigenvalue_rank8 ha hp]
    simp [blocksTrace, Block.trace, triv, bracket, e8Neighbours, Finset.sum_range_succ]

/-! ## 4. Rank 16: from `CLSpectrum` and `DeligneDelta` -/

section Rank16

open RH.Rank16Holonomy

/-- **Rank 16**: every eigen-system is the photon `[15] ⊕ [1]` or the cusp `Δ₁₁[4] ⊕ [7] ⊕ [1]`. -/
theorem arthurBlocks_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime]
    (hD : DeligneDelta ℓ) : ArthurBlocks ℓ (rank16 nbrOdd) := by
  intro f a ha
  rcases eigen_cases nbrOdd hCL f a ha with h | h
  · refine ⟨[triv 0 15, triv 7 1], rfl, ?_, ∅, fun p hp _ => ?_⟩
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact triv_rep ℓ _ _
    · rw [h p hp]
      simp [blocksTrace, Block.trace, triv, bracket, N16]
  · refine ⟨[⟨2, fun p => (tau p : ℚ), 0, 4⟩, triv 4 7, triv 7 1], rfl, ?_, ∅, fun p hp _ => ?_⟩
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact repAt_of_deligneDelta ℓ hD
      · exact triv_rep ℓ _ _
      · exact triv_rep ℓ _ _
    · rw [h p hp]
      simp only [blocksTrace, Block.trace, triv, bracket, mu16, Finset.sum_range_succ, Finset.sum_range_zero]
      ring

end Rank16

/-! ## 5. Rank 24: from the constituents and Chenevier–Lannes -/

/-- **Rank 24**: with representations of the eleven constituents at `ℓ` and Chenevier–Lannes' identification of each
`eₖ`'s system with the parameter `ψₖ` off a finite set, every eigen-system is a parameter's blocks. -/
theorem arthurBlocks_rank24 (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (ℓ : ℕ) [Fact ℓ.Prime] (F : Forms)
    (h11 : RepAt ℓ (Fin 2) F.d11) (h15 : RepAt ℓ (Fin 2) F.d15) (h17 : RepAt ℓ (Fin 2) F.d17)
    (h19 : RepAt ℓ (Fin 2) F.d19) (h21 : RepAt ℓ (Fin 2) F.d21)
    (hsym : RepAt ℓ (Fin 3) (fun p => F.d11 p ^ 2 - (p : ℚ) ^ 11))
    (hs197 : RepAt ℓ (Fin 4) F.s19_7) (hs215 : RepAt ℓ (Fin 4) F.s21_5) (hs219 : RepAt ℓ (Fin 4) F.s21_9)
    (hs2113 : RepAt ℓ (Fin 4) F.s21_13)
    (a : Fin 24 → ℕ → ℚ) (ha : ∀ k, IsHeckeEigen (RH.ShtukaThree.rank24 nbrOdd) (RH.ShtukaThree.eQ k) (a k))
    (T : Finset ℕ) (hCL : ∀ k p, p.Prime → p ∉ T → a k p = blocksTrace (params F k) p) :
    ArthurBlocks ℓ (RH.ShtukaThree.rank24 nbrOdd) := by
  intro f b hb
  have hcon : ∀ c : Fin 11, RepAt ℓ (Fin (conDim c)) (conTr F c) := by
    intro c
    fin_cases c
    exacts [repAt_trivial ℓ, h11, h15, h17, h19, h21, hsym, hs197, hs215, hs219, hs2113]
  -- at 2: f is a multiple of some eₖ
  obtain ⟨k, hk⟩ := RH.ShtukaThree.eigenvalue_two nbrOdd f (b 2) (hb.2 2 Nat.prime_two) hb.1
  obtain ⟨c, hc⟩ := RH.ShtukaThree.eigen_two_eq_smul nbrOdd k f (by rw [← hk]; exact hb.2 2 Nat.prime_two)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hb.1 (by rw [hc, zero_smul])
  -- so eₖ is an eigenvector with the system b, and b agrees with a k at every prime
  have hek : IsHeckeEigen (RH.ShtukaThree.rank24 nbrOdd) (RH.ShtukaThree.eQ k) b := by
    refine ⟨(ha k).1, fun p hp => ?_⟩
    have h := hb.2 p hp
    rw [hc, Matrix.mulVec_smul, smul_comm] at h
    exact smul_right_injective _ hc0 h
  refine ⟨params F k, params_dim F k, ?_, T, fun p hp hpT => ?_⟩
  · intro bl hbl
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hbl
    exact hcon cd.1
  · rw [RH.Glue.eigen_unique hek (ha k) hp, hCL k p hp hpT]

/-! ## 6. The global shtuka over the whole series from the node -/

/-- **One rung from the node**: the layer's fields, with `ArthurBlocks` at some `ℓ` for its Frobenius equation. -/
structure ArthurRung (k : ℕ) where
  genus : Shtuka (k + 1)
  reciprocal : RH.GluedGenus.Balanced genus.G
  mass : genus.G.mass = RH.GluedGenus.siegelMass (8 * (k + 1))
  ℓ : ℕ
  hℓ : Fact ℓ.Prime
  blocks : @ArthurBlocks ℓ hℓ genus.G
  cls : AddSubgroup (Fin (8 * (k + 1)) → ℝ) → genus.G.ι
  cls_isometric : ∀ L₁ L₂, RH.GlobalShtuka.Isometric L₁ L₂ → cls L₁ = cls L₂
  counted : ∀ p (hp : p.Prime),
    0 < genus.G.nbr p (cls (RH.GlobalShtuka.rungInf k p hp).L) (cls (RH.GlobalShtuka.rungInf k p hp).L')

/-- The record's rung nodes from the Arthur rung. -/
def ArthurRung.toRungNodes {k : ℕ} (N : ArthurRung k) : RH.GlobalShtuka.RungNodes k where
  genus := N.genus
  reciprocal := N.reciprocal
  mass := N.mass
  holonomy := @holonomyNode_of_arthurBlocks _ _ N.ℓ N.hℓ N.blocks
  cls := N.cls
  cls_isometric := N.cls_isometric
  counted := N.counted

/-- **The nodes of the whole series**: an Arthur rung at every `k ≥ 1` (rank `16, 24, 32, …`). -/
structure ArthurNodes where
  rung : ∀ k, ArthurRung (k + 1)

/-- **The global shtuka over the infinite series from the Arthur node at every rung.** -/
def globalShtuka_of_arthur (N : ArthurNodes) : RH.GlobalShtuka.GlobalShtuka :=
  RH.GlobalShtuka.globalShtuka_of_nodes ⟨fun k => (N.rung k).toRungNodes⟩

/-- **What it gives**: at every rung the layer's genus is the node's, and it satisfies the Frobenius equation. -/
theorem globalShtuka_of_arthur_spec (N : ArthurNodes) (k : ℕ) :
    ((globalShtuka_of_arthur N).layer (k + 1)).genus = (N.rung k).genus ∧
      GlobalHolonomy ((globalShtuka_of_arthur N).layer (k + 1)).genus.G :=
  ⟨rfl, ((globalShtuka_of_arthur N).layer (k + 1)).holonomy⟩

/-! ## 7. The seam -/

/-- **The Frobenius equation on the infinite series.**
- At every rank the Arthur block node gives `GlobalHolonomy`.
- It holds at rank 8 with no hypothesis, at rank 16 from `CLSpectrum` and `DeligneDelta`, and at rank 24 from the
  constituents and Chenevier–Lannes.
- With it at every rung, the global shtuka exists over the whole series. -/
theorem infinite_series :
    (∀ {ℓ : ℕ} [Fact ℓ.Prime] {G : GluedGenus}, ArthurBlocks ℓ G → GlobalHolonomy G) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ArthurBlocks ℓ rank8) ∧
      (∀ (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ), RH.Rank16Holonomy.CLSpectrum nbrOdd → ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        RH.Rank16Holonomy.DeligneDelta ℓ → ArthurBlocks ℓ (rank16 nbrOdd)) ∧
      (∀ (N : ArthurNodes) (k : ℕ), GlobalHolonomy ((globalShtuka_of_arthur N).layer (k + 1)).genus.G) :=
  ⟨fun h => globalHolonomy_of_arthurBlocks h, fun ℓ _ => arthurBlocks_rank8 ℓ,
    fun nbrOdd hCL ℓ _ hD => arthurBlocks_rank16 nbrOdd hCL ℓ hD,
    fun N k => (globalShtuka_of_arthur_spec N k).2⟩

end RH.ArthurSeries
