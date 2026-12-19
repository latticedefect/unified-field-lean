import Vendor.Whole.Dec18.TurokCmHartnollMp.ArthurSeries
import Vendor.Whole.Dec14.GaussianShtuka.GaussianShtuka
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka

/-!
# The Frobenius equation by blocks at every rung the record has: 2, 4, 8, 16, 24, 32

The block lemma (`RH.GaloisBlocks`) and the uniform node (`RH.ArthurSeries`) are carried to every rung of the ladder that
the record builds.

**A character as a constituent** (`repAt_character`). A continuous character `χ` of `Gal(ℚ̄/ℚ)` with value `c(p)` at
Frobenius is a one-dimensional representation, so it can head a block. The record's `χ₄`
(`RH.GaussianShtuka.chi4Gal`, `ℓ = 2`) is one (`repAt_chi4`).

**The rungs.**
* **Rank 2, the Gaussian rung** (`gauss_blocks`, no hypothesis): `[1] ⊕ χ₄[1]`, traces `1 + χ₄(p)`. This is the
  record's `gaussCount`, so the Gaussian moduli's Frobenius equation comes out of blocks.
* **Rank 4, the Hurwitz rung** (`d4_blocks`, no hypothesis): `[3] ⊕ [1]`, traces `1 + p + p² + p`, for the D₄ moduli.
* **The photon at every rank** (`photon_blocks`): `[n − 1] ⊕ [1]`, shifted to `p^{n/2−1}`. At rank 32 this is the
  rung-32 photon (`photon32_blocks`).
* **Rank 8** (`RH.ArthurSeries.arthurBlocks_rank8`, no hypothesis), **rank 16** (from `CLSpectrum` and `DeligneDelta`),
  **rank 24** (from the constituents and Chenevier–Lannes): the node, hence `GlobalHolonomy`.

`rungs` collects them.
-/

set_option autoImplicit false

namespace RH.RungSeries

open RH.GluedGenus RH.GaloisBlocks RH.ShtukaFamily RH.Rank24Ladder

attribute [local instance 10000] instDecidableEqFin

/-! ## 1. A character as a constituent -/

/-- **A continuous character with value `c(p)` at Frobenius is a one-dimensional representation.** -/
theorem repAt_character (ℓ : ℕ) [Fact ℓ.Prime] (χ : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ)
    (hc : Continuous (fun σ => (χ σ : PadicAlgCl ℓ))) (c : ℕ → ℚ) (S : Finset ℕ)
    (hfrob : ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p → (χ σ : PadicAlgCl ℓ) = algebraMap ℚ (PadicAlgCl ℓ) (c p)) :
    RepAt ℓ (Fin 1) c := by
  refine ⟨(RH.Rank16Holonomy.diagRep χ (fun _ : Fin 1 => 1)).toHomUnits, S, ?_, fun p hp hS σ hσ => ?_⟩
  · have : (fun σ => (((RH.Rank16Holonomy.diagRep χ (fun _ : Fin 1 => 1)).toHomUnits σ :
        (Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ))ˣ) : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ))) =
          fun σ => Matrix.diagonal fun _ : Fin 1 => (χ σ : PadicAlgCl ℓ) ^ 1 := by
      funext σ
      rfl
    rw [this]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => hc.pow 1)
  · show Matrix.trace (Matrix.diagonal fun _ : Fin 1 => (χ σ : PadicAlgCl ℓ) ^ 1) = _
    rw [Matrix.trace_diagonal, Fin.sum_univ_one, pow_one, hfrob p hp hS σ hσ]

/-- **`χ₄` is a constituent at `ℓ = 2`**: the record's `chi4Gal`, value `χ₄(p)` at Frobenius at every odd `p`. -/
theorem repAt_chi4 : RepAt 2 (Fin 1) (fun p => ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℚ)) :=
  repAt_character 2 RH.GaussianShtuka.chi4Gal RH.GaussianShtuka.continuous_chi4Gal _ {2}
    fun p hp hS σ hσ => by
      rw [RH.GaussianShtuka.chi4Gal_frob hp (by simpa using hS) hσ, map_intCast]

/-! ## 2. Rank 2: the Gaussian rung -/

/-- The Gaussian rung's blocks: `[1] ⊕ χ₄[1]`. -/
def gaussBlocks : List Block :=
  [⟨1, fun _ => 1, 0, 1⟩, ⟨1, fun p => ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℚ), 0, 1⟩]

theorem gaussBlocks_trace (p : ℕ) : blocksTrace gaussBlocks p = (RH.GaussianShtuka.gaussCount p : ℚ) := by
  have h := RH.GaussianShtuka.gaussCount_cast p
  have h' : ((RH.GaussianShtuka.gaussCount p : ℕ) : ℚ) = 1 + ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℚ) := by
    exact_mod_cast h
  rw [h']
  simp [gaussBlocks, blocksTrace, Block.trace, bracket]

/-- **Rank 2 by blocks, no hypothesis**: every eigen-system of the Gaussian moduli is the traces of `[1] ⊕ χ₄[1]`. -/
theorem gauss_blocks : RH.GaussianShtuka.gaussModuli.FrobeniusEquation := by
  intro f a h
  have hrep : RepAt 2 (Fin (blocksDim gaussBlocks)) (blocksTrace gaussBlocks) := by
    refine repAt_blocks 2 gaussBlocks fun b hb => ?_
    simp only [gaussBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact repAt_trivial 2
    · exact repAt_chi4
  have hr := repAt_congr 2 hrep ∅ fun p hp _ =>
    (gaussBlocks_trace p).trans (RH.GaussianShtuka.gaussModuli_eigen h hp).symm
  exact hasGaloisRep_of_repAt 2 hr

/-! ## 3. Rank 4: the Hurwitz rung -/

/-- The Hurwitz rung's blocks: `[3] ⊕ [1]`. -/
def d4Blocks : List Block := [⟨1, fun _ => 1, 0, 3⟩, ⟨1, fun _ => 1, 1, 1⟩]

/-- **Rank 4 by blocks, no hypothesis**: every eigen-system of the D₄ moduli is the traces of `[3] ⊕ [1]`. -/
theorem d4_blocks : RH.HurwitzShtuka.d4Moduli.FrobeniusEquation := by
  intro f a h
  have hrep : RepAt 2 (Fin (blocksDim d4Blocks)) (blocksTrace d4Blocks) := by
    refine repAt_blocks 2 d4Blocks fun b hb => ?_
    simp only [d4Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact repAt_trivial 2
  have hr := repAt_congr 2 hrep ∅ (b := a) fun p hp _ => by
    rw [RH.HurwitzShtuka.d4Moduli_eigen h hp]
    simp [d4Blocks, blocksTrace, Block.trace, bracket, photonCount, Finset.sum_range_succ]
  exact hasGaloisRep_of_repAt 2 hr

/-! ## 4. The photon at every rank, rank 32 included -/

/-- The photon's blocks at rank `n`: `[n − 1] ⊕ [1]` at `p^{n/2−1}`. -/
def photonBlocks (n : ℕ) : List Block := [⟨1, fun _ => 1, 0, n - 1⟩, ⟨1, fun _ => 1, n / 2 - 1, 1⟩]

theorem photonBlocks_trace (n p : ℕ) : blocksTrace (photonBlocks n) p = (photonCount n p : ℚ) := by
  simp [photonBlocks, blocksTrace, Block.trace, bracket, photonCount]

theorem photonBlocks_dim {n : ℕ} (hn : 1 ≤ n) : blocksDim (photonBlocks n) = n := by
  simp [photonBlocks, blocksDim]
  omega

/-- **The photon at every rank by blocks**: `HasGaloisRep n` with the photon's traces, at any `ℓ`. -/
theorem photon_blocks (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (hn : 1 ≤ n) :
    HasGaloisRep n (fun p => (photonCount n p : ℚ)) := by
  have hrep : RepAt ℓ (Fin (blocksDim (photonBlocks n))) (blocksTrace (photonBlocks n)) := by
    refine repAt_blocks ℓ (photonBlocks n) fun b hb => ?_
    simp only [photonBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact repAt_trivial ℓ
  have hr := repAt_reindex ℓ (finCongr (photonBlocks_dim hn)) hrep
  exact hasGaloisRep_of_repAt ℓ (repAt_congr ℓ hr ∅ fun p _ _ => photonBlocks_trace n p)

/-- **The rung-32 photon by blocks**: `[31] ⊕ [1]`. -/
theorem photon32_blocks : HasGaloisRep 32 (fun p => (photonCount 32 p : ℚ)) :=
  photon_blocks 2 (by norm_num)

/-! ## 5. The seam -/

/-- **The Frobenius equation by blocks at every rung the record has.**
- Rank 2 (Gaussian, `[1] ⊕ χ₄[1]`) and rank 4 (Hurwitz, `[3] ⊕ [1]`): no hypothesis.
- Rank 8: the node holds with no hypothesis; rank 16 from `CLSpectrum` and `DeligneDelta`.
- The photon at every rank, rank 32 included, `[n − 1] ⊕ [1]`.
- Rank 24 and every rank: `GlobalHolonomy` from the node (`RH.ArthurSeries`). -/
theorem rungs :
    RH.GaussianShtuka.gaussModuli.FrobeniusEquation ∧ RH.HurwitzShtuka.d4Moduli.FrobeniusEquation ∧
      GlobalHolonomy rank8 ∧
      (∀ nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ, RH.Rank16Holonomy.CLSpectrum nbrOdd → ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        RH.Rank16Holonomy.DeligneDelta ℓ → GlobalHolonomy (rank16 nbrOdd)) ∧
      HasGaloisRep 32 (fun p => (photonCount 32 p : ℚ)) ∧
      (∀ {ℓ : ℕ} [Fact ℓ.Prime] {G : GluedGenus}, RH.ArthurSeries.ArthurBlocks ℓ G → GlobalHolonomy G) :=
  ⟨gauss_blocks, d4_blocks, RH.ArthurSeries.globalHolonomy_of_arthurBlocks (RH.ArthurSeries.arthurBlocks_rank8 2),
    fun nbrOdd hCL ℓ _ hD =>
      RH.ArthurSeries.globalHolonomy_of_arthurBlocks (RH.ArthurSeries.arthurBlocks_rank16 nbrOdd hCL ℓ hD),
    photon32_blocks, fun h => RH.ArthurSeries.globalHolonomy_of_arthurBlocks h⟩

end RH.RungSeries
