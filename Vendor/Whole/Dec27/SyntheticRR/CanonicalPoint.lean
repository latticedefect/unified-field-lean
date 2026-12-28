import Vendor.Whole.Dec27.SyntheticRR.PositiveFour

/-!
# The canonical form of the block's amplituhedron point, and its normalization by the Weil form (2026-12-27)

Tom, 2026-12-27: "commit and wrie it into this", "where does it wire it in".

`PositiveFour.canonical4_pos` is stated at the moment vector `momentVec4 t w N = Σ_l w_l (1, t_l, …, t_l⁴)`. This file says what
that point is in the tree's two earlier bodies of work.

* **It is the block's point of the amplituhedron.** The moment vector is the `k = 1` row of the Hankel matrix `C · Z` of
  `BlockAmplituhedron` on the degree-4 curve (`momentVec4_eq_hankel`), and that row spans a point of the tree's
  `RH.PositiveGeometry.amplituhedron 1 4` (`BlockAmplituhedron.block_mem_amplituhedron`). So on a block the `m = 4` canonical form of
  `A_{N+1, 1, 4}` at the point the trace formula places is positive for every number of zeros (`block_point_canonical`).
* **Its normalization is a piece of the Weil form.** Every flag term of the closed form carries `1/M(1)`, and `M(1) = Σ_l w_l` is the
  `(0, 0)` moment of the Hankel matrix (`Mo_one_eq_hankel`). On the χ-block of a real primitive `χ` with root number `1` that moment
  is at most χ's Weil form, the explicit formula of `L(χ, s)` (`chi_Mo_one_le_weilFormL`, from `piece_le_weilFormL`).
-/

open Matrix RH.GrassmannJoin RH.PositiveGeometry
open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.Formula RH.FieldWeilLevels.LChi
open RH.FieldWeilLevels.ExplicitFormulaWindows
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.SyntheticRR.BlockAmplituhedron

namespace RH.SyntheticRR.CanonicalPoint

open RH.SyntheticRR.StokesFour RH.SyntheticRR.BCFWFour RH.SyntheticRR.PositiveFour
open BlockCanonicalFour (Increasing momentVec4 mz4 br5 canonical4)

/-- **The moment point of `canonical4` is the `k = 1` row of the block's Hankel point** `C · Z` on the degree-4 moment curve. -/
theorem momentVec4_eq_hankel (t w : ℕ → ℝ) (N : ℕ) :
    momentVec4 t w N = fun I => (momentRows (fun j : Fin (N + 1) => t j) (fun j => w j) 1 *
      nodeCurve (fun j : Fin (N + 1) => t j) 5) 0 I := by
  ext I
  rw [momentRows_mul]
  simp only [Matrix.of_apply, momentVec4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_range (fun l => w l * mz4 (t l) I)]
  refine Finset.sum_congr rfl fun j _ => ?_
  fin_cases I <;> simp [mz4]

/-- **The normalization `M(1)` is the `(0, 0)` moment** of the Hankel point. -/
theorem Mo_one_eq_hankel (t w : ℕ → ℝ) (N : ℕ) :
    Mo N t w 1 = (momentRows (fun j : Fin (N + 1) => t j) (fun j => w j) 1 *
      nodeCurve (fun j : Fin (N + 1) => t j) 1) 0 0 := by
  rw [momentRows_mul]
  simp only [Matrix.of_apply, Mo, Pi.one_apply, mul_one]
  rw [Finset.sum_range (fun l => w l)]
  simp

theorem strictMono_of_increasing {t : ℕ → ℝ} {N : ℕ} (ht : Increasing t N) :
    StrictMono fun j : Fin (N + 1) => t j :=
  fun i j hij => ht i j hij (Nat.lt_succ_iff.mp j.2)

section Blocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- **On a block, the `m = 4` canonical form of the amplituhedron point placed by the trace formula is positive, for every
number of zeros.** For `N + 1 ≥ 5` indices of OpenAI's Artin operator with increasing ordinates and a window with `ĝ > 0` at
them: the `k = 1` Hankel row spans a point of `A_{N+1, 1, 4}`, it is the moment vector, and off the BCFW face brackets the
canonical form there is the closed form over the boundary facets and is `> 0`. -/
theorem block_point_canonical (M : ∀ ψ : Spectral.Character L, Spectral.Model ψ) (g : ℝ → ℝ) (y : ℕ → artinIdx M)
    {N : ℕ} (hN : 4 ≤ N) (hy : Increasing (fun l => artinOrd M (y l)) N)
    (hg : ∀ l, l ≤ N → 0 < (zeroTransform g (Spectral.critical (artinOrd M (y l)))).re)
    (hB : ∀ i j, 1 ≤ i → i + 2 ≤ j → j + 1 ≤ N → ∀ v u x z, v ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      u ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → x ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      z ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ z → u ≠ x → u ≠ z → x ≠ z →
      br5 (momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) N) (mz4 (artinOrd M (y v)))
        (mz4 (artinOrd M (y u))) (mz4 (artinOrd M (y x))) (mz4 (artinOrd M (y z))) ≠ 0) :
    Submodule.span ℝ (Set.range fun i => (momentRows (fun j : Fin (N + 1) => artinOrd M (y j))
        (fun j => blockWeight M g (y j)) 1 * nodeCurve (fun j : Fin (N + 1) => artinOrd M (y j)) (1 + 4)) i) ∈
        amplituhedron 1 4 (nodeCurve (fun j : Fin (N + 1) => artinOrd M (y j)) (1 + 4)) ∧
      momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) N =
        (momentRows (fun j : Fin (N + 1) => artinOrd M (y j)) (fun j => blockWeight M g (y j)) 1 *
          nodeCurve (fun j : Fin (N + 1) => artinOrd M (y j)) 5) 0 ∧
      0 < canonical4 (momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) N)
        (fun l => mz4 (artinOrd M (y l))) N :=
  ⟨block_mem_amplituhedron M (fun j : Fin (N + 1) => y j) (strictMono_of_increasing hy)
      (fun j => BlockCanonicalFour.blockWeight_pos M g (y j) (hg j (Nat.lt_succ_iff.mp j.2))) 4 (by omega),
    momentVec4_eq_hankel _ _ N, (block_canonical4_pos M g y hN hy hg hB).2⟩

end Blocks

section WeilForm

open RH.OpenAIERH.Join (Kc)

variable {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}

/-- **The normalization of every flag term is at most the Weil form.** On the χ-block of a real primitive `χ` with root number
`1`, the moment `M(1) = Σ_l w_l` of the point of `canonical4_pos` is at most χ's Weil form, the explicit formula of `L(χ, s)`. -/
theorem chi_Mo_one_le_weilFormL (hR : RealPrim χ) (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Complex.Gammaℝ (s + a)) (hreal : ∀ m : ℕ, (((χ m).re : ℝ) : ℂ) = χ m)
    (M : ∀ ψ : Spectral.Character (Kc n), Spectral.Model ψ) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (y : ℕ → ArtinBridge.chiBlock n χ M) {N : ℕ} (hy : Increasing (fun l => artinOrd M (y l).1) N) :
    Mo N (fun l => artinOrd M (y l).1) (fun l => blockWeight M g (y l).1) 1 ≤
      weilFormL a (Real.log n / 2) (cχ χ) x g := by
  rw [Mo_one_eq_hankel]
  exact piece_le_weilFormL hR a ha hγ hreal M x hx g hg (fun j : Fin (N + 1) => y j)
    (strictMono_of_increasing hy) one_pos one_pos

end WeilForm

end RH.SyntheticRR.CanonicalPoint
