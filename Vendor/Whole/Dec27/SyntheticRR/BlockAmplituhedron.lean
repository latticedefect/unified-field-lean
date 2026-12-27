import Vendor.Whole.Dec27.SyntheticRR.ArtinPair
import Vendor.Whole.Dec25.PositiveGeometry.Amplituhedron

/-!
# The amplituhedron of a block: its two positivities are the critical line (2026-12-27)

Tom, 2026-12-27: "and wire the amplituhedron positivity to the blocks".

The tree amplituhedron (`RH.PositiveGeometry.amplituhedron`, Arkani-Hamed–Trnka) is `Y = C · Z` with two positivities:
external data `Z` whose ordered maximal minors are positive (`PosData`) and `C` totally nonnegative (`TNN`). A block of
OpenAI's Artin operator carries both.

* **Positive data from real ordinates.** The indices of the Artin operator sit on the critical line, OpenAI's multiplicity
  being `0` off it, so their ordinates are real. Any `n` of them in increasing order, on the moment curve
  `(1, t, t², …)`, are positive external data (`posData_nodeCurve`, Vandermonde; the tree's `posData_moment` is the
  nodes `0, 1, …, n − 1`).
* **A nonnegative `C` from the trace formula.** A window `g` weighs an index by OpenAI's multiplicity times `Re Z_g` at its
  ordinate (`blockWeight`), the summand of the trace formula on the blocks (`ArtinLegs.weilFormL_eq_chiBlock`,
  `ArtinPair.weilFormL_eq_chiBlocks`). On the line `Re Z_g = ĝ(γ)² ≥ 0` (`blockWeight_nonneg`). The moment rows
  `C_{a j} = w_j t_j^a` have minors `V(t) ∏ w ≥ 0` (`minor_momentRows`), so `C` is totally nonnegative (`tnn_momentRows`).
* **The point.** `C · Z` is the Hankel matrix of moments of the window's spectral measure on the piece,
  `Σ_j w_j t_j^{a + I}` (`momentRows_mul`). It lies in the amplituhedron when the weights are positive
  (`hankel_mem_amplituhedron`), and its locality brackets `⟨Y Z_i Z_{i+1} Z_j Z_{j+1}⟩` are `≥ 0` for any window
  (`block_bracket_four_nonneg`, from the tree's `bracket_four_nonneg`): **every finite piece of every block, weighed by any
  window, is a point of the amplituhedron of its own zeros** (`block_amplituhedron`).
* **Its first coordinate is the Weil form.** For a real primitive `χ` with root number `1`, the `(0, 0)` moment of a piece of the
  χ-block is at most χ's Weil form (`piece_le_weilFormL`), the whole block being the explicit formula.
-/

open Matrix RH.GrassmannJoin RH.PositiveGeometry
open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.Formula RH.FieldWeilLevels.LChi
open RH.FieldWeilLevels.ExplicitFormulaWindows
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

namespace RH.SyntheticRR.BlockAmplituhedron

attribute [-instance] Classical.decEq Classical.propDecidable

variable {n : ℕ}

/-! ## The moment curve through real nodes, and the moment rows of nonnegative weights -/

/-- The moment curve `(1, t, t², …, t^{d−1})` through the nodes `t`. -/
def nodeCurve (t : Fin n → ℝ) (d : ℕ) : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun a I => t a ^ (I : ℕ)

theorem det_vandermonde_pos {t : Fin n → ℝ} (ht : StrictMono t) {d : ℕ} {g : Fin d → Fin n} (hg : StrictMono g) :
    0 < (Matrix.vandermonde fun i => t (g i)).det := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  rw [sub_pos]
  exact ht (hg (Finset.mem_Ioi.1 hj))

/-- **Real nodes in increasing order are positive external data.** -/
theorem posData_nodeCurve {t : Fin n → ℝ} (ht : StrictMono t) (d : ℕ) : PosData (nodeCurve t d) := by
  intro g hg
  have h : (nodeCurve t d).submatrix g id = Matrix.vandermonde fun i => t (g i) := by
    ext i j
    simp [nodeCurve, Matrix.vandermonde_apply]
  rw [h]
  exact det_vandermonde_pos ht hg

/-- The first `k` moment rows of the weights `w` at the nodes `t`: `C_{a j} = w_j t_j^a`. -/
def momentRows (t w : Fin n → ℝ) (k : ℕ) : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun a j => w j * t j ^ (a : ℕ)

/-- A maximal minor of the moment rows is the Vandermonde of the nodes times the product of the weights. -/
theorem minor_momentRows (t w : Fin n → ℝ) {k : ℕ} (g : Fin k → Fin n) :
    RH.GrassmannJoin.minor (momentRows t w k) g = (Matrix.vandermonde fun i => t (g i)).det * ∏ i, w (g i) := by
  unfold RH.GrassmannJoin.minor
  have h : (momentRows t w k).submatrix id g =
      (Matrix.vandermonde fun i => t (g i))ᵀ * Matrix.diagonal (fun i => w (g i)) := by
    ext a j
    simp [momentRows, Matrix.vandermonde_apply, Matrix.mul_diagonal, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]

/-- **Nonnegative weights at increasing real nodes give a totally nonnegative `C`.** -/
theorem tnn_momentRows {t w : Fin n → ℝ} (ht : StrictMono t) (hw : ∀ j, 0 ≤ w j) (k : ℕ) :
    TNN (momentRows t w k) := by
  intro g hg
  rw [minor_momentRows]
  exact mul_nonneg (det_vandermonde_pos ht hg).le (Finset.prod_nonneg fun i _ => hw _)

theorem fullRank_momentRows {t w : Fin n → ℝ} (ht : StrictMono t) (hw : ∀ j, 0 < w j) {k : ℕ} (hk : k ≤ n) :
    FullRank (momentRows t w k) := by
  refine ⟨Fin.castLE hk, Fin.strictMono_castLE hk, ?_⟩
  rw [minor_momentRows]
  exact mul_pos (det_vandermonde_pos ht (Fin.strictMono_castLE hk)) (Finset.prod_pos fun i _ => hw _)

/-- **`C · Z` is the Hankel matrix of moments**: `(C Z)_{a I} = Σ_j w_j t_j^{a + I}`. -/
theorem momentRows_mul (t w : Fin n → ℝ) (k d : ℕ) :
    momentRows t w k * nodeCurve t d =
      Matrix.of fun (a : Fin k) (I : Fin d) => ∑ j, w j * t j ^ ((a : ℕ) + (I : ℕ)) := by
  ext a I
  simp only [Matrix.mul_apply, momentRows, nodeCurve, Matrix.of_apply, pow_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The moments of positive weights at increasing real nodes are a point of the amplituhedron of the nodes.** -/
theorem hankel_mem_amplituhedron {t w : Fin n → ℝ} (ht : StrictMono t) (hw : ∀ j, 0 < w j) {k : ℕ} (m : ℕ)
    (hk : k ≤ n) :
    Submodule.span ℝ (Set.range fun i => (momentRows t w k * nodeCurve t (k + m)) i) ∈
      amplituhedron k m (nodeCurve t (k + m)) :=
  ⟨momentRows t w k, tnn_momentRows ht (fun j => (hw j).le) k, fullRank_momentRows ht hw hk, rfl⟩

/-! ## The blocks -/

section Blocks

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- The weight of an index of the Artin operator in the trace formula of a window `g`: OpenAI's multiplicity times
`Re Z_g` at its ordinate. -/
noncomputable def blockWeight (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) (g : ℝ → ℝ) (x : artinIdx M) : ℝ :=
  (Spectral.mult x.1.1.1 (Spectral.critical (artinOrd M x)) : ℝ) *
    (zeroTransform g (Spectral.critical (artinOrd M x))).re

/-- **On the critical line every weight is `≥ 0`**: `Re Z_g(½ + iγ) = ĝ(γ)²`. -/
theorem blockWeight_nonneg (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) {x₀ : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x₀ g) (x : artinIdx M) : 0 ≤ blockWeight M g x :=
  mul_nonneg (Nat.cast_nonneg _) (zeroTransform_re_nonneg_of_line hg (by simp [Spectral.critical]))

/-- **Every finite piece of every block, weighed by any window, is a point of the amplituhedron of its own zeros.** For
indices `y₀, …, y_{n−1}` of OpenAI's Artin operator of `K` with increasing ordinates `t`, and `w` their weights for the
window `g`: the moment curve through `t` is positive data, the moment rows of `w` are totally nonnegative, and their product is
the Hankel matrix of moments `Σ_j w_j t_j^{a + I}` of the window's spectral measure on the piece. -/
theorem block_amplituhedron (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) {x₀ : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x₀ g) (y : Fin n → artinIdx M) (hy : StrictMono fun j => artinOrd M (y j)) (k d : ℕ) :
    PosData (nodeCurve (fun j => artinOrd M (y j)) d) ∧
      TNN (momentRows (fun j => artinOrd M (y j)) (fun j => blockWeight M g (y j)) k) ∧
      momentRows (fun j => artinOrd M (y j)) (fun j => blockWeight M g (y j)) k *
          nodeCurve (fun j => artinOrd M (y j)) d =
        Matrix.of fun (a : Fin k) (I : Fin d) => ∑ j, blockWeight M g (y j) * artinOrd M (y j) ^ ((a : ℕ) + (I : ℕ)) :=
  ⟨posData_nodeCurve hy d, tnn_momentRows hy (fun j => blockWeight_nonneg M hg (y j)) k, momentRows_mul _ _ k d⟩

/-- **Locality on a block**: the brackets `⟨Y Z_i Z_{i+1} Z_j Z_{j+1}⟩` of the window's moment point are `≥ 0`. -/
theorem block_bracket_four_nonneg (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) {x₀ : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x₀ g) (y : Fin n → artinIdx M) (hy : StrictMono fun j => artinOrd M (y j)) (k : ℕ)
    {i i' j j' : Fin n} (hi : (i' : ℕ) = i + 1) (hj : (j' : ℕ) = j + 1) :
    0 ≤ bracketFour (momentRows (fun j => artinOrd M (y j)) (fun j => blockWeight M g (y j)) k *
        nodeCurve (fun j => artinOrd M (y j)) (k + 4))
      (nodeCurve (fun j => artinOrd M (y j)) (k + 4) i) (nodeCurve (fun j => artinOrd M (y j)) (k + 4) i')
      (nodeCurve (fun j => artinOrd M (y j)) (k + 4) j) (nodeCurve (fun j => artinOrd M (y j)) (k + 4) j') :=
  bracket_four_nonneg (tnn_momentRows hy (fun j => blockWeight_nonneg M hg (y j)) k) (posData_nodeCurve hy _) hi hj

/-- **With positive weights the piece is a point of the amplituhedron** `A_{n,k,m}` of its zeros. -/
theorem block_mem_amplituhedron (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) {g : ℝ → ℝ}
    (y : Fin n → artinIdx M) (hy : StrictMono fun j => artinOrd M (y j)) (hw : ∀ j, 0 < blockWeight M g (y j))
    {k : ℕ} (m : ℕ) (hk : k ≤ n) :
    Submodule.span ℝ (Set.range fun i => (momentRows (fun j => artinOrd M (y j)) (fun j => blockWeight M g (y j)) k *
        nodeCurve (fun j => artinOrd M (y j)) (k + m)) i) ∈
      amplituhedron k m (nodeCurve (fun j => artinOrd M (y j)) (k + m)) :=
  hankel_mem_amplituhedron hy hw m hk

end Blocks

/-! ## The first moment is the Weil form -/

section WeilForm

open RH.OpenAIERH.Join (Kc)

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- The block sum of the trace formula converges, for a real primitive `χ` with root number `1`. -/
theorem chiBlock_summable (hR : RealPrim χ) (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Complex.Gammaℝ (s + a)) (hreal : ∀ n : ℕ, (((χ n).re : ℝ) : ℂ) = χ n)
    (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable fun y : ArtinBridge.chiBlock N χ M => blockWeight M g y.1 := by
  letI := zeroData hR
  obtain ⟨wt, A, hA⟩ := OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.result
  have hF := hA.energy (Kc N)
  obtain ⟨e, he⟩ := ArtinBridge.chiBlock_equiv N χ hF hR.ne_one M
  let E : XiZeros (Ξχ χ) ≃ ArtinBridge.chiBlock N χ M := (ArtinLegs.xiZerosEquiv hR).trans e.symm
  have hs := (explicit_formula_chi hR a ha hγ hreal x hx g hg).1
  rw [← E.symm.summable_iff] at hs
  refine hs.congr fun y => ?_
  have hval : ((E.symm y).val : ℂ) = Spectral.critical (artinOrd M y.1) := by
    show (e y).1 = _
    rw [RH.SyntheticRR.DirichletF.zerosChi_line χ (e y), he y]
    simp only [Spectral.critical]
    ring
  have hc : (Spectral.critical (artinOrd M y.1)).re = 1 / 2 := by simp [Spectral.critical]
  simp only [Function.comp_apply, hval]
  rw [ArtinLegs.xiDivisor_eq_mult hR hF (by rw [hc]; norm_num) (by rw [hc]; norm_num)]
  unfold blockWeight
  rw [y.2]
  push_cast
  rfl

/-- **The first moment of a piece of the χ-block is at most χ's Weil form**: the `(0, 0)` entry of the window's moment point,
the piece's share of the trace formula, is bounded by the whole block's, which is the explicit formula. -/
theorem piece_le_weilFormL (hR : RealPrim χ) (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Complex.Gammaℝ (s + a)) (hreal : ∀ n : ℕ, (((χ n).re : ℝ) : ℂ) = χ n)
    (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    {n : ℕ} (y : Fin n → ArtinBridge.chiBlock N χ M) (hy : StrictMono fun j => artinOrd M (y j).1) {k d : ℕ}
    (hk : 0 < k) (hd : 0 < d) :
    (momentRows (fun j => artinOrd M (y j).1) (fun j => blockWeight M g (y j).1) k *
        nodeCurve (fun j => artinOrd M (y j).1) d) ⟨0, hk⟩ ⟨0, hd⟩ ≤
      weilFormL a (Real.log N / 2) (cχ χ) x g := by
  classical
  rw [momentRows_mul]
  simp only [Matrix.of_apply, add_zero, pow_zero, mul_one]
  have hinj : Function.Injective y := fun i j h => hy.injective (by simp [h])
  rw [ArtinLegs.weilFormL_eq_chiBlock hR a ha hγ hreal M x hx g hg]
  have hsum := chiBlock_summable hR a ha hγ hreal M x hx g hg
  calc ∑ j, blockWeight M g (y j).1 = ∑ b ∈ Finset.univ.image y, blockWeight M g b.1 := by
        rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    _ ≤ ∑' b : ArtinBridge.chiBlock N χ M, blockWeight M g b.1 :=
        hsum.sum_le_tsum _ (fun b _ => blockWeight_nonneg M hg b.1)
    _ = _ := by
        refine tsum_congr fun b => ?_
        unfold blockWeight
        rw [b.2]

end WeilForm

end RH.SyntheticRR.BlockAmplituhedron
