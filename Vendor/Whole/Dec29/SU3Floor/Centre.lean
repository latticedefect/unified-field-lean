import Vendor.Whole.Dec25.SpectralWeight.WilsonInfluence
import Vendor.Whole.Dec25.SpectralWeight.DoublingDefect

/-!
# The centre of SU(N) and the influence of a plaquette: the gap for every `N ≥ 4` up to `β = 1/6`, and SU(3) up to `3/20`

Tom, 2026-12-29: "Do even N too, using the centre".

For even `N` the centre of SU(N) contains `−1`, so the trace reaches `−N` and the floor of the Wilson weight is `e^{−2β}` exactly
(`Odd.lean` moved odd `N` only). The centre does something else for every `N`: Haar measure does not see it. So a tilt can be
averaged over the `N` centre elements `ζ^k I`, and its first order cancels, `Σ_k ζ^k = 0`. That is what `RH.SpectralWeight.wilson_infl`
did for SU(2) with `−1` alone; here it is done for every `N` with the whole centre.

* **`trace_moment`**: `∫ |tr g|² = 1` on SU(N), `N ≥ 1` (Schur's orthogonality, the case needed). A diagonal phase in SU(N) kills
  `∫ g_ii conj g_jj`, `i ≠ j` (`offdiag_zero`); a signed transposition in SU(N) makes every column of a row weigh the same (`col_eq`);
  the rows are unit vectors (`row_sum`). ym_gap has the general statement (`LinkFusion.integral_trace_mul_trace`), on another pin.
* **`ck`**, **`tN_ck`**, **`sym_int`**: the centre elements, `tr(ζ^k g) = ζ^k tr g`, and the average over the centre.
* **`avg_bounds`**: for `6β ≤ 1` the centre average of the tilt `e^{β S}` of a link by its six plaquettes lies in `[1, 1 + 36β²]`.
* **`moment_N`**: under that tilt `∫ (Re tr(gc)/N)² ≤ (1 + 36β²)/N²` of the mass.
* **`wilsonN_infl`**: the influence of one plaquette is at most `β cosh(2β) √(1 + 36β²)/N`, by `RH.SpectralWeight.tilt_l2`, where the
  floor gave `tanh β`.
* **`uniformGap_centre`**, **`smallBox_centre`**: the gap uniform in the volume, and the one box, when `14 β cosh(2β) √(1 + 36β²) < N`.
* **`uniformGap_sixth`**, **`smallBox_sixth`**: every SU(N) with `N ≥ 4`, even or odd, for `0 ≤ β ≤ 1/6`.
* **`uniformGap_three_twentieths`**, **`smallBox_three_twentieths`**: SU(3) for `0 ≤ β ≤ 3/20`.

**What moved.** Every SU(N), `N ≥ 4`: from `1/14` to `1/6`, about `2.3` times; SU(4), SU(6), … had not moved before. SU(3): from `2/21`
(the floor, `RH.SU3Floor.uniformGap_su3`) to `3/20`. SU(5): from `2/(7(2 + φ))` to `1/6`. The bound `6β ≤ 1` is where
`|e^y − 1 − y| ≤ y²` stops; past it the method needs another bound on the exponential. The strip in the coupling does not move:
GapStrip's cone charges the plaquette's sup norm, not its variance.

**What it is not.** Strong coupling. The SU(N) crossover in this normalisation grows like `N²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

noncomputable section

namespace RH.SU3Floor

open MeasureTheory StatementsV3 Matrix

section haar

variable {N : ℕ}

theorem cont_entry (a b : Fin N) : Continuous fun g : SUN N => (g : Matrix (Fin N) (Fin N) ℂ) a b :=
  (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)

theorem integrable_sunHaarN {F : SUN N → ℝ} (hF : Continuous F) : Integrable F (sunHaar N) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem intC {F : SUN N → ℂ} (hF : Continuous F) : Integrable F (sunHaar N) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The diagonal phase matrix `i` at `i`, `−i` at `j`. -/
def phaseD (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k => (if k = i then Complex.I else 1) * (if k = j then -Complex.I else 1)

theorem ite_unit (p : Prop) [Decidable p] {z : ℂ} (hz : z * star z = 1) : (if p then z else 1) * star (if p then z else 1) = 1 := by
  split_ifs
  · exact hz
  · simp

theorem I_unit : Complex.I * star Complex.I = 1 := by rw [Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]

theorem negI_unit : -Complex.I * star (-Complex.I) = 1 := by rw [star_neg, neg_mul_neg, I_unit]

theorem phaseD_mem (i j : Fin N) : phaseD i j ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · rw [phaseD, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k
    simp only [Pi.star_apply]
    rw [star_mul', mul_mul_mul_comm, ite_unit _ I_unit, ite_unit _ negI_unit, one_mul]
  · rw [phaseD, Matrix.det_diagonal, Finset.prod_mul_distrib, Fintype.prod_ite_eq' i (fun _ => Complex.I),
      Fintype.prod_ite_eq' j (fun _ => -Complex.I)]
    simp

/-- **The entries off the diagonal do not correlate**: `∫ g_ii conj g_jj = 0`, `i ≠ j`. -/
theorem offdiag_zero {i j : Fin N} (hij : i ≠ j) :
    ∫ g, (g : Matrix (Fin N) (Fin N) ℂ) i i * star ((g : Matrix (Fin N) (Fin N) ℂ) j j) ∂(sunHaar N) = 0 := by
  set D : SUN N := ⟨phaseD i j, phaseD_mem i j⟩
  have h := integral_mul_left_eq_self (μ := sunHaar N) (fun g : SUN N => (g : Matrix (Fin N) (Fin N) ℂ) i i * star ((g : Matrix (Fin N) (Fin N) ℂ) j j)) D
  have e : ∀ g : SUN N, ((D * g : SUN N) : Matrix (Fin N) (Fin N) ℂ) i i * star (((D * g : SUN N) : Matrix (Fin N) (Fin N) ℂ) j j) =
      -((g : Matrix (Fin N) (Fin N) ℂ) i i * star ((g : Matrix (Fin N) (Fin N) ℂ) j j)) := fun g => by
    show (phaseD i j * (g : Matrix (Fin N) (Fin N) ℂ)) i i * star ((phaseD i j * (g : Matrix (Fin N) (Fin N) ℂ)) j j) = _
    rw [phaseD, Matrix.diagonal_mul, Matrix.diagonal_mul, if_pos rfl, if_neg hij, if_neg (Ne.symm hij), if_pos rfl, mul_one, one_mul,
      star_mul', star_neg]
    have hsI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
    rw [hsI, neg_neg]
    linear_combination ((g : Matrix (Fin N) (Fin N) ℂ) i i * star ((g : Matrix (Fin N) (Fin N) ℂ) j j)) * Complex.I_sq
  simp only [e, integral_neg] at h
  linear_combination -h / 2

/-- The signed transposition of `i` and `k`: it sends `e_i` to `e_k` and `e_k` to `−e_i`. -/
def sgnSwap (i k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  (Equiv.swap i k).permMatrix ℂ * Matrix.diagonal fun b => if b = i then -1 else 1

theorem permMatrix_apply' (σ : Equiv.Perm (Fin N)) (a b : Fin N) : σ.permMatrix ℂ a b = if σ a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem sgnSwap_apply (i k a b : Fin N) : sgnSwap i k a b = if (Equiv.swap i k) a = b then (if b = i then -1 else 1) else 0 := by
  rw [sgnSwap, Matrix.mul_diagonal, permMatrix_apply']
  split_ifs <;> simp

theorem sgnSwap_mem {i k : Fin N} (hik : i ≠ k) : sgnSwap i k ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, sgnSwap_apply]
    rw [Finset.sum_eq_single ((Equiv.swap i k) a)]
    · by_cases hac : a = c
      · subst hac
        simp only [if_true]
        split_ifs <;> simp
      · have : (Equiv.swap i k) c ≠ (Equiv.swap i k) a := fun h => hac ((Equiv.swap i k).injective h).symm
        simp [hac, this]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [sgnSwap, Matrix.det_mul, Matrix.det_permutation, Equiv.Perm.sign_swap hik, Matrix.det_diagonal,
      Fintype.prod_ite_eq' i (fun _ => (-1 : ℂ))]
    simp

theorem mul_sgnSwap_apply (A : Matrix (Fin N) (Fin N) ℂ) (i k : Fin N) : (A * sgnSwap i k) i i = -A i k := by
  rw [sgnSwap, ← mul_assoc, Matrix.mul_diagonal, if_pos rfl, Matrix.mul_apply]
  simp only [permMatrix_apply']
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    have : (Equiv.swap i k) b ≠ i := by
      intro h; apply hb; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h; exact h
    simp [this]
  · simp

/-- **Every column carries the same weight**: `∫ |g_ik|² = ∫ |g_ii|²`. -/
theorem col_eq (i k : Fin N) : ∫ g, Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i k) ∂(sunHaar N) =
    ∫ g, Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i i) ∂(sunHaar N) := by
  rcases eq_or_ne i k with rfl | hik
  · rfl
  set P : SUN N := ⟨sgnSwap i k, sgnSwap_mem hik⟩
  rw [← integral_mul_right_eq_self (μ := sunHaar N) (fun g : SUN N => Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i i)) P]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i k) = Complex.normSq (((g : Matrix (Fin N) (Fin N) ℂ) * sgnSwap i k) i i)
  rw [mul_sgnSwap_apply, Complex.normSq_neg]

/-- The rows of a unitary matrix are unit vectors. -/
theorem row_sum (g : SUN N) (i : Fin N) : ∑ k, Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i k) = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have e : ∀ k, (g : Matrix (Fin N) (Fin N) ℂ) i k * star (g : Matrix (Fin N) (Fin N) ℂ) k i =
      (Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i k) : ℂ) := fun k => by
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj]
  simp only [e] at h
  exact_mod_cast h

theorem cont_normSq (a b : Fin N) : Continuous fun g : SUN N => Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) a b) :=
  Complex.continuous_normSq.comp (cont_entry a b)

/-- **`∫ |g_ii|² = 1/N`.** -/
theorem diag_moment (i : Fin N) : (N : ℝ) * ∫ g, Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i i) ∂(sunHaar N) = 1 := by
  have h1 : ∫ g, ∑ k, Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i k) ∂(sunHaar N) = 1 := by
    simp only [row_sum]; simp
  rw [integral_finsetSum _ fun k _ => (cont_normSq i k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)] at h1
  simp only [col_eq] at h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact h1

/-- **The second moment of the trace on `SU(N)`**: `∫ |tr g|² = 1`, `N ≥ 1`. -/
theorem trace_moment (hN : 1 ≤ N) : ∫ g, Complex.normSq (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)) ∂(sunHaar N) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have e : ∀ g : SUN N, ((Complex.normSq (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)) : ℝ) : ℂ) =
      ∑ a, ∑ b, (g : Matrix (Fin N) (Fin N) ℂ) a a * star ((g : Matrix (Fin N) (Fin N) ℂ) b b) := fun g => by
    rw [← Complex.mul_conj, Matrix.trace, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    rfl
  have hc : ∀ a b : Fin N, Continuous fun g : SUN N => (g : Matrix (Fin N) (Fin N) ℂ) a a * star ((g : Matrix (Fin N) (Fin N) ℂ) b b) :=
    fun a b => (cont_entry a a).mul ((cont_entry b b).star)
  have h : ((∫ g, Complex.normSq (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)) ∂(sunHaar N) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => intC (hc a b)]
    have h2 : ∀ a : Fin N, ∫ g, ∑ b, (g : Matrix (Fin N) (Fin N) ℂ) a a * star ((g : Matrix (Fin N) (Fin N) ℂ) b b) ∂(sunHaar N) =
        ((1 / N : ℝ) : ℂ) := fun a => by
      rw [integral_finsetSum _ fun b _ => intC (hc a b), Finset.sum_eq_single a (fun b _ hb => offdiag_zero (Ne.symm hb)) (by simp)]
      have h3 : ∀ g : SUN N, (g : Matrix (Fin N) (Fin N) ℂ) a a * star ((g : Matrix (Fin N) (Fin N) ℂ) a a) =
          ((Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) a a) : ℝ) : ℂ) := fun g => by rw [Complex.star_def, Complex.mul_conj]
      simp only [h3]
      rw [integral_complex_ofReal]
      congr 1
      have := diag_moment (N := N) a
      field_simp
      linarith
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  exact_mod_cast h

end haar

/-! ## The centre -/

section centre

variable {N : ℕ}

open Real

/-- The normalised trace and its real part. -/
def tN (g : SUN N) : ℂ := Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ) / (N : ℂ)
def xN (g : SUN N) : ℝ := (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / N

theorem xN_eq (g : SUN N) : xN g = (tN g).re := by
  unfold xN tN
  rw [Complex.div_natCast_re]

theorem norm_entry_le (g : SUN N) (i k : Fin N) : ‖(g : Matrix (Fin N) (Fin N) ℂ) i k‖ ≤ 1 := by
  have h1 : Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i k) ≤ 1 := by
    rw [← row_sum g i]
    exact Finset.single_le_sum (f := fun k => Complex.normSq ((g : Matrix (Fin N) (Fin N) ℂ) i k)) (fun j _ => Complex.normSq_nonneg _)
      (Finset.mem_univ k)
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg ((g : Matrix (Fin N) (Fin N) ℂ) i k)]

theorem norm_tN_le (hN : 1 ≤ N) (g : SUN N) : ‖tN g‖ ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold tN
  rw [norm_div, Complex.norm_natCast, div_le_one hN0, Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_entry_le g i i
  simpa using this

theorem abs_xN_le (hN : 1 ≤ N) (g : SUN N) : |xN g| ≤ 1 := by
  rw [xN_eq]; exact (Complex.abs_re_le_norm _).trans (norm_tN_le hN g)

/-- The generator of the centre. -/
def zN (N : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / N)

theorem zN_prim (hN : 1 ≤ N) : IsPrimitiveRoot (zN N) N := Complex.isPrimitiveRoot_exp N (by omega)

theorem norm_zN_pow (hN : 1 ≤ N) (k : ℕ) : ‖zN N ^ k‖ = 1 := by
  rw [norm_pow, (zN_prim hN).norm'_eq_one (by omega), one_pow]

/-- **The centre element `ζ^k I`.** -/
def ck (hN : 1 ≤ N) (k : ℕ) : SUN N := ⟨zN N ^ k • 1, by
  have h1 := norm_zN_pow hN k
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  refine ⟨?_, by rw [← pow_mul, mul_comm, pow_mul, (zN_prim hN).pow_eq_one, one_pow]⟩
  have h2 : zN N ^ k * star (zN N ^ k) = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  rw [h2, one_smul]⟩

theorem tN_ck (hN : 1 ≤ N) (k : ℕ) (g : SUN N) : tN (ck hN k * g) = zN N ^ k * tN g := by
  unfold tN
  show Matrix.trace ((zN N ^ k • 1 : Matrix (Fin N) (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ)) / (N : ℂ) = _
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem cont_tN : Continuous fun g : SUN N => tN g :=
  (continuous_finsetSum _ fun i _ => cont_entry i i).div_const _

theorem cont_xN : Continuous fun g : SUN N => xN g :=
  (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => cont_entry (N := N) i i)).div_const _

/-- **Averaging over the centre**: for `F` that the centre does not see, `∫ F G = ∫ F · (1/N) Σ_k G(ζ^k g)`. -/
theorem sym_int (hN : 1 ≤ N) {F G : SUN N → ℝ} (hF : Continuous F) (hG : Continuous G) (hinv : ∀ k g, F (ck hN k * g) = F g) :
    ∫ g, F g * G g ∂(sunHaar N) = ∫ g, F g * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, G (ck hN k * g)) ∂(sunHaar N) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have cG : ∀ k, Continuous fun g => G (ck hN k * g) := fun k => hG.comp (continuous_const.mul continuous_id)
  have each : ∀ k, ∫ g, F g * G (ck hN k * g) ∂(sunHaar N) = ∫ g, F g * G g ∂(sunHaar N) := fun k => by
    rw [← integral_mul_left_eq_self (μ := sunHaar N) (fun g => F g * G g) (ck hN k)]
    simp only [hinv]
  have e : ∀ g, F g * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, G (ck hN k * g)) = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, F g * G (ck hN k * g) :=
    fun g => by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1; funext k; ring
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_sunHaarN (F := fun g => F g * G (ck hN k * g)) (hF.mul (cG k))]
  simp only [each, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- The plaquettes through a link, as complex numbers: a list of staples and the middle of two more. -/
def stapleC (l : List (SUN N)) (a b g : SUN N) : ℂ := (l.map fun s => tN (g * s)).sum + (tN (g * a) + tN (g * b)) / 2
def stapleR (l : List (SUN N)) (a b g : SUN N) : ℝ := (l.map fun s => xN (g * s)).sum + (xN (g * a) + xN (g * b)) / 2

theorem stapleR_eq (l : List (SUN N)) (a b g : SUN N) : stapleR l a b g = (stapleC l a b g).re := by
  have h : ∀ l : List (SUN N), (l.map fun s => xN (g * s)).sum = ((l.map fun s => tN (g * s)).sum).re := fun l => by
    induction l with
    | nil => simp
    | cons s l ih => simp only [List.map_cons, List.sum_cons, Complex.add_re]; rw [ih, xN_eq]
  unfold stapleR stapleC
  rw [h, Complex.add_re, Complex.div_ofNat_re, Complex.add_re, xN_eq, xN_eq]

theorem stapleC_ck (hN : 1 ≤ N) (l : List (SUN N)) (a b : SUN N) (k : ℕ) (g : SUN N) :
    stapleC l a b (ck hN k * g) = zN N ^ k * stapleC l a b g := by
  have h : ∀ l : List (SUN N), (l.map fun s => tN (ck hN k * g * s)).sum = zN N ^ k * (l.map fun s => tN (g * s)).sum := fun l => by
    induction l with
    | nil => simp
    | cons s l ih => simp only [List.map_cons, List.sum_cons]; rw [ih, mul_assoc, tN_ck]; ring
  unfold stapleC
  rw [h, mul_assoc, mul_assoc, tN_ck, tN_ck]; ring

theorem norm_stapleC_le (hN : 1 ≤ N) (l : List (SUN N)) (hl : l.length ≤ 5) (a b g : SUN N) : ‖stapleC l a b g‖ ≤ 6 := by
  have h : ∀ l : List (SUN N), ‖(l.map fun s => tN (g * s)).sum‖ ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      exact (norm_add_le _ _).trans (by linarith [norm_tN_le hN (g * s)])
  have h1 := h l
  have h2 : (l.length : ℝ) ≤ 5 := by exact_mod_cast hl
  have h3 : ‖(tN (g * a) + tN (g * b)) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]
    have := (norm_add_le (tN (g * a)) (tN (g * b))).trans (add_le_add (norm_tN_le hN _) (norm_tN_le hN _))
    linarith
  unfold stapleC
  exact (norm_add_le _ _).trans (by linarith)

theorem cont_stapleR (l : List (SUN N)) (a b : SUN N) : Continuous (stapleR l a b) :=
  (continuous_list_sum _ fun _ _ => cont_xN.comp (continuous_id.mul continuous_const)).add
    (((cont_xN.comp (continuous_id.mul continuous_const)).add (cont_xN.comp (continuous_id.mul continuous_const))).div_const _)

/-- **The centre average of the tilt** lies in `[1, 1 + 36β²]` for `6β ≤ 1`: its first order cancels, `Σ_k ζ^k = 0`. -/
theorem avg_bounds (h2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h6 : 6 * β ≤ 1) (l : List (SUN N)) (hl : l.length ≤ 5) (a b g : SUN N) :
    1 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Real.exp (β * stapleR l a b (ck (by omega) k * g)) ∧
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Real.exp (β * stapleR l a b (ck (by omega) k * g)) ≤ 1 + 36 * β ^ 2 := by
  have hN : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set T := stapleC l a b g with hT
  have hTn := norm_stapleC_le hN l hl a b g
  set y : ℕ → ℝ := fun k => β * (zN N ^ k * T).re with hy
  have hyk : ∀ k, β * stapleR l a b (ck hN k * g) = y k := fun k => by
    rw [stapleR_eq, stapleC_ck]
  have hsum : ∑ k ∈ Finset.range N, y k = 0 := by
    have hz := (zN_prim hN).geom_sum_eq_zero (by omega)
    simp only [hy, ← Finset.mul_sum]
    rw [← Complex.re_sum, ← Finset.sum_mul, hz, zero_mul, Complex.zero_re, mul_zero]
  have hyb : ∀ k, |y k| ≤ 6 * β := fun k => by
    simp only [hy]
    rw [abs_mul, abs_of_nonneg hβ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hβ
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_zN_pow hN, one_mul]; exact hTn
  simp only [hyk]
  constructor
  · have := Finset.sum_le_sum (s := Finset.range N) fun k _ => Real.add_one_le_exp (y k)
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_add] at this
    rw [le_inv_mul_iff₀ hN0, mul_one]; exact this
  · have hk : ∀ k ∈ Finset.range N, Real.exp (y k) ≤ y k + (1 + 36 * β ^ 2) := fun k _ => by
      have h1 := Real.abs_exp_sub_one_sub_id_le ((hyb k).trans h6)
      have h2 : y k ^ 2 ≤ 36 * β ^ 2 := by
        have := sq_le_sq' (abs_le.1 (hyb k)).1 (abs_le.1 (hyb k)).2
        nlinarith
      have := (abs_le.1 h1).2
      linarith
    have := Finset.sum_le_sum hk
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_add] at this
    rw [inv_mul_le_iff₀ hN0]; exact this

/-- **The second moment of a plaquette under the tilt of six**, on `SU(N)`: at most `(1 + 36β²)/N²` of the mass. -/
theorem moment_N (h2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h6 : 6 * β ≤ 1) (l : List (SUN N)) (hl : l.length ≤ 5) (a b c : SUN N) :
    ∫ g, xN (g * c) ^ 2 * Real.exp (β * stapleR l a b g) ∂(sunHaar N) ≤
      (1 + 36 * β ^ 2) / (N : ℝ) ^ 2 * ∫ g, Real.exp (β * stapleR l a b g) ∂(sunHaar N) := by
  have hN : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have cS := cont_stapleR l a b
  have cE : Continuous fun g => Real.exp (β * stapleR l a b g) := Real.continuous_exp.comp (continuous_const.mul cS)
  have cT : Continuous fun g : SUN N => Complex.normSq (tN (g * c)) := Complex.continuous_normSq.comp (cont_tN.comp (continuous_id.mul continuous_const))
  have cA : Continuous fun g => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Real.exp (β * stapleR l a b (ck hN k * g)) :=
    continuous_const.mul (continuous_finsetSum _ fun k _ => cE.comp (continuous_const.mul continuous_id))
  -- the real part against the whole trace
  have s1 : ∫ g, xN (g * c) ^ 2 * Real.exp (β * stapleR l a b g) ∂(sunHaar N) ≤
      ∫ g, Complex.normSq (tN (g * c)) * Real.exp (β * stapleR l a b g) ∂(sunHaar N) := by
    refine integral_mono (integrable_sunHaarN (((cont_xN.comp (continuous_id.mul continuous_const)).pow 2).mul cE))
      (integrable_sunHaarN (cT.mul cE)) fun g => ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [xN_eq, sq]; exact Complex.re_sq_le_normSq _
  -- the centre does not see the whole trace
  have s2 := sym_int hN cT cE fun k g => by
    show Complex.normSq (tN (ck hN k * g * c)) = Complex.normSq (tN (g * c))
    rw [mul_assoc, tN_ck, Complex.normSq_mul, Complex.normSq_eq_norm_sq (zN N ^ k), norm_zN_pow hN, one_pow, one_mul]
  have s3 : ∫ g, Complex.normSq (tN (g * c)) * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Real.exp (β * stapleR l a b (ck hN k * g))) ∂(sunHaar N) ≤
      ∫ g, Complex.normSq (tN (g * c)) * (1 + 36 * β ^ 2) ∂(sunHaar N) :=
    integral_mono (integrable_sunHaarN (cT.mul cA)) (integrable_sunHaarN (cT.mul continuous_const)) fun g =>
      mul_le_mul_of_nonneg_left (avg_bounds h2 hβ h6 l hl a b g).2 (Complex.normSq_nonneg _)
  have s4 : ∫ g, Complex.normSq (tN (g * c)) ∂(sunHaar N) = 1 / (N : ℝ) ^ 2 := by
    rw [integral_mul_right_eq_self (μ := sunHaar N) (fun g => Complex.normSq (tN g)) c]
    have e : ∀ g : SUN N, Complex.normSq (tN g) = Complex.normSq (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)) / (N : ℝ) ^ 2 := fun g => by
      unfold tN; rw [Complex.normSq_div, Complex.normSq_natCast]; ring
    simp only [e]
    rw [integral_div, trace_moment hN]
  have s5 : 1 ≤ ∫ g, Real.exp (β * stapleR l a b g) ∂(sunHaar N) := by
    have h := sym_int hN continuous_const cE (F := fun _ => (1 : ℝ)) fun _ _ => rfl
    simp only [one_mul] at h
    rw [h]
    have := integral_mono (integrable_const (1 : ℝ)) (integrable_sunHaarN cA) fun g => (avg_bounds h2 hβ h6 l hl a b g).1
    simpa using this
  rw [s2] at s1
  rw [integral_mul_const, s4] at s3
  have hV : 0 ≤ (1 + 36 * β ^ 2) / (N : ℝ) ^ 2 := by positivity
  calc _ ≤ _ := s1.trans s3
    _ = (1 + 36 * β ^ 2) / (N : ℝ) ^ 2 * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s5 hV

end centre

/-! ## The influence of Wilson's plaquette on `SU(N)` -/

section influence

open Real RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge

variable {N : ℕ}

theorem wilsonN_w {β : ℝ} (hβ : 0 ≤ β) (g : SUN N) : (wilson N hβ).w g = Real.exp (-β) * Real.exp (β * xN g) := by
  show Real.exp (-(β * plaq N g)) = _
  rw [← Real.exp_add]; congr 1; unfold plaq xN; ring

theorem wilsonN_prod {β : ℝ} (hβ : 0 ≤ β) (l : List (SUN N)) (a g : SUN N) :
    (wilson N hβ).w (g * a) * (l.map fun s => (wilson N hβ).w (g * s)).prod =
      Real.exp (-β) ^ (l.length + 1) * Real.exp (β * ((l.map fun s => xN (g * s)).sum + xN (g * a))) := by
  have h : (l.map fun s => (wilson N hβ).w (g * s)).prod =
      Real.exp (-β) ^ l.length * Real.exp (β * (l.map fun s => xN (g * s)).sum) := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
      rw [ih, wilsonN_w, mul_add β, Real.exp_add]; ring
  rw [h, wilsonN_w, mul_add β, Real.exp_add]; ring

/-- **The influence of Wilson's plaquette on `SU(N)`, `N ≥ 2`**: at most `β cosh(2β) √(1 + 36β²)/N` for `6β ≤ 1`. -/
theorem wilsonN_infl (h2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h6 : 6 * β ≤ 1) :
    Infl (wilson N hβ) (β * Real.cosh (2 * β) * Real.sqrt (1 + 36 * β ^ 2) / N) := by
  have hN : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  intro l hl a b φ d hφ hd
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  obtain ⟨c₀, hc₀⟩ := exists_range hφ hd
  have cS := cont_stapleR l a b
  set σ : SUN N → ℝ := fun g => Real.exp (β * stapleR l a b g) with hσ
  have cσ : Continuous σ := Real.continuous_exp.comp (continuous_const.mul cS)
  have cxa : Continuous fun g : SUN N => xN (g * a) := cont_xN.comp (continuous_id.mul continuous_const)
  have cxb : Continuous fun g : SUN N => xN (g * b) := cont_xN.comp (continuous_id.mul continuous_const)
  set h : SUN N → ℝ := fun g => β / 2 * (xN (g * a) - xN (g * b)) with hh
  have ch : Continuous h := continuous_const.mul (cxa.sub cxb)
  have hk : Real.exp (-β) ^ (l.length + 1) ≠ 0 := (pow_pos (Real.exp_pos _) _).ne'
  have e1 : (fun g => (wilson N hβ).w (g * a) * (l.map fun s => (wilson N hβ).w (g * s)).prod) =
      fun g => Real.exp (-β) ^ (l.length + 1) * (σ g * Real.exp (h g)) := funext fun g => by
    rw [wilsonN_prod]
    simp only [hσ, hh]
    rw [← Real.exp_add]; congr 2; unfold stapleR; ring
  have e2 : (fun g => (wilson N hβ).w (g * b) * (l.map fun s => (wilson N hβ).w (g * s)).prod) =
      fun g => Real.exp (-β) ^ (l.length + 1) * (σ g * Real.exp (-h g)) := funext fun g => by
    rw [wilsonN_prod]
    simp only [hσ, hh]
    rw [← Real.exp_add]; congr 2; unfold stapleR; ring
  rw [e1, e2, mean_const_mul _ _ _ hk, mean_const_mul _ _ _ hk]
  have hB : ∀ g, |h g| ≤ β := fun g => by
    have h1 := abs_le.1 (abs_xN_le hN (g * a))
    have h2 := abs_le.1 (abs_xN_le hN (g * b))
    simp only [hh]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β / 2)]
    have h3 : |xN (g * a) - xN (g * b)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  set V := (1 + 36 * β ^ 2) / (N : ℝ) ^ 2 with hV
  have hv : ∫ g, h g ^ 2 * σ g ∂(sunHaar N) ≤ β ^ 2 * V * ∫ g, σ g ∂(sunHaar N) := by
    have h1 : ∫ g, h g ^ 2 * σ g ∂(sunHaar N) ≤
        ∫ g, (β ^ 2 / 2 * (xN (g * a) ^ 2 * σ g) + β ^ 2 / 2 * (xN (g * b) ^ 2 * σ g)) ∂(sunHaar N) := by
      refine integral_mono (integrable_sunHaarN ((ch.pow 2).mul cσ))
        (integrable_sunHaarN ((continuous_const.mul ((cxa.pow 2).mul cσ)).add (continuous_const.mul ((cxb.pow 2).mul cσ)))) fun g => ?_
      show h g ^ 2 * σ g ≤ β ^ 2 / 2 * (xN (g * a) ^ 2 * σ g) + β ^ 2 / 2 * (xN (g * b) ^ 2 * σ g)
      have h2 : h g ^ 2 ≤ β ^ 2 / 2 * xN (g * a) ^ 2 + β ^ 2 / 2 * xN (g * b) ^ 2 := by
        simp only [hh]
        nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg (xN (g * a) + xN (g * b)))]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (β * stapleR l a b g)).le
      calc _ ≤ _ := h3
        _ = _ := by simp only [hσ]; ring
    rw [integral_add (integrable_sunHaarN (F := fun g => β ^ 2 / 2 * (xN (g * a) ^ 2 * σ g)) (continuous_const.mul ((cxa.pow 2).mul cσ)))
      (integrable_sunHaarN (F := fun g => β ^ 2 / 2 * (xN (g * b) ^ 2 * σ g)) (continuous_const.mul ((cxb.pow 2).mul cσ))),
      integral_const_mul, integral_const_mul] at h1
    have m2 := mul_le_mul_of_nonneg_left (moment_N h2 hβ h6 l hl a b a) (by positivity : 0 ≤ β ^ 2 / 2)
    have m3 := mul_le_mul_of_nonneg_left (moment_N h2 hβ h6 l hl a b b) (by positivity : 0 ≤ β ^ 2 / 2)
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add m2 m3
      _ = _ := by simp only [hσ, hV]; ring
  have hV0 : 0 ≤ V := by positivity
  have ht := tilt_l2 (sunHaar N) cσ (fun g => Real.exp_pos _) ch hφ hB hd0 hc₀ (mul_nonneg (sq_nonneg β) hV0) hv
  refine ht.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ, hV, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hN0.le]
  ring

end influence

/-! ## The gap -/

section gap

open Real RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge

/-- **The mass gap of the four-dimensional `SU(N)` lattice theory, uniform in the volume**, for `N ≥ 2` and `6β ≤ 1` with
`14 β cosh(2β) √(1 + 36β²) < N`. -/
theorem uniformGap_centre {N : ℕ} (h2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h6 : 6 * β ≤ 1)
    (h : 14 * (β * Real.cosh (2 * β) * Real.sqrt (1 + 36 * β ^ 2)) < N) : UniformGap N β := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [← uniformGapW_wilson_iff hβ]
  refine uniformGapW_of_infl _ (wilsonN_infl h2 hβ h6) ?_
  rw [← mul_div_assoc, div_lt_one hN0]; exact h

/-- **And the small box.** -/
theorem smallBox_centre {N : ℕ} (h2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h6 : 6 * β ≤ 1)
    (h : 14 * (β * Real.cosh (2 * β) * Real.sqrt (1 + 36 * β ^ 2)) < N) : RH.OneBox.SmallBox N β := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine smallBox_of_infl hβ (wilsonN_infl h2 hβ h6) ?_
  rw [← mul_div_assoc, div_lt_one hN0]; exact h

theorem cosh_le_of {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (ha : a ^ 2 / 2 < 1) : Real.cosh x ≤ 1 / (1 - a ^ 2 / 2) := by
  refine (Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxa)]; exact hxa)).trans
    ((Real.cosh_le_exp_half_sq a).trans (Real.exp_bound_div_one_sub_of_interval (by positivity) ha))

/-- `14 β cosh(2β) √(1 + 36β²) < 3` at `β ≤ 3/20`. -/
theorem crit_three {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3 / 20) : 14 * (β * Real.cosh (2 * β) * Real.sqrt (1 + 36 * β ^ 2)) < 3 := by
  have h1 : Real.cosh (2 * β) ≤ 1 / (1 - (3 / 10) ^ 2 / 2) := cosh_le_of (by positivity) (by linarith) (by norm_num)
  have h2 : Real.sqrt (1 + 36 * β ^ 2) ≤ 13454 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have h3 : β * Real.cosh (2 * β) ≤ 3 / 20 * (1 / (1 - (3 / 10) ^ 2 / 2)) := mul_le_mul h h1 (Real.cosh_pos _).le (by norm_num)
  calc 14 * (β * Real.cosh (2 * β) * Real.sqrt (1 + 36 * β ^ 2)) ≤ 14 * (3 / 20 * (1 / (1 - (3 / 10) ^ 2 / 2)) * (13454 / 10000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
    _ < 3 := by norm_num

/-- `14 β cosh(2β) √(1 + 36β²) < 4` at `β ≤ 1/6`. -/
theorem crit_four {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 6) : 14 * (β * Real.cosh (2 * β) * Real.sqrt (1 + 36 * β ^ 2)) < 4 := by
  have h1 : Real.cosh (2 * β) ≤ 1 / (1 - (1 / 3) ^ 2 / 2) := cosh_le_of (by positivity) (by linarith) (by norm_num)
  have h2 : Real.sqrt (1 + 36 * β ^ 2) ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have h3 : β * Real.cosh (2 * β) ≤ 1 / 6 * (1 / (1 - (1 / 3) ^ 2 / 2)) := mul_le_mul h h1 (Real.cosh_pos _).le (by norm_num)
  calc 14 * (β * Real.cosh (2 * β) * Real.sqrt (1 + 36 * β ^ 2)) ≤ 14 * (1 / 6 * (1 / (1 - (1 / 3) ^ 2 / 2)) * (14143 / 10000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
    _ < 4 := by norm_num

/-- **`SU(3)`: the gap and the box for `0 ≤ β ≤ 3/20`.** -/
theorem uniformGap_three_twentieths {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3 / 20) : UniformGap 3 β :=
  uniformGap_centre (by norm_num) hβ (by linarith) (by exact_mod_cast crit_three hβ h)

theorem smallBox_three_twentieths {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3 / 20) : RH.OneBox.SmallBox 3 β :=
  smallBox_centre (by norm_num) hβ (by linarith) (by exact_mod_cast crit_three hβ h)

/-- **Every `SU(N)` with `N ≥ 4`, even `N` included: the gap and the box for `0 ≤ β ≤ 1/6`.** -/
theorem uniformGap_sixth {N : ℕ} (h4 : 4 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 6) : UniformGap N β :=
  uniformGap_centre (by omega) hβ (by linarith) ((crit_four hβ h).trans_le (by exact_mod_cast h4))

theorem smallBox_sixth {N : ℕ} (h4 : 4 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 6) : RH.OneBox.SmallBox N β :=
  smallBox_centre (by omega) hβ (by linarith) ((crit_four hβ h).trans_le (by exact_mod_cast h4))

end gap

end RH.SU3Floor

end

#print axioms RH.SU3Floor.trace_moment
#print axioms RH.SU3Floor.moment_N
#print axioms RH.SU3Floor.wilsonN_infl
#print axioms RH.SU3Floor.uniformGap_centre
#print axioms RH.SU3Floor.uniformGap_three_twentieths
#print axioms RH.SU3Floor.uniformGap_sixth
#print axioms RH.SU3Floor.smallBox_sixth
