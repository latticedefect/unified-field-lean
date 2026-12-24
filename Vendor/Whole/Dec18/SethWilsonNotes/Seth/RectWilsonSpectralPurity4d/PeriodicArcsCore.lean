/- Module E0: Periodic-Arcs Spectral Purity & Thermal Covariance Bounds, 2x2 Multiplication Counterexample, and Splice Excision (`YMCentre.Spectral.PeriodicArcsCore`).
Scope: `clay_complete = false`; `0` Clay seams closed; pure Mathlib + `CoupledPurityDoubling4D`. -/
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.CoupledPurityDoubling4d.CoupledPurityDoubling4D
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.Set
-- PORT: the source project's lakefile sets this limit for every file
set_option maxHeartbeats 4000000
noncomputable section
namespace YMCentre.Spectral
abbrev PosSpectrum := YMCentre.IR.CoupledPurityDoubling4D.PosSpectrum
-- Part 1: Thermal trace-excess / vacuum-weight purity bounds
def PosSpectrum.weight (s : PosSpectrum) (N i : ℕ) : ℝ := s.lam i ^ N / s.Z N
lemma PosSpectrum.weight_nonneg (s : PosSpectrum) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) : 0 ≤ s.weight N i := div_nonneg (pow_nonneg (s.lam_nonneg i) N) (s.Z_pos hN).le
lemma PosSpectrum.summable_weight (s : PosSpectrum) {N : ℕ} (hN : 1 ≤ N) : Summable (s.weight N) := (s.summable_pow hN).div_const (s.Z N)
lemma PosSpectrum.tsum_weight (s : PosSpectrum) {N : ℕ} (hN : 1 ≤ N) : ∑' i : ℕ, s.weight N i = 1 := by change ∑' i : ℕ, s.lam i ^ N / s.Z N = 1; rw [tsum_div_const]; exact div_self (s.Z_pos hN).ne'
theorem PosSpectrum.purity_le_vacWeight (s : PosSpectrum) {N : ℕ} (hN : 1 ≤ N) : s.purity N ≤ s.weight N 0 := by
  have hZ : 0 < s.Z N := s.Z_pos hN
  have hZ2 : s.Z (2 * N) ≤ s.lam 0 ^ N * s.Z N := ((s.summable_pow (by omega)).tsum_le_tsum (fun i => by rw [two_mul, pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.lam_nonneg i) (s.lam_antitone (Nat.zero_le i)) N) (pow_nonneg (s.lam_nonneg i) N)) ((s.summable_pow hN).mul_left _)).trans_eq tsum_mul_left
  change s.Z (2 * N) / s.Z N ^ 2 ≤ s.lam 0 ^ N / s.Z N; rw [div_le_div_iff₀ (pow_pos hZ 2) hZ]; nlinarith
theorem PosSpectrum.excitedWeight_le_one_sub_purity (s : PosSpectrum) {N : ℕ} (hN : 1 ≤ N) : 1 - s.weight N 0 ≤ 1 - s.purity N := sub_le_sub_left (s.purity_le_vacWeight hN) 1
theorem PosSpectrum.tsum_excitedWeight (s : PosSpectrum) {N : ℕ} (hN : 1 ≤ N) : ∑' i : ℕ, s.weight N (i + 1) = 1 - s.weight N 0 := by have h0 := (s.summable_weight hN).tsum_eq_zero_add; rw [s.tsum_weight hN] at h0; linarith
lemma PosSpectrum.weight_zero_le_one (s : PosSpectrum) {N : ℕ} (hN : 1 ≤ N) : s.weight N 0 ≤ 1 := by have h := s.tsum_excitedWeight hN; have hnn : 0 ≤ ∑' i : ℕ, s.weight N (i + 1) := tsum_nonneg fun i => s.weight_nonneg hN (i + 1); linarith
-- Part 2: Exact both-arcs + thermal mixed L^2(μ) / L^∞ covariance bound
private lemma abs_tsum_le {f : ℕ → ℝ} (hf : Summable (fun i => |f i|)) : |∑' i, f i| ≤ ∑' i, |f i| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)
private lemma summable_of_abs {f : ℕ → ℝ} (hf : Summable (fun i => |f i|)) : Summable f := Summable.of_norm_bounded hf fun _ => (Real.norm_eq_abs _).le
private lemma tsum_succ_le {f : ℕ → ℝ} (hnn : ∀ i, 0 ≤ f i) (hf : Summable f) : ∑' i, f (i + 1) ≤ ∑' i, f i := by have h := hf.tsum_eq_zero_add; linarith [hnn 0]
private lemma sum_range_succ_le {f : ℕ → ℝ} (hnn : ∀ i, 0 ≤ f i) (hf : Summable f) (n : ℕ) : ∑ i ∈ Finset.range n, f (i + 1) ≤ ∑' i, f i := (((summable_nat_add_iff 1).mpr hf).sum_le_tsum (Finset.range n) fun _ _ => hnn _).trans (tsum_succ_le hnn hf)
private lemma tsum_mul_le_of_sq {a b : ℕ → ℝ} {X Y : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : Summable (fun i => a i ^ 2)) (hsb : Summable (fun i => b i ^ 2)) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : ∑' i, a i ^ 2 ≤ X ^ 2) (hY : ∑' i, b i ^ 2 ≤ Y ^ 2) :
    Summable (fun i => a i * b i) ∧ ∑' i, a i * b i ≤ X * Y := by
  have hsab : Summable (fun i => a i * b i) := Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (hb i)) (fun i => by nlinarith [sq_nonneg (a i - b i)]) ((hsa.add hsb).div_const 2)
  refine ⟨hsab, ?_⟩
  rcases hX0.eq_or_lt with rfl | hXp
  · have ha0 : ∀ i, a i = 0 := fun i => sq_eq_zero_iff.mp (le_antisymm ((hsa.le_tsum i fun _ _ => sq_nonneg _).trans (by simpa using hX)) (sq_nonneg _)); simp [ha0]
  · rcases hY0.eq_or_lt with rfl | hYp
    · have hb0 : ∀ i, b i = 0 := fun i => sq_eq_zero_iff.mp (le_antisymm ((hsb.le_tsum i fun _ _ => sq_nonneg _).trans (by simpa using hY)) (sq_nonneg _)); simp [hb0]
    · have hpt : ∀ i, a i * b i ≤ (Y / (2 * X)) * a i ^ 2 + (X / (2 * Y)) * b i ^ 2 := fun i => (by rw [← mul_le_mul_iff_left₀ (show 0 < 2 * X * Y by positivity)]; have hrhs : (2 * X * Y) * ((Y / (2 * X)) * a i ^ 2 + (X / (2 * Y)) * b i ^ 2) = Y ^ 2 * a i ^ 2 + X ^ 2 * b i ^ 2 := (by field_simp); nlinarith [sq_nonneg (Y * a i - X * b i)])
      have hle := hsab.tsum_le_tsum hpt ((hsa.mul_left _).add (hsb.mul_left _)); rw [Summable.tsum_add (hsa.mul_left _) (hsb.mul_left _), tsum_mul_left, tsum_mul_left] at hle
      have h1 := mul_le_mul_of_nonneg_left hX (show 0 ≤ Y / (2 * X) by positivity); have h2 := mul_le_mul_of_nonneg_left hY (show 0 ≤ X / (2 * Y) by positivity)
      have hsum : (Y / (2 * X)) * X ^ 2 + (X / (2 * Y)) * Y ^ 2 = X * Y := (by field_simp; ring); linarith
theorem PosSpectrum.periodic_cov_mixed_le (s : PosSpectrum) {N t : ℕ} (hN : 2 ≤ N) (ht1 : 1 ≤ t) (htN : t < N)
    (F G : ℕ → ℕ → ℝ) (hFsym : ∀ i j, F i j = F j i) (hGsym : ∀ i j, G i j = G j i)
    {MF MG LF LG : ℝ} (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG) (hLF0 : 0 ≤ LF) (hLG0 : 0 ≤ LG)
    (hFrow : ∀ i, Summable (fun j => F i j ^ 2) ∧ ∑' j, F i j ^ 2 ≤ MF ^ 2) (hGrow : ∀ i, Summable (fun j => G i j ^ 2) ∧ ∑' j, G i j ^ 2 ≤ MG ^ 2)
    (hFL2 : ∑' i, s.weight N i * (∑' j, F i j ^ 2) ≤ LF ^ 2) (hGL2 : ∑' i, s.weight N i * (∑' j, G i j ^ 2) ≤ LG ^ 2)
    (hF0 : ∑' i, s.weight N i * F i i = 0) (hG0 : ∑' i, s.weight N i * G i i = 0) :
    |∑' i, ∑' j, (s.lam i ^ t * s.lam j ^ (N - t) / s.Z N) * (F i j * G j i)| ≤
      ((s.lam 1 / s.lam 0) ^ t + (s.lam 1 / s.lam 0) ^ (N - t) + (1 - s.purity N) / s.purity N) * (LF * LG) + (1 - s.purity N) * (MF * MG) := by
  have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 2) hN; have hZ : 0 < s.Z N := s.Z_pos hN1
  have hw_nn := s.weight_nonneg hN1; have hp0 : 0 < s.weight N 0 := div_pos (pow_pos s.lam0_pos N) hZ
  have hp0_le := s.weight_zero_le_one hN1; have hP_pos := s.purity_pos hN1; have hP_le := s.purity_le_vacWeight hN1
  set r : ℝ := s.lam 1 / s.lam 0; have hr0 : 0 ≤ r := div_nonneg (s.lam_nonneg 1) s.lam0_pos.le
  have hFabs : ∀ i j, |F i j| ≤ MF := fun i j => abs_le_of_sq_le_sq (((hFrow i).1.le_tsum j fun _ _ => sq_nonneg _).trans (hFrow i).2) hMF0
  have hGabs : ∀ i j, |G i j| ≤ MG := fun i j => abs_le_of_sq_le_sq (((hGrow i).1.le_tsum j fun _ _ => sq_nonneg _).trans (hGrow i).2) hMG0
  let K (i j : ℕ) : ℝ := s.lam i ^ t * s.lam j ^ (N - t) / s.Z N; let T (i j : ℕ) : ℝ := K i j * (F i j * G j i)
  have hK_nn : ∀ i j, 0 ≤ K i j := fun i j => div_nonneg (mul_nonneg (pow_nonneg (s.lam_nonneg i) t) (pow_nonneg (s.lam_nonneg j) (N - t))) hZ.le
  have hTabs_le : ∀ i j, |T i j| ≤ ((MF * MG / s.Z N) * s.lam i ^ t) * s.lam j ^ (N - t) := fun i j => by
    rw [show |T i j| = K i j * (|F i j| * |G j i|) by dsimp only [T]; rw [abs_mul, abs_of_nonneg (hK_nn i j), abs_mul]]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hFabs i j) (hGabs j i) (abs_nonneg _) hMF0) (hK_nn i j)).trans_eq (by dsimp only [K]; ring)
  have hs_row_abs : ∀ i, Summable (fun j => |T i j|) := fun i => Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hTabs_le i) ((s.summable_pow (Nat.sub_pos_of_lt htN)).mul_left _)
  have hs_row : ∀ i, Summable (fun j => T i j) := fun i => summable_of_abs (hs_row_abs i)
  have hs_outer_abs : Summable (fun i => ∑' j, |T i j|) := Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
    (fun i => ((hs_row_abs i).tsum_le_tsum (hTabs_le i) ((s.summable_pow (Nat.sub_pos_of_lt htN)).mul_left _)).trans_eq
      (by rw [tsum_mul_left]; change ((MF * MG / s.Z N) * s.lam i ^ t) * s.Z (N - t) = _; ring))
    ((s.summable_pow ht1).mul_left ((MF * MG / s.Z N) * s.Z (N - t)))
  have hs_outer : Summable (fun i => ∑' j, T i j) := Summable.of_norm_bounded hs_outer_abs fun i => (by rw [Real.norm_eq_abs]; exact abs_tsum_le (hs_row_abs i))
  have hs_col0_abs : Summable (fun i => |T (i + 1) 0|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => (hs_row_abs (i + 1)).le_tsum 0 fun _ _ => abs_nonneg _) ((summable_nat_add_iff 1).mpr hs_outer_abs)
  have hs_exc_abs : Summable (fun i => ∑' j, |T (i + 1) (j + 1)|) := Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun i => tsum_succ_le (fun _ => abs_nonneg _) (hs_row_abs (i + 1))) ((summable_nat_add_iff 1).mpr hs_outer_abs)
  have hs_exc : Summable (fun i => ∑' j, T (i + 1) (j + 1)) := Summable.of_norm_bounded hs_exc_abs fun i => (by rw [Real.norm_eq_abs]; exact abs_tsum_le ((summable_nat_add_iff 1).mpr (hs_row_abs (i + 1))))
  have hsplit : ∑' i, ∑' j, T i j = T 0 0 + (∑' j, T 0 (j + 1)) + (∑' i, T (i + 1) 0) + (∑' i, ∑' j, T (i + 1) (j + 1)) := by
    rw [hs_outer.tsum_eq_zero_add, (hs_row 0).tsum_eq_zero_add, show (fun i => ∑' j, T (i + 1) j) = fun i => T (i + 1) 0 + ∑' j, T (i + 1) (j + 1) from funext fun i => (hs_row (i + 1)).tsum_eq_zero_add, Summable.tsum_add (summable_of_abs hs_col0_abs) hs_exc]; ring
  have htri : |∑' i, ∑' j, T i j| ≤ |T 0 0| + |∑' j, T 0 (j + 1)| + |∑' i, T (i + 1) 0| + |∑' i, ∑' j, T (i + 1) (j + 1)| := (by rw [hsplit]; linarith [abs_add_le (T 0 0 + ∑' j, T 0 (j + 1) + ∑' i, T (i + 1) 0) (∑' i, ∑' j, T (i + 1) (j + 1)), abs_add_le (T 0 0 + ∑' j, T 0 (j + 1)) (∑' i, T (i + 1) 0), abs_add_le (T 0 0) (∑' j, T 0 (j + 1))])
  -- Term 1: (0, 0) diagonal term via centering + Cauchy-Schwarz
  have hdiag : ∀ (A : ℕ → ℕ → ℝ) (MA LA : ℝ), 0 ≤ MA → 0 ≤ LA → (∀ i, Summable (fun j => A i j ^ 2) ∧ ∑' j, A i j ^ 2 ≤ MA ^ 2) →
      (∑' i, s.weight N i * (∑' j, A i j ^ 2) ≤ LA ^ 2) → (∑' i, s.weight N i * A i i = 0) → |s.weight N 0 * A 0 0| ≤ Real.sqrt (1 - s.weight N 0) * LA := by
    intro A MA LA hMA0 hLA0 hArow hAL2 hA0
    have hsAL2 : Summable (fun i => s.weight N i * (∑' j, A i j ^ 2)) := Summable.of_nonneg_of_le (fun i => mul_nonneg (hw_nn i) (tsum_nonneg fun _ => sq_nonneg _)) (fun i => mul_le_mul_of_nonneg_left (hArow i).2 (hw_nn i)) ((s.summable_weight hN1).mul_right _)
    have hsAd_abs : Summable (fun i => s.weight N i * |A i i|) := Summable.of_nonneg_of_le (fun i => mul_nonneg (hw_nn i) (abs_nonneg _)) (fun i => mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq (((hArow i).1.le_tsum i fun _ _ => sq_nonneg _).trans (hArow i).2) hMA0) (hw_nn i)) ((s.summable_weight hN1).mul_right _)
    have hsAd : Summable (fun i => s.weight N i * A i i) := Summable.of_norm_bounded hsAd_abs fun i => (by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn i)])
    have heq0 : s.weight N 0 * A 0 0 = -(∑' i, s.weight N (i + 1) * A (i + 1) (i + 1)) := (by have h := hsAd.tsum_eq_zero_add; linarith)
    have habs : |s.weight N 0 * A 0 0| ≤ ∑' i, s.weight N (i + 1) * |A (i + 1) (i + 1)| := (by rw [heq0, abs_neg]; simpa only [abs_mul, abs_of_nonneg (hw_nn _)] using abs_tsum_le (f := fun i => s.weight N (i + 1) * A (i + 1) (i + 1)) (by simpa only [abs_mul, abs_of_nonneg (hw_nn _)] using (summable_nat_add_iff 1).mpr hsAd_abs))
    have hble : ∀ i, (Real.sqrt (s.weight N (i + 1)) * |A (i + 1) (i + 1)|) ^ 2 ≤ s.weight N (i + 1) * (∑' j, A (i + 1) j ^ 2) := fun i => (by rw [mul_pow, Real.sq_sqrt (hw_nn _), sq_abs]; exact mul_le_mul_of_nonneg_left ((hArow (i + 1)).1.le_tsum (i + 1) fun _ _ => sq_nonneg _) (hw_nn _))
    have hsb := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hble ((summable_nat_add_iff 1).mpr hsAL2)
    have hcs := tsum_mul_le_of_sq (a := fun i => Real.sqrt (s.weight N (i + 1))) (b := fun i => Real.sqrt (s.weight N (i + 1)) * |A (i + 1) (i + 1)|) (X := Real.sqrt (1 - s.weight N 0)) (fun _ => Real.sqrt_nonneg _) (fun _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (by simpa [Real.sq_sqrt (hw_nn _)] using (summable_nat_add_iff 1).mpr (s.summable_weight hN1)) hsb (Real.sqrt_nonneg _) hLA0
      (by simp [Real.sq_sqrt (hw_nn _), s.tsum_excitedWeight hN1, Real.sq_sqrt (sub_nonneg.mpr hp0_le)]) ((hsb.tsum_le_tsum hble ((summable_nat_add_iff 1).mpr hsAL2)).trans ((tsum_succ_le (fun i => mul_nonneg (hw_nn i) (tsum_nonneg fun _ => sq_nonneg _)) hsAL2).trans hAL2))
    exact habs.trans (by simpa only [← mul_assoc, Real.mul_self_sqrt (hw_nn _)] using hcs.2)
  have hT00 : |T 0 0| ≤ ((1 - s.purity N) / s.purity N) * (LF * LG) := by
    have hK00 : K 0 0 = s.weight N 0 := (by dsimp only [K, PosSpectrum.weight]; rw [← pow_add, Nat.add_sub_of_le htN.le])
    have hEq : |T 0 0| = |s.weight N 0 * F 0 0| * |s.weight N 0 * G 0 0| / s.weight N 0 := (by simp only [T, hK00, abs_mul, abs_of_nonneg hp0.le]; field_simp)
    have hmul := mul_le_mul (hdiag F MF LF hMF0 hLF0 hFrow hFL2 hF0) (hdiag G MG LG hMG0 hLG0 hGrow hGL2 hG0) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hLF0)
    have hstep : |T 0 0| ≤ ((1 - s.weight N 0) / s.weight N 0) * (LF * LG) := by
      rw [hEq]; refine (div_le_div_of_nonneg_right hmul hp0.le).trans_eq ?_
      rw [show (Real.sqrt (1 - s.weight N 0) * LF) * (Real.sqrt (1 - s.weight N 0) * LG) = (Real.sqrt (1 - s.weight N 0) * Real.sqrt (1 - s.weight N 0)) * (LF * LG) by ring, Real.mul_self_sqrt (sub_nonneg.mpr hp0_le), mul_div_right_comm]
    exact hstep.trans (mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ hp0 hP_pos]; nlinarith) (mul_nonneg hLF0 hLG0))
  -- Terms 2 & 3: return arc (0, j+1) and forward arc (i+1, 0) via shared row-0 Cauchy-Schwarz
  have hrow0 : Summable (fun k => s.weight N 0 * (|F 0 (k + 1)| * |G 0 (k + 1)|)) ∧ ∑' k, s.weight N 0 * (|F 0 (k + 1)| * |G 0 (k + 1)|) ≤ LF * LG := by
    have hsFL2 : Summable (fun i => s.weight N i * (∑' j, F i j ^ 2)) := Summable.of_nonneg_of_le (fun i => mul_nonneg (hw_nn i) (tsum_nonneg fun _ => sq_nonneg _)) (fun i => mul_le_mul_of_nonneg_left (hFrow i).2 (hw_nn i)) ((s.summable_weight hN1).mul_right _)
    have hsGL2 : Summable (fun i => s.weight N i * (∑' j, G i j ^ 2)) := Summable.of_nonneg_of_le (fun i => mul_nonneg (hw_nn i) (tsum_nonneg fun _ => sq_nonneg _)) (fun i => mul_le_mul_of_nonneg_left (hGrow i).2 (hw_nn i)) ((s.summable_weight hN1).mul_right _)
    have hcs := tsum_mul_le_of_sq (a := fun k => Real.sqrt (s.weight N 0) * |F 0 (k + 1)|) (b := fun k => Real.sqrt (s.weight N 0) * |G 0 (k + 1)|)
      (fun _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (fun _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (by simpa [mul_pow, Real.sq_sqrt hp0.le, sq_abs] using ((summable_nat_add_iff 1).mpr (hFrow 0).1).mul_left (s.weight N 0))
      (by simpa [mul_pow, Real.sq_sqrt hp0.le, sq_abs] using ((summable_nat_add_iff 1).mpr (hGrow 0).1).mul_left (s.weight N 0)) hLF0 hLG0
      (by simp only [mul_pow, Real.sq_sqrt hp0.le, sq_abs, tsum_mul_left]; exact (mul_le_mul_of_nonneg_left (tsum_succ_le (fun _ => sq_nonneg _) (hFrow 0).1) hp0.le).trans ((hsFL2.le_tsum 0 fun _ _ => mul_nonneg (hw_nn _) (tsum_nonneg fun _ => sq_nonneg _)).trans hFL2))
      (by simp only [mul_pow, Real.sq_sqrt hp0.le, sq_abs, tsum_mul_left]; exact (mul_le_mul_of_nonneg_left (tsum_succ_le (fun _ => sq_nonneg _) (hGrow 0).1) hp0.le).trans ((hsGL2.le_tsum 0 fun _ _ => mul_nonneg (hw_nn _) (tsum_nonneg fun _ => sq_nonneg _)).trans hGL2))
    have hfun : (fun k => (Real.sqrt (s.weight N 0) * |F 0 (k + 1)|) * (Real.sqrt (s.weight N 0) * |G 0 (k + 1)|)) = fun k => s.weight N 0 * (|F 0 (k + 1)| * |G 0 (k + 1)|) := funext fun k => by rw [show (Real.sqrt (s.weight N 0) * |F 0 (k + 1)|) * (Real.sqrt (s.weight N 0) * |G 0 (k + 1)|) = (Real.sqrt (s.weight N 0) * Real.sqrt (s.weight N 0)) * (|F 0 (k + 1)| * |G 0 (k + 1)|) by ring, Real.mul_self_sqrt hp0.le]
    rwa [hfun] at hcs
  have hlam_succ : ∀ k, s.lam (k + 1) ≤ r * s.lam 0 := fun k => (by dsimp only [r]; rw [div_mul_cancel₀ _ s.lam0_pos.ne']; exact s.lam_antitone (Nat.succ_le_succ (Nat.zero_le k)))
  have hT0j : |∑' j, T 0 (j + 1)| ≤ r ^ (N - t) * (LF * LG) := by
    have hpt : ∀ j, |T 0 (j + 1)| ≤ r ^ (N - t) * (s.weight N 0 * (|F 0 (j + 1)| * |G 0 (j + 1)|)) := fun j => by
      have hK : K 0 (j + 1) ≤ r ^ (N - t) * s.weight N 0 := by
        have hp := pow_le_pow_left₀ (s.lam_nonneg (j + 1)) (hlam_succ j) (N - t); rw [mul_pow] at hp
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (pow_nonneg s.lam0_pos.le t)) hZ.le).trans_eq ?_
        dsimp only [PosSpectrum.weight]; rw [show s.lam 0 ^ t * (r ^ (N - t) * s.lam 0 ^ (N - t)) = r ^ (N - t) * (s.lam 0 ^ t * s.lam 0 ^ (N - t)) by ring, ← pow_add, Nat.add_sub_of_le htN.le, mul_div_assoc]
      dsimp only [T]; rw [abs_mul, abs_of_nonneg (hK_nn 0 (j + 1)), abs_mul, hGsym (j + 1) 0]; exact (mul_le_mul_of_nonneg_right hK (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
    exact (abs_tsum_le ((summable_nat_add_iff 1).mpr (hs_row_abs 0))).trans ((((summable_nat_add_iff 1).mpr (hs_row_abs 0)).tsum_le_tsum hpt (hrow0.1.mul_left _)).trans (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hrow0.2 (pow_nonneg hr0 _)))
  have hTi0 : |∑' i, T (i + 1) 0| ≤ r ^ t * (LF * LG) := by
    have hpt : ∀ i, |T (i + 1) 0| ≤ r ^ t * (s.weight N 0 * (|F 0 (i + 1)| * |G 0 (i + 1)|)) := fun i => by
      have hK : K (i + 1) 0 ≤ r ^ t * s.weight N 0 := by
        have hp := pow_le_pow_left₀ (s.lam_nonneg (i + 1)) (hlam_succ i) t; rw [mul_pow] at hp
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (pow_nonneg s.lam0_pos.le (N - t))) hZ.le).trans_eq ?_
        dsimp only [PosSpectrum.weight]; rw [mul_assoc, ← pow_add, Nat.add_sub_of_le htN.le, mul_div_assoc]
      dsimp only [T]; rw [abs_mul, abs_of_nonneg (hK_nn (i + 1) 0), abs_mul, hFsym (i + 1) 0]; exact (mul_le_mul_of_nonneg_right hK (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
    exact (abs_tsum_le hs_col0_abs).trans ((hs_col0_abs.tsum_le_tsum hpt (hrow0.1.mul_left _)).trans (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hrow0.2 (pow_nonneg hr0 _)))
  -- Term 4: excited-to-excited thermal block (i+1, j+1) via weighted AM-GM + finite-range sum_comm
  have hTexc : |∑' i, ∑' j, T (i + 1) (j + 1)| ≤ (1 - s.purity N) * (MF * MG) := by
    rcases hMF0.eq_or_lt with rfl | hMFp
    · have h0 : ∀ i j, T (i + 1) (j + 1) = 0 := fun i j => (by simp [T, abs_nonpos_iff.mp (hFabs (i + 1) (j + 1))]); simp [h0]
    · rcases hMG0.eq_or_lt with rfl | hMGp
      · have h0 : ∀ i j, T (i + 1) (j + 1) = 0 := fun i j => (by simp [T, abs_nonpos_iff.mp (hGabs (j + 1) (i + 1))]); simp [h0]
      · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); set w1 : ℝ := (t : ℝ) / (N : ℝ); set w2 : ℝ := ((N - t : ℕ) : ℝ) / (N : ℝ)
        have hw1 : 0 ≤ w1 := div_nonneg (Nat.cast_nonneg _) hNR.le; have hw2 : 0 ≤ w2 := div_nonneg (Nat.cast_nonneg _) hNR.le
        have hw12 : w1 + w2 = 1 := (by dsimp only [w1, w2]; rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le htN.le, div_self hNR.ne'])
        have hNw1 : (N : ℝ) * w1 = (t : ℝ) := mul_div_cancel₀ _ hNR.ne'; have hNw2 : (N : ℝ) * w2 = ((N - t : ℕ) : ℝ) := mul_div_cancel₀ _ hNR.ne'
        have hK_amgm : ∀ i j, K i j ≤ w1 * s.weight N i + w2 * s.weight N j := fun i j => by
          have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (pow_nonneg (s.lam_nonneg i) N) (pow_nonneg (s.lam_nonneg j) N) hw12
          rw [← Real.rpow_natCast (s.lam i) N, ← Real.rpow_mul (s.lam_nonneg i), hNw1, Real.rpow_natCast, ← Real.rpow_natCast (s.lam j) N, ← Real.rpow_mul (s.lam_nonneg j), hNw2, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hgm
          simpa only [K, PosSpectrum.weight, add_div, mul_div_assoc] using div_le_div_of_nonneg_right hgm hZ.le
        set α : ℝ := MG / (2 * MF); set β : ℝ := MF / (2 * MG); have hα : 0 ≤ α := (by dsimp only [α]; positivity); have hβ : 0 ≤ β := (by dsimp only [β]; positivity)
        let B (u v : ℕ) : ℝ := s.weight N (u + 1) * (α * F (u + 1) (v + 1) ^ 2 + β * G (u + 1) (v + 1) ^ 2)
        have hblock : ∀ p q : ℕ, ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range q, B u v ≤ (1 - s.weight N 0) * (MF * MG) := fun p q => by
          have hrow : ∀ u, ∑ v ∈ Finset.range q, B u v ≤ s.weight N (u + 1) * (MF * MG) := fun u => by
            dsimp only [B]; rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hFsum := (sum_range_succ_le (fun _ => sq_nonneg _) (hFrow (u + 1)).1 q).trans (hFrow (u + 1)).2; have hGsum := (sum_range_succ_le (fun _ => sq_nonneg _) (hGrow (u + 1)).1 q).trans (hGrow (u + 1)).2
            have heq : α * MF ^ 2 + β * MG ^ 2 = MF * MG := (by dsimp only [α, β]; field_simp; ring)
            exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hFsum hα, mul_le_mul_of_nonneg_left hGsum hβ]) (hw_nn (u + 1))
          refine (Finset.sum_le_sum fun u _ => hrow u).trans ?_; rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by rw [← s.tsum_excitedWeight hN1]; exact ((summable_nat_add_iff 1).mpr (s.summable_weight hN1)).sum_le_tsum (Finset.range p) fun _ _ => hw_nn _) (by positivity)
        have hfin : ∀ n m : ℕ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, |T (i + 1) (j + 1)| ≤ (1 - s.weight N 0) * (MF * MG) := fun n m => by
          have hpt : ∀ i j, |T (i + 1) (j + 1)| ≤ w1 * B i j + w2 * B j i := fun i j => by
            have hfg : |F (i + 1) (j + 1)| * |G (j + 1) (i + 1)| ≤ α * F (i + 1) (j + 1) ^ 2 + β * G (j + 1) (i + 1) ^ 2 := (by rw [← mul_le_mul_iff_left₀ (show 0 < 2 * MF * MG by positivity)]; have hrhs : (2 * MF * MG) * (α * F (i + 1) (j + 1) ^ 2 + β * G (j + 1) (i + 1) ^ 2) = MG ^ 2 * F (i + 1) (j + 1) ^ 2 + MF ^ 2 * G (j + 1) (i + 1) ^ 2 := (by dsimp only [α, β]; field_simp); nlinarith [sq_nonneg (MG * |F (i + 1) (j + 1)| - MF * |G (j + 1) (i + 1)|), sq_abs (F (i + 1) (j + 1)), sq_abs (G (j + 1) (i + 1))])
            have h1 : |T (i + 1) (j + 1)| ≤ (w1 * s.weight N (i + 1) + w2 * s.weight N (j + 1)) * (α * F (i + 1) (j + 1) ^ 2 + β * G (j + 1) (i + 1) ^ 2) := (by dsimp only [T]; rw [abs_mul, abs_of_nonneg (hK_nn _ _), abs_mul]; exact mul_le_mul (hK_amgm (i + 1) (j + 1)) hfg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (mul_nonneg hw1 (hw_nn _)) (mul_nonneg hw2 (hw_nn _))))
            refine h1.trans_eq ?_; dsimp only [B]; rw [add_mul, mul_assoc, mul_assoc]; exact congrArg₂ (· + ·) (by rw [hGsym (j + 1) (i + 1)]) (by rw [hFsym (i + 1) (j + 1)])
          refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j).trans ?_; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range m) (f := fun i j => B j i)]
          have hwsum : w1 * ((1 - s.weight N 0) * (MF * MG)) + w2 * ((1 - s.weight N 0) * (MF * MG)) = (1 - s.weight N 0) * (MF * MG) := (by rw [← add_mul, hw12, one_mul])
          linarith [mul_le_mul_of_nonneg_left (hblock n m) hw1, mul_le_mul_of_nonneg_left (hblock m n) hw2]
        have hfin_n : ∀ n, ∑ i ∈ Finset.range n, ∑' j, |T (i + 1) (j + 1)| ≤ (1 - s.weight N 0) * (MF * MG) := fun n => le_of_tendsto (tendsto_finsetSum (Finset.range n) fun i _ => ((summable_nat_add_iff 1).mpr (hs_row_abs (i + 1))).hasSum.tendsto_sum_nat) (Filter.Eventually.of_forall fun m => hfin n m)
        have h_abs : ∑' i, ∑' j, |T (i + 1) (j + 1)| ≤ (1 - s.weight N 0) * (MF * MG) := le_of_tendsto hs_exc_abs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hfin_n)
        have hs_exc_norm : Summable (fun i => |∑' j, T (i + 1) (j + 1)|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => abs_tsum_le ((summable_nat_add_iff 1).mpr (hs_row_abs (i + 1)))) hs_exc_abs
        exact ((abs_tsum_le hs_exc_norm).trans (hs_exc_norm.tsum_le_tsum (fun i => abs_tsum_le ((summable_nat_add_iff 1).mpr (hs_row_abs (i + 1)))) hs_exc_abs)).trans (h_abs.trans (mul_le_mul_of_nonneg_right (s.excitedWeight_le_one_sub_purity hN1) (by positivity)))
  have hrhs : (r ^ t + r ^ (N - t) + (1 - s.purity N) / s.purity N) * (LF * LG) = r ^ t * (LF * LG) + r ^ (N - t) * (LF * LG) + ((1 - s.purity N) / s.purity N) * (LF * LG) := (by ring)
  change |∑' i, ∑' j, T i j| ≤ _; linarith
-- Part 3: 2x2 strictly-positive multiplication-operator counterexample
def matExp {n : Type*} [Fintype n] [DecidableEq n] (T F : Matrix n n ℝ) (N : ℕ) : ℝ := (F * T ^ N).trace / (T ^ N).trace
def matVar {n : Type*} [Fintype n] [DecidableEq n] (T F : Matrix n n ℝ) (N : ℕ) : ℝ := (F ^ 2 * T ^ N).trace / (T ^ N).trace - matExp T F N ^ 2
def matCov {n : Type*} [Fintype n] [DecidableEq n] (T F : Matrix n n ℝ) (N t : ℕ) : ℝ := (F * T ^ t * F * T ^ (N - t)).trace / (T ^ N).trace - matExp T F N ^ 2
theorem periodic_l2_counterexample {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {N t : ℕ} (hN : 2 ≤ N) (ht1 : 1 ≤ t) (htN : t < N) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℝ, T.PosSemidef ∧ (∀ a b : Fin 2, 0 < T a b) ∧ (∀ k : ℕ, (T ^ k).trace = 1 + r ^ k) ∧
      (∃ v₀ v₁ : Fin 2 → ℝ, v₀ ⬝ᵥ v₀ = 1 ∧ v₁ ⬝ᵥ v₁ = 1 ∧ v₀ ⬝ᵥ v₁ = 0 ∧ T.mulVec v₀ = v₀ ∧ T.mulVec v₁ = r • v₁) ∧
      let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]; 0 < matVar T F N ∧ (1 - ε) * matVar T F N < matCov T F N t := by
  have hrN0 : 0 < r ^ N := pow_pos hr0 N; have hrN1 : r ^ N < 1 := pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hN))
  set Z : ℝ := 1 + r ^ N; have hZ : 0 < Z := (by positivity); set u : ℝ := ε * r ^ N / (4 * Z); have hu0 : 0 < u := (by positivity)
  have hu4 : u < 1 / 4 := (by dsimp [u]; rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith); have h1u : 0 < 1 - u := (by linarith)
  set c : ℝ := Real.sqrt (1 - u); set s : ℝ := Real.sqrt u; have hc0 : 0 < c := Real.sqrt_pos.mpr h1u; have hs0 : 0 < s := Real.sqrt_pos.mpr hu0
  have hc2 : c ^ 2 = 1 - u := Real.sq_sqrt h1u.le; have hs2 : s ^ 2 = u := Real.sq_sqrt hu0.le; have hcs : c ^ 2 + s ^ 2 = 1 := (by linarith)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -s], ![s, c]]; let D : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k => Matrix.diagonal ![1, r ^ k]; let T : Matrix (Fin 2) (Fin 2) ℝ := Q * D 1 * Q.transpose
  have hQtQ : Q.transpose * Q = 1 := (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Q, Fin.sum_univ_two] <;> first | linear_combination hcs | ring)
  have hQQt : Q * Q.transpose = 1 := (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Q, Fin.sum_univ_two] <;> first | linear_combination hcs | ring)
  have hTpow : ∀ k : ℕ, T ^ k = Q * D k * Q.transpose := fun k => by
    induction k with
    | zero => have hD0 : D 0 = 1 := (by ext i j; fin_cases i <;> fin_cases j <;> simp [D]); simp [hD0, hQQt]
    | succ k ih =>
      rw [pow_succ, ih]; have hDk : D k * D 1 = D (k + 1) := (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [D, Fin.sum_univ_two, pow_succ])
      calc (Q * D k * Q.transpose) * (Q * D 1 * Q.transpose) = Q * D k * (Q.transpose * Q) * D 1 * Q.transpose := by simp only [Matrix.mul_assoc]
        _ = Q * (D k * D 1) * Q.transpose := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * D (k + 1) * Q.transpose := by rw [hDk]
  have hTpsd : T.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; rw [Matrix.conjTranspose_apply]; dsimp only [T]; rw [Matrix.mul_apply, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Q, D, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    (fun x => by rw [show star x ⬝ᵥ T.mulVec x = (c * x 0 + s * x 1) ^ 2 + r * (-s * x 0 + c * x 1) ^ 2 by simp only [T, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Q, D]; simp; ring]; positivity)
  have hTpos : ∀ a b : Fin 2, 0 < T a b := fun a b => (by dsimp only [T]; rw [Matrix.mul_apply]; fin_cases a <;> fin_cases b <;> simp [Q, D, Matrix.mul_apply, Fin.sum_univ_two] <;> first | nlinarith [sq_pos_of_pos hc0, sq_pos_of_pos hs0, hr0] | nlinarith [mul_pos hc0 hs0, hr1])
  have hTtr : ∀ k : ℕ, (T ^ k).trace = 1 + r ^ k := fun k => (by rw [hTpow k, Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul]; simp [D, Matrix.trace_diagonal, Fin.sum_univ_two])
  have heig : ∃ v₀ v₁ : Fin 2 → ℝ, v₀ ⬝ᵥ v₀ = 1 ∧ v₁ ⬝ᵥ v₁ = 1 ∧ v₀ ⬝ᵥ v₁ = 0 ∧ T.mulVec v₀ = v₀ ∧ T.mulVec v₁ = r • v₁ := by
    have hQt0 : Q.transpose.mulVec ![c, s] = ![1, 0] := (by ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> first | linear_combination hcs | ring)
    have hQt1 : Q.transpose.mulVec ![-s, c] = ![0, 1] := (by ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> first | linear_combination hcs | ring)
    refine ⟨![c, s], ![-s, c], by simp [dotProduct, Fin.sum_univ_two]; linear_combination hcs, by simp [dotProduct, Fin.sum_univ_two]; linear_combination hcs, by simp [dotProduct, Fin.sum_univ_two]; ring, ?_, ?_⟩
    · dsimp only [T]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQt0]; ext i; fin_cases i <;> simp [Q, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · dsimp only [T]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQt1]; ext i; fin_cases i <;> simp [Q, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  refine ⟨T, hTpsd, hTpos, hTtr, heig, ?_⟩; dsimp only; let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hT11 : ∀ k : ℕ, (T ^ k) 1 1 = u + r ^ k * (1 - u) := fun k => (by rw [hTpow k, Matrix.mul_apply]; simp [Q, D, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hs2 + r ^ k * hc2)
  have hFT : ∀ k : ℕ, (F * T ^ k).trace = u + r ^ k * (1 - u) := fun k => (by simp [F, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hT11 k])
  have hF2 : F ^ 2 = F := (by ext i j; rw [sq, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [F, Fin.sum_univ_two])
  have hFCov : (F * T ^ t * F * T ^ (N - t)).trace = (u + r ^ t * (1 - u)) * (u + r ^ (N - t) * (1 - u)) := (by simp [F, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hT11 t, hT11 (N - t)])
  have hVar_eq : matVar T F N = (u + r ^ N * (1 - u)) * ((1 - u) + r ^ N * u) / Z ^ 2 := (by simp only [matVar, matExp, hF2, hFT N, hTtr N]; dsimp [Z]; field_simp; ring)
  have hVar_pos : 0 < matVar T F N := (by rw [hVar_eq]; positivity)
  have hDiff : matVar T F N - matCov T F N t = u * (1 - u) * (1 - r ^ t) * (1 - r ^ (N - t)) / Z := (by have hrtN : r ^ t * r ^ (N - t) = r ^ N := (by rw [← pow_add, Nat.add_sub_of_le htN.le]); simp only [matVar, matCov, hF2, hFT N, hFCov, hTtr N, sub_sub_sub_cancel_right]; rw [← sub_div]; congr 1; rw [← hrtN]; ring)
  have hrt0 : 0 < r ^ t := pow_pos hr0 t; have hrt1 : r ^ t < 1 := pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) ht1))
  have hrNt0 : 0 < r ^ (N - t) := pow_pos hr0 (N - t); have hrNt1 : r ^ (N - t) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt (Nat.sub_pos_of_lt htN))
  have hDiff_lt : matVar T F N - matCov T F N t < u * (1 - u) / Z := (by rw [hDiff]; apply div_lt_div_of_pos_right _ hZ; have hprod : (1 - r ^ t) * (1 - r ^ (N - t)) < 1 := (by nlinarith); nlinarith [mul_pos hu0 h1u])
  have hVar_ge : r ^ N * (1 - u) ^ 2 / Z ^ 2 < matVar T F N := (by rw [hVar_eq]; apply div_lt_div_of_pos_right _ (sq_pos_of_pos hZ); nlinarith [mul_pos hu0 h1u, mul_pos (sq_pos_of_pos hu0) hrN0, mul_pos (mul_pos (sq_pos_of_pos hrN0) hu0) h1u])
  have hu_cmp : u * (1 - u) / Z < ε * (r ^ N * (1 - u) ^ 2 / Z ^ 2) := (by rw [show u * (1 - u) / Z = ε * (r ^ N * (1 - u) / (4 * Z ^ 2)) by dsimp [u]; field_simp]; exact mul_lt_mul_of_pos_left (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; have hpos4 : 0 < r ^ N * (1 - u) * Z ^ 2 * (3 - 4 * u) := mul_pos (mul_pos (mul_pos hrN0 h1u) (sq_pos_of_pos hZ)) (by linarith); have hdiff : r ^ N * (1 - u) ^ 2 * (4 * Z ^ 2) - r ^ N * (1 - u) * Z ^ 2 = r ^ N * (1 - u) * Z ^ 2 * (3 - 4 * u) := (by ring); linarith) hε0)
  exact ⟨hVar_pos, by nlinarith⟩
-- Part 4: Two-copy splice and bounded exceptional-set excision lemmas
theorem one_sub_inv_cosh_le_half_sq (d : ℝ) : 0 ≤ 1 - (Real.cosh d)⁻¹ ∧ 1 - (Real.cosh d)⁻¹ ≤ d ^ 2 / 2 := by
  have hc1 : 1 ≤ Real.cosh d := (by rw [Real.cosh_eq, Real.exp_neg, one_le_div (by norm_num : (0 : ℝ) < 2)]; have he := Real.exp_pos d; have hmul : (Real.exp d + (Real.exp d)⁻¹) * Real.exp d = Real.exp d ^ 2 + 1 := (by field_simp); nlinarith [sq_nonneg (Real.exp d - 1)])
  have hinv : Real.exp (-(d ^ 2 / 2)) ≤ (Real.cosh d)⁻¹ := (by rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (Real.cosh_le_exp_half_sq d))
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hc1), by linarith [Real.add_one_le_exp (-(d ^ 2 / 2))]⟩
theorem purity_splice_excision {α : Type*} [MeasurableSpace α] (ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure ν]
    (D : α → ℝ) (hDm : Measurable D) (hD2 : MeasureTheory.Integrable (fun ω => D ω ^ 2) ν) (Zbad : Set α) (hZbad : MeasurableSet Zbad) :
    1 - ∫ ω, (Real.cosh (D ω))⁻¹ ∂ν ≤ (ν Zbad).toReal + (∫ ω in Zbadᶜ, D ω ^ 2 ∂ν) / 2 := by
  have hinv_int : MeasureTheory.Integrable (fun ω => (Real.cosh (D ω))⁻¹) ν := (MeasureTheory.integrable_const (1 : ℝ)).mono' (((Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne').measurable.comp hDm).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos (D ω)))]; linarith [(one_sub_inv_cosh_le_half_sq (D ω)).1])
  have hsub_int : MeasureTheory.Integrable (fun ω => 1 - (Real.cosh (D ω))⁻¹) ν := (MeasureTheory.integrable_const (1 : ℝ)).sub hinv_int
  have h1 : 1 - ∫ ω, (Real.cosh (D ω))⁻¹ ∂ν = ∫ ω, (1 - (Real.cosh (D ω))⁻¹) ∂ν := (by rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const (1 : ℝ)) hinv_int, MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, mul_one])
  have hsplit := MeasureTheory.integral_add_compl hZbad hsub_int
  have hbad : ∫ ω in Zbad, (1 - (Real.cosh (D ω))⁻¹) ∂ν ≤ (ν Zbad).toReal := (by simpa [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def] using MeasureTheory.integral_mono hsub_int.integrableOn (MeasureTheory.integrable_const (1 : ℝ)).integrableOn (fun ω => by linarith [inv_pos.mpr (Real.cosh_pos (D ω))]))
  have hgood : ∫ ω in Zbadᶜ, (1 - (Real.cosh (D ω))⁻¹) ∂ν ≤ (∫ ω in Zbadᶜ, D ω ^ 2 ∂ν) / 2 := (by simpa [MeasureTheory.integral_div] using MeasureTheory.integral_mono hsub_int.integrableOn (hD2.div_const 2).integrableOn (fun ω => (one_sub_inv_cosh_le_half_sq (D ω)).2))
  linarith
theorem purity_splice_no_excision {α : Type*} [MeasurableSpace α] (ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure ν]
    (D : α → ℝ) (hDm : Measurable D) (hD2 : MeasureTheory.Integrable (fun ω => D ω ^ 2) ν) :
    1 - ∫ ω, (Real.cosh (D ω))⁻¹ ∂ν ≤ (∫ ω, D ω ^ 2 ∂ν) / 2 := by simpa using purity_splice_excision ν D hDm hD2 ∅ MeasurableSet.empty
end YMCentre.Spectral
