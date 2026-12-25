import Vendor.Whole.Dec24.OpenaiLawBridge.Slice
import Vendor.Whole.Dec24.CentreFlux.SpectralBox
import Vendor.Whole.Nov17.YmGapNewer.SliceGaussLaw

/-!
# The gap ym_gap needs is the gap the tree defines

ym_gap's input at the reference coupling (`FoldTrajectory.RatioBaseAt`) speaks of `TimeDefectRoute.SliceRatio G β n r`: for
every family of finite spectra whose traces converge to the Wilson partition functions over the spatial torus of side `n` at
every time period, every eigenvalue off the top is eventually at most `r` times the top one. The tree's gap is
`RH.TransferOperator.HasRatio (transfer N L β) r`, a statement about the transfer operator itself, and `UniformGap N β` is
one such ratio `e^{-δ}` for every large side. Here the two are joined.

* `SliceRatio`: ym_gap's definition, restated verbatim on the `Spectrum` and `periodZ` of the build.
* `sliceRatio_of_hasRatio`: `HasRatio (transfer (n+1) m β) r` gives `SliceRatio (suGauge n) β m r'` for every `r' > r`.
  The loss is in the definition: `SliceRatio` asks the finite spectra to be below `r` themselves, and spectra that converge
  to one with ratio exactly `r` may approach it from above.
* `hasRatio_of_sliceRatio`: `SliceRatio (suGauge n) β m r` with `0 ≤ r` gives `HasRatio (transfer (n+1) m β) r`, no loss.
* **`uniformGap_iff_sliceRatio`**: `UniformGap (n+1) β ↔ ∃ δ > 0, ∃ L₀, ∀ m ≥ L₀, SliceRatio (suGauge n) β m e^{-δ}`.

Used by name: `periodZ_eq_boxZ`, `suGauge` (`Vendor/Whole/Dec24/OpenaiLawBridge/Slice.lean`); `hasSum_eigenvalues`,
`transfer_symm`, `transfer_nonneg`, `transfer_hasRatio` (`Vendor/Whole/Dec23/TransferOperator/`); `boxZ_cube`,
`hasRatio_of_eigenbasis` (`Vendor/Whole/Dec23/OneBox/`); `eq_smul_top` (`Vendor/Whole/Dec24/CentreFlux/`);
`YangMills.SliceGaussLaw.slice_spectrum` (`Vendor/Whole/Nov17/YmGapNewer/SliceGaussLaw.lean`). New: the passage between the
limits of finite spectra and the spectrum of the operator (`traceBound`, `pair_le`, and the two directions).
-/

set_option autoImplicit false

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.OpenaiLawBridge
open YangMills.SpecialUnitary YangMills.TraceConcentration

/-- ym_gap's `TimeDefectRoute.SliceRatio`, verbatim (`.lake/ym_gap/YMGap/TimeDefectRoute.lean:116`), on the `Spectrum` of
`Definitions/Def_U64_TraceConcentration.lean` and the `periodZ` of `YmGapNewer/SliceGaussLaw.lean`. -/
def SliceRatio (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (YangMills.SliceGaussLaw.periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top → (S j).lam i / (S j).lam (S j).top ≤ r

/-! ## Two inequalities on a spectrum with a top -/

/-- **The traces of a spectrum with ratio `ρ`**: `Z(N)² - Z(2N) ≤ ρ^{N-2} t^{2N-4} Z(2) (2t² + Z(2))`. -/
theorem traceBound {ι : Type*} {x : ι → ℝ} {Z : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hZ : ∀ N, 2 ≤ N → HasSum (fun i => x i ^ N) (Z N))
    {i₀ : ι} (ht : 0 < x i₀) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : ∀ i, i ≠ i₀ → x i ≤ ρ * x i₀) (k : ℕ) :
    Z (k + 2) ^ 2 - Z (2 * (k + 2)) ≤ ρ ^ k * (x i₀ ^ (2 * k) * (Z 2 * (2 * x i₀ ^ 2 + Z 2))) := by
  classical
  set t := x i₀
  have hrem : ∀ m, 2 ≤ m → HasSum (fun i => if i = i₀ then 0 else x i ^ m) (Z m - t ^ m) := fun m hm => by
    refine ((hZ m hm).sub (hasSum_ite_eq i₀ (t ^ m))).congr_fun fun i => ?_
    by_cases hi : i = i₀
    · subst hi; simp [t]
    · simp [hi]
  have h0 : ∀ m, 2 ≤ m → 0 ≤ Z m - t ^ m := fun m hm => (hrem m hm).nonneg fun i => by
    split_ifs
    · exact le_rfl
    · exact pow_nonneg (hx i) _
  have hE : Z (k + 2) - t ^ (k + 2) ≤ (ρ * t) ^ k * (Z 2 - t ^ 2) := by
    refine hasSum_le (fun i => ?_) (hrem (k + 2) (by omega)) ((hrem 2 le_rfl).mul_left ((ρ * t) ^ k))
    by_cases hi : i = i₀
    · simp [hi]
    · simp only [hi, if_false, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx i) (h i hi) _) (sq_nonneg _)
  have hA : 0 ≤ Z 2 - t ^ 2 := h0 2 le_rfl
  have hB := h0 (2 * (k + 2)) (by omega)
  have hC := h0 (k + 2) (by omega)
  have hrk : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  have hrk1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
  have htk : 0 < t ^ k := pow_pos ht k
  set E := Z (k + 2) - t ^ (k + 2) with hEd
  have e1 : Z (k + 2) = t ^ k * t ^ 2 + E := by rw [hEd, pow_add]; ring
  have e2 : t ^ (2 * (k + 2)) = (t ^ k * t ^ 2) ^ 2 := by rw [← pow_add, ← pow_mul, mul_comm]
  have hE1 : E ≤ ρ ^ k * (t ^ k * Z 2) := by
    refine hE.trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) htk.le) hrk
  have hZ2 : 0 ≤ Z 2 := by nlinarith [sq_nonneg t]
  have hE2 : E ≤ t ^ k * Z 2 := hE1.trans (mul_le_of_le_one_left (by positivity) hrk1)
  calc Z (k + 2) ^ 2 - Z (2 * (k + 2)) ≤ E * (2 * (t ^ k * t ^ 2) + E) := by rw [e1]; rw [e2] at hB; nlinarith
    _ ≤ (ρ ^ k * (t ^ k * Z 2)) * (2 * (t ^ k * t ^ 2) + t ^ k * Z 2) :=
        mul_le_mul hE1 (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [two_mul k, pow_add]; ring

/-- **Two eigenvalues are seen by the doubling of the period**: `2 x_i^N x_j^N ≤ Z(N)² - Z(2N)`. -/
theorem pair_le {ι : Type*} {x : ι → ℝ} {N : ℕ} {z z₂ : ℝ} (hx : ∀ i, 0 ≤ x i) (hz : HasSum (fun i => x i ^ N) z)
    (hz₂ : HasSum (fun i => x i ^ (2 * N)) z₂) {i j : ι} (hij : i ≠ j) : 2 * (x i ^ N * x j ^ N) ≤ z ^ 2 - z₂ := by
  classical
  have hs : HasSum (fun l => x l ^ N * (z - x l ^ N)) (z ^ 2 - z₂) := by
    have := (hz.mul_right z).sub hz₂
    rw [← sq] at this
    refine this.congr_fun fun l => ?_
    rw [mul_comm 2 N, pow_mul]; ring
  have h2 : ∀ a b, a ≠ b → x a ^ N + x b ^ N ≤ z := fun a b hab => by
    have := sum_le_hasSum {a, b} (fun l _ => pow_nonneg (hx l) N) hz
    rwa [Finset.sum_pair hab] at this
  have h1 : ∀ a, x a ^ N ≤ z := fun a => le_hasSum hz a fun l _ => pow_nonneg (hx l) N
  have h := sum_le_hasSum {i, j} (fun l _ => mul_nonneg (pow_nonneg (hx l) N) (sub_nonneg.2 (h1 l))) hs
  rw [Finset.sum_pair hij] at h
  have a1 := mul_le_mul_of_nonneg_left (show x j ^ N ≤ z - x i ^ N by linarith [h2 i j hij]) (pow_nonneg (hx i) N)
  have a2 := mul_le_mul_of_nonneg_left (show x i ^ N ≤ z - x j ^ N by linarith [h2 i j hij]) (pow_nonneg (hx j) N)
  linarith

theorem spectrum_hasSum {ι : Type*} [Fintype ι] (S : Spectrum ι) (N : ℕ) : HasSum (fun i => S.lam i ^ N) (S.Z N) :=
  hasSum_fintype _

/-! ## Limits of finite spectra -/

/-- **From the limit to the finite spectra**: if the limit of the traces is a spectrum with ratio `ρ`, the finite spectra
have every ratio `r' > ρ` from some point on. -/
theorem eventually_ratio {ι : Type*} {x : ι → ℝ} {Z : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hZ : ∀ N, 2 ≤ N → HasSum (fun i => x i ^ N) (Z N)) {i₀ : ι} (ht : 0 < x i₀) {ρ r' : ℝ} (hρ0 : 0 ≤ ρ)
    (hr' : ρ < r') (h : ∀ i, i ≠ i₀ → x i ≤ ρ * x i₀) {d : ℕ → ℕ} (S : ∀ j, Spectrum (Fin (d j)))
    (hS : ∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop (𝓝 (Z N))) :
    ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top → (S j).lam i / (S j).lam (S j).top ≤ r' := by
  rcases le_or_gt 1 r' with h1 | h1
  · exact Eventually.of_forall fun j i _ => (div_le_one (S j).top_pos).2 (((S j).le_top i).trans le_rfl) |>.trans h1
  have hρ1 : ρ ≤ 1 := (hr'.trans h1).le
  have hr0 : 0 < r' := hρ0.trans_lt hr'
  set t := x i₀ with htd
  have htZ : ∀ N, 2 ≤ N → t ^ N ≤ Z N := fun N hN => le_hasSum (hZ N hN) i₀ fun l _ => pow_nonneg (hx l) N
  have hA : 0 < Z 2 := (pow_pos ht 2).trans_le (htZ 2 le_rfl)
  -- the constant below which the top of the finite spectra does not fall
  set c := t ^ 2 / (4 * Z 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]; linarith [htZ 2 le_rfl]
  -- choose the period
  set K := Z 2 * (2 * t ^ 2 + Z 2) / t ^ 4 with hK
  have hlim : Tendsto (fun k : ℕ => (ρ / r') ^ k * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ0 hr0.le) ((div_lt_one hr0).2 hr')).mul_const K
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (show 0 < 2 * r' ^ 2 * c ^ 2 by positivity))).exists
  set N := k + 2 with hN
  have hk' : ρ ^ k * (t ^ (2 * k) * (Z 2 * (2 * t ^ 2 + Z 2))) < 2 * r' ^ N * (c ^ 2 * t ^ (2 * N)) := by
    have e1 : ρ ^ k * (t ^ (2 * k) * (Z 2 * (2 * t ^ 2 + Z 2))) = ((ρ / r') ^ k * K) * (r' ^ k * t ^ (2 * N)) := by
      rw [hK, hN, div_pow, show 2 * (k + 2) = 2 * k + 4 by ring, pow_add t]
      have : r' ^ k ≠ 0 := by positivity
      have : t ≠ 0 := ht.ne'
      field_simp
    have e2 : 2 * r' ^ N * (c ^ 2 * t ^ (2 * N)) = (2 * r' ^ 2 * c ^ 2) * (r' ^ k * t ^ (2 * N)) := by
      rw [hN, pow_add]; ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right hk (by positivity)
  have hdef := (((hS N (by omega)).pow 2).sub (hS (2 * N) (by omega))).eventually
    (gt_mem_nhds ((traceBound hx hZ ht hρ0 hρ1 h k).trans_lt hk'))
  have h2 := (hS 2 (by omega)).eventually (gt_mem_nhds (show Z 2 < 2 * Z 2 by linarith))
  have hpt : 0 < t ^ (2 * N) := by positivity
  have h3 := (hS (2 * N) (by omega)).eventually (lt_mem_nhds
    (show t ^ (2 * N) / 2 < Z (2 * N) by linarith [htZ (2 * N) (by omega)]))
  filter_upwards [hdef, h2, h3] with j hd hz2 hz2N i hi
  by_contra hcon
  rw [not_le, lt_div_iff₀ (S j).top_pos] at hcon
  set T := (S j).lam (S j).top with hT
  have hT0 : 0 < T := (S j).top_pos
  have hbad := pair_le (S j).nonneg (spectrum_hasSum (S j) N) (spectrum_hasSum (S j) (2 * N)) hi
  have hle : r' ^ N * T ^ N ≤ (S j).lam i ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcon.le N
  -- the top does not fall: `T^{2N} ≥ c² t^{2N}`
  have hZT : (S j).Z (2 * N) ≤ T ^ (2 * (k + 1)) * (S j).Z 2 := by
    unfold Spectrum.Z
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [show 2 * N = 2 * (k + 1) + 2 by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ((S j).nonneg l) ((S j).le_top l) _) (sq_nonneg _)
  set q := (T / t) ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hqk : c ≤ q ^ (k + 1) := by
    have e : q ^ (k + 1) = T ^ (2 * (k + 1)) / t ^ (2 * (k + 1)) := by rw [hq, ← pow_mul, div_pow]
    rw [e, hc, div_le_div_iff₀ (by positivity) (by positivity)]
    have e3 : t ^ 2 * t ^ (2 * (k + 1)) = t ^ (2 * N) := by rw [← pow_add]; congr 1; omega
    rw [e3]
    have hp : 0 < T ^ (2 * (k + 1)) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hz2 hp]
  have hqN : c ^ 2 ≤ q ^ N := by
    rcases le_or_gt 1 q with hq1 | hq1
    · exact (pow_le_one₀ hc0.le hc1).trans (one_le_pow₀ hq1)
    · have : c ≤ q := hqk.trans (pow_le_of_le_one hq0.le hq1.le (by omega))
      calc c ^ 2 = c * c := sq c
        _ ≤ q ^ (k + 1) * q := mul_le_mul hqk this hc0.le (by positivity)
        _ = q ^ N := by rw [hN, pow_succ q (k + 1)]
  have hTN : c ^ 2 * t ^ (2 * N) ≤ T ^ (2 * N) := by
    have e : q ^ N = T ^ (2 * N) / t ^ (2 * N) := by rw [hq, ← pow_mul, div_pow]
    rwa [e, le_div_iff₀ hpt] at hqN
  have hTT : T ^ (2 * N) = T ^ N * T ^ N := by rw [two_mul, pow_add]
  have a1 : r' ^ N * (c ^ 2 * t ^ (2 * N)) ≤ r' ^ N * T ^ (2 * N) := mul_le_mul_of_nonneg_left hTN (by positivity)
  have a2 : r' ^ N * T ^ (2 * N) ≤ (S j).lam i ^ N * T ^ N := by
    rw [hTT, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hle (by positivity)
  linarith

/-- **From the finite spectra to the limit**: if finite spectra with ratio `r ≤ 1` have traces that converge to those of a
spectrum with top `x i₀`, that spectrum has the ratio `r`. -/
theorem limit_ratio {ι : Type*} {x : ι → ℝ} {Z : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hZ : ∀ N, 2 ≤ N → HasSum (fun i => x i ^ N) (Z N)) {i₀ : ι} (ht : 0 < x i₀) (htop : ∀ i, x i ≤ x i₀) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {d : ℕ → ℕ} (S : ∀ j, Spectrum (Fin (d j)))
    (hS : ∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop (𝓝 (Z N)))
    (h : ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top → (S j).lam i / (S j).lam (S j).top ≤ r) (i : ι) (hi : i ≠ i₀) :
    x i ≤ r * x i₀ := by
  set t := x i₀ with htd
  have hA : 0 < Z 2 := (pow_pos ht 2).trans_le (le_hasSum (hZ 2 le_rfl) i₀ fun l _ => pow_nonneg (hx l) 2)
  -- `2 (x_i t)^{k+4} ≤ r^{k+2} · 3 Z(2)² Z(2k+4)`
  have key : ∀ k : ℕ, 2 * (x i ^ (k + 4) * t ^ (k + 4)) ≤ r ^ (k + 2) * (Z (2 * (k + 2)) * (3 * Z 2 ^ 2)) := fun k => by
    refine (pair_le hx (hZ (k + 4) (by omega)) (hZ (2 * (k + 4)) (by omega)) hi).trans ?_
    refine le_of_tendsto_of_tendsto (((hS (k + 4) (by omega)).pow 2).sub (hS (2 * (k + 4)) (by omega)))
      (((hS (2 * (k + 2)) (by omega)).mul (((hS 2 (by omega)).pow 2).const_mul 3)).const_mul (r ^ (k + 2))) ?_
    filter_upwards [h] with j hj
    have hb := traceBound (S j).nonneg (fun N _ => spectrum_hasSum (S j) N) (S j).top_pos hr0 hr1
      (fun l hl => (div_le_iff₀ (S j).top_pos).1 (hj l hl)) (k + 2)
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _))
    have e : ∀ N, (S j).lam (S j).top ^ N ≤ (S j).Z N := fun N =>
      le_hasSum (spectrum_hasSum (S j) N) _ fun l _ => pow_nonneg ((S j).nonneg l) N
    have hz := (pow_pos (S j).top_pos 2).trans_le (e 2)
    refine mul_le_mul (e _) ?_ (by positivity) ((pow_pos (S j).top_pos _).le.trans (e _))
    nlinarith [e 2]
  have hZle : ∀ k : ℕ, Z (2 * (k + 2)) ≤ t ^ (2 * (k + 1)) * Z 2 := fun k => by
    refine hasSum_le (fun l => ?_) (hZ (2 * (k + 2)) (by omega)) ((hZ 2 le_rfl).mul_left _)
    rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by ring, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx l) (htop l) _) (sq_nonneg _)
  by_contra hcon
  rw [not_le] at hcon
  have hxi : 0 < x i := (mul_nonneg hr0 ht.le).trans_lt hcon
  set y := x i with hy
  have hq1 : r * t / y < 1 := (div_lt_one hxi).2 hcon
  have hlim : Tendsto (fun k : ℕ => (r * t / y) ^ (k + 2) * (3 * Z 2 ^ 3)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).comp (tendsto_add_atTop_nat 2)).mul_const
      (3 * Z 2 ^ 3)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (show 0 < 2 * (y ^ 2 * t ^ 4) by positivity))).exists
  have h1 := (key k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hZle k) (by positivity))
    (pow_nonneg hr0 (k + 2)))
  have h2 : (r * t / y) ^ (k + 2) * (3 * Z 2 ^ 3) * (y ^ (k + 2) * t ^ k) =
      r ^ (k + 2) * (t ^ (2 * (k + 1)) * Z 2 * (3 * Z 2 ^ 2)) := by
    rw [div_pow, mul_pow, show 2 * (k + 1) = (k + 2) + k by ring, pow_add t (k + 2) k]
    field_simp
  have h3 := mul_lt_mul_of_pos_right hk (show 0 < y ^ (k + 2) * t ^ k by positivity)
  rw [h2] at h3
  have h4 : 2 * (y ^ 2 * t ^ 4) * (y ^ (k + 2) * t ^ k) = 2 * (y ^ (k + 4) * t ^ (k + 4)) := by
    rw [show k + 4 = (k + 2) + 2 by ring, pow_add y (k + 2) 2, show k + 2 + 2 = k + 4 by ring, pow_add t k 4]; ring
  linarith

/-! ## The transfer operator -/

/-- **The spectrum of the transfer operator under a ratio `r < 1`**: a Hilbert basis of eigenvectors with eigenvalues
`λ_i ≥ 0`, a top one `λ_{i₀} > 0`, the others at most `r λ_{i₀}`, and `∑ λ_i^m = Z(m, L, L, L)` for `m ≥ 2`. -/
theorem spectrum_of_hasRatio {N L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr : r < 1)
    (h : HasRatio (transfer N L β) r) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) (ls : ι → ℝ) (i₀ : ι),
      (∀ i, 0 ≤ ls i) ∧ (∀ i, transfer N L β (e i) = ls i • e i) ∧ 0 < ls i₀ ∧ (∀ i, i ≠ i₀ → ls i ≤ r * ls i₀) ∧
        ∀ m, 2 ≤ m → HasSum (fun i => ls i ^ m) (boxZ N β m L L L) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨lam, Ω, hl, hΩ1, hΩ, hf⟩ := h
  obtain ⟨ι, -, e, ls, he, hs⟩ := hasSum_eigenvalues (sliceHaar N L) (K := transferKernel N L β) (transferKernel_symm β)
  have he' : ∀ i, transfer N L β (e i) = ls i • e i := he
  have hnn : ∀ i, 0 ≤ ls i := fun i => by
    have h := transfer_nonneg N L hβ (e i)
    rw [he' i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  obtain ⟨i₀, hi₀⟩ : ∃ i, inner ℝ (e i) Ω ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h := e.hasSum_inner_mul_inner Ω Ω
    have h0 : (fun i => inner ℝ Ω (e i) * inner ℝ (e i) Ω) = fun _ => (0 : ℝ) :=
      funext fun i => by rw [hcon i, mul_zero]
    rw [h0, real_inner_self_eq_norm_sq, hΩ1] at h
    have := h.unique hasSum_zero
    norm_num at this
  have hl0 : ls i₀ = lam := by
    have e1 : inner ℝ (transfer N L β (e i₀)) Ω = inner ℝ (e i₀) (transfer N L β Ω) := transfer_symm N L β (e i₀) Ω
    rw [he' i₀, hΩ, real_inner_smul_left, inner_smul_right] at e1
    exact mul_right_cancel₀ hi₀ e1
  have hei0 := RH.CentreFlux.eq_smul_top hl hr hΩ hΩ1 hf (show transfer N L β (e i₀) = lam • e i₀ by rw [← hl0]; exact he' i₀)
  have ha : inner ℝ Ω (e i₀) ≠ 0 := by rwa [real_inner_comm]
  refine ⟨ι, e, ls, i₀, hnn, he', hl0 ▸ hl, fun i hi => ?_, fun m hm => ?_⟩
  · have ho : inner ℝ Ω (e i) = 0 := by
      have h0 : inner ℝ (e i₀) (e i) = 0 := e.orthonormal.2 (Ne.symm hi)
      rw [hei0, real_inner_smul_left] at h0
      exact (mul_eq_zero.1 h0).resolve_left ha
    have h1 := hf (e i) ho
    rw [he' i, norm_smul, e.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs] at h1
    rw [hl0]
    exact (le_abs_self _).trans h1
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← boxZ_cube N L β (j + 2)]
    exact hs j

variable {n : ℕ} {m : ℕ+} {β : ℝ}

/-- ym_gap's partition function with time period `N` is the tree's box `N × m × m × m`. -/
theorem periodZ_re (N : ℕ) (hN : 0 < N) :
    (YangMills.SliceGaussLaw.periodZ (G := suGauge n) (n := m) YM.timeAxis β N).re = boxZ (n + 1) β N m m m := by
  have : NeZero N := ⟨hN.ne'⟩
  have h : YangMills.SliceGaussLaw.periodZ (G := suGauge n) (n := m) YM.timeAxis β N =
      RH.OpenaiLawBridge.periodZ (suGauge n) m YM.timeAxis β N := rfl
  rw [h, periodZ_eq_boxZ, Complex.ofReal_re]

/-- **The tree's ratio gives ym_gap's**, at every larger value. -/
theorem sliceRatio_of_hasRatio (hβ : 0 ≤ β) {r r' : ℝ} (hr0 : 0 ≤ r) (hr : r < r')
    (h : HasRatio (transfer (n + 1) m β) r) : SliceRatio (suGauge n) β m r' := by
  intro d S hS
  rcases le_or_gt 1 r with h1 | h1
  · exact Eventually.of_forall fun j i _ =>
      ((div_le_one (S j).top_pos).2 ((S j).le_top i)).trans (h1.trans hr.le)
  obtain ⟨ι, e, ls, i₀, hnn, -, h0, hle, hs⟩ := spectrum_of_hasRatio hβ h1 h
  exact eventually_ratio hnn hs h0 hr0 hr hle S fun N hN => by
    have := hS N hN
    rwa [periodZ_re N hN] at this

/-- **ym_gap's ratio gives the tree's**, with no loss. -/
theorem hasRatio_of_sliceRatio (hβ : 0 ≤ β) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : SliceRatio (suGauge n) β m r) : HasRatio (transfer (n + 1) m β) r := by
  obtain ⟨r₀, hr₀, hr₀1, h₀⟩ := transfer_hasRatio (n + 1) m hβ
  obtain ⟨ι, e, ls, i₀, hnn, he, h0, hle, hs⟩ := spectrum_of_hasRatio hβ hr₀1 h₀
  obtain ⟨d, S, hS⟩ := YangMills.SliceGaussLaw.slice_spectrum (G := suGauge n) (n := m) YM.timeAxis β hβ
  refine hasRatio_of_eigenbasis e (transfer_symm (n + 1) m β) he hnn h0 hr0
    (limit_ratio hnn hs h0 (fun i => ?_) hr0 hr1 S (fun N hN => ?_) (h d S hS))
  · by_cases hi : i = i₀
    · rw [hi]
    · exact (hle i hi).trans (mul_le_of_le_one_left h0.le hr₀1.le)
  · have := hS N hN
    rwa [periodZ_re N hN] at this

/-- ym_gap's gap at one coupling on every large torus: the conclusion of `RatioBaseAt` with the family removed. -/
def SliceGapAtCoupling (G : YM.Gauge) (β : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ m : YM.Lattice.Side, L₀ ≤ (m : ℕ) → SliceRatio G β m (Real.exp (-δ))

/-- **`UniformGap` is ym_gap's gap of the slice spectra**, at every `SU(n + 1)` and `β ≥ 0`. -/
theorem uniformGap_iff_sliceRatio (hβ : 0 ≤ β) : UniformGap (n + 1) β ↔ SliceGapAtCoupling (suGauge n) β := by
  constructor
  · rintro ⟨δ, hδ, L₀, h⟩
    refine ⟨δ / 2, by positivity, L₀, fun m hm => ?_⟩
    exact sliceRatio_of_hasRatio hβ (Real.exp_pos _).le (Real.exp_lt_exp.2 (by linarith)) (h m hm)
  · rintro ⟨δ, hδ, L₀, h⟩
    refine ⟨δ, hδ, L₀, fun L _ hL => ?_⟩
    exact hasRatio_of_sliceRatio (m := ⟨L, Nat.pos_of_ne_zero (NeZero.ne L)⟩) hβ (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith)) (h ⟨L, Nat.pos_of_ne_zero (NeZero.ne L)⟩ hL)

end RH.YmChainJoins

#print axioms RH.YmChainJoins.sliceRatio_of_hasRatio
#print axioms RH.YmChainJoins.hasRatio_of_sliceRatio
#print axioms RH.YmChainJoins.uniformGap_iff_sliceRatio
