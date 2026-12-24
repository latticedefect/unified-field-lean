import Vendor.Whole.Dec23.OneBox.Flux
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.LogConvexGap
import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin

/-!
# The 2D tori are sums of powers: OneBox's doubling and Seth's log-convexity on them

`RH.OneBox.Spectral z` says `z n = ∑ λ_i^n` for `n ≥ 2` with `λ_i ≥ 0`.

* `weights_spectral`: every ym_gap 2D torus `W.Z` (`YangMills.TorusTwoD.Weights`) is `Spectral`, with `λ_j = a_j`.
  `weights_double`, `weights_log_le`: OneBox's doubling (`Spectral.double`) and its two-scale bound (`Spectral.log_le`)
  on it.
* `torusZ_spectral`, `latticeZ_spectral`: Seth's SU(2) lattice torus on product Haar measure is `Spectral` in its time
  period, with `λ_k = (κ_k Z_β)^{m+1}`, normalised `λ_j = W_j(β/2)^L`.
* `torusZ_swap`, `latticeZ_swap`: the lattice torus is symmetric in its two periods.
* `spectral_sq_succ_le`: a `Spectral` sequence is log-convex, `z(n + 1)² ≤ z(n) z(n + 2)` for `n ≥ 2` (Cauchy–Schwarz on
  `λ^{n+1} = √(λ^n λ^{n+2})`).
* `spectral_ratio_le`, `box_ratio_le`: Seth's converter `YMCentre.LogConvexGap.seq_ratio_le` applies to every `Spectral`
  sequence and to every box partition function of `RH.OneBox.Box`: a bound `z(s + 2)² ≤ K c^{2s}` at arbitrarily large
  `s` gives `z 3 ≤ c z 2`.

Why it is here: OneBox's doubling route (`RH.OneBox.Box`, toward `RH.TransferOperator.UniformGap`) and Seth's Landau-type
converter both act on sums of powers; this puts the 2D tori of ym_gap and of Seth's lattice under both, and shows the
converter's hypothesis of log-convexity is a consequence of OneBox's `Spectral`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorusContinuum

open Filter Topology YangMills.TorusTwoD RH.OneBox

/-! ## ym_gap's 2D torus -/

/-- **ym_gap's 2D torus is a sum of powers**: `W.Z n = ∑_j a_j^n`. -/
theorem weights_spectral (W : Weights) : Spectral W.Z :=
  ⟨ℕ, W.a, W.nonneg, fun _ hn => (W.summable_pow (by omega)).hasSum⟩

/-- **OneBox's doubling on ym_gap's torus**: purity `≥ 1 − v`, `v ≤ 1/8`, at area `n ≥ 2` gives purity
`≥ 1 − (2/3) v²` at area `2n`. -/
theorem weights_double (W : Weights) {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : v ≤ 1 / 8)
    (hP : 1 - v ≤ W.Z (2 * n) / W.Z n ^ 2) : 1 - 2 / 3 * v ^ 2 ≤ W.Z (2 * (2 * n)) / W.Z (2 * n) ^ 2 :=
  (weights_spectral W).double hn (W.Z_pos (by omega)) (W.Z_pos (by omega)) hv hP

/-- **OneBox's two-scale bound on ym_gap's torus**: `p log Z(q) ≤ q log Z(p)` for `2 ≤ p ≤ q`. -/
theorem weights_log_le (W : Weights) {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    p * Real.log (W.Z q) ≤ q * Real.log (W.Z p) := by
  set z : ℕ → ℝ := fun n => if 2 ≤ n then W.Z n else 1 with hz
  have hs : Spectral z := by
    obtain ⟨ι, lam, h0, h⟩ := weights_spectral W
    exact ⟨ι, lam, h0, fun n hn => by simp only [hz, if_pos hn]; exact h n hn⟩
  have hpos : ∀ n, 0 < z n := fun n => by
    simp only [hz]
    split_ifs with h
    · exact W.Z_pos (by omega)
    · exact one_pos
  have h := hs.log_le hpos hp hpq
  simpa only [hz, if_pos hp, if_pos (hp.trans hpq)] using h

/-! ## Seth's lattice torus in its time period -/

/-- **The SU(2) lattice torus is a sum of powers in its time period**: `torusZ m (T − 1) β 0 = ∑_k ((κ_k Z_β)^{m+1})^T`
for `T ≥ 2`. -/
theorem torusZ_spectral {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Spectral fun T => YMCentre.Toy2D.torusZ m (T - 1) β 0 := by
  refine ⟨ℕ, fun k => (YMCentre.Toy2D.kappa β k * YMCentre.Toy2D.Zβ β) ^ (m + 1), fun k => ?_, fun T hT => ?_⟩
  · show 0 ≤ (YMCentre.Toy2D.kappa β k * YMCentre.Toy2D.Zβ β) ^ (m + 1)
    rw [YMCentre.Toy2D.kappa_eq_cHat YMCentre.Toy2D.openSU2CharacterStatements]
    exact pow_nonneg (mul_pos (YMCentre.Toy2D.cHat_pos hβ k) (YMCentre.Toy2D.Zβ_pos β)).le _
  · have h := YMCentre.Toy2D.torusZ_hasSum m (T - 1) hβ 0
    simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ T)] at h
    simpa only [← pow_mul] using h

/-- **The normalised lattice torus is a sum of powers in its time period**: `latticeZ β L T = ∑_j (W_j(β/2)^L)^T`. -/
theorem latticeZ_spectral {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L) :
    Spectral fun T => RH.MigdalJoin.latticeZ β L T := by
  refine ⟨ℕ, fun j => (RH.WilsonTorus.wilsonWeights (β / 2) (half_pos hβ)).a j ^ L,
    fun j => pow_nonneg ((RH.WilsonTorus.wilsonWeights (β / 2) (half_pos hβ)).nonneg j) L, fun T hT => ?_⟩
  show HasSum _ (RH.MigdalJoin.latticeZ β L T)
  rw [RH.MigdalJoin.latticeZ_eq hβ hL (by omega)]
  have h := ((RH.WilsonTorus.wilsonWeights (β / 2) (half_pos hβ)).summable_pow (A := L * T)
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))).hasSum
  unfold Weights.Zt Weights.Z
  simpa only [← pow_mul] using h

/-- **The lattice torus is symmetric in its two periods.** -/
theorem torusZ_swap {β : ℝ} (hβ : 0 < β) (m n : ℕ) (tw : ZMod 2) :
    YMCentre.Toy2D.torusZ m n β tw = YMCentre.Toy2D.torusZ n m β tw := by
  have h1 := YMCentre.Toy2D.torusZ_hasSum m n hβ tw
  have h2 := YMCentre.Toy2D.torusZ_hasSum n m hβ tw
  rw [Nat.mul_comm (n + 1) (m + 1)] at h2
  exact h1.unique h2

theorem latticeZ_swap {β : ℝ} (hβ : 0 < β) (L T : ℕ) :
    RH.MigdalJoin.latticeZ β L T = RH.MigdalJoin.latticeZ β T L := by
  unfold RH.MigdalJoin.latticeZ
  rw [torusZ_swap hβ (L - 1) (T - 1) 0, Nat.mul_comm L T]

/-! ## Log-convexity and Seth's converter -/

/-- **A sum of powers is log-convex**: `z(n + 1)² ≤ z(n) z(n + 2)` for `n ≥ 2`. -/
theorem spectral_sq_succ_le {z : ℕ → ℝ} (h : Spectral z) {n : ℕ} (hn : 2 ≤ n) :
    z (n + 1) ^ 2 ≤ z n * z (n + 2) := by
  obtain ⟨ι, lam, h0, hs⟩ := h
  refine le_of_tendsto_of_tendsto' ((hs (n + 1) (by omega)).pow 2)
    (Filter.Tendsto.mul (hs n hn) (hs (n + 2) (by omega))) fun S => ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => pow_nonneg (h0 i) _)
    (fun i _ => pow_nonneg (h0 i) _) fun i _ => le_of_eq ?_
  ring

/-- **Seth's log-convexity converter on a sum of powers**: if `z(s + 2)² ≤ K c^{2s}` for arbitrarily large `s`, then
`z 3 ≤ c z 2`. -/
theorem spectral_ratio_le {z : ℕ → ℝ} (h : Spectral z) {c K : ℝ} (hc : 0 < c)
    (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, z (s + 2) ^ 2 ≤ K * (c ^ 2) ^ s) : z 3 ≤ c * z 2 :=
  YMCentre.LogConvexGap.seq_ratio_le (n := fun k => z (k + 2)) (fun _ => h.nonneg (by omega))
    (fun k => spectral_sq_succ_le h (n := k + 2) (by omega)) hc hwin

/-- **Seth's converter on a box partition function** of `RH.OneBox.Box`, in its first period. -/
theorem box_ratio_le {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Box Z) (a b d : ℕ) {c K : ℝ} (hc : 0 < c)
    (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, Z (s + 2) a b d ^ 2 ≤ K * (c ^ 2) ^ s) : Z 3 a b d ≤ c * Z 2 a b d :=
  spectral_ratio_le (h.spec a b d) hc hwin

/-- ym_gap's 2D torus is log-convex in the area. -/
theorem weights_sq_succ_le (W : Weights) {n : ℕ} (hn : 2 ≤ n) : W.Z (n + 1) ^ 2 ≤ W.Z n * W.Z (n + 2) :=
  spectral_sq_succ_le (weights_spectral W) hn

/-- Seth's lattice torus is log-convex in its time period. -/
theorem latticeZ_sq_succ_le {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L) {T : ℕ} (hT : 2 ≤ T) :
    RH.MigdalJoin.latticeZ β L (T + 1) ^ 2 ≤ RH.MigdalJoin.latticeZ β L T * RH.MigdalJoin.latticeZ β L (T + 2) :=
  spectral_sq_succ_le (latticeZ_spectral hβ hL) hT

end RH.TorusContinuum
