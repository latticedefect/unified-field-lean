import Vendor.Whole.Dec25.RootIILimit.SplitGap
import Vendor.Whole.Dec25.RootIILimit.BilliardClassical
import Vendor.Whole.Dec24.GravityLaw.HoleLimit

/-!
# The split statement keeps the difficulty with the classical limit: the even fields need heat to move

`GowdyExistenceSplit` (`SplitStatement.lean`) asks the classical limit of the even fields, whose slope is bounded in the number of points. These theorems say what that costs. They were found
and compiled by the independent checker of `SplitStatement.lean` and `SplitGap.lean` (2026-12-25, in its check file) and are brought into the tree here with the proofs unchanged.

* `evenPart`, **`even_iff`**: `ClassicalLimitEven L f Q` is `ClassicalLimit L f` of the even part of the field, by `Iff.rfl`.
* **`static_no_classical`**: if the even fields do not depend on the time, `ClassicalLimitEven` fails for separating observables. The solution used is the homogeneous vacuum one whose point
  `1/4 + i e^τ` moves inside the table (`tilt_isVacuum`, `HoleLimit.lean`).
* `even_static`: where the heat of the made states is at most `ℓ n` with `ħ Z ℓ → 0` along the lattices, the even fields of a limit with `IsLimitOn Adm` and `ClausesOn Adm` do not depend on
  the time. Only the slope of the even insertions is used; nothing is asked of the odd ones.
* **`split_no_small_heat`**: so the last conjunct of `GowdyExistenceSplit` fails where the heat is at most `ℓ ħ n` with `ħ Z ℓ → 0` at each `ħ` (a bounded heat is one case), whatever the odd
  insertions are.
* `split_log_zero`, **`split_empty_of_expGap`**, **conditional on `ExpGap T`, a named proposition that is not proved**: with a heat of the size `1 + log(n + 1)` (the size in the free
  analogue, not proved for the table) the last conjunct fails for every `Z` and every choice of insertions. These are the two hypotheses that empty the window for bounded slopes in
  `window_empty_of_expGap` (`WindowCore.lean`).

**In plain words.** Treating the average over the circle apart removes the argument with a constant test function (`not_hasFields_scaled`, `RunTests.lean`). It keeps the tension between the
running of the coupling and the classical limit, and puts it on the even fields: with `Z ħ n → 0` a field of bounded slope moves only if the heat grows at least like `1/(ħ Z)`. The fields with
the larger slope can supply `signal`; they cannot make the even fields follow a solution that moves. `RootIISplit` is neither proved nor refuted here: the bound on the heat is a hypothesis,
`UniformEnergyUpTo`, which is asked of all words and is not proved for the table, and `ExpGap` is not proved.

Used by name: `ClassicalLimitEven`, `Adm`, `AdmWord`, `RenSplit`, `GowdyField.IsLimitOn`, `GowdyField.ClausesOn`, `EvolutionClauseOn`, `DecouplesOn` (`SplitStatement.lean`), `HasFieldsOn`,
`hasFieldsOn_of_split`, `split_Z_zero`, `split_rate_gap_bounded` (`SplitGap.lean`), `still_of_quiet`, `Quiet` (`WindowStill.lean`), `UniformEnergyUpTo` (`SpeedGowdy.lean`), `flatTest`, `ext_dense`
(`BilliardClassical.lean`), `tiltP`, `tiltL`, `tilt_isVacuum`, `quarter_mem_tile` (`HoleLimit.lean`), `ExpGap`, `log_nonneg'` (`WindowCore.lean`), `gRen_rate`, `gRen_eps`, `gRen_data`. The proof of
`split_log_zero` is that of `log_zero_of_expGap` (`RunPhysical.lean`) with the two slopes of the split statement. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace RH.GravityLaw.RootIILimit
open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open RH.GravityLaw.Gowdy (pt late)
open RH.GravityLaw.HoleLimit (tiltP tiltL tilt_isVacuum contDiff_tiltP contDiff_tiltL quarter_mem_tile)
open scoped Topology InnerProductSpace NNReal
variable {L : ℝ}

/-- the even part of a field -/
def evenPart (Q : GowdyField L) : GowdyField L where
  H := Q.H
  normed := Q.normed
  inner := Q.inner
  complete := Q.complete
  vacuum := Q.vacuum
  φ τ v h := Q.φ τ (2 * v) h
  U := Q.U
  R := Q.R

/-- `ClassicalLimitEven` is literally `ClassicalLimit` of the even part. -/
theorem even_iff (f : ℕ → Obs) (Q : ℝ → GowdyField L) : ClassicalLimitEven L f Q ↔ ClassicalLimit L f (fun ħ => evenPart (Q ħ)) := Iff.rfl

/-- the moving homogeneous solution `1/4 + i e^τ` -/
theorem static_no_classical (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {Q : ℝ → GowdyField L}
    (H : ∀ ħ, 0 < ħ → ∀ k h, (Q ħ).W 1 (2 * k) h = (Q ħ).W 2 (2 * k) h) : ¬ ClassicalLimitEven L f Q := fun hcl => by
  have hin : ∀ τ : ℝ, 0 < τ → ∀ θ, gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt τ θ) ∈ tile := fun τ hτ θ => by
    refine quarter_mem_tile ?_
    simp only [tiltP, Gowdy.pt_zero, Gowdy.pt_one]; linarith
  have hθ : ∀ τ θ : ℝ, gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt τ θ) = gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt τ 0) := fun τ θ => by
    refine UpperHalfPlane.ext (Complex.ext rfl ?_)
    show Real.exp (-(tiltP (-1) 0 0 (pt τ θ))) = Real.exp (-(tiltP (-1) 0 0 (pt τ 0)))
    simp [tiltP]
  have hne : gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt 1 0) ≠ gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt 2 0) := fun h => by
    have h2 : Real.exp (-(tiltP (-1) 0 0 (pt 1 0))) = Real.exp (-(tiltP (-1) 0 0 (pt 2 0))) := congrArg UpperHalfPlane.im h
    have h3 := Real.exp_injective h2
    simp [tiltP] at h3
  obtain ⟨k, hk⟩ := hf _ (hin 1 one_pos 0) _ (hin 2 two_pos 0) hne
  obtain ⟨x, -, h2⟩ := hcl (tiltP (-1) 0 0) (fun _ => 1 / 4) (tiltL (-1) 0) 0 1 2 (fun _ _ => (contDiff_tiltP _ _ _).contDiffAt) (fun _ _ => contDiffAt_const)
    (fun _ _ => (contDiff_tiltL _ _).contDiffAt) (fun t x _ => by simp [tiltP]) (fun _ _ _ => rfl) (fun t x _ => by simp [tiltL])
    (fun p _ => tilt_isVacuum (-1) 0 0 (1 / 4) p (mem_univ _)) one_pos ⟨1, fun τ hτ θ => by rw [one_smul]; exact hin τ (by linarith [hτ.1]) θ⟩
  set a := (f k).1 (gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt 1 0)) with ha
  set b := (f k).1 (gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt 2 0)) with hb
  have hab : a - b ≠ 0 := sub_ne_zero.2 hk
  set h := flatTest L (1 / (L * (a - b)))
  have e : ∀ τ, ∫ θ in (0 : ℝ)..L, h.1 θ * (f k).1 (gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt τ θ)) =
      1 / (a - b) * (f k).1 (gowdyPt (tiltP (-1) 0 0) (fun _ => 1 / 4) (pt τ 0)) := fun τ => by
    simp only [hθ τ]
    show ∫ θ in (0 : ℝ)..L, 1 / (L * (a - b)) * _ = _
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  have l1 := h2 1 ⟨le_rfl, one_le_two⟩ k h
  have l2 := h2 2 ⟨one_le_two, le_rfl⟩ k h
  rw [e] at l1 l2
  have l3 := l1.congr' (f₂ := fun ħ => ⟪x ħ, (Q ħ).W 2 (2 * k) h (x ħ)⟫_ℂ) (by
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    rw [H ħ hħ k h])
  have l4 := tendsto_nhds_unique l3 l2
  rw [← ha, ← hb] at l4
  have l5 : Complex.exp (((1 : ℝ) : ℂ) * Complex.I) = 1 := by
    have h6 : (((1 : ℝ) : ℂ) * Complex.I) = ((1 / (a - b) * a : ℝ) : ℂ) * Complex.I - ((1 / (a - b) * b : ℝ) : ℂ) * Complex.I := by
      rw [← sub_mul, ← Complex.ofReal_sub]; congr 2; field_simp
    rw [h6, Complex.exp_sub, l4, div_self (Complex.exp_ne_zero _)]
  have h7 := congrArg Complex.im l5
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at h7
  exact absurd h7 (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'

theorem ext_denseOn {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {s : ι → E} {I : Set ι}
    (hs : Dense (Submodule.span ℂ (s '' I) : Set E)) {S S' : E ≃ₗᵢ[ℂ] E}
    (h : ∀ i ∈ I, ∀ j ∈ I, ⟪s j, S (s i)⟫_ℂ = ⟪s j, S' (s i)⟫_ℂ) : S = S' := by
  have e : s '' I = range fun i : I => s i := by ext; simp
  rw [e] at hs
  exact ext_dense hs fun i => eq_of_inner hs fun j => h i i.2 j j.2

section gowdy
variable {κ : Type*} {T : WaveSystem κ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  (hA : ∀ k, ∃ C : ℝ, ∀ n, Slope C (A n (2 * k)))
include hħ hZ hL hV hA

/-- Only the slope of the EVEN insertions is used; nothing on the odd ones. -/
theorem even_static {ℓ : ℕ → ℝ} (hℓ : ∀ n, 1 ≤ ℓ n) (HE : UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) ℓ) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hlim : Tendsto (fun k => ħ * Z ħ (r k) * ℓ (r k)) atTop (𝓝 0)) {Q : GowdyField L}
    (hQ : Q.IsLimitOn Adm T (gRen Z ħ) (fun _ => A) V r) (hc : Q.ClausesOn Adm) (j : ℕ) (h : Test L) (τ σ : ℝ) : Q.W τ (2 * j) h = Q.W σ (2 * j) h := by
  obtain ⟨C, hC⟩ := hA j
  have hn := fun n => mul_pos hħ (hZ n)
  have hS0 : (0 : ℝ) < |C| + 1 := by positivity
  have hw : ∀ n t, |rate L (gRen Z ħ) (cCl ħ) n t| / ((n : ℝ) + 1) = ħ * Z ħ n / (2 * L) := fun n t => by
    have h0 := hn n
    rw [gRen_rate n h0 hL, abs_of_nonneg (by positivity)]; field_simp
  have hq : Quiet T L (gRen Z ħ) (cCl ħ) A V (fun _ => |C| + 1) r := fun w R η hη => by
    obtain ⟨E, hE⟩ := HE () w R
    have h1 : Tendsto (fun k => (|C| + 1) ^ 2 * (|E| / (2 * L)) * (ħ * Z ħ (r k) * ℓ (r k))) atTop (𝓝 0) := by simpa using hlim.const_mul ((|C| + 1) ^ 2 * (|E| / (2 * L)))
    filter_upwards [hr.eventually hE, h1.eventually_le_const hη] with k e1 e2 t ht
    obtain ⟨q, a, b⟩ := e1 t ht
    refine ⟨q, a, le_trans ?_ e2⟩
    have h0 := hn (r k)
    have hℓ0 : 0 ≤ ℓ (r k) := zero_le_one.trans (hℓ _)
    calc _ = (|C| + 1) ^ 2 * (|rate L (gRen Z ħ) (cCl ħ) (r k) t| / ((r k : ℝ) + 1) *
            (|rate L (gRen Z ħ) (cCl ħ) (r k) t| * enN T (r k) (eps (gRen Z ħ) (r k) t) q)) := by rw [← sq_abs (rate L (gRen Z ħ) (cCl ħ) (r k) t)]; ring
      _ ≤ (|C| + 1) ^ 2 * (ħ * Z ħ (r k) / (2 * L) * (|E| * ℓ (r k))) := by
          rw [hw]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right (le_abs_self E) hℓ0)) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have ha : ∀ R η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ t ∈ Icc (-R) R, (|C| + 1) ^ 2 * (|rate L (gRen Z ħ) (cCl ħ) (r k) t| / ((r k : ℝ) + 1)) ≤ η := fun R η hη => by
    have h1 : Tendsto (fun k => (|C| + 1) ^ 2 * (1 / (2 * L)) * (ħ * Z ħ (r k) * ℓ (r k))) atTop (𝓝 0) := by simpa using hlim.const_mul ((|C| + 1) ^ 2 * (1 / (2 * L)))
    filter_upwards [h1.eventually_le_const hη] with k e2 t _
    refine le_trans ?_ e2
    rw [hw]
    have h0 := hn (r k)
    calc (|C| + 1) ^ 2 * (ħ * Z ħ (r k) / (2 * L)) = (|C| + 1) ^ 2 * (1 / (2 * L)) * (ħ * Z ħ (r k) * 1) := by ring
      _ ≤ _ := by have := hℓ (r k); gcongr
  refine ext_denseOn hc.cyclic fun w' hw' w hw2 => ?_
  have h1 := still_of_quiet T (S := fun _ => |C| + 1) (v := 2 * j) (fun n => ⟨_, (gRen_data n (hn n) hL).1, (gRen_data n (hn n) hL).2.1⟩) (fun n => (gRen_data n (hn n) hL).2.2) hV hL
    (fun _ => hS0) (fun n => (hC n).pos) hq ha w' h σ τ
  have ad : ∀ t : ℝ, AdmWord Adm ((t, 2 * j, h) :: w') := fun t a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Or.inl (even_two_mul j)
    · exact hw' a ha
  have h2 := (hQ w ((τ, 2 * j, h) :: w') hw2 (ad τ)).sub (hQ w ((σ, 2 * j, h) :: w') hw2 (ad σ))
  refine sub_eq_zero.1 (tendsto_nhds_unique h2 (squeeze_zero_norm (fun k => ?_) h1))
  rw [← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  simp only [latState_eq_act]
  rw [norm_act, norm_vac, one_mul]
  rfl
end gowdy

/-- **The last conjunct of `GowdyExistenceSplit` fails where the heat is at most `ℓ ħ n` with `ħ Z ℓ → 0`** (e.g. bounded heat), whatever the odd insertions. -/
theorem split_no_small_heat {κ : Type*} {T : WaveSystem κ} (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
    {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hR : RenSplit Z A f) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) {ℓ : ℝ → ℕ → ℝ} (hℓ : ∀ ħ n, 1 ≤ ℓ ħ n)
    (HE : ∀ ħ, 0 < ħ → UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A ħ) (V ħ) (vac0 T (gRen Z ħ)) (ℓ ħ))
    (hlim : ∀ ħ, 0 < ħ → Tendsto (fun n => ħ * Z ħ n * ℓ ħ n) atTop (𝓝 0)) :
    ¬ ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimitOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).ClausesOn Adm ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClauseOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          DecouplesOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧ ClassicalLimitEven L f Q := fun H => by
  obtain ⟨Q, h1, h2⟩ := H id strictMono_id
  refine static_no_classical hL hf (fun ħ hħ k h => ?_) h2
  obtain ⟨q, hq, a, b, -, -⟩ := h1 ħ hħ
  exact even_static hħ (hR.ren.Z_pos ħ hħ) hL (hV ħ hħ) (hR.classical ħ hħ) (hℓ ħ) (HE ħ hħ) hq.tendsto_atTop ((hlim ħ hħ).comp hq.tendsto_atTop) a b k h 1 2

/-- `log_zero_of_expGap` with the two slopes of the split statement; the proof is the tree's with two names changed. -/
theorem split_log_zero {κ : Type*} {T : WaveSystem κ} {P : ℕ → Test L → Prop} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  (hA : ∀ k, ∃ C : ℝ, ∀ n, Slope C (A n (2 * k))) (hB : ∀ k, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A n (2 * k + 1)))
  (H : HasFieldsOn P T (gRen Z ħ) (fun _ => A) V) (HG : ExpGap T) : Tendsto (fun n : ℕ => ħ * Z ħ n * Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, hg⟩ := HG
  have h0 := (split_Z_zero hħ hZ hL hV hA hB H).const_mul ħ
  rw [mul_zero] at h0
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  have ht : Tendsto (fun τ : ℝ => C * Real.exp (-τ)) atTop (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  rw [mul_zero] at ht
  obtain ⟨τ, hτ⟩ := (ht.eventually_lt_const (half_pos hη)).exists
  obtain ⟨B, hB⟩ := split_rate_gap_bounded hħ hZ hL hV hA hB H τ
  set K := (|B| + 1) * (2 * L) / c with hKd
  have hK : 0 < K := by positivity
  have h1 : Tendsto (fun n => ħ * Z ħ n * Real.log K - ħ * Z ħ n * Real.log (ħ * Z ħ n)) atTop (𝓝 0) := by
    have a := h0.mul_const (Real.log K)
    have b := (Real.continuous_mul_log.tendsto 0).comp h0
    simpa using a.sub b
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hη))
  refine ⟨N, fun n hn => ?_⟩
  have hp := mul_pos hħ (hZ n)
  have hN' := hN n hn
  have k0 := hB n
  rw [gRen_rate n hp hL] at k0
  have k1 := hg n _ (eps_nonneg (gRen Z ħ) n τ)
  have k2 : √(eps (gRen Z ħ) n τ) = Real.exp (-τ) / (ħ * Z ħ n) := by
    rw [gRen_eps n hp.le, Real.sqrt_div (Real.exp_pos _).le, Real.sqrt_sq hp.le]
    congr 1
    rw [show -2 * τ = -τ + -τ by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [k2] at k1
  set z := ħ * Z ħ n with hz
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hp.le (log_nonneg' n))]
  have k3 : ((n : ℝ) + 1) * Real.exp (-(C * (Real.exp (-τ) / z))) ≤ K / z := by
    have a := (mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ z * ((n : ℝ) + 1) / (2 * L))).trans (k0.trans ((le_abs_self B).trans (by linarith : |B| ≤ |B| + 1)))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * L)] at a
    rw [hKd, div_div, le_div_iff₀ (mul_pos hc hp)]
    linarith
  have k4 := Real.log_le_log (by positivity) k3
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hK.ne' hp.ne'] at k4
  have k5 := mul_le_mul_of_nonneg_left k4 hp.le
  have e : z * (Real.log ((n : ℝ) + 1) + -(C * (Real.exp (-τ) / z))) = z * Real.log ((n : ℝ) + 1) - C * Real.exp (-τ) := by field_simp; ring
  rw [e] at k5
  linarith


/-- **Conditional on `ExpGap T`: `GowdyExistenceSplit` has no data with a heat of the size `1 + log (n + 1)`**, whatever the odd insertions are. -/
theorem split_empty_of_expGap {κ : Type*} {T : WaveSystem κ} (HG : ExpGap T) (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
    {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hR : RenSplit Z A f) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n))
    (HE : ∀ ħ, 0 < ħ → UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A ħ) (V ħ) (vac0 T (gRen Z ħ)) (fun n => 1 + Real.log ((n : ℝ) + 1))) :
    ¬ ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimitOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).ClausesOn Adm ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClauseOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          DecouplesOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧ ClassicalLimitEven L f Q := fun H =>
  split_no_small_heat hL hf hR hV (ℓ := fun _ n => 1 + Real.log ((n : ℝ) + 1)) (fun _ n => by linarith [log_nonneg' n]) HE (fun ħ hħ => by
    have h1 := split_log_zero hħ (hR.ren.Z_pos ħ hħ) hL (hV ħ hħ) (hR.classical ħ hħ) (hR.unit ħ hħ) (hasFieldsOn_of_split H hħ) HG
    have h2 := (split_Z_zero hħ (hR.ren.Z_pos ħ hħ) hL (hV ħ hħ) (hR.classical ħ hħ) (hR.unit ħ hħ) (hasFieldsOn_of_split H hħ)).const_mul ħ
    have h3 := h2.add h1
    simp only [mul_zero, add_zero] at h3
    exact h3.congr fun n => by ring) H

end RH.GravityLaw.RootIILimit
#print axioms RH.GravityLaw.RootIILimit.even_iff
#print axioms RH.GravityLaw.RootIILimit.static_no_classical
#print axioms RH.GravityLaw.RootIILimit.even_static
#print axioms RH.GravityLaw.RootIILimit.split_no_small_heat
#print axioms RH.GravityLaw.RootIILimit.split_log_zero
#print axioms RH.GravityLaw.RootIILimit.split_empty_of_expGap
