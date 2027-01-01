import Vendor.Whole.Jan01.DeepCentre.InputQuarter
import Vendor.Whole.Dec31.DeepLine.EulerLog
import Vendor.Whole.Dec26.PrimesInAP.LeastPrimeSharp

/-!
# DeepCentre.CentreIntegral: the Euler log at the centre of an `ExplicitInput`, with the central zero

For `g` with `ExplicitInput g a` (critical line `Re u = ½`) and the sharp explicit formula at `Re = ¼` (`ExplicitQuarter`, the
conclusion of `RH.DeepCentre.explicitFormula_input`), at the centre `u = ½` (`sPt 0`):

* **`eulerLogC_eq`**: `Σ_{n ≤ x} a(n) n^{−½}/log n = S(x) x^{−½}/log x + J(x)`, `J(x) = ∫₂^x S(u) k(u) du` (partial summation,
  as `RH.DeepLine.EulerLog.eulerLog_eq`).
* **`Jc_tendsto`**: `J(x) + m₀ log log x` converges, `m₀` the order of `g` at `½`. The central zero has no oscillation and gives
  exactly `−m₀ log log x` (`zI_centre`, as `RH.DeepLine.ZeroAtLine.zInt_at_zero`); the other zeros, all on `Re = ½` with `γ ≠ 0`,
  give a Cauchy integral, window by window (as `RH.DeepLine.IntegralConv.Jint_tendsto`), with `Σ 1/(|ρ| |γ|)` bounded
  (`zsumR_recip_im_le`, from `RH.PrimesInAP.recip_sq_bound`).
* **`avg_boundaryC_tendsto`**: the boundary term averaged over the front `[x, 2x]` tends to `0`, from `∫₁^u S = O(u^{3/2})`
  (`psiOneC_bound`, the explicit formula at height `x` on `[x, 2x]`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepCentre.Centre

open Filter Topology MeasureTheory RH.NFExplicit RH.CurveExplicit RH.DeepLine.ZeroDist RH.DeepLine.IntegralConv
  RH.DeepLine.EulerLog

variable {g : ℂ → ℂ} {a : ℕ → ℂ}

/-- The partial sum `S(x) = Σ_{n ≤ x} a(n)`. -/
def Ssum (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

/-- The zeros of `g` in the strip with `|Im ρ| ≤ T`, as a `Finset`. -/
def box (hI : ExplicitInput g a) (T : ℝ) : Finset ℂ := (zerosBox_finite_of g hI.entireOne T).toFinset

/-- **The sharp explicit formula at `Re = ¼`** for `S`, the conclusion of `RH.DeepCentre.explicitFormula_input`. -/
def ExplicitQuarter (hI : ExplicitInput g a) : Prop :=
  ∃ C : ℝ, ∀ x T : ℝ, 2 ≤ T → T ≤ x →
    ‖Ssum a x + ∑ ρ ∈ box hI T, (analyticOrderNatAt g ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      C * (x * Real.log x ^ 2 / T + x ^ (1 / 4 : ℝ) * Real.log x ^ 2)

/-- The Euler log's integral at the centre, `J(x) = ∫₂^x S(u) k(u) du`. -/
def Jc (a : ℕ → ℂ) (x : ℝ) : ℂ := ∫ u in (2 : ℝ)..x, Ssum a u * kw 0 u

/-- One zero's term, `∫_A^B m(ρ) (u^ρ/ρ) k(u) du`. -/
def zI (g : ℂ → ℂ) (ρ : ℂ) (A B : ℝ) : ℂ := ∫ u in A..B, (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) * kw 0 u

/-- The Euler log at the centre, `Σ_{n ≤ x} a(n) n^{−½}/log n`. -/
def eulerLogC (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * Gw 0 n

/-- The first primitive `Ψ(u) = ∫₁^u S`. -/
def psiOneC (a : ℕ → ℂ) (u : ℝ) : ℂ := ∫ w in (1 : ℝ)..u, Ssum a w

lemma sPt_zero : sPt 0 = (1 / 2 : ℂ) := by simp [sPt]

/-! ### Integrability -/

theorem Ssum_intervalIntegrable (a : ℕ → ℂ) (x y : ℝ) : IntervalIntegrable (Ssum a) volume x y := by
  set S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 1 k, a n with hS
  change IntervalIntegrable (fun u : ℝ => S ⌊u⌋₊) volume x y
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.range (⌊max x y⌋₊ + 1), ‖S k‖) measure_Ioc_lt_top.ne
    ((measurable_from_top (f := S)).comp (Nat.measurable_floor (R := ℝ))).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun u hu => ?_
  have hle : ⌊u⌋₊ ≤ ⌊max x y⌋₊ := Nat.floor_le_floor hu.2
  exact Finset.single_le_sum (f := fun k => ‖S k‖) (fun k _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hle))

theorem measurable_Ssum (a : ℕ → ℂ) : Measurable (Ssum a) :=
  (measurable_from_top (f := fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n)).comp (Nat.measurable_floor (R := ℝ))

theorem Skw_intervalIntegrable (a : ℕ → ℂ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    IntervalIntegrable (fun u => Ssum a u * kw 0 u) volume x y :=
  (Ssum_intervalIntegrable a x y).mul_continuousOn (kw_continuousOn_uIcc 0 hx hy)

theorem zterm_ii (g : ℂ → ℂ) (ρ : ℂ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    IntervalIntegrable (fun u : ℝ => (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) * kw 0 u) volume x y := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := fun h => by
    have h1 := h.1
    have h2 : (1 : ℝ) < min x y := lt_min hx hy
    exact absurd (lt_of_lt_of_le h2 h1) (by norm_num)
  exact (((intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).div_const ρ).const_mul
    (analyticOrderNatAt g ρ : ℂ)).mul_continuousOn (kw_continuousOn_uIcc 0 hx hy)

theorem zI_add (g : ℂ → ℂ) (ρ : ℂ) {x y z : ℝ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) :
    zI g ρ x y + zI g ρ y z = zI g ρ x z :=
  intervalIntegral.integral_add_adjacent_intervals (zterm_ii g ρ hx hy) (zterm_ii g ρ hy hz)

theorem zsum_ii (hI : ExplicitInput g a) (T : ℝ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    IntervalIntegrable (fun u : ℝ => ∑ ρ ∈ box hI T, (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ))
      volume x y := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := fun h => by
    have h1 := h.1
    have h2 : (1 : ℝ) < min x y := lt_min hx hy
    exact absurd (lt_of_lt_of_le h2 h1) (by norm_num)
  rw [intervalIntegrable_iff]
  refine integrable_finsetSum _ fun ρ _ => intervalIntegrable_iff.1 ?_
  exact ((intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).div_const ρ).const_mul _

theorem integral_box_kw (hI : ExplicitInput g a) (T : ℝ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    ∫ u in x..y, (∑ ρ ∈ box hI T, (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) * kw 0 u =
      ∑ ρ ∈ box hI T, zI g ρ x y := by
  simp_rw [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun ρ _ => zterm_ii g ρ hx hy

theorem box_mono (hI : ExplicitInput g a) {T T' : ℝ} (h : T ≤ T') : box hI T ⊆ box hI T' :=
  Set.Finite.toFinset_subset_toFinset.2 fun _ ⟨h0, h1, h2, hT⟩ => ⟨h0, h1, h2, hT.trans h⟩

theorem mem_box {hI : ExplicitInput g a} {T : ℝ} {ρ : ℂ} :
    ρ ∈ box hI T ↔ g ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
  unfold box; rw [Set.Finite.mem_toFinset]; rfl

/-! ### One window -/

theorem err_pointwise (hI : ExplicitInput g a) {C : ℝ}
    (hC : ∀ x T : ℝ, 2 ≤ T → T ≤ x →
      ‖Ssum a x + ∑ ρ ∈ box hI T, (analyticOrderNatAt g ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * (x * Real.log x ^ 2 / T + x ^ (1 / 4 : ℝ) * Real.log x ^ 2))
    {A u : ℝ} (hA : 3 ≤ A) (hAu : A ≤ u) (hu : u ≤ 2 * A) :
    ‖(Ssum a u + ∑ ρ ∈ box hI A, (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) * kw 0 u‖ ≤
      768 * |C| * (‖sPt 0‖ + 1) * u ^ (-(9 / 8) : ℝ) := by
  have hu3 : (3 : ℝ) ≤ u := hA.trans hAu
  have hu0 : (0 : ℝ) < u := by linarith
  have e := hC u A (by linarith) hAu
  have hk := norm_kw_le 0 hu3
  have hlog := log_sq_le_eighth (by linarith : (1 : ℝ) ≤ u)
  have h18 : u ^ (1 / 8 : ℝ) ≤ u ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h14 : u ^ (1 / 4 : ℝ) * u ^ (1 / 8 : ℝ) = u ^ (3 / 8 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
  have hpow : u ^ (3 / 8 : ℝ) * u ^ (-(3 / 2) : ℝ) = u ^ (-(9 / 8) : ℝ) := by
    rw [← Real.rpow_add hu0]; norm_num
  have h4pos : 0 ≤ u ^ (1 / 4 : ℝ) := by positivity
  generalize hW : Ssum a u + ∑ ρ ∈ box hI A, (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) = W at e
  generalize Real.log u = l at hlog e
  have hl0 : 0 ≤ l ^ 2 := sq_nonneg l
  have hfrac : u * l ^ 2 / A ≤ 2 * l ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hbr : u * l ^ 2 / A + u ^ (1 / 4 : ℝ) * l ^ 2 ≤ 768 * u ^ (3 / 8 : ℝ) := by
    have a1 : u ^ (1 / 4 : ℝ) * l ^ 2 ≤ u ^ (1 / 4 : ℝ) * (256 * u ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog h4pos
    have a2 : u ^ (1 / 4 : ℝ) * (256 * u ^ (1 / 8 : ℝ)) = 256 * u ^ (3 / 8 : ℝ) := by rw [← h14]; ring
    linarith
  have hbr0 : 0 ≤ u * l ^ 2 / A + u ^ (1 / 4 : ℝ) * l ^ 2 := by
    have : 0 ≤ u * l ^ 2 / A := div_nonneg (mul_nonneg hu0.le hl0) (by linarith)
    positivity
  have hP : ‖W‖ ≤ |C| * (768 * u ^ (3 / 8 : ℝ)) :=
    e.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hbr0).trans
      (mul_le_mul_of_nonneg_left hbr (abs_nonneg C)))
  rw [norm_mul]
  calc ‖W‖ * ‖kw 0 u‖ ≤ (|C| * (768 * u ^ (3 / 8 : ℝ))) * ((‖sPt 0‖ + 1) * u ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul hP hk (norm_nonneg _) (by positivity)
    _ = 768 * |C| * (‖sPt 0‖ + 1) * (u ^ (3 / 8 : ℝ) * u ^ (-(3 / 2) : ℝ)) := by ring
    _ = _ := by rw [hpow]

theorem window_step (hI : ExplicitInput g a) (hEF : ExplicitQuarter hI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A B : ℝ, 3 ≤ A → A ≤ B → B ≤ 2 * A →
      ∃ e : ℂ, ‖e‖ ≤ 4 * K * (A ^ (-(1 / 8) : ℝ) - B ^ (-(1 / 8) : ℝ)) ∧
        ∫ u in A..B, Ssum a u * kw 0 u = e - ∑ ρ ∈ box hI A, zI g ρ A B := by
  obtain ⟨C, hC⟩ := hEF
  refine ⟨2 * (768 * |C| * (‖sPt 0‖ + 1)), by positivity, fun A B hA hAB hB => ?_⟩
  have hA1 : (1 : ℝ) < A := by linarith
  have hB1 : (1 : ℝ) < B := by linarith
  have hZ := (zsum_ii hI A hA1 hB1).mul_continuousOn (kw_continuousOn_uIcc 0 hA1 hB1)
  have hPZ := ((Ssum_intervalIntegrable a A B).add (zsum_ii hI A hA1 hB1)).mul_continuousOn
    (kw_continuousOn_uIcc 0 hA1 hB1)
  have h0 : (0 : ℝ) ∉ Set.uIcc A B := by
    rw [Set.uIcc_of_le hAB]; intro h; linarith [h.1]
  refine ⟨∫ u in A..B, (Ssum a u + ∑ ρ ∈ box hI A, (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) * kw 0 u,
    ?_, ?_⟩
  · have hg : IntervalIntegrable (fun u : ℝ => 768 * |C| * (‖sPt 0‖ + 1) * u ^ (-(9 / 8) : ℝ)) volume A B :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hAB (ae_of_all _ fun u hu =>
      err_pointwise hI hC hA hu.1.le (hu.2.trans hB)) hg).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0⟩),
      show (-(9 / 8) : ℝ) + 1 = -(1 / 8) by norm_num]
    ring
  · rw [← integral_box_kw hI A hA1 hB1, ← intervalIntegral.integral_sub hPZ hZ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring

theorem windows_glue (hI : ExplicitInput g a) (K X : ℝ) (hX : 3 ≤ X)
    (hW : ∀ A B : ℝ, X ≤ A → A ≤ B → B ≤ 2 * A →
      ∃ e : ℂ, ‖e‖ ≤ 4 * K * (A ^ (-(1 / 8) : ℝ) - B ^ (-(1 / 8) : ℝ)) ∧
        ∫ u in A..B, Ssum a u * kw 0 u = e - ∑ ρ ∈ box hI A, zI g ρ A B) :
    ∀ m : ℕ, ∀ Y : ℝ, X ≤ Y → Y ≤ X * 2 ^ m → ∃ e : ℂ, ∃ T : ℝ, ∃ A : ℂ → ℝ,
      ‖e‖ ≤ 4 * K * (X ^ (-(1 / 8) : ℝ) - Y ^ (-(1 / 8) : ℝ)) ∧ X ≤ T ∧ T ≤ Y ∧ (∀ ρ, X ≤ A ρ ∧ A ρ ≤ Y) ∧
      (∀ ρ ∈ box hI X, A ρ = X) ∧
      ∫ u in X..Y, Ssum a u * kw 0 u = e - ∑ ρ ∈ box hI T, zI g ρ (A ρ) Y := by
  classical
  intro m
  induction m with
  | zero =>
    intro Y hXY hY
    have hYX : Y = X := le_antisymm (by simpa using hY) hXY
    subst hYX
    refine ⟨0, Y, fun _ => Y, by simp, le_rfl, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl, ?_⟩
    simp [zI]
  | succ m ih =>
    intro Y hXY hY
    by_cases hYm : Y ≤ X * 2 ^ m
    · exact ih Y hXY hYm
    rw [not_le] at hYm
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hXY' : X ≤ X * 2 ^ m := le_mul_of_one_le_right (by linarith) h2m
    have hY2 : Y ≤ 2 * (X * 2 ^ m) := by rw [pow_succ] at hY; linarith
    obtain ⟨e, T, A, he, hT0, hTY, hA, hAX, hG⟩ := ih (X * 2 ^ m) hXY' le_rfl
    obtain ⟨e', he', hG'⟩ := hW (X * 2 ^ m) Y hXY' hYm.le hY2
    refine ⟨e + e', X * 2 ^ m, fun ρ => if ρ ∈ box hI T then A ρ else X * 2 ^ m,
      (norm_add_le _ _).trans (by linarith), hXY', hYm.le, ?_, ?_, ?_⟩
    · intro ρ
      dsimp only
      split_ifs
      · exact ⟨(hA ρ).1, (hA ρ).2.trans hYm.le⟩
      · exact ⟨hXY', hYm.le⟩
    · intro ρ hρ
      dsimp only
      rw [if_pos (box_mono hI hT0 hρ)]
      exact hAX ρ hρ
    · have hsub : box hI T ⊆ box hI (X * 2 ^ m) := box_mono hI hTY
      have h1 : (1 : ℝ) < X := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (Skw_intervalIntegrable a h1 (by linarith : (1 : ℝ) < X * 2 ^ m))
        (Skw_intervalIntegrable a (by linarith : (1 : ℝ) < X * 2 ^ m) (by linarith : (1 : ℝ) < Y)), hG, hG']
      have hpt : ∀ ρ ∈ box hI (X * 2 ^ m),
          zI g ρ (if ρ ∈ box hI T then A ρ else X * 2 ^ m) Y =
            (if ρ ∈ box hI T then zI g ρ (A ρ) (X * 2 ^ m) else 0) + zI g ρ (X * 2 ^ m) Y := by
        intro ρ _
        split_ifs
        · exact (zI_add g ρ (by linarith [(hA ρ).1]) (by linarith) (by linarith)).symm
        · ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
      ring

/-! ### The zeros off the centre -/

theorem re_of_mem_box (hI : ExplicitInput g a) {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ box hI T) : ρ.re = 1 / 2 := by
  obtain ⟨hL, h0, -, -⟩ := mem_box.1 hρ
  exact hI.onLine ρ (by linarith) hL

theorem norm_zI_le (hI : ExplicitInput g a) {T X A B : ℝ} (ρ : ℂ) (hρ : ρ ∈ box hI T) (hne : ρ ≠ sPt 0)
    (hX : 3 ≤ X) (hXA : X ≤ A) (hAB : A ≤ B) :
    ‖zI g ρ A B‖ ≤ (analyticOrderNatAt g ρ : ℝ) * ((4 * ‖sPt 0‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im|))) := by
  have hre := re_of_mem_box hI hρ
  have hα : ρ.im ≠ 0 := by
    intro h
    apply hne
    apply Complex.ext
    · simp [sPt, hre]
    · simp [sPt, h]
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hA3 : 3 ≤ A := hX.trans hXA
  have hexp : ρ + (-(sPt 0) - 1) = ((ρ.im : ℝ) : ℂ) * Complex.I - 1 := by
    apply Complex.ext
    · simp [sPt, hre]; norm_num
    · simp [sPt]
  have hint : zI g ρ A B = ((analyticOrderNatAt g ρ : ℂ) / ρ) * ∫ u in A..B,
      (u : ℂ) ^ (((ρ.im : ℝ) : ℂ) * Complex.I - 1) * (sPt 0 / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2) := by
    unfold zI
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hAB] at hu
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    have hc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
    simp only [kw]
    rw [← hexp, Complex.cpow_add _ _ hc]
    ring
  have hD := dirichlet_integral_bound ρ.im hα (sPt 0) hA3 hAB
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlXA : Real.log X ≤ Real.log A := Real.log_le_log (by linarith) hXA
  have hαpos : 0 < |ρ.im| := abs_pos.2 hα
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  have e : (analyticOrderNatAt g ρ : ℝ) * ((4 * ‖sPt 0‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im|))) =
      (analyticOrderNatAt g ρ : ℝ) / ‖ρ‖ * ((4 * ‖sPt 0‖ + 4) / (|ρ.im| * Real.log X)) := by
    field_simp
  rw [hint, norm_mul, norm_div, Complex.norm_natCast, e]
  refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
  gcongr

/-- **The zeros seen from the centre**: `Σ_{|γ| ≤ T} 1/(|ρ| |γ|)` is bounded uniformly in `T` (the zero at `γ = 0`, if any,
has weight `1/0 = 0`). -/
theorem zsumR_recip_im_le (hI : ExplicitInput g a) :
    ∃ Z : ℝ, ∀ T : ℝ, zsumR g T (fun ρ => 1 / (‖ρ‖ * |ρ.im|)) ≤ Z := by
  classical
  obtain ⟨C', hC'0, hC'⟩ := hI.zero_density
  have hg := hI.entireOne
  set R := zsumR g 1 (fun ρ => 1 / ‖ρ‖ ^ 2) + 2 * C' * RH.PrimesInAP.logSqSum with hR
  refine ⟨2 * R + zsumR g 1 (fun ρ => 1 / (‖ρ‖ * |ρ.im|)), fun T => ?_⟩
  have hsq := RH.PrimesInAP.recip_sq_bound g hg hC'0 hC' T
  rw [zsumR_eq_of g hg T] at hsq ⊢
  have hw0 : ∀ ρ : ℂ, 0 ≤ 1 / (‖ρ‖ * |ρ.im|) := fun ρ => by positivity
  have hpt : ∀ ρ ∈ (zerosBox_finite_of g hg T).toFinset,
      (analyticOrderNatAt g ρ : ℝ) * (1 / (‖ρ‖ * |ρ.im|)) ≤
        2 * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2)) +
          (analyticOrderNatAt g ρ : ℝ) * (if ρ ∈ zerosBox g 1 then 1 / (‖ρ‖ * |ρ.im|) else 0) := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, -⟩ := (zerosBox_finite_of g hg T).mem_toFinset.mp hρ
    have hm : (0 : ℝ) ≤ analyticOrderNatAt g ρ := Nat.cast_nonneg _
    by_cases hd : |ρ.im| ≤ 1
    · rw [if_pos ⟨hL, h0, h1, hd⟩]
      have : 0 ≤ 2 * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2)) := by positivity
      linarith
    · push Not at hd
      have hn : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith) (Complex.abs_im_le_norm ρ)
      have hnb : ‖ρ‖ ≤ 2 * |ρ.im| := by
        have := Complex.norm_le_abs_re_add_abs_im ρ
        rw [abs_of_pos h0] at this; linarith
      have hfar : 1 / (‖ρ‖ * |ρ.im|) ≤ 2 * (1 / ‖ρ‖ ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * (1 / ‖ρ‖ ^ 2) * (‖ρ‖ * |ρ.im|) = 2 * |ρ.im| / ‖ρ‖ := by field_simp
        rw [this, le_div_iff₀ hn]; linarith
      have hite : 0 ≤ (analyticOrderNatAt g ρ : ℝ) * (if ρ ∈ zerosBox g 1 then 1 / (‖ρ‖ * |ρ.im|) else 0) := by
        apply mul_nonneg hm
        split_ifs
        · exact hw0 ρ
        · exact le_rfl
      have := mul_le_mul_of_nonneg_left hfar hm
      nlinarith
  have hind : ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset,
      (analyticOrderNatAt g ρ : ℝ) * (if ρ ∈ zerosBox g 1 then 1 / (‖ρ‖ * |ρ.im|) else 0) ≤
        zsumR g 1 (fun ρ => 1 / (‖ρ‖ * |ρ.im|)) := by
    rw [zsumR_eq_of g hg 1]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact (zerosBox_finite_of g hg 1).mem_toFinset.mpr hx.2
    · intro x _ _
      exact mul_nonneg (Nat.cast_nonneg _) (hw0 x)
  calc ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℝ) * (1 / (‖ρ‖ * |ρ.im|))
      ≤ ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (2 * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2)) +
          (analyticOrderNatAt g ρ : ℝ) * (if ρ ∈ zerosBox g 1 then 1 / (‖ρ‖ * |ρ.im|) else 0)) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2) +
        ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset,
          (analyticOrderNatAt g ρ : ℝ) * (if ρ ∈ zerosBox g 1 then 1 / (‖ρ‖ * |ρ.im|) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) hind

theorem norm_sum_zI_erase_le (hI : ExplicitInput g a) {Z : ℝ}
    (hZ : ∀ T : ℝ, zsumR g T (fun ρ => 1 / (‖ρ‖ * |ρ.im|)) ≤ Z) {T X Y : ℝ}
    (hX : 3 ≤ X) (A : ℂ → ℝ) (hA : ∀ ρ, X ≤ A ρ ∧ A ρ ≤ Y) :
    ‖∑ ρ ∈ (box hI T).erase (sPt 0), zI g ρ (A ρ) Y‖ ≤ (4 * ‖sPt 0‖ + 4) / Real.log X * Z := by
  have hc : 0 ≤ (4 * ‖sPt 0‖ + 4) / Real.log X := div_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hw : ∀ ρ : ℂ, 0 ≤ (analyticOrderNatAt g ρ : ℝ) * ((4 * ‖sPt 0‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im|))) :=
    fun ρ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc (by positivity))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ρ ∈ (box hI T).erase (sPt 0), ‖zI g ρ (A ρ) Y‖
      ≤ ∑ ρ ∈ (box hI T).erase (sPt 0),
          (analyticOrderNatAt g ρ : ℝ) * ((4 * ‖sPt 0‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im|))) :=
        Finset.sum_le_sum fun ρ hρ => norm_zI_le hI ρ (Finset.mem_of_mem_erase hρ) (Finset.ne_of_mem_erase hρ)
          hX (hA ρ).1 (hA ρ).2
    _ ≤ ∑ ρ ∈ box hI T,
          (analyticOrderNatAt g ρ : ℝ) * ((4 * ‖sPt 0‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im|))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun ρ _ _ => hw ρ
    _ = (4 * ‖sPt 0‖ + 4) / Real.log X * zsumR g T (fun ρ => 1 / (‖ρ‖ * |ρ.im|)) := by
        rw [zsumR_eq_of g hI.entireOne T, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hZ T) hc

/-! ### The central zero -/

/-- **The central zero's own term**: `u^{½} k(u) = (1/u)(½/log u + 1/log² u)`, so
`zI ½ A B = m (log log B − log log A) + (m/½)(1/log A − 1/log B)`. -/
theorem zI_centre (g : ℂ → ℂ) {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    zI g (sPt 0) A B = (analyticOrderNatAt g (sPt 0) : ℂ) *
        ((Real.log (Real.log B) - Real.log (Real.log A) : ℝ) : ℂ) +
      (analyticOrderNatAt g (sPt 0) : ℂ) / sPt 0 * (((Real.log A)⁻¹ - (Real.log B)⁻¹ : ℝ) : ℂ) := by
  set m : ℂ := (analyticOrderNatAt g (sPt 0) : ℂ)
  have hs0 : sPt 0 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [sPt] at this
  have hsub : ∀ x ∈ Set.uIcc A B, 1 < x := fun x hx => by rw [Set.uIcc_of_le hAB] at hx; linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc A B, HasDerivAt
      (fun y : ℝ => m * ((Real.log (Real.log y) : ℝ) : ℂ) - m / sPt 0 * (((Real.log y)⁻¹ : ℝ) : ℂ))
      (m * ((x : ℂ) ^ (sPt 0) / sPt 0) * kw 0 x) x := by
    intro x hx
    have hx1 := hsub x hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos hx1
    have h1 := ((Real.hasDerivAt_log hx0.ne').log hl.ne').ofReal_comp
    have h2 := ((Real.hasDerivAt_log hx0.ne').inv hl.ne').ofReal_comp
    refine ((h1.const_mul m).sub (h2.const_mul (m / sPt 0))).congr_deriv ?_
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    have hlc : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    have hc : (x : ℂ) ^ (sPt 0) * (x : ℂ) ^ (-(sPt 0) - 1) = (x : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hxc, show sPt 0 + (-(sPt 0) - 1) = -1 by ring, Complex.cpow_neg_one]
    unfold kw
    have e : m * ((x : ℂ) ^ (sPt 0) / sPt 0) *
        ((x : ℂ) ^ (-(sPt 0) - 1) * (sPt 0 / (Real.log x : ℂ) + 1 / (Real.log x : ℂ) ^ 2)) =
        m / sPt 0 * ((x : ℂ) ^ (sPt 0) * (x : ℂ) ^ (-(sPt 0) - 1)) *
          (sPt 0 / (Real.log x : ℂ) + 1 / (Real.log x : ℂ) ^ 2) := by ring
    rw [e, hc]
    push_cast
    field_simp
    ring
  unfold zI
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (zterm_ii g (sPt 0) hA (by linarith))]
  push_cast
  ring

/-- Off the box the order is `0`: if `½` is not a zero in the box, `m(½) = 0`. -/
theorem order_centre_eq_zero_of (hI : ExplicitInput g a) {T : ℝ} (hT : 0 ≤ T) (h : sPt 0 ∉ box hI T) :
    analyticOrderNatAt g (sPt 0) = 0 := by
  have hne : g (sPt 0) ≠ 0 := by
    intro h0
    apply h
    rw [mem_box]
    refine ⟨h0, by simp [sPt], by simp [sPt]; norm_num, by simp [sPt]; exact hT⟩
  have h1 : analyticOrderAt g (sPt 0) = 0 :=
    (analyticOrderAt_eq_zero).2 (Or.inr hne)
  simp [analyticOrderNatAt, h1]

/-- The box sum is the sum off the centre plus the centre's term, in every case. -/
theorem sum_box_split (hI : ExplicitInput g a) {T X Y : ℝ} (hX : 1 < X) (hXT : X ≤ T) (A : ℂ → ℝ)
    (hAX : ∀ ρ ∈ box hI X, A ρ = X) :
    ∑ ρ ∈ box hI T, zI g ρ (A ρ) Y = ∑ ρ ∈ (box hI T).erase (sPt 0), zI g ρ (A ρ) Y + zI g (sPt 0) X Y := by
  classical
  by_cases h : sPt 0 ∈ box hI T
  · rw [← Finset.add_sum_erase _ _ h, add_comm]
    have hX' : sPt 0 ∈ box hI X := by
      obtain ⟨h0, h1, h2, -⟩ := mem_box.1 h
      exact mem_box.2 ⟨h0, h1, h2, by simp [sPt]; linarith⟩
    rw [hAX _ hX']
  · rw [Finset.erase_eq_of_notMem h]
    have hm := order_centre_eq_zero_of hI (by linarith) h
    have : zI g (sPt 0) X Y = 0 := by unfold zI; simp [hm]
    rw [this, add_zero]

/-- **The Euler log's integral at the centre, with the central zero's `log log`, converges**: `J(x) + m₀ log log x` has a
limit, `m₀` the order of `g` at `½`. -/
theorem Jc_tendsto (hI : ExplicitInput g a) (hEF : ExplicitQuarter hI) :
    ∃ J : ℂ, Tendsto (fun x : ℝ => Jc a x + (analyticOrderNatAt g (sPt 0) : ℂ) *
      ((Real.log (Real.log x) : ℝ) : ℂ)) atTop (𝓝 J) := by
  obtain ⟨K, hK0, hKW⟩ := window_step hI hEF
  obtain ⟨Z, hZ⟩ := zsumR_recip_im_le hI
  set m : ℂ := (analyticOrderNatAt g (sPt 0) : ℂ) with hm
  set F : ℝ → ℂ := fun x => Jc a x + m * ((Real.log (Real.log x) : ℝ) : ℂ) with hF
  have key : ∀ X Y : ℝ, 3 ≤ X → X ≤ Y →
      ‖F Y - F X‖ ≤ 4 * K * X ^ (-(1 / 8) : ℝ) + (4 * ‖sPt 0‖ + 4) / Real.log X * Z +
        ‖m / sPt 0‖ * (2 / Real.log X) := by
    intro X Y hX hXY
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y / X) (by norm_num : (1 : ℝ) < 2)
    have hYm : Y ≤ X * 2 ^ n := by
      rw [div_lt_iff₀ (by linarith)] at hn; linarith
    obtain ⟨e, T, A, he, hXT, -, hA, hAX, hEq⟩ := windows_glue hI K X hX
      (fun A B hA hAB hB => hKW A B (hX.trans hA) hAB hB) n Y hXY hYm
    have hJ : Jc a Y - Jc a X = ∫ u in X..Y, Ssum a u * kw 0 u := by
      unfold Jc
      rw [intervalIntegral.integral_interval_sub_left
        (Skw_intervalIntegrable a (by norm_num) (by linarith : (1 : ℝ) < Y))
        (Skw_intervalIntegrable a (by norm_num) (by linarith : (1 : ℝ) < X))]
    have hsplit := sum_box_split hI (by linarith) hXT A hAX (Y := Y)
    have hcen := zI_centre g (by linarith : (1 : ℝ) < X) hXY
    have hs := norm_sum_zI_erase_le hI hZ (T := T) hX A hA
    have hdiff : F Y - F X = e - ∑ ρ ∈ (box hI T).erase (sPt 0), zI g ρ (A ρ) Y -
        m / sPt 0 * (((Real.log X)⁻¹ - (Real.log Y)⁻¹ : ℝ) : ℂ) := by
      have h1 : F Y - F X = (Jc a Y - Jc a X) + m * ((Real.log (Real.log Y) - Real.log (Real.log X) : ℝ) : ℂ) := by
        simp only [hF]; push_cast; ring
      rw [h1, hJ, hEq, hsplit, hcen]
      ring
    have hlX : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hlY : Real.log X ≤ Real.log Y := Real.log_le_log (by linarith) hXY
    have hr : ‖(((Real.log X)⁻¹ - (Real.log Y)⁻¹ : ℝ) : ℂ)‖ ≤ 2 / Real.log X := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : (Real.log Y)⁻¹ ≤ (Real.log X)⁻¹ := inv_anti₀ (by linarith) hlY
      have h3 : 0 ≤ (Real.log Y)⁻¹ := inv_nonneg.2 (by linarith)
      rw [abs_of_nonneg (by linarith), div_eq_mul_inv]
      linarith
    have hY0 : 0 ≤ Y ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [hdiff]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ hs)) ?_
    · nlinarith [mul_nonneg hK0 hY0]
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have hB : Tendsto (fun X : ℝ => 4 * K * X ^ (-(1 / 8) : ℝ) + (4 * ‖sPt 0‖ + 4) / Real.log X * Z +
      ‖m / sPt 0‖ * (2 / Real.log X)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (4 * K)
    have h2 := ((tendsto_const_nhds (x := 4 * ‖sPt 0‖ + 4)).div_atTop Real.tendsto_log_atTop).mul_const Z
    have h3 := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_log_atTop).const_mul ‖m / sPt 0‖
    simpa using (h1.add h2).add h3
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN1, hN2⟩ := ((hB.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (3 : ℝ))).exists
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (key N n hN2 hn) hN1

/-! ### Partial summation -/

theorem eulerLogC_eq (ha0 : a 0 = 0) (ha1 : a 1 = 0) (x : ℝ) (hx : 2 ≤ x) :
    eulerLogC a x = Ssum a x * Gw 0 x + Jc a x := by
  have hpos : ∀ u ∈ Set.Icc 2 x, 1 < u := fun u hu => by linarith [hu.1]
  have hpos' : ∀ u ∈ Set.uIcc 2 x, 1 < u := fun u hu => hpos u (by rwa [Set.uIcc_of_le hx] at hu)
  have habel := sum_mul_eq_sub_integral_mul₁ a ha0 ha1 x (f := Gw 0)
    (fun u hu => (hasDerivAt_Gw 0 (hpos u hu)).differentiableAt)
    (((continuousOn_kw 0 hpos).neg).integrableOn_Icc.congr_fun
      (fun u hu => ((hasDerivAt_Gw 0 (hpos u hu)).deriv).symm) measurableSet_Icc)
  rw [sum_Icc_zero_eq_Icc_one _ (by simp [ha0]), sum_Icc_zero_eq_Icc_one _ ha0,
    ← intervalIntegral.integral_of_le hx] at habel
  have hint : ∫ u in (2 : ℝ)..x, deriv (Gw 0) u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, a k =
      -∫ u in (2 : ℝ)..x, Ssum a u * kw 0 u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [(hasDerivAt_Gw 0 (hpos' u hu)).deriv, sum_Icc_zero_eq_Icc_one _ ha0]
    simp only [Ssum]
    ring
  rw [hint] at habel
  unfold eulerLogC Jc
  rw [show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * Gw 0 n) = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Gw 0 k * a k from
    Finset.sum_congr rfl fun k _ => mul_comm _ _, habel]
  simp only [Ssum]
  ring

/-! ### The front average of the boundary term -/

theorem window_integral_bound (hI : ExplicitInput g a) (hEF : ExplicitQuarter hI) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x → ‖∫ u in x..(2 * x), Ssum a u‖ ≤ K₀ * (x * Real.sqrt x) := by
  obtain ⟨C, hC⟩ := hEF
  obtain ⟨C', hC'0, hC'⟩ := hI.zero_density
  have hg := hI.entireOne
  set R := max (zsumR g 1 (fun ρ => 1 / ‖ρ‖ ^ 2) + 2 * C' * RH.PrimesInAP.logSqSum) 0 with hR
  have hRb : ∀ T, zsumR g T (fun ρ => 1 / ‖ρ‖ ^ 2) ≤ R := fun T =>
    (RH.PrimesInAP.recip_sq_bound g hg hC'0 hC' T).trans (le_max_left _ _)
  refine ⟨384 * |C| + 4 * R, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hx1 : (1 : ℝ) < x := by linarith
  have hx21 : (1 : ℝ) < 2 * x := by linarith
  set Zf : ℝ → ℂ := fun u => ∑ ρ ∈ box hI x, (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) with hZf
  have hsx : Real.sqrt x ≥ 0 := Real.sqrt_nonneg x
  -- the error part
  have hE : ‖∫ u in x..(2 * x), (Ssum a u + Zf u)‖ ≤ 384 * |C| * Real.sqrt x * |2 * x - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le hxx] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hu1 : 1 ≤ u := by linarith [hu.1]
    have e := hC u x (by linarith) hu.1.le
    have hlog := log_sq_le hu1
    have h14 : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = Real.sqrt u := by
      rw [← Real.rpow_add hu0, Real.sqrt_eq_rpow]; norm_num
    have h1 : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have hsu : Real.sqrt u ≤ 2 * Real.sqrt x := by
      calc Real.sqrt u ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hu.2
        _ = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
        _ ≤ 2 * Real.sqrt x := by
          have : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right this hsx
    have hl0 : 0 ≤ Real.log u ^ 2 := sq_nonneg _
    have hfrac : u * Real.log u ^ 2 / x ≤ 2 * Real.log u ^ 2 := by
      rw [div_le_iff₀ hx0]; nlinarith [hu.2]
    have hbr : u * Real.log u ^ 2 / x + u ^ (1 / 4 : ℝ) * Real.log u ^ 2 ≤ 192 * Real.sqrt u := by
      have a1 : u ^ (1 / 4 : ℝ) * Real.log u ^ 2 ≤ u ^ (1 / 4 : ℝ) * (64 * u ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have a2 : Real.log u ^ 2 ≤ 64 * Real.sqrt u := by
        rw [← h14]; nlinarith
      nlinarith
    have hbr0 : 0 ≤ u * Real.log u ^ 2 / x + u ^ (1 / 4 : ℝ) * Real.log u ^ 2 := by
      have : 0 ≤ u * Real.log u ^ 2 / x := div_nonneg (mul_nonneg hu0.le hl0) hx0.le
      positivity
    calc ‖Ssum a u + Zf u‖ ≤ |C| * (u * Real.log u ^ 2 / x + u ^ (1 / 4 : ℝ) * Real.log u ^ 2) :=
          e.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hbr0)
      _ ≤ |C| * (192 * (2 * Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left (hbr.trans (by linarith)) (abs_nonneg C)
      _ = 384 * |C| * Real.sqrt x := by ring
  -- the zeros' part
  have hZint : ∫ u in x..(2 * x), Zf u = ∑ ρ ∈ box hI x, (analyticOrderNatAt g ρ : ℂ) / ρ *
      (((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) / (ρ + 1) := by
    simp only [hZf]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hre := re_of_mem_box hI hρ
      have hr1 : ρ ≠ -1 := by intro h; rw [h] at hre; norm_num at hre
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        integral_cpow (Or.inl (by rw [hre]; norm_num))]
      ring
    · intro ρ _
      have h0 : (0 : ℝ) ∉ Set.uIcc x (2 * x) := by
        rw [Set.uIcc_of_le hxx]; intro h; linarith [h.1]
      exact ((intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).div_const ρ).const_mul _
  have hZb : ‖∫ u in x..(2 * x), Zf u‖ ≤ 4 * R * (x * Real.sqrt x) := by
    rw [hZint]
    refine (norm_sum_le _ _).trans ?_
    have hx32 : (x : ℝ) ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one, Real.sqrt_eq_rpow]
    have h2x32 : (2 * x : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 * (x * Real.sqrt x) := by
      rw [Real.mul_rpow (by norm_num) hx0.le, hx32]
      have : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have : 0 ≤ x * Real.sqrt x := by positivity
      nlinarith
    have hpt : ∀ ρ ∈ box hI x, ‖(analyticOrderNatAt g ρ : ℂ) / ρ *
        (((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) / (ρ + 1)‖ ≤
        4 * (x * Real.sqrt x) * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2)) := by
      intro ρ hρ
      have hre := re_of_mem_box hI hρ
      have hρ0 : 0 < ‖ρ‖ := by
        have := Complex.abs_re_le_norm ρ; rw [hre] at this; linarith [abs_nonneg (1 / 2 : ℝ)]
      have hρ1 : ‖ρ‖ ≤ ‖ρ + 1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg ρ), ← Real.sqrt_sq (norm_nonneg (ρ + 1))]
        apply Real.sqrt_le_sqrt
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
        rw [hre]; nlinarith
      have hre1 : (ρ + 1).re = 3 / 2 := by simp [hre]; norm_num
      have hn1 : ‖((2 * x : ℝ) : ℂ) ^ (ρ + 1)‖ = (2 * x) ^ ((3 : ℝ) / 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre1]
      have hn2 : ‖(x : ℂ) ^ (ρ + 1)‖ = x * Real.sqrt x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre1, hx32]
      have hnum : ‖((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖ ≤ 4 * (x * Real.sqrt x) := by
        refine (norm_sub_le _ _).trans ?_
        rw [hn1, hn2]; linarith
      rw [norm_div, norm_mul, norm_div, Complex.norm_natCast]
      have hρ10 : 0 < ‖ρ + 1‖ := lt_of_lt_of_le hρ0 hρ1
      rw [div_le_iff₀ hρ10]
      calc (analyticOrderNatAt g ρ : ℝ) / ‖ρ‖ * ‖((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖
          ≤ (analyticOrderNatAt g ρ : ℝ) / ‖ρ‖ * (4 * (x * Real.sqrt x)) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = 4 * (x * Real.sqrt x) * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2)) * ‖ρ‖ := by
            field_simp
        _ ≤ 4 * (x * Real.sqrt x) * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2)) * ‖ρ + 1‖ :=
            mul_le_mul_of_nonneg_left hρ1 (by positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hs : ∑ ρ ∈ box hI x, (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2) ≤ R := by
      have := hRb x; rwa [zsumR_eq_of g hg x] at this
    have : 0 ≤ 4 * (x * Real.sqrt x) := by positivity
    nlinarith
  have hsplit : ∫ u in x..(2 * x), Ssum a u = (∫ u in x..(2 * x), (Ssum a u + Zf u)) - ∫ u in x..(2 * x), Zf u := by
    rw [← intervalIntegral.integral_sub ((Ssum_intervalIntegrable a x (2 * x)).add (zsum_ii hI x hx1 hx21))
      (zsum_ii hI x hx1 hx21)]
    simp
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [show |2 * x - x| = x by rw [abs_of_nonneg (by linarith)]; ring] at hE
  nlinarith

theorem psiOneC_bound (hI : ExplicitInput g a) (hEF : ExplicitQuarter hI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ u → ‖psiOneC a u‖ ≤ K * u ^ ((3 : ℝ) / 2) := by
  obtain ⟨K₀, hK₀, hW⟩ := window_integral_bound hI hEF
  have hI' : ∀ x y : ℝ, IntervalIntegrable (Ssum a) volume x y := Ssum_intervalIntegrable a
  have hbase : ∀ u : ℝ, 1 ≤ u → u ≤ 4 → ‖psiOneC a u‖ ≤ ∫ w in (1 : ℝ)..4, ‖Ssum a w‖ := by
    intro u hu1 hu4
    unfold psiOneC
    refine (intervalIntegral.norm_integral_le_integral_norm hu1).trans ?_
    refine intervalIntegral.integral_mono_interval le_rfl hu1 hu4 ?_ (hI' 1 4).norm
    exact Filter.Eventually.of_forall fun w => norm_nonneg _
  generalize hBd : (∫ w in (1 : ℝ)..4, ‖Ssum a w‖) = B at hbase
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbase 1 le_rfl (by norm_num))
  have hstep : ∀ n : ℕ, ∀ u : ℝ, 1 ≤ u → u ≤ 4 * 2 ^ n → ‖psiOneC a u‖ ≤ B + K₀ * (u * Real.sqrt u) := by
    intro n
    induction n with
    | zero =>
      intro u hu1 hu4
      have h := hbase u hu1 (by simpa using hu4)
      have : 0 ≤ K₀ * (u * Real.sqrt u) := by positivity
      linarith
    | succ n ih =>
      intro u hu1 hun
      by_cases h4 : u ≤ 4
      · have h := hbase u hu1 h4
        have : 0 ≤ K₀ * (u * Real.sqrt u) := by positivity
        linarith
      · replace h4 := not_le.mp h4
        have hsplit : psiOneC a u = psiOneC a (u / 2) + ∫ w in (u / 2)..(2 * (u / 2)), Ssum a w := by
          unfold psiOneC
          rw [show 2 * (u / 2) = u by ring]
          exact (intervalIntegral.integral_add_adjacent_intervals (hI' 1 (u / 2)) (hI' (u / 2) u)).symm
        have h1 := ih (u / 2) (by linarith) (by rw [pow_succ] at hun; linarith)
        have h2 := hW (u / 2) (by linarith)
        have hsq : Real.sqrt (u / 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
        have hmono : K₀ * (u / 2 * Real.sqrt (u / 2)) + K₀ * (u / 2 * Real.sqrt (u / 2)) ≤
            K₀ * (u * Real.sqrt u) := by
          have : u / 2 * Real.sqrt (u / 2) + u / 2 * Real.sqrt (u / 2) ≤ u * Real.sqrt u := by nlinarith
          nlinarith
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        linarith
  refine ⟨B + K₀, by positivity, fun u hu => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, u ≤ 4 * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt u (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]⟩
  have h := hstep n u hu hn
  have e32 : u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]
  rw [e32]
  have hus : 1 ≤ u * Real.sqrt u := by
    have : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu
    nlinarith
  nlinarith

theorem continuousWithinAt_Ioi_Ssum (a : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt (Ssum a) (Set.Ioi x) x := by
  unfold Ssum
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one x)] with w hw
  rw [(Nat.floor_eq_iff (by linarith [hw.1])).2 ⟨(Nat.floor_le hx).trans hw.1.le, hw.2⟩]

theorem hasDerivWithinAt_psiOneC (a : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (psiOneC a) (Ssum a x) (Set.Ioi x) x := by
  have h := intervalIntegral.integral_hasDerivWithinAt_right (a := 1) (b := x) (s := Set.Ici x) (t := Set.Ioi x)
    (Ssum_intervalIntegrable a 1 x) (measurable_Ssum a).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuousWithinAt_Ioi_Ssum a hx)
  exact h.mono Set.Ioi_subset_Ici_self

/-- **The boundary term averaged over the front tends to `0`**: `(1/x) ∫ₓ^{2x} S(v) v^{−½}/log v dv → 0`. -/
theorem avg_boundaryC_tendsto (hI : ExplicitInput g a) (hEF : ExplicitQuarter hI) :
    Tendsto (fun x : ℝ => (1 / (x : ℂ)) * ∫ v in x..(2 * x), Ssum a v * Gw 0 v) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := psiOneC_bound hI hEF
  have hlim : Tendsto (fun x : ℝ => K * (‖sPt 0‖ + 4) / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero_norm' ?_ hlim
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx2 : 2 ≤ x := he2.trans hx
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hL0 : 0 < Real.log x := by linarith
  have hpos : ∀ v ∈ Set.uIcc x (2 * x), 1 < v := fun v hv => by
    rw [Set.uIcc_of_le hxx] at hv; linarith [hv.1]
  have hbp : ∫ v in x..(2 * x), Ssum a v * Gw 0 v =
      Gw 0 (2 * x) * psiOneC a (2 * x) - Gw 0 x * psiOneC a x -
        ∫ v in x..(2 * x), (-kw 0 v) * psiOneC a v := by
    rw [show (∫ v in x..(2 * x), Ssum a v * Gw 0 v) = ∫ v in x..(2 * x), Gw 0 v * Ssum a v from
        intervalIntegral.integral_congr fun v _ => mul_comm _ _]
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := Gw 0) (v := psiOneC a) (u' := fun v => -kw 0 v)
      (continuousOn_Gw 0 hpos) ?_ ?_ ?_ ?_ (Ssum_intervalIntegrable a x (2 * x))
    · exact (intervalIntegral.continuous_primitive (fun x y => Ssum_intervalIntegrable a x y) 1).continuousOn
    · intro v hv
      rw [min_eq_left hxx, max_eq_right hxx] at hv
      exact (hasDerivAt_Gw 0 (by linarith [hv.1])).hasDerivWithinAt
    · intro v hv
      rw [min_eq_left hxx, max_eq_right hxx] at hv
      exact hasDerivWithinAt_psiOneC a (by linarith [hv.1])
    · exact (continuousOn_kw 0 hpos).neg.intervalIntegrable
  have hb1 : ‖Gw 0 (2 * x) * psiOneC a (2 * x)‖ ≤ K * (2 * x) / Real.log x :=
    (norm_Gw_mul_le 0 (by linarith) _ (hK (2 * x) (by linarith))).trans
      (div_le_div_of_nonneg_left (mul_nonneg hK0 (by linarith)) hL0 (Real.log_le_log hx0 hxx))
  have hb2 : ‖Gw 0 x * psiOneC a x‖ ≤ K * x / Real.log x :=
    norm_Gw_mul_le 0 (by linarith) _ (hK x (by linarith))
  have hb3 : ‖∫ v in x..(2 * x), (-kw 0 v) * psiOneC a v‖ ≤ (‖sPt 0‖ + 1) * K / Real.log x * |2 * x - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hxx] at hv
    have hv1 : 1 < v := by linarith [hv.1]
    have hv0 : 0 < v := by linarith
    have hlv : Real.log x ≤ Real.log v := Real.log_le_log hx0 hv.1.le
    have hkw := RH.DeepLine.EulerLog.norm_kw_le 0 hv1 (hL.trans hlv)
    have hk := hK v hv1.le
    have hsK : 0 ≤ (‖sPt 0‖ + 1) * K := mul_nonneg (by positivity) hK0
    rw [norm_mul, norm_neg]
    calc ‖kw 0 v‖ * ‖psiOneC a v‖ ≤ (v ^ (-(3 : ℝ) / 2) * ((‖sPt 0‖ + 1) / Real.log v)) * (K * v ^ ((3 : ℝ) / 2)) :=
          mul_le_mul hkw hk (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hv0.le _) (div_nonneg (by positivity) (by linarith)))
      _ = (‖sPt 0‖ + 1) * K / Real.log v * (v ^ (-(3 : ℝ) / 2) * v ^ ((3 : ℝ) / 2)) := by ring
      _ = (‖sPt 0‖ + 1) * K / Real.log v := by rw [← Real.rpow_add hv0]; norm_num
      _ ≤ (‖sPt 0‖ + 1) * K / Real.log x := div_le_div_of_nonneg_left hsK hL0 hlv
  have habs : |2 * x - x| = x := by rw [abs_of_nonneg (by linarith)]; ring
  rw [habs] at hb3
  have hN : ‖Gw 0 (2 * x) * psiOneC a (2 * x) - Gw 0 x * psiOneC a x -
      ∫ v in x..(2 * x), (-kw 0 v) * psiOneC a v‖ ≤
      K * (2 * x) / Real.log x + K * x / Real.log x + (‖sPt 0‖ + 1) * K / Real.log x * x :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) hb3)
  rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hx0.le, hbp]
  calc 1 / x * ‖Gw 0 (2 * x) * psiOneC a (2 * x) - Gw 0 x * psiOneC a x -
        ∫ v in x..(2 * x), (-kw 0 v) * psiOneC a v‖ ≤
        1 / x * (K * (2 * x) / Real.log x + K * x / Real.log x + (‖sPt 0‖ + 1) * K / Real.log x * x) :=
        mul_le_mul_of_nonneg_left hN (one_div_pos.2 hx0).le
    _ = K * (‖sPt 0‖ + 4) / Real.log x := by field_simp; ring

/-- The boundary term is integrable on every front `[x, 2x]`, `x ≥ 2`. -/
theorem boundary_ii (a : ℕ → ℂ) {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun v => Ssum a v * Gw 0 v) volume x (2 * x) := by
  refine (Ssum_intervalIntegrable a x (2 * x)).mul_continuousOn (continuousOn_Gw 0 ?_)
  intro u hu
  rw [Set.uIcc_of_le (by linarith)] at hu
  linarith [hu.1]

end RH.DeepCentre.Centre
