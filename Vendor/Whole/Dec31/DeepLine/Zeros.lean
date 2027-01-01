import Vendor.Whole.Dec31.DeepLine.Inputs
import Vendor.Whole.Dec26.PrimesInAP.DirichletZeros
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors

/-!
# DeepLine.Zeros: the zeros in a window, from the tree

Four results of Alpöge's tree that the November files used, in his words on his definitions, proved here from the tree:
* **`zfin`**: the zeros of `L(s, χ)` in `0 < Re s < 1`, `|Im s − t| ≤ T` are finitely many (his
  `GlobalTheory.ExplicitFormulaRight.zfin`);
* **`zsumR_eq`**: the finsum `zsumR` is the finite sum over them (his `zsumR_eq`);
* **`zeroCount_holds`**: at most `C log(q(|t| + 2))` zeros, with multiplicity, in a unit window, one `C` for every primitive
  `χ` (his `GlobalTheory.Mem.An.zeroCount_holds`, the statement `ZeroCount`);
* **`recip_bound`**: `Σ_{|γ| ≤ 1} 1/|ρ| ≤ C q² log²(3q)` and `Σ_{|γ| ≤ T} 1/|ρ| ≤ C q² log²(3q) + C log²(qT)` (his
  `GlobalTheory.ExplicitFormulaRight.recip_bound`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepLine

open GlobalTheory.Mem.An

/-- Alpöge's `GlobalTheory.Mem.An.ZeroCount`, word for word. -/
def ZeroCount : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
    zsumR χ t 1 (fun _ => 1) ≤ C * Real.log (q * (|t| + 2))


/-! ### The entire function carrying the strip zeros of `L(χ, ·)`

`Gχ χ` is `L(χ, ·)` for `χ ≠ 1` and Mathlib's `LFunctionTrivChar₁ q = (s − 1) L(1, s)` (the pole removed) for `χ = 1`. It is
entire with `Gχ χ 1 ≠ 0` (`RH.NFExplicit.EntireOne`), and off `s = 1` it is `L(χ, ·)` times a function with no zero, so its
zeros in the strip, and their orders, are those of `L(χ, ·)`. -/

open RH.NFExplicit

open Classical in
/-- `L(χ, ·)` with the pole at `1` multiplied away when `χ = 1`. -/
def Gχ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else DirichletCharacter.LFunction χ

open Classical in
/-- The factor: `s − 1` for `χ = 1`, else `1`. -/
def Eχ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := if χ = 1 then s - 1 else 1

theorem entireOne_G {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : EntireOne (Gχ χ) := by
  by_cases h : χ = 1
  · subst h
    simp only [Gχ, if_true]
    exact ⟨DirichletCharacter.differentiable_LFunctionTrivChar₁ q,
      DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q⟩
  · simp only [Gχ, h, if_false]
    exact RH.PrimesInAP.entireOne_L χ h

theorem G_eventually {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    Gχ χ =ᶠ[nhds s] fun z => Eχ χ z * DirichletCharacter.LFunction χ z := by
  by_cases h : χ = 1
  · subst h
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    simp only [Gχ, Eχ, if_true]
    exact Function.update_of_ne hz _ _
  · filter_upwards with z
    simp [Gχ, Eχ, h]

theorem E_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) : Eχ χ s ≠ 0 := by
  by_cases h : χ = 1
  · simp only [Eχ, h, if_true]; exact sub_ne_zero.mpr hs
  · simp [Eχ, h]

theorem G_eq_zero_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    Gχ χ s = 0 ↔ DirichletCharacter.LFunction χ s = 0 := by
  rw [(G_eventually χ hs).self_of_nhds, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (E_ne_zero χ hs), Or.inr⟩

theorem analyticAt_L {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {1}ᶜ := fun z hz =>
    (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hs)

theorem analyticAt_E {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : AnalyticAt ℂ (Eχ χ) s := by
  by_cases h : χ = 1
  · have e : Eχ χ = fun z => z - 1 := by funext z; simp [Eχ, h]
    rw [e]; fun_prop
  · have e : Eχ χ = fun _ => 1 := by funext z; simp [Eχ, h]
    rw [e]; exact analyticAt_const

theorem order_G {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    analyticOrderNatAt (Gχ χ) s = zmult χ s := by
  unfold zmult analyticOrderNatAt
  rw [analyticOrderAt_congr (G_eventually χ hs)]
  have := analyticOrderAt_mul (analyticAt_E χ s) (analyticAt_L χ hs)
  simp only [Pi.mul_def] at this
  rw [this, (analyticAt_E χ s).analyticOrderAt_eq_zero.mpr (E_ne_zero χ hs), zero_add]

theorem ne_one_of_re {s : ℂ} (h : s.re < 1) : s ≠ 1 := by
  rintro rfl; simp at h

theorem zerosIn_subset_box {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) :
    zerosIn χ t T ⊆ zerosBox (Gχ χ) (|t| + T) := by
  rintro ρ ⟨h0, h1, h2, h3⟩
  refine ⟨(G_eq_zero_iff χ (ne_one_of_re h1)).mpr h3, h0, h1, ?_⟩
  calc |ρ.im| = |(ρ.im - t) + t| := by ring_nf
    _ ≤ |ρ.im - t| + |t| := abs_add_le _ _
    _ ≤ |t| + T := by linarith

theorem zerosIn_eq_near {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    zerosIn χ t 1 = zerosNear (Gχ χ) t := by
  ext ρ
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨(G_eq_zero_iff χ (ne_one_of_re h1)).mpr h3, h0, h1, h2⟩
  · rintro ⟨h3, h0, h1, h2⟩; exact ⟨h0, h1, h2, (G_eq_zero_iff χ (ne_one_of_re h1)).mp h3⟩

theorem zerosIn_eq_box {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    zerosIn χ 0 T = zerosBox (Gχ χ) T := by
  ext ρ
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨(G_eq_zero_iff χ (ne_one_of_re h1)).mpr h3, h0, h1, by simpa using h2⟩
  · rintro ⟨h3, h0, h1, h2⟩
    exact ⟨h0, h1, by simpa using h2, (G_eq_zero_iff χ (ne_one_of_re h1)).mp h3⟩

theorem zsumR_one_eq_countNear {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    zsumR χ t 1 (fun _ => 1) = countNear (Gχ χ) t := by
  unfold GlobalTheory.Mem.An.zsumR countNear
  rw [zerosIn_eq_near]
  refine finsum_mem_congr rfl fun ρ hρ => ?_
  rw [order_G χ (ne_one_of_re hρ.2.2.1), mul_one]

theorem zsumR_eq_box {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (f : ℂ → ℝ) :
    zsumR χ 0 T f = RH.NFExplicit.zsumR (Gχ χ) T f := by
  unfold GlobalTheory.Mem.An.zsumR RH.NFExplicit.zsumR
  rw [zerosIn_eq_box]
  refine finsum_mem_congr rfl fun ρ hρ => ?_
  rw [order_G χ (ne_one_of_re hρ.2.2.1)]

/-- `(s − 1) ζ(s)`, as Mathlib's `LFunctionTrivChar₁ 1`, continues `(s − 1) ζ_ℚ`. -/
theorem isContinuation_trivChar₁_one : IsContinuation ℚ (DirichletCharacter.LFunctionTrivChar₁ 1) := by
  refine ⟨DirichletCharacter.differentiable_LFunctionTrivChar₁ 1,
    DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1, fun s hs => ?_⟩
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  simp only [DirichletCharacter.LFunctionTrivChar₁, DirichletCharacter.LFunctionTrivChar]
  rw [Function.update_of_ne hs1, DirichletCharacter.LFunction_modOne_eq, RH.OpenAIERH.dedekindZeta_rat s hs]

/-- A primitive trivial character has modulus one (the proof of `RH.FormalConjectures.modulus_one_of_primitive_one`). -/
theorem modulus_one_of_primitive_one' {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (h1 : χ = 1) : q = 1 := by
  subst h1
  have := hχ
  unfold DirichletCharacter.IsPrimitive at this
  rw [DirichletCharacter.conductor_one] at this
  exact this.symm

/-- **The unit-window count**, on `Gχ`, with a nonnegative constant. -/
theorem countNear_G_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
    countNear (Gχ χ) t ≤ A * Real.log (q * (|t| + 2)) := by
  obtain ⟨C₀, hC₀⟩ := zero_density ℚ _ isContinuation_trivChar₁_one
  obtain ⟨C₁, hC₁, hd⟩ := RH.PrimesInAP.zero_density_L
  refine ⟨max C₀ 0 + 2 * C₁, by positivity, fun q _ χ hχ t => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL0 : 0 ≤ Real.log (q * (|t| + 2)) := Real.log_nonneg (by nlinarith [abs_nonneg t])
  have hLt : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  by_cases h1 : χ = 1
  · have hq := modulus_one_of_primitive_one' hχ h1
    subst hq
    subst h1
    simp only [Gχ, if_true, Nat.cast_one, one_mul]
    calc countNear (DirichletCharacter.LFunctionTrivChar₁ 1) t ≤ C₀ * Real.log (|t| + 2) := hC₀ t
      _ ≤ max C₀ 0 * Real.log (|t| + 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) hLt
      _ ≤ (max C₀ 0 + 2 * C₁) * Real.log (|t| + 2) := by nlinarith
  · simp only [Gχ, h1, if_false]
    have hx : (2 : ℝ) ≤ q * (|t| + 2) := by nlinarith [abs_nonneg t]
    have hlog : Real.log ((q + 1) * (|t| + 2)) ≤ 2 * Real.log (q * (|t| + 2)) := by
      rw [← Real.log_rpow (by linarith), Real.rpow_two]
      refine Real.log_le_log (by positivity) ?_
      have e1 : ((q : ℝ) + 1) * (|t| + 2) ≤ 2 * (q * (|t| + 2)) := by nlinarith [abs_nonneg t]
      have e2 : 2 * ((q : ℝ) * (|t| + 2)) ≤ (q * (|t| + 2)) ^ 2 := by nlinarith
      linarith
    calc countNear (DirichletCharacter.LFunction χ) t ≤ C₁ * Real.log ((q + 1) * (|t| + 2)) := hd q χ h1 t
      _ ≤ C₁ * (2 * Real.log (q * (|t| + 2))) := mul_le_mul_of_nonneg_left hlog hC₁
      _ ≤ (max C₀ 0 + 2 * C₁) * Real.log (q * (|t| + 2)) := by nlinarith [le_max_right C₀ 0]

/-- The dyadic sum of `1/|ρ|` from a unit-window count `a + b log(|t| + 2)` (the `hmain` of
`RH.NFExplicit.recip_bound_explicit`, with the count split so that `a` does not multiply `log² T`). -/
theorem recip_main (g : ℂ → ℂ) (hg : EntireOne g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ t : ℝ, countNear g t ≤ a + b * Real.log (|t| + 2)) (T : ℝ) (hT : 2 ≤ T) :
    RH.NFExplicit.zsumR g T (fun ρ => 1 / ‖ρ‖) ≤
      RH.NFExplicit.zsumR g 1 (fun ρ => 1 / ‖ρ‖) + 2 * (a + b * Real.log (T + 3)) * (1 + Real.log T) := by
  have hT0 : 0 < T := by linarith
  rw [zsumR_eq_of g hg T]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun ρ => |ρ.im| ≤ 1)]
  refine add_le_add ?_ ?_
  · rw [zsumR_eq_of g hg 1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ρ _ _ => by positivity)
    intro ρ hρ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    rw [Set.Finite.mem_toFinset]
    obtain ⟨⟨h0, h1, h2, -⟩, h3⟩ := hρ
    exact ⟨h0, h1, h2, h3⟩
  · have hmaps : ∀ ρ ∈ (zerosBox_finite_of g hg T).toFinset.filter (fun ρ => ¬ |ρ.im| ≤ 1),
        (fun ρ : ℂ => ⌊|ρ.im|⌋₊) ρ ∈ Finset.Icc 1 ⌊T⌋₊ := by
      intro ρ hρ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      obtain ⟨⟨-, -, -, h3⟩, h4⟩ := hρ
      rw [Finset.mem_Icc]
      refine ⟨Nat.le_floor ?_, Nat.floor_le_floor h3⟩
      push_cast; linarith [not_le.mp h4]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hharm : ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (1 / (n : ℝ)) ≤ 1 + Real.log T := by
      have h := harmonic_le_one_add_log ⌊T⌋₊
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
      simp only [one_div]
      refine h.trans ?_
      have hN : (0 : ℝ) < ⌊T⌋₊ := by
        have : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
        exact_mod_cast this
      linarith [Real.log_le_log hN (Nat.floor_le hT0.le)]
    have hB : 0 ≤ a + b * Real.log (T + 3) := by
      have : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
      positivity
    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
            (1 / (n : ℝ)) * (countNear g (n + 1 / 2) + countNear g (-(n + 1 / 2))) := by
          refine Finset.sum_le_sum fun n hn => fiber_bound_of g hg n (Finset.mem_Icc.mp hn).1 _ ?_
          intro ρ hρ
          rw [Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
          obtain ⟨⟨⟨h0, h1, h2, -⟩, -⟩, h5⟩ := hρ
          exact ⟨h0, h1, h2, h5⟩
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (1 / (n : ℝ)) * (2 * (a + b * Real.log (T + 3))) := by
          refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnT : (n : ℝ) ≤ T := by
            have := (Finset.mem_Icc.mp hn).2
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le hT0.le)
          have hlog : Real.log ((n : ℝ) + 1 / 2 + 2) ≤ Real.log (T + 3) :=
            Real.log_le_log (by positivity) (by linarith)
          have e1 : |(n : ℝ) + 1 / 2| = n + 1 / 2 := abs_of_pos (by positivity)
          have e2 : |-((n : ℝ) + 1 / 2)| = n + 1 / 2 := by rw [abs_neg, e1]
          have c1 := hc ((n : ℝ) + 1 / 2)
          have c2 := hc (-((n : ℝ) + 1 / 2))
          rw [e1] at c1
          rw [e2] at c2
          have := mul_le_mul_of_nonneg_left hlog hb
          linarith
      _ = 2 * (a + b * Real.log (T + 3)) * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (1 / (n : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ 2 * (a + b * Real.log (T + 3)) * (1 + Real.log T) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)


theorem zfin {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) :
    (zerosIn χ t T).Finite :=
  (zerosBox_finite_of _ (entireOne_G χ) (|t| + T)).subset (zerosIn_subset_box χ t T)

theorem zsumR_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) (f : ℂ → ℝ) :
    zsumR χ t T f = ∑ ρ ∈ (zfin χ t T).toFinset, (zmult χ ρ : ℝ) * f ρ :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem zeroCount_holds : ZeroCount := by
  obtain ⟨A, -, hA⟩ := countNear_G_le
  exact ⟨A, fun q _ χ hχ t => by rw [zsumR_one_eq_countNear]; exact hA q χ hχ t⟩

/-- Under GRH, the zeros up to height `1` give `Σ 1/|ρ| ≤ 2 · #zeros`, since `|ρ| ≥ Re ρ = ½`. -/
theorem recip_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * zsumR χ 0 1 (fun _ => 1) := by
  rw [zsumR_eq, zsumR_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨h0, h1, -, h3⟩ := hρ
  have hre := grhChi χ hχ ρ h0 h1 h3
  have hn : (1 : ℝ) / 2 ≤ ‖ρ‖ := by
    have := Complex.abs_re_le_norm ρ
    rw [hre, abs_of_pos (by norm_num)] at this
    exact this
  have : 1 / ‖ρ‖ ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hm : (0 : ℝ) ≤ zmult χ ρ := Nat.cast_nonneg _
  nlinarith


theorem recip_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ C * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) ∧
      zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) ≤
        C * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) + C * Real.log (q * T) ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := countNear_G_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set k : ℝ := 1 / Real.log 2 + 1 with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨2 * A + 6 * A * k + 1, by positivity, fun q _ χ hχ T hT => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT0 : 0 < T := by linarith
  -- the window at height `1`
  have hl3 : 1 ≤ Real.log (3 * q) := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have : Real.log 3 ≤ Real.log (3 * q) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hX : Real.log (q * (|(0 : ℝ)| + 2)) ≤ (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 := by
    have e : (q : ℝ) * (|(0 : ℝ)| + 2) = 2 * q := by simp; ring
    rw [e]
    have a1 : Real.log (2 * q) ≤ Real.log (3 * q) := Real.log_le_log (by positivity) (by linarith)
    have a2 : Real.log (3 * q) ≤ Real.log (3 * q) ^ 2 := by nlinarith
    have a3 : Real.log (3 * q) ^ 2 ≤ (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 := by
      have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log (3 * q))]
    linarith
  have hXn : 0 ≤ (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 := by positivity
  have h1 : zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * A * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
    have c := hA q χ hχ 0
    rw [← zsumR_one_eq_countNear] at c
    have := recip_one_le χ hχ
    have := mul_le_mul_of_nonneg_left hX hA0
    nlinarith
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hA0) hk0]) hXn), ?_⟩
  -- the dyadic sum
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hcount : ∀ t : ℝ, countNear (Gχ χ) t ≤ A * Real.log q + A * Real.log (|t| + 2) := by
    intro t
    have := hA q χ hχ t
    rw [Real.log_mul (by positivity) (by positivity)] at this
    linarith
  have hm := recip_main (Gχ χ) (entireOne_G χ) (mul_nonneg hA0 hlq) hA0 hcount T hT
  rw [← zsumR_eq_box, ← zsumR_eq_box] at hm
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlT0 : 0 ≤ Real.log T := hl2.le.trans hlT
  have h3 : Real.log (T + 3) ≤ 3 * Real.log T := by
    have hp : T + 3 ≤ T ^ 3 := by
      have h4 : 4 ≤ T ^ 2 := by nlinarith
      have h5 : T ^ 3 = T * T ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left h4 hT0.le]
    calc Real.log (T + 3) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith) hp
      _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
  have hkT : 1 + Real.log T ≤ k * Real.log T := by
    have : 1 ≤ Real.log T / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    calc 1 + Real.log T ≤ Real.log T / Real.log 2 + Real.log T := by linarith
      _ = k * Real.log T := by rw [hk]; ring
  have hqT : Real.log (q * T) = Real.log q + Real.log T := Real.log_mul (by positivity) (by positivity)
  have hP : 2 * (A * Real.log q + A * Real.log (T + 3)) * (1 + Real.log T) ≤
      6 * A * k * Real.log (q * T) ^ 2 := by
    rw [hqT]
    have hl3' : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    calc 2 * (A * Real.log q + A * Real.log (T + 3)) * (1 + Real.log T)
        ≤ 2 * (A * Real.log q + A * (3 * Real.log T)) * (k * Real.log T) := by
          gcongr
      _ = 2 * A * k * ((Real.log q + 3 * Real.log T) * Real.log T) := by ring
      _ ≤ 2 * A * k * (3 * (Real.log q + Real.log T) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg hlq hlT0, sq_nonneg (Real.log q)]
      _ = 6 * A * k * (Real.log q + Real.log T) ^ 2 := by ring
  have hY : 0 ≤ Real.log (q * T) ^ 2 := sq_nonneg _
  have hC1 : 2 * A ≤ 2 * A + 6 * A * k + 1 := by nlinarith [mul_nonneg hA0 hk0]
  have hC2 : 6 * A * k ≤ 2 * A + 6 * A * k + 1 := by nlinarith
  have := mul_le_mul_of_nonneg_right hC1 hXn
  have := mul_le_mul_of_nonneg_right hC2 hY
  linarith

end RH.DeepLine
