import Vendor.Whole.Dec31.DeepLine.AlmostDeep
import Vendor.Whole.Dec31.DeepLine.DeepEquiv

/-!
# DeepLine.Moments: Conrad's condition at every `x` from the moments of the zeros' sum

The mean square (`AlmostDeep.block_sq_le`, Cramér) leaves exceptions to `|ψ₀(χ, x)| ≤ ε √x log x` of logarithmic measure
`O(1/log² X)` in `[X, 2X]`; one exception costs an interval of logarithmic measure about `ε/√x`, because `ψ₀` moves by at most
`log u` per unit (`slow_variation`). The gap from `1/log x` to `1/√x` is closed by moments of order `2k`, `k ≈ log X`:

* **`moment χ k X`** `= ∫_{X}^{X²} (|ψ₀(χ, u)|/√u)^{2k} du/u`, over `log u ∈ [log X, 2 log X]`, a window long enough to resolve
  the zeros' ordinates at their spacing.
* **`SubGaussianMoments χ`** (named, open): `moment χ k X ≤ log X · (C k)^k` at `k = ⌊log X⌋` for large `X`. This is what the
  limiting distribution of `ψ₀(χ, e^y) e^{−y/2}` gives if the ordinates are linearly independent (a sum of independent phases
  with `Σ 1/|ρ|² < ∞`, Hoeffding), made uniform on the finite window: the `k`-fold near-coincidences
  `γ₁ + … + γ_k ≈ γ′₁ + … + γ′_k` are the diagonal's size. At `k = 1` it is Cramér's mean square (`moment_one_le`).
* **`psiLittleO_of_subGaussian`**: it gives Conrad's condition `ψ₀(χ, x) = o(√x log x)`, at every `x`.
* **`deepRH_of_subGaussian`**: for every primitive `χ` at once, the Euler products converge on the whole line (`DeepEquiv.deepRH_iff`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepLine.Moments

open MeasureTheory Filter Topology GlobalTheory.Mem.An
open Formalism.MainNotions.GlobalTheoryTheory (psi0)

/-- The `2k`-th moment of `ψ₀(χ, u)/√u` over `[X, X²]` against `du/u`. -/
def moment {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (X : ℝ) : ENNReal :=
  ∫⁻ u in Set.Icc X (X ^ 2), ENNReal.ofReal ((‖psi0 χ u‖ / Real.sqrt u) ^ (2 * k) / u)

/-- **Sub-Gaussian moments at `k = ⌊log X⌋`** (named, open). -/
def SubGaussianMoments {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    moment χ ⌊Real.log X⌋₊ X ≤ ENNReal.ofReal (Real.log X * (C * ⌊Real.log X⌋₊) ^ ⌊Real.log X⌋₊)

/-- **`ψ₀` moves slowly**: from `x` to `u ≥ x` it changes by at most `(u − x + 1) log u + (u − x)`. -/
theorem sum_Icc_one_sub (f : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc 1 b, f n - ∑ n ∈ Finset.Icc 1 a, f n = ∑ n ∈ Finset.Ioc a b, f n := by
  have e : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [e, e, ← Finset.sum_Ioc_consecutive f (Nat.zero_le a) hab]
  ring

/-- The sum of `Λ(n) χ(n)` over `⌊x⌋ < n ≤ ⌊u⌋` has norm at most `(u − x + 1) log u`. -/
theorem norm_sum_Ioc_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x u : ℝ} (hx : 1 ≤ x) (hxu : x ≤ u) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊u⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
      (u - x + 1) * Real.log u := by
  have hu1 : 1 ≤ u := hx.trans hxu
  have hu0 : 0 < u := by linarith
  have hab : ⌊x⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono hxu
  calc _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊u⌋₊, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊u⌋₊, Real.log u := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Ioc] at hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt hn.1)
        have hnu : (n : ℝ) ≤ u := (Nat.cast_le.2 hn.2).trans (Nat.floor_le hu0.le)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖ ≤ ArithmeticFunction.vonMangoldt n * 1 :=
              mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log n := by rw [mul_one]; exact ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log u := Real.log_le_log (by linarith) hnu
    _ = ((⌊u⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) * Real.log u := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ ≤ (u - x + 1) * Real.log u := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hu1)
        rw [Nat.cast_sub hab]
        have h1 := Nat.floor_le hu0.le
        have h2 := Nat.lt_floor_add_one x
        linarith

/-- **`ψ₀` moves slowly**: from `x` to `u ≥ x` it changes by at most `(u − x + 1) log u + (u − x)`. -/
theorem slow_variation {q : ℕ} (χ : DirichletCharacter ℂ q) {x u : ℝ} (hx : 1 ≤ x) (hxu : x ≤ u) :
    ‖psi0 χ u - psi0 χ x‖ ≤ (u - x + 1) * Real.log u + (u - x) := by
  have hab : ⌊x⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono hxu
  have hS := norm_sum_Ioc_le χ hx hxu
  have hre : ∀ A B c d : ℂ, (A - c) - (B - d) = (A - B) - (c - d) := fun _ _ _ _ => by ring
  unfold psi0
  rw [hre, sum_Icc_one_sub _ hab]
  refine (norm_sub_le _ _).trans (add_le_add hS ?_)
  split_ifs
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  · simp only [sub_self, norm_zero]; linarith

/-- **`k = 1` is Cramér's mean square**: for primitive `χ`, `moment χ 1 X ≤ C log X` for large `X` (the dyadic blocks of
`AlmostDeep.block_sq_le`). -/
theorem moment_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → moment χ 1 X ≤ ENNReal.ofReal (C * Real.log X) := by
  obtain ⟨C, X₀, hX₀, hB⟩ := RH.DeepLine.AlmostDeep.block_sq_le RH.DeepLine.explicitFormulaQuarter χ hχ
    (RH.DeepLine.grhChi χ hχ)
  set g : ℝ → ENNReal := fun u => ENNReal.ofReal (‖psi0 χ u‖ ^ 2 / u ^ 2) with hg
  have hblock : ∀ Y, X₀ ≤ Y → ∫⁻ u in Set.Icc Y (2 * Y), g u ≤ ENNReal.ofReal C := by
    intro Y hY
    obtain ⟨hint, hle⟩ := hB Y hY
    have hYY : Y ≤ 2 * Y := by linarith
    have hint' : IntegrableOn (fun u => ‖psi0 χ u‖ ^ 2 / u ^ 2) (Set.Ioc Y (2 * Y)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hYY).1 hint
    calc ∫⁻ u in Set.Icc Y (2 * Y), g u = ∫⁻ u in Set.Ioc Y (2 * Y), g u :=
          (setLIntegral_congr Ioc_ae_eq_Icc).symm
      _ = ENNReal.ofReal (∫ u in Set.Ioc Y (2 * Y), ‖psi0 χ u‖ ^ 2 / u ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun u => by positivity)).symm
      _ ≤ ENNReal.ofReal C := by
          apply ENNReal.ofReal_le_ofReal
          rw [← intervalIntegral.integral_of_le hYY]
          exact hle
  have hind : ∀ Y, X₀ ≤ Y → ∀ n : ℕ, ∫⁻ u in Set.Icc Y (2 ^ n * Y), g u ≤ n * ENNReal.ofReal C := by
    intro Y hY n
    have hY0 : 0 < Y := by linarith
    induction n with
    | zero =>
      rw [pow_zero, one_mul, Set.Icc_self, Nat.cast_zero, zero_mul]
      exact (setLIntegral_measure_zero _ _ (Real.volume_singleton)).le
    | succ n ih =>
      have hsub : Set.Icc Y (2 ^ (n + 1) * Y) ⊆ Set.Icc Y (2 ^ n * Y) ∪ Set.Icc (2 ^ n * Y) (2 * (2 ^ n * Y)) := by
        rintro u ⟨h1, h2⟩
        by_cases h : u ≤ 2 ^ n * Y
        · exact Or.inl ⟨h1, h⟩
        · refine Or.inr ⟨le_of_not_ge h, ?_⟩
          rw [pow_succ] at h2
          linarith
      have hYn : X₀ ≤ 2 ^ n * Y := hY.trans (le_mul_of_one_le_left hY0.le (one_le_pow₀ one_le_two))
      calc ∫⁻ u in Set.Icc Y (2 ^ (n + 1) * Y), g u
          ≤ ∫⁻ u in Set.Icc Y (2 ^ n * Y) ∪ Set.Icc (2 ^ n * Y) (2 * (2 ^ n * Y)), g u := lintegral_mono_set hsub
        _ ≤ (∫⁻ u in Set.Icc Y (2 ^ n * Y), g u) + ∫⁻ u in Set.Icc (2 ^ n * Y) (2 * (2 ^ n * Y)), g u :=
            lintegral_union_le _ _ _
        _ ≤ n * ENNReal.ofReal C + ENNReal.ofReal C := add_le_add ih (hblock _ hYn)
        _ = ((n + 1 : ℕ) : ENNReal) * ENNReal.ofReal C := by push_cast; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * max C 0 / Real.log 2, X₀, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := hX₀.trans hX
  have hX0 : 0 < X := by linarith
  have hLX : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos hX2
  set N := ⌈Real.log X / Real.log 2⌉₊ with hN
  have hXN : X ≤ 2 ^ N := by
    have h1 : Real.log X ≤ N * Real.log 2 := by
      have := Nat.le_ceil (Real.log X / Real.log 2)
      rwa [div_le_iff₀ hlog2] at this
    calc X = Real.exp (Real.log X) := (Real.exp_log hX0).symm
      _ ≤ Real.exp (N * Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 ^ N := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hNle : (N : ℝ) ≤ 2 * (Real.log X / Real.log 2) := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (hlog2.le.trans hLX) hlog2.le)
    have h2 : 1 ≤ Real.log X / Real.log 2 := by rw [le_div_iff₀ hlog2]; linarith
    rw [← hN] at h1
    linarith
  have hmom : moment χ 1 X ≤ ∫⁻ u in Set.Icc X (X ^ 2), g u := by
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => ?_))
    have hu : 0 < u := hX0.trans_le hu.1
    apply le_of_eq
    simp only [hg]
    rw [mul_one, div_pow, Real.sq_sqrt hu.le, div_div, ← sq]
  calc moment χ 1 X ≤ ∫⁻ u in Set.Icc X (X ^ 2), g u := hmom
    _ ≤ ∫⁻ u in Set.Icc X (2 ^ N * X), g u := by
        refine lintegral_mono_set (Set.Icc_subset_Icc le_rfl ?_)
        rw [sq]
        exact mul_le_mul_of_nonneg_right hXN hX0.le
    _ ≤ N * ENNReal.ofReal C := hind X hX N
    _ ≤ N * ENNReal.ofReal (max C 0) := by gcongr; exact le_max_left _ _
    _ = ENNReal.ofReal (N * max C 0) := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * max C 0 / Real.log 2 * Real.log X) := by
        apply ENNReal.ofReal_le_ofReal
        calc (N : ℝ) * max C 0 ≤ 2 * (Real.log X / Real.log 2) * max C 0 :=
              mul_le_mul_of_nonneg_right hNle (le_max_right _ _)
          _ = 2 * max C 0 / Real.log 2 * Real.log X := by ring

/-- **The moments' growth beats the sub-Gaussian bound**: for `ε, C > 0`, at every large `k`,
`8 e^{k+1} (k + 1) (C k)^k < (ε k)^{2k} ε`. -/
theorem growth {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      8 * Real.exp (k + 1) * (k + 1) * (C * k) ^ k < (ε * k) ^ (2 * k) * ε := by
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  set c := 16 * e / ε + 1 with hc
  set M := 2 * e * c with hM
  refine ⟨max 1 ⌈M * C / ε ^ 2⌉₊, le_max_left _ _, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkM : M * C / ε ^ 2 ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
  set b := ε ^ 2 * k / C with hb
  have hbM : M ≤ b := by
    rw [hb, le_div_iff₀ hC]
    rw [div_le_iff₀ (by positivity)] at hkM
    linarith
  have hsplit : (ε * k) ^ (2 * k) = b ^ k * (C * k) ^ k := by
    rw [pow_mul, ← mul_pow]
    congr 1
    rw [hb]
    field_simp
  have hCk : 0 < (C * k) ^ k := by positivity
  have hexp : Real.exp (k + 1) = e ^ k * e := by rw [Real.exp_add, he, Real.exp_one_pow]
  have h2k : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast h
  have hc1 : 1 ≤ c := by
    have : 0 ≤ 16 * e / ε := by positivity
    linarith
  have hck : c ≤ c ^ k := le_self_pow₀ hc1 (by omega)
  have hbk : M ^ k ≤ b ^ k := pow_le_pow_left₀ (by positivity) hbM k
  have hMk : M ^ k = 2 ^ k * e ^ k * c ^ k := by rw [hM, mul_pow, mul_pow]
  have hcε : c * ε = 16 * e + ε := by rw [hc]; field_simp
  have hpos : 0 < e ^ k * (k + 1) := by positivity
  have key : 8 * (e ^ k * e) * (k + 1) < b ^ k * ε := by
    calc 8 * (e ^ k * e) * (k + 1) < (16 * e + ε) * e ^ k * (k + 1) := by
          nlinarith [mul_lt_mul_of_pos_right (show 8 * e < 16 * e + ε by linarith) hpos]
      _ = c * ε * e ^ k * (k + 1) := by rw [hcε]
      _ ≤ c ^ k * ε * e ^ k * 2 ^ k := by gcongr
      _ = M ^ k * ε := by rw [hMk]; ring
      _ ≤ b ^ k * ε := by gcongr
  rw [hsplit, hexp]
  calc 8 * (e ^ k * e) * (k + 1) * (C * k) ^ k < b ^ k * ε * (C * k) ^ k :=
        mul_lt_mul_of_pos_right key hCk
    _ = b ^ k * (C * k) ^ k * ε := by ring

/-- **One exception costs a short interval**: if `|ψ₀(χ, x)| > ε √x log x`, then on `[x − h, x]`, `h = ε√x/8`,
`|ψ₀(χ, v)|/√v ≥ ε k` with `k = ⌊log √x⌋`, so the moment at `X = √x` is at least `(ε k)^{2k} h / x`. -/
theorem moment_lower {q : ℕ} (χ : DirichletCharacter ℂ q) {ε x : ℝ} (hε : 0 < ε)
    (h8 : 8 ≤ ε * Real.sqrt x) (hL : 1 ≤ Real.log x) (hs1 : 1 ≤ Real.sqrt x)
    (hsx : Real.sqrt x ≤ x - ε * Real.sqrt x / 8)
    (hbig : ε * (Real.sqrt x * Real.log x) < ‖psi0 χ x‖) :
    ENNReal.ofReal ((ε * ⌊Real.log (Real.sqrt x)⌋₊) ^ (2 * ⌊Real.log (Real.sqrt x)⌋₊) / x *
        (ε * Real.sqrt x / 8)) ≤ moment χ ⌊Real.log (Real.sqrt x)⌋₊ (Real.sqrt x) := by
  have hs0 : 0 < Real.sqrt x := by linarith
  have hx0 : 0 < x := Real.sqrt_pos.1 hs0
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hls : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  have hkle : (⌊Real.log (Real.sqrt x)⌋₊ : ℝ) ≤ Real.log x / 2 := by
    have := Nat.floor_le (show 0 ≤ Real.log (Real.sqrt x) by rw [hls]; linarith)
    exact this.trans hls.le
  set k := ⌊Real.log (Real.sqrt x)⌋₊ with hk
  set s := Real.sqrt x with hsdef
  set h := ε * s / 8 with hh
  have hpt : ∀ v ∈ Set.Icc (x - h) x,
      ENNReal.ofReal ((ε * k) ^ (2 * k) / x) ≤ ENNReal.ofReal ((‖psi0 χ v‖ / Real.sqrt v) ^ (2 * k) / v) := by
    rintro v ⟨hv1, hv2⟩
    have hv1' : 1 ≤ v := (hs1.trans hsx).trans hv1
    have hv0 : 0 < v := by linarith
    have hsv := slow_variation χ hv1' hv2
    have hxv : x - v ≤ h := by linarith
    have hL0 : 0 ≤ Real.log x := by linarith
    have hlow : ε * s * Real.log x / 2 ≤ ‖psi0 χ v‖ := by
      have h1 := norm_sub_norm_le (psi0 χ x) (psi0 χ v)
      have h2 : (x - v + 1) * Real.log x + (x - v) ≤ (h + 1) * Real.log x + h := by nlinarith
      have h3 : (h + 1) * Real.log x + h ≤ ε * s * Real.log x / 2 := by
        rw [hh]
        nlinarith [mul_nonneg (sub_nonneg.2 h8) hL0, mul_nonneg (sub_nonneg.2 hL) (show 0 ≤ ε * s by positivity)]
      have h4 : ε * (s * Real.log x) = ε * s * Real.log x := by ring
      linarith
    have hratio : ε * k ≤ ‖psi0 χ v‖ / Real.sqrt v := by
      have hsv' : Real.sqrt v ≤ s := Real.sqrt_le_sqrt hv2
      have hsvp : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
      rw [le_div_iff₀ hsvp]
      calc ε * k * Real.sqrt v ≤ ε * (Real.log x / 2) * s := by gcongr
        _ = ε * s * Real.log x / 2 := by ring
        _ ≤ ‖psi0 χ v‖ := hlow
    apply ENNReal.ofReal_le_ofReal
    have hek : 0 ≤ ε * k := by positivity
    calc (ε * k) ^ (2 * k) / x ≤ (‖psi0 χ v‖ / Real.sqrt v) ^ (2 * k) / x := by gcongr
      _ ≤ (‖psi0 χ v‖ / Real.sqrt v) ^ (2 * k) / v := by gcongr
  calc ENNReal.ofReal ((ε * k) ^ (2 * k) / x * h)
      = ∫⁻ _ in Set.Icc (x - h) x, ENNReal.ofReal ((ε * k) ^ (2 * k) / x) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ∫⁻ v in Set.Icc (x - h) x, ENNReal.ofReal ((‖psi0 χ v‖ / Real.sqrt v) ^ (2 * k) / v) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hpt))
    _ ≤ ∫⁻ v in Set.Icc s (s ^ 2), ENNReal.ofReal ((‖psi0 χ v‖ / Real.sqrt v) ^ (2 * k) / v) :=
        lintegral_mono_set (by rw [hsq]; exact Set.Icc_subset_Icc hsx le_rfl)
    _ = moment χ k s := rfl

/-- **Conrad's condition at every `x`, from the moments.** -/
theorem psiLittleO_of_subGaussian {q : ℕ} (χ : DirichletCharacter ℂ q) (h : SubGaussianMoments χ) :
    RH.DeepLine.PsiLittleO χ := by
  obtain ⟨C, X₀, hC⟩ := h
  set C' := |C| + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  have hup : ∀ X, X₀ ≤ X → 0 ≤ Real.log X → moment χ ⌊Real.log X⌋₊ X ≤
      ENNReal.ofReal ((⌊Real.log X⌋₊ + 1) * (C' * ⌊Real.log X⌋₊) ^ ⌊Real.log X⌋₊) := by
    intro X hX hL
    refine (hC X hX).trans (ENNReal.ofReal_le_ofReal ?_)
    set k := ⌊Real.log X⌋₊ with hk
    have h1 : (C * k) ^ k ≤ (C' * k) ^ k := by
      calc (C * k) ^ k ≤ |C * k| ^ k := by rw [← abs_pow]; exact le_abs_self _
        _ ≤ (C' * k) ^ k := by
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : Real.log X ≤ k + 1 := (Nat.lt_floor_add_one _).le
    calc Real.log X * (C * k) ^ k ≤ Real.log X * (C' * k) ^ k := mul_le_mul_of_nonneg_left h1 hL
      _ ≤ (k + 1) * (C' * k) ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hmain : ∀ ε > 0, ∀ᶠ x in atTop, ‖psi0 χ x‖ ≤ ε * (Real.sqrt x * Real.log x) := by
    intro ε hε
    obtain ⟨K, hK1, hK⟩ := growth hε hC'0
    have hs := Real.tendsto_sqrt_atTop
    have hk : Tendsto (fun x => ⌊Real.log (Real.sqrt x)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp hs)
    filter_upwards [hs.eventually_ge_atTop X₀, hs.eventually_ge_atTop (8 / ε),
      hs.eventually_ge_atTop (1 + ε / 8), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hk.eventually_ge_atTop K] with x hX0 h8 h18 hL hKx
    by_contra hbig
    push Not at hbig
    have h8' : 8 ≤ ε * Real.sqrt x := by rw [div_le_iff₀ hε] at h8; linarith
    have hs1 : 1 ≤ Real.sqrt x := by linarith
    have hs0 : 0 < Real.sqrt x := by linarith
    have hx0 : 0 < x := Real.sqrt_pos.1 hs0
    have hxs : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
    have hsx : Real.sqrt x ≤ x - ε * Real.sqrt x / 8 := by nlinarith
    have hlow := moment_lower χ hε h8' hL hs1 hsx hbig
    have hupx := hup (Real.sqrt x) hX0 (Real.log_nonneg hs1)
    set s := Real.sqrt x with hsdef
    set k := ⌊Real.log s⌋₊ with hkdef
    set R := ((k : ℝ) + 1) * (C' * k) ^ k with hR
    have hR0 : 0 ≤ R := by positivity
    have hreal := (ENNReal.ofReal_le_ofReal_iff hR0).1 (hlow.trans hupx)
    have hsne : s ≠ 0 := hs0.ne'
    set A := (ε * k) ^ (2 * k) with hA
    have e1 : A / x * (ε * s / 8) = A * ε / (8 * s) := by rw [hxs]; field_simp
    rw [e1, div_le_iff₀ (by positivity)] at hreal
    have hse : s ≤ Real.exp (k + 1) := ((Real.log_lt_iff_lt_exp hs0).1 (Nat.lt_floor_add_one _)).le
    have h3 : R * (8 * s) ≤ R * (8 * Real.exp (k + 1)) := by gcongr
    have h4 := hK k hKx
    have h5 : 8 * Real.exp (k + 1) * (k + 1) * (C' * k) ^ k = R * (8 * Real.exp (k + 1)) := by rw [hR]; ring
    linarith
  unfold RH.DeepLine.PsiLittleO
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hmain (ε / 2) (by positivity), eventually_gt_atTop 1] with x hx h1
  have hd : 0 < Real.sqrt x * Real.log x := mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.log_pos h1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hd]
  nlinarith

/-- **Deep RH on the whole line, for every primitive `χ`, from the moments.** -/
theorem deepRH_of_subGaussian
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → SubGaussianMoments χ) :
    RH.DeepLine.DeepEquiv.DeepRHPrimitive := by
  intro q _ χ hχ
  exact psiLittleO_of_subGaussian χ (h q χ hχ)

end RH.DeepLine.Moments
