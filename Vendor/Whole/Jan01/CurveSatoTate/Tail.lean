import Vendor.Whole.Jan01.CurveSatoTate.Window

/-!
# CurveSatoTate.Tail: from unit log windows to the primes between `√N` and `N`

A sequence `x_p`, bounded by `3`, whose weighted sums over the unit log windows tend to `0`,
`Σ_{n < log p ≤ n + 1} (log p/p) x_p → 0`, has `Σ_{√N < p ≤ N} x_p/p → 0` (**`tail_tendsto`**). The range `(½ log N, log N]` is cut into
the unit windows `(½ log N + k, ½ log N + k + 1]` and one shorter piece; on a window `1/log p` is `1/a` to within `1/a²`, and
the weights of a window are at most `2` (OpenAI's prime number theorem in log windows, `logDensity_pWeight`). The count of windows is at
most `½ log N`, so `|Σ| ≤ ε/2 + 24/log N`.

This is the form in which `RH.DeepCentre.Centre.SymSquarePNT` asks for the second moment, with `x_p = c_p² − 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveSatoTate

open Filter Topology Set
open OAI.NumberTheory.BSD.RADCOM

/-- The primes `p ≤ N` with `a < log p ≤ a + 1`. -/
def win (N : ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p => p.Prime ∧ a < Real.log p ∧ Real.log p ≤ a + 1)

/-- The primes as natural numbers. -/
def primeEmb : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_win {N : ℕ} {a : ℝ} {p : ℕ} :
    p ∈ win N a ↔ p < N + 1 ∧ p.Prime ∧ a < Real.log p ∧ Real.log p ≤ a + 1 := by
  simp [win]

theorem win_subset (N : ℕ) (a : ℝ) : win N a ⊆ (logWindow a (Ioc 0 1)).map primeEmb := by
  intro m hm
  obtain ⟨-, hp, h1, h2⟩ := mem_win.1 hm
  refine Finset.mem_map.2 ⟨⟨m, hp⟩, (mem_logWindow bddAbove_Ioc).2 ⟨?_, ?_⟩, rfl⟩
  · change 0 < Real.log (m : ℝ) - a
    linarith
  · change Real.log (m : ℝ) - a ≤ 1
    linarith

theorem log_lt_log_of_lt {N p : ℕ} (hp : p.Prime) (h : N < p) : Real.log N < Real.log p := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_pos (by exact_mod_cast hp.one_lt)
  · exact Real.log_lt_log (by exact_mod_cast h0) (by exact_mod_cast h)

theorem map_subset_win {N : ℕ} {a : ℝ} (h : a + 1 ≤ Real.log N) : (logWindow a (Ioc 0 1)).map primeEmb ⊆ win N a := by
  intro m hm
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hm
  have hw := (mem_logWindow bddAbove_Ioc).1 hp
  have hw1 : a < Real.log (p.val : ℝ) := by have := hw.1; change 0 < Real.log (p.val : ℝ) - a at this; linarith
  have hw2 : Real.log (p.val : ℝ) ≤ a + 1 := by have := hw.2; change Real.log (p.val : ℝ) - a ≤ 1 at this; linarith
  refine mem_win.2 ⟨?_, p.property, hw1, hw2⟩
  by_contra hN
  have := log_lt_log_of_lt p.property (show N < p.val by simp [primeEmb] at hN ⊢; omega)
  linarith

theorem win_eq {N : ℕ} {a : ℝ} (h : a + 1 ≤ Real.log N) : win N a = (logWindow a (Ioc 0 1)).map primeEmb :=
  Finset.Subset.antisymm (win_subset N a) (map_subset_win h)

/-- The weights of a window, over `ℕ`, are those of OpenAI's window. -/
theorem sum_win_eq {N : ℕ} {a : ℝ} (h : a + 1 ≤ Real.log N) (G : ℕ → ℝ) :
    ∑ p ∈ win N a, G p = ∑ p ∈ logWindow a (Ioc 0 1), G p.val := by
  rw [win_eq h, Finset.sum_map]
  rfl

theorem sum_win_le {N : ℕ} {a : ℝ} {G : ℕ → ℝ} (hG : ∀ p, 0 ≤ G p) :
    ∑ p ∈ win N a, G p ≤ ∑ p ∈ logWindow a (Ioc 0 1), G p.val := by
  calc ∑ p ∈ win N a, G p ≤ ∑ p ∈ (logWindow a (Ioc 0 1)).map primeEmb, G p :=
        Finset.sum_le_sum_of_subset_of_nonneg (win_subset N a) (fun _ _ _ => hG _)
    _ = _ := by rw [Finset.sum_map]; rfl

theorem pWeight_eq (p : Nat.Primes) : pWeight p = Real.log (p.val : ℝ) / (p.val : ℝ) := rfl

/-- On `a < ℓ ≤ a + 1`, `|1/ℓ − 1/a| ≤ 1/a²`. -/
theorem inv_sub_inv_le {a ℓ : ℝ} (ha : 0 < a) (h1 : a < ℓ) (h2 : ℓ ≤ a + 1) : |1 / ℓ - 1 / a| ≤ 1 / a ^ 2 := by
  have hℓ : 0 < ℓ := ha.trans h1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le ha h1.le)),
    div_sub_div _ _ ha.ne' hℓ.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **From unit log windows to the primes between `√N` and `N`.** -/
theorem tail_tendsto (x : ℕ → ℝ) (hx : ∀ p, |x p| ≤ 3)
    (H : Tendsto (fun n : ℝ => ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * x p.val) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ∑ p ∈ Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt N < p) (Finset.range (N + 1)),
      x p / p) atTop (𝓝 0) := by
  have H2 := (logDensity_pWeight).tendsto_Ioc (zero_le_one' ℝ)
  rw [sub_zero, mul_one] at H2
  rw [Metric.tendsto_atTop] at H H2 ⊢
  intro ε hε
  obtain ⟨n₁, h₁⟩ := H (ε / 2) (by positivity)
  obtain ⟨n₂, h₂⟩ := H2 1 one_pos
  set n₀ : ℝ := max (max n₁ n₂) 1 with hn₀
  have hn₁ : n₁ ≤ n₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hn₂ : n₂ ≤ n₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hn1 : 1 ≤ n₀ := le_max_right _ _
  -- the weights of a window are at most `2`
  have hW : ∀ (N : ℕ) (a : ℝ), n₀ ≤ a → ∑ p ∈ win N a, Real.log p / p ≤ 2 := by
    intro N a ha
    have h := h₂ a (hn₂.trans ha)
    rw [Real.dist_eq, abs_lt] at h
    calc ∑ p ∈ win N a, Real.log p / p ≤ ∑ p ∈ logWindow a (Ioc 0 1), Real.log (p.val : ℝ) / (p.val : ℝ) :=
          sum_win_le (fun p => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
      _ = ∑ p ∈ logWindow a (Ioc 0 1), pWeight p := rfl
      _ ≤ 2 := by linarith
  -- the window sums are small
  have hS : ∀ (N : ℕ) (a : ℝ), n₀ ≤ a → a + 1 ≤ Real.log N →
      |∑ p ∈ win N a, Real.log p / p * x p| ≤ ε / 2 := by
    intro N a ha haN
    have h := h₁ a (hn₁.trans ha)
    rw [Real.dist_eq, sub_zero] at h
    rw [sum_win_eq haN]
    exact h.le
  -- a large enough `N`
  set T : ℝ := max (2 * n₀) (48 / ε + 1) with hT
  refine ⟨⌈Real.exp T⌉₊ + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℕ) ≤ N := le_trans (Nat.le_add_left 1 _) hN
    exact_mod_cast this
  have hexp : Real.exp T ≤ N := by
    have h1 := Nat.le_ceil (Real.exp T)
    have h2 : ((⌈Real.exp T⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  set L := Real.log (N : ℝ) with hL
  have hLT : T ≤ L := (Real.le_log_iff_exp_le hNpos).2 hexp
  set h := L / 2 with hh
  have hh₀ : n₀ ≤ h := by have := le_max_left (2 * n₀) (48 / ε + 1); rw [hh]; linarith
  have hh1 : 1 ≤ h := hn1.trans hh₀
  have hhpos : 0 < h := by linarith
  have hLε : 48 / ε < L := by have := le_max_right (2 * n₀) (48 / ε + 1); linarith
  -- the set of the sum
  set A := Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt N < p) (Finset.range (N + 1)) with hA
  have hAlog : ∀ p ∈ A, h < Real.log p ∧ Real.log p ≤ L := by
    intro p hp
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpN, hpp, hsq⟩ := hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    refine ⟨?_, Real.log_le_log hp0 (by exact_mod_cast Nat.lt_succ_iff.1 hpN)⟩
    have hlt : (N : ℝ) < (p : ℝ) * p := by exact_mod_cast Nat.sqrt_lt.1 hsq
    have := Real.log_lt_log hNpos hlt
    rw [Real.log_mul hp0.ne' hp0.ne'] at this
    rw [hh]
    linarith
  have hlogA : ∀ {p : ℕ}, p.Prime → h < Real.log p → Nat.sqrt N < p := by
    intro p hpp hlp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    refine Nat.sqrt_lt.2 ?_
    have h2 : Real.log N < Real.log ((p : ℝ) * p) := by rw [Real.log_mul hp0.ne' hp0.ne']; rw [hh] at hlp; linarith
    have := (Real.log_lt_log_iff hNpos (by positivity)).1 h2
    exact_mod_cast this
  -- the fibres
  set K : ℕ := ⌈h⌉₊ - 1 with hK
  have hceil1 : 1 ≤ ⌈h⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hhpos).ne'
  have hKh : (K : ℝ) < h := by
    have h1 := Nat.ceil_lt_add_one hhpos.le
    have h2 : ((K : ℕ) : ℝ) + 1 = (⌈h⌉₊ : ℝ) := by
      rw [hK, Nat.cast_sub hceil1, Nat.cast_one, sub_add_cancel]
    linarith
  let g : ℕ → ℕ := fun p => ⌈Real.log p - h⌉₊ - 1
  have hgmem : ∀ p ∈ A, g p ∈ Finset.range (K + 1) := by
    intro p hp
    have hlp := hAlog p hp
    have : ⌈Real.log p - h⌉₊ ≤ ⌈h⌉₊ := Nat.ceil_mono (by rw [hh] at hlp ⊢; linarith [hlp.2])
    rw [Finset.mem_range]
    simp only [g, hK]
    omega
  have hgwin : ∀ p ∈ A, h + g p < Real.log p ∧ Real.log p ≤ h + g p + 1 := by
    intro p hp
    have hlp := hAlog p hp
    set c := ⌈Real.log p - h⌉₊ with hc
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith [hlp.1])).ne'
    have hce := (Nat.ceil_eq_iff (Nat.one_le_iff_ne_zero.1 hc1)).1 hc.symm
    have hcast : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by rw [Nat.cast_sub hc1, Nat.cast_one, sub_add_cancel]
    show h + ((c - 1 : ℕ) : ℝ) < Real.log p ∧ Real.log p ≤ h + ((c - 1 : ℕ) : ℝ) + 1
    constructor <;> linarith [hce.1, hce.2]
  have hfib_sub : ∀ k ∈ Finset.range (K + 1), A.filter (fun p => g p = k) ⊆ win N (h + k) := by
    intro k _ p hp
    obtain ⟨hpA, hgk⟩ := Finset.mem_filter.1 hp
    have hw := hgwin p hpA
    rw [hgk] at hw
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hpA
    exact mem_win.2 ⟨hpA.1, hpA.2.1, hw.1, hw.2⟩
  have hfib_eq : ∀ k < K, A.filter (fun p => g p = k) = win N (h + k) := by
    intro k hk
    refine Finset.Subset.antisymm (hfib_sub k (Finset.mem_range.2 (by omega))) fun p hp => ?_
    obtain ⟨hpN, hpp, h1, h2⟩ := mem_win.1 hp
    have hsq := hlogA hpp (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · simp only [hA, Finset.mem_filter, Finset.mem_range]
      exact ⟨hpN, hpp, hsq⟩
    · have hce : ⌈Real.log p - h⌉₊ = k + 1 := by
        rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k), Nat.succ_sub_one]
        push_cast
        constructor <;> linarith
      simp only [g, hce, Nat.add_sub_cancel]
  -- the bound on one fibre
  have hx' : ∀ p : ℕ, p.Prime → |x p / p| ≤ 3 * (Real.log p / p) / (h + 0) → True := fun _ _ _ => trivial
  clear hx'
  have hfull : ∀ k < K, |∑ p ∈ A.filter (fun p => g p = k), x p / p| ≤ ε / (2 * h) + 6 / h ^ 2 := by
    intro k hk
    rw [hfib_eq k hk]
    set a := h + k with ha
    have hah : h ≤ a := by rw [ha]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have ha0 : 0 < a := hhpos.trans_le hah
    have ha1 : a + 1 ≤ L := by
      have hk1 : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast hk
      rw [ha]; linarith
    have hsplit : ∑ p ∈ win N a, x p / p = (1 / a) * ∑ p ∈ win N a, Real.log p / p * x p +
        ∑ p ∈ win N a, Real.log p / p * x p * (1 / Real.log p - 1 / a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨-, hpp, h1, -⟩ := mem_win.1 hp
      have hl : 0 < Real.log p := ha0.trans h1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      field_simp
      ring
    rw [hsplit]
    have h1 : |(1 / a) * ∑ p ∈ win N a, Real.log p / p * x p| ≤ ε / (2 * h) := by
      rw [abs_mul, abs_of_pos (one_div_pos.2 ha0)]
      calc 1 / a * |∑ p ∈ win N a, Real.log p / p * x p| ≤ 1 / h * (ε / 2) :=
            mul_le_mul (one_div_le_one_div_of_le hhpos hah) (hS N a (hh₀.trans hah) ha1) (abs_nonneg _)
              (one_div_nonneg.2 hhpos.le)
        _ = ε / (2 * h) := by field_simp
    have h2 : |∑ p ∈ win N a, Real.log p / p * x p * (1 / Real.log p - 1 / a)| ≤ 6 / h ^ 2 := by
      calc |∑ p ∈ win N a, Real.log p / p * x p * (1 / Real.log p - 1 / a)|
          ≤ ∑ p ∈ win N a, |Real.log p / p * x p * (1 / Real.log p - 1 / a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ win N a, Real.log p / p * (3 / a ^ 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨-, hpp, hl1, hl2⟩ := mem_win.1 hp
            have hw0 : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
            rw [abs_mul, abs_mul, abs_of_nonneg hw0, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hw0
            calc |x p| * |1 / Real.log p - 1 / a| ≤ 3 * (1 / a ^ 2) :=
                  mul_le_mul (hx p) (inv_sub_inv_le ha0 hl1 hl2) (abs_nonneg _) (by norm_num)
              _ = 3 / a ^ 2 := by ring
        _ = (∑ p ∈ win N a, Real.log p / p) * (3 / a ^ 2) := by rw [Finset.sum_mul]
        _ ≤ 2 * (3 / h ^ 2) := by
            refine mul_le_mul (hW N a (hh₀.trans hah)) ?_ (by positivity) (by norm_num)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hhpos.le hah 2)
        _ = 6 / h ^ 2 := by ring
    calc _ ≤ |(1 / a) * ∑ p ∈ win N a, Real.log p / p * x p| +
          |∑ p ∈ win N a, Real.log p / p * x p * (1 / Real.log p - 1 / a)| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hlast : |∑ p ∈ A.filter (fun p => g p = K), x p / p| ≤ 6 / h := by
    set a := h + K with ha
    have hah : h ≤ a := by rw [ha]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have ha0 : 0 < a := hhpos.trans_le hah
    have hsub := hfib_sub K (Finset.mem_range.2 (Nat.lt_succ_self K))
    calc |∑ p ∈ A.filter (fun p => g p = K), x p / p| ≤ ∑ p ∈ A.filter (fun p => g p = K), |x p / p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ A.filter (fun p => g p = K), 3 / a * (Real.log p / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨-, hpp, hl1, -⟩ := mem_win.1 (hsub hp)
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          rw [abs_div, abs_of_pos hp0]
          have hl : a ≤ Real.log p := hl1.le
          calc |x p| / p ≤ 3 / p := div_le_div_of_nonneg_right (hx p) hp0.le
            _ = 3 / a * (a / p) := by field_simp
            _ ≤ 3 / a * (Real.log p / p) := by gcongr
      _ = 3 / a * ∑ p ∈ A.filter (fun p => g p = K), Real.log p / p := by rw [Finset.mul_sum]
      _ ≤ 3 / a * ∑ p ∈ win N a, Real.log p / p := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_) (by positivity)
          exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      _ ≤ 3 / h * 2 := mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hhpos hah) (hW N a (hh₀.trans hah))
            (Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) (by positivity)
      _ = 6 / h := by ring
  -- all fibres
  rw [Real.dist_eq, sub_zero, ← Finset.sum_fiberwise_of_maps_to hgmem]
  calc |∑ k ∈ Finset.range (K + 1), ∑ p ∈ A.filter (fun p => g p = k), x p / p|
      ≤ ∑ k ∈ Finset.range (K + 1), |∑ p ∈ A.filter (fun p => g p = k), x p / p| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range K, |∑ p ∈ A.filter (fun p => g p = k), x p / p| +
          |∑ p ∈ A.filter (fun p => g p = K), x p / p| := Finset.sum_range_succ _ _
    _ ≤ ∑ k ∈ Finset.range K, (ε / (2 * h) + 6 / h ^ 2) + 6 / h :=
          add_le_add (Finset.sum_le_sum fun k hk => hfull k (Finset.mem_range.1 hk)) hlast
    _ = K * (ε / (2 * h) + 6 / h ^ 2) + 6 / h := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ h * (ε / (2 * h) + 6 / h ^ 2) + 6 / h := by gcongr
    _ = ε / 2 + 24 / L := by
        have hL0 : L ≠ 0 := by
          have : 0 < 48 / ε := div_pos (by norm_num) hε
          linarith
        rw [hh]; field_simp; ring
    _ < ε := by
        have : 24 / L < ε / 2 := by
          rw [div_lt_iff₀ (by linarith [hLT, le_max_right (2 * n₀) (48 / ε + 1), div_pos (by norm_num : (0:ℝ) < 48) hε])]
          rw [div_lt_iff₀ hε] at hLε
          linarith
        linarith

end RH.CurveSatoTate
