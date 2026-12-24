import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Existence

/-!
# Every start of a billiard is a limit of vacuum spacetimes

* `Rescaled.nonneg_of_start`: a limit of rescaled solutions that starts inside the walls stays in the cone.
* `Rescaled.start`: it starts with the limit of the velocities.
* `realise`: for every point `B₀` with all `B₀ᵢ > 0`, `∑ B₀ = 1`, and every null velocity `v₀` with `∑ v₀ = 1`, there are vacuum Bianchi IX
  metrics whose rescaled scale factors converge, uniformly on bounded intervals, to a billiard that starts from `B₀` with velocity `v₀`.

On the proof path: every point inside the walls, with every null direction, is the start of a billiard that is a limit of a sequence of
solutions of Einstein's equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

section

variable {u w : ℕ → Fin 3 → ℝ → ℝ} {L : ℕ → ℝ} {K : ℝ} (h : Rescaled u w L K)
  {B : Fin 3 → ℝ → ℝ} (hB : ∀ i, ∀ τ, 0 ≤ τ → Tendsto (fun n => u n i τ) atTop (𝓝 (B i τ)))

include h hB

theorem Rescaled.nonneg_zero (h1 : 0 < B 0 0 + B 1 0) (h2 : 0 < B 2 0 + B 0 0) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ B 0 τ := by
  by_contra hc
  push Not at hc
  obtain ⟨m1, -, m2⟩ := h.pair_mono hB le_rfl hτ
  have a1 := ((hB 0 τ hτ).add (hB 1 τ hτ)).eventually_const_lt (h1.trans_le m1)
  have a2 := ((hB 2 τ hτ).add (hB 0 τ hτ)).eventually_const_lt (h2.trans_le m2)
  have a3 := (hB 0 τ hτ).eventually_lt_const (show B 0 τ < B 0 τ / 2 by linarith)
  obtain ⟨n, b1, b2, b3, b4⟩ := (a1.and (a2.and (a3.and
    (h.Ltop.eventually_gt_atTop ((9 * K ^ 2 + 3) / -B 0 τ))))).exists
  have hL := h.Lpos n
  have hK := h.K_nonneg
  have hcon := h.con n τ hτ
  rw [wallPot_eq] at hcon
  simp only [dewitt, Fin.sum_univ_three] at hcon
  -- the large scale factor
  have e0 : 1 + L n * -B 0 τ ≤ exp (2 * -(L n * u n 0 τ)) := by
    have h3 := Real.add_one_le_exp (2 * -(L n * u n 0 τ))
    have h4 : L n * u n 0 τ ≤ L n * (B 0 τ / 2) := mul_le_mul_of_nonneg_left b3.le hL.le
    linarith
  have e1 : exp (2 * -(L n * u n 0 τ)) * exp (2 * -(L n * u n 1 τ)) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by have := mul_pos hL b1; linarith)
  have e2 : exp (2 * -(L n * u n 2 τ)) * exp (2 * -(L n * u n 0 τ)) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by have := mul_pos hL b2; linarith)
  have hsum : (w n 0 τ + w n 1 τ + w n 2 τ) ^ 2 ≤ (3 * K) ^ 2 := by
    have c0 := abs_le.1 (h.bd n τ hτ 0)
    have c1 := abs_le.1 (h.bd n τ hτ 1)
    have c2 := abs_le.1 (h.bd n τ hτ 2)
    exact sq_le_sq' (by linarith) (by linarith)
  have hbig : 9 * K ^ 2 + 3 < L n * -B 0 τ := by rwa [div_lt_iff₀ (by linarith)] at b4
  set x := exp (2 * -(L n * u n 0 τ))
  set y := exp (2 * -(L n * u n 1 τ))
  set z := exp (2 * -(L n * u n 2 τ))
  have hx : 9 * K ^ 2 + 4 ≤ x := by linarith
  have hx2 : (9 * K ^ 2 + 4) * 4 ≤ x * x := mul_le_mul hx (by linarith [sq_nonneg K]) (by norm_num) (by linarith [sq_nonneg K])
  linarith [sq_nonneg (y - z), sq_nonneg (w n 0 τ), sq_nonneg (w n 1 τ), sq_nonneg (w n 2 τ), sq_nonneg K]

/-- **A limit that starts inside the walls stays in the cone.** -/
theorem Rescaled.nonneg_of_start (hs : ∀ i, 0 < B i 0) : ∀ τ, 0 ≤ τ → ∀ i, 0 ≤ B i τ := by
  intro τ hτ i
  have h1 := (h.relabel (Equiv.swap 0 i)).nonneg_zero (B := fun k => B (Equiv.swap 0 i k)) (fun _ => hB _)
    (add_pos (hs _) (hs _)) (add_pos (hs _) (hs _)) hτ
  simpa only [Equiv.swap_apply_left] using h1

/-- **A limit that starts inside the walls starts with the limit of the velocities.** -/
theorem Rescaled.start (hs : ∀ i, 0 < B i 0) {v : Fin 3 → ℝ} (hv : ∀ i, Tendsto (fun n => w n i 0) atTop (𝓝 (v i))) :
    ∃ ε > 0, ∀ τ ∈ Icc 0 ε, ∀ i, B i τ = B i 0 + v i * τ := by
  have hK := h.K_nonneg
  set m := min (B 0 0) (min (B 1 0) (B 2 0)) / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min (hs 0) (lt_min (hs 1) (hs 2)))
  have m0 : 2 * m ≤ B 0 0 := by rw [hm]; linarith [min_le_left (B 0 0) (min (B 1 0) (B 2 0))]
  have m1 : 2 * m ≤ B 1 0 := by
    rw [hm]; linarith [min_le_right (B 0 0) (min (B 1 0) (B 2 0)), min_le_left (B 1 0) (B 2 0)]
  have m2 : 2 * m ≤ B 2 0 := by
    rw [hm]; linarith [min_le_right (B 0 0) (min (B 1 0) (B 2 0)), min_le_right (B 1 0) (B 2 0)]
  set ε := m / (2 * (K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hKε : K * (ε - 0) ≤ m / 2 := by
    have : (K + 1) * ε = m / 2 := by rw [hε]; field_simp
    linarith
  have h0m : (0 : ℝ) ∈ Icc 0 ε := left_mem_Icc.2 hε0.le
  have w0 := h.eventually_ge hB le_rfl h0m hKε hm0 m0
  have w1 := h.eventually_ge hB le_rfl h0m hKε hm0 m1
  have w2 := h.eventually_ge hB le_rfl h0m hKε hm0 m2
  obtain ⟨P, Q, -, hP, hQ, δ, hδ, hest⟩ := h.one_wall hB le_rfl hε0 hm0 w1 w2
  obtain ⟨c, hc, δc, hδc, hc2⟩ := affine_limit (f := fun n => u n 0) (g := fun n => w n 0) (F := B 0) hε0
    (fun n τ hτ => h.d1 n τ hτ.1 0) (fun n τ hτ => h.d2 n τ hτ.1 0) hδ
    (by filter_upwards [hest, w0] with n a1 a2 τ hτ; exact ((a1 τ hτ).2.2.2.2.2 (a2 τ hτ)).1)
    fun τ hτ => hB 0 τ hτ.1
  have lim : ∀ {f : ℕ → ℝ} {l : ℝ} {d : ℕ → ℝ}, Tendsto d atTop (𝓝 0) → (∀ᶠ n in atTop, |f n - l| ≤ d n) →
      Tendsto f atTop (𝓝 l) := fun {f l d} hd hf => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hf hd
  have ec : c = v 0 := tendsto_nhds_unique (lim hδc (hc2.mono fun n hn => hn 0 h0m)) (hv 0)
  have eP : P = v 0 + v 1 :=
    tendsto_nhds_unique (lim hδ (hest.mono fun n hn => (hn 0 h0m).1)) ((hv 0).add (hv 1))
  have eQ : Q = v 0 + v 2 :=
    tendsto_nhds_unique (lim hδ (hest.mono fun n hn => (hn 0 h0m).2.1)) ((hv 0).add (hv 2))
  refine ⟨ε, hε0, fun τ hτ i => ?_⟩
  have a1 := hc τ hτ
  have a2 := hP τ hτ
  have a3 := hQ τ hτ
  rw [ec, sub_zero] at a1
  rw [eP, sub_zero] at a2
  rw [eQ, sub_zero] at a3
  fin_cases i
  · exact a1
  · show B 1 τ = B 1 0 + v 1 * τ; linear_combination a2 - a1
  · show B 2 τ = B 2 0 + v 2 * τ; linear_combination a3 - a1

end

/-- A vacuum solution whose rescaled start is close to a given point and velocity. -/
theorem exists_near_start {B₀ v₀ : Fin 3 → ℝ} (hB : ∀ i, 0 < B₀ i) (hB1 : ∑ i, B₀ i = 1) (hv : dewitt v₀ = 0)
    (hv1 : ∑ i, v₀ i = 1) {δ : ℝ} (hδ : 0 < δ) (Λ : ℝ) :
    ∃ b : Fin 3 → ℝ → ℝ, ∃ T < 0, (∀ i, ContDiffOn ℝ 2 (b i) (Iio 0)) ∧ IsMixmaster b (Iio 0) ∧
      Flow b (fun i => deriv (b i)) 0 ∧ Λ < len b (fun i => deriv (b i)) T ∧
      (∀ i, |rescale b (fun i => deriv (b i)) T i 0 - B₀ i| < δ) ∧
      ∀ i, |rescaleV b (fun i => deriv (b i)) T i 0 - v₀ i| < δ := by
  -- the potential at `−L B₀` and the shift of the velocity that keeps the constraint
  set V : ℝ → ℝ := fun L => wallPot fun i => -(L * B₀ i) with hV
  have hV0 : Tendsto V atTop (𝓝 0) := by
    have t : ∀ c : ℝ, 0 < c → Tendsto (fun L : ℝ => exp (-(c * L))) atTop (𝓝 0) := fun c hc => tendsto_exp_neg_mul hc
    have h4 := fun i => t (4 * B₀ i) (by linarith [hB i])
    have h2 := fun i j => t (2 * (B₀ i + B₀ j)) (by linarith [hB i, hB j])
    have h := ((((h4 0).add (h4 1)).add (h4 2)).const_mul (1 / 2)).sub (((h2 0 1).add (h2 1 2)).add (h2 2 0))
    have e0 : (1 : ℝ) / 2 * (0 + 0 + 0) - (0 + 0 + 0) = 0 := by norm_num
    rw [e0] at h
    refine h.congr fun L => ?_
    rw [hV]; beta_reduce
    rw [wallPot, Fin.sum_univ_three]
    ring_nf
  set lam : ℝ → ℝ := fun L => (-4 + √(16 + 24 * V L)) / 12 with hlam
  have hlam0 : Tendsto lam atTop (𝓝 0) := by
    have h1 : Tendsto (fun L => (-4 + √(16 + 24 * V L)) / 12) atTop (𝓝 ((-4 + √(16 + 24 * 0)) / 12)) :=
      (((Real.continuous_sqrt.tendsto _).comp ((hV0.const_mul 24).const_add 16)).const_add (-4)).div_const 12
    have e : (-4 + √(16 + 24 * (0 : ℝ))) / 12 = 0 := by
      rw [mul_zero, add_zero, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rwa [e] at h1
  have hP0 : Tendsto (fun L => log (1 + 3 * lam L)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L => 1 + 3 * lam L) atTop (𝓝 1) := by simpa using (hlam0.const_mul 3).const_add 1
    simpa using h1.log one_ne_zero
  have hlen : Tendsto (fun L => L + 3 / 2 * log (1 + 3 * lam L)) atTop atTop :=
    tendsto_id.atTop_add (hP0.const_mul (3 / 2))
  have hr : ∀ i, Tendsto (fun L => (L * B₀ i + 1 / 2 * log (1 + 3 * lam L)) / (L + 3 / 2 * log (1 + 3 * lam L))) atTop
      (𝓝 (B₀ i)) := by
    intro i
    have h1 : Tendsto (fun L => (1 / 2 * log (1 + 3 * lam L) - 3 / 2 * log (1 + 3 * lam L) * B₀ i) /
        (L + 3 / 2 * log (1 + 3 * lam L))) atTop (𝓝 0) :=
      ((hP0.const_mul (1 / 2)).sub ((hP0.const_mul (3 / 2)).mul_const (B₀ i))).div_atTop hlen
    have h2 := h1.const_add (B₀ i)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hlen.eventually_gt_atTop 0] with L hL
    have := hL.ne'
    rw [eq_div_iff this, add_mul, div_mul_cancel₀ _ this]
    ring
  have hw : ∀ i, Tendsto (fun L => (v₀ i + lam L) / (1 + 3 * lam L)) atTop (𝓝 (v₀ i)) := by
    intro i
    have h1 : Tendsto (fun L => (v₀ i + lam L) / (1 + 3 * lam L)) atTop (𝓝 ((v₀ i + 0) / (1 + 3 * 0))) :=
      (hlam0.const_add _).div ((hlam0.const_mul 3).const_add 1) (by norm_num)
    simpa using h1
  -- choose `L`
  have near : ∀ {f : ℝ → ℝ} {l : ℝ}, Tendsto f atTop (𝓝 l) → ∀ᶠ L in atTop, |f L - l| < δ / 2 := fun {f l} hf => by
    have := (Metric.tendsto_nhds.1 hf) (δ / 2) (by positivity)
    simpa only [Real.dist_eq] using this
  obtain ⟨L, hL1, hL2, hL3, hL4, hL5⟩ := ((hV0.eventually_const_lt (show (-1 / 2 : ℝ) < 0 by norm_num)).and
    ((hlam0.eventually_const_lt (show (-1 / 6 : ℝ) < 0 by norm_num)).and ((hlen.eventually_gt_atTop (max Λ 0)).and
      ((eventually_all.2 fun i => near (hr i)).and (eventually_all.2 fun i => near (hw i)))))).exists
  have hsum3 : ∑ i, (v₀ i + lam L) = 1 + 3 * lam L := by
    rw [Fin.sum_univ_three] at hv1 ⊢
    linarith
  have hPpos : 0 < 1 + 3 * lam L := by linarith
  have hsq : 6 * lam L ^ 2 + 4 * lam L = V L := by
    have h1 : √(16 + 24 * V L) ^ 2 = 16 + 24 * V L := Real.sq_sqrt (by linarith)
    have h2 : √(16 + 24 * V L) = 12 * lam L + 4 := by rw [hlam]; ring
    rw [h2] at h1; linarith
  have hc : dewitt (fun i => v₀ i + lam L) + wallPot (fun i => -(L * B₀ i)) = 0 := by
    have h1 : wallPot (fun i => -(L * B₀ i)) = V L := rfl
    rw [h1, ← hsq]
    rw [dewitt_eq] at hv ⊢
    rw [Fin.sum_univ_three] at hv1
    linear_combination hv - 4 * lam L * hv1
  obtain ⟨b, hb, hmix, hpos, tb, tv⟩ := exists_mixmaster hc (by rw [hsum3]; exact hPpos)
  have hflow := IsMixmaster.flow hb hmix hpos
  set v : Fin 3 → ℝ → ℝ := fun i => deriv (b i) with hvdef
  -- the limits as `T → 0`
  have tP : Tendsto (expan v) (𝓝[<] 0) (𝓝 (1 + 3 * lam L)) := by
    have h1 := ((tv 0).add (tv 1)).add (tv 2)
    rw [← hsum3, Fin.sum_univ_three]; exact h1
  have tlog : Tendsto (fun t => log (expan v t)) (𝓝[<] 0) (𝓝 (log (1 + 3 * lam L))) := tP.log hPpos.ne'
  have tS : Tendsto (sumB b) (𝓝[<] 0) (𝓝 (-L)) := by
    have h1 := ((tb 0).add (tb 1)).add (tb 2)
    have e : -(L * B₀ 0) + -(L * B₀ 1) + -(L * B₀ 2) = -L := by
      rw [Fin.sum_univ_three] at hB1; linear_combination (-L) * hB1
    rwa [e] at h1
  have tlen : Tendsto (len b v) (𝓝[<] 0) (𝓝 (L + 3 / 2 * log (1 + 3 * lam L))) := by
    have h1 := ((tS.const_mul (4 / 3)).sub (tlog.const_mul 2)).const_mul (-(3 / 4))
    have e : -(3 / 4) * (4 / 3 * -L - 2 * log (1 + 3 * lam L)) = L + 3 / 2 * log (1 + 3 * lam L) := by ring
    rwa [e] at h1
  have hlenpos : 0 < L + 3 / 2 * log (1 + 3 * lam L) := (le_max_right Λ 0).trans_lt hL3
  have tr : ∀ i, Tendsto (fun T => rescale b v T i 0) (𝓝[<] 0)
      (𝓝 ((L * B₀ i + 1 / 2 * log (1 + 3 * lam L)) / (L + 3 / 2 * log (1 + 3 * lam L)))) := fun i => by
    have h1 := ((tb i).neg.add (tlog.const_mul (1 / 2))).div tlen hlenpos.ne'
    rw [neg_neg] at h1
    refine h1.congr fun T => ?_
    simp only [rescale, mul_zero, sub_zero]
    rfl
  have trv : ∀ i, Tendsto (fun T => rescaleV b v T i 0) (𝓝[<] 0) (𝓝 ((v₀ i + lam L) / (1 + 3 * lam L))) := fun i => by
    refine ((tv i).div tP hPpos.ne').congr fun T => ?_
    simp only [rescaleV, mul_zero, sub_zero]
    rfl
  have near' : ∀ {f : ℝ → ℝ} {l l' : ℝ}, Tendsto f (𝓝[<] 0) (𝓝 l) → |l - l'| < δ / 2 → ∀ᶠ T in 𝓝[<] (0 : ℝ), |f T - l'| < δ :=
    fun {f l l'} hf hl => by
      have := (Metric.tendsto_nhds.1 hf) (δ / 2) (by positivity)
      filter_upwards [this] with T hT
      rw [Real.dist_eq] at hT
      have := abs_add_le (f T - l) (l - l')
      rw [sub_add_sub_cancel] at this
      linarith
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := ((tlen.eventually_const_lt ((le_max_left Λ 0).trans_lt hL3)).and
    ((eventually_all.2 fun i => near' (tr i) (hL4 i)).and ((eventually_all.2 fun i => near' (trv i) (hL5 i)).and
      self_mem_nhdsWithin))).exists
  exact ⟨b, T, hT4, hb, hmix, hflow, hT1, hT2, hT3⟩

/-- **Every start of a billiard inside the walls is the limit of vacuum spacetimes.** For `B₀` with all `B₀ᵢ > 0`, `∑ B₀ = 1`, and `v₀` null
with `∑ v₀ = 1`, there are vacuum Bianchi IX metrics, on `t < 0`, and times `T n < 0` from which the rescaled scale factors converge,
uniformly on bounded intervals, to a billiard `B` that starts from `B₀` with velocity `v₀`, stays inside the cone and does not stop. -/
theorem realise {B₀ v₀ : Fin 3 → ℝ} (hB₀ : ∀ i, 0 < B₀ i) (hB1 : ∑ i, B₀ i = 1) (hv : dewitt v₀ = 0)
    (hv1 : ∑ i, v₀ i = 1) :
    ∃ (b : ℕ → Fin 3 → ℝ → ℝ) (T : ℕ → ℝ) (B : Fin 3 → ℝ → ℝ), (∀ n i, ContDiffOn ℝ 2 (b n i) (Iio 0)) ∧
      (∀ n, IsVacuum (mixmasterMetric (b n)) (eulerSlab (Iio 0))) ∧ (∀ n, T n < 0) ∧
      Tendsto (fun n => len (b n) (fun i => deriv (b n i)) (T n)) atTop atTop ∧
      (∀ i A, TendstoUniformlyOn (fun n τ => rescale (b n) (fun i => deriv (b n i)) (T n) i τ) (B i) atTop (Icc 0 A)) ∧
      IsBilliard B ∧ (∀ i, B i 0 = B₀ i) ∧ (∃ ε > 0, ∀ τ ∈ Icc 0 ε, ∀ i, B i τ = B₀ i + v₀ i * τ) ∧
      (∀ τ, 0 ≤ τ → dewitt (fun i => B i τ) < 0) ∧
      ∀ A, ∃ c > 0, ∀ s t, 0 ≤ s → s ≤ t → t ≤ A → c * (t - s) ≤ (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s) := by
  have hex := fun n : ℕ => exists_near_start hB₀ hB1 hv hv1 (δ := 1 / ((n : ℝ) + 1)) (by positivity) (n : ℝ)
  choose b T hT hb hmix hflow hlen hr hrv using hex
  have hlenpos : ∀ n, 0 < len (b n) (fun i => deriv (b n i)) (T n) := fun n => (Nat.cast_nonneg n).trans_lt (hlen n)
  have hlentop : Tendsto (fun n => len (b n) (fun i => deriv (b n i)) (T n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hlen n).le) tendsto_natCast_atTop_atTop
  have hlu : ∀ n, lu (b n) (fun i => deriv (b n i)) (T n) ≤ 0 := fun n => by
    have := hlenpos n; rw [len] at this; linarith
  have hR := rescaled_seq (v := fun n i => deriv (b n i)) (t₀ := fun _ => 0) hflow hT hlenpos hlentop hlu
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim : ∀ {f : ℕ → ℝ} {l : ℝ}, (∀ n, |f n - l| < 1 / ((n : ℝ) + 1)) → Tendsto f atTop (𝓝 l) := fun {f l} hf => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf n).le) h1
  have t0 : ∀ i, Tendsto (fun n => rescale (b n) (fun i => deriv (b n i)) (T n) i 0) atTop (𝓝 (B₀ i)) := fun i =>
    lim fun n => hr n i
  have tv : ∀ i, Tendsto (fun n => rescaleV (b n) (fun i => deriv (b n i)) (T n) i 0) atTop (𝓝 (v₀ i)) := fun i =>
    lim fun n => hrv n i
  have hbd : ∀ n i, |rescale (b n) (fun i => deriv (b n i)) (T n) i 0| ≤ 2 := fun n i => by
    have h2 := abs_lt.1 (hr n i)
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h4 : B₀ i ≤ 1 := by
      rw [← hB1]; exact Finset.single_le_sum (fun j _ => (hB₀ j).le) (Finset.mem_univ i)
    exact abs_le.2 ⟨by linarith [hB₀ i], by linarith⟩
  obtain ⟨φ, hφ, B, hB, hBu⟩ := exists_limit hR.K_nonneg (fun n i s t hs ht => hR.lip n i hs ht) hbd
  have hRφ := rescaled_seq (b := fun n => b (φ n)) (v := fun n i => deriv (b (φ n) i)) (t₀ := fun _ => 0)
    (T := fun n => T (φ n)) (fun n => hflow _) (fun n => hT _) (fun n => hlenpos _) (hlentop.comp hφ.tendsto_atTop)
    fun n => hlu _
  have hB0 : ∀ i, B i 0 = B₀ i := fun i => tendsto_nhds_unique (hB i 0 le_rfl) ((t0 i).comp hφ.tendsto_atTop)
  have hs : ∀ i, 0 < B i 0 := fun i => by rw [hB0]; exact hB₀ i
  have hBn := hRφ.nonneg_of_start hB hs
  have hin : dewitt (fun i => B i 0) < 0 := by
    rw [dewitt_eq]
    have := mul_pos (hs 0) (hs 1)
    have := mul_pos (hs 1) (hs 2)
    have := mul_pos (hs 2) (hs 0)
    linarith
  refine ⟨fun n => b (φ n), fun n => T (φ n), B, fun n => hb _, fun n =>
    (bianchiNine_gauge_isVacuum_iff isOpen_Iio (hb _)).2 (hmix _), fun n => hT _, hlentop.comp hφ.tendsto_atTop, hBu,
    hRφ.isBilliard hB hBn, hB0, ?_, fun τ hτ => (hRφ.inside hB hBn le_rfl hτ).trans_lt hin, ?_⟩
  · obtain ⟨ε, hε, h2⟩ := hRφ.start hB hs fun i => (tv i).comp hφ.tendsto_atTop
    exact ⟨ε, hε, fun τ hτ i => by rw [h2 τ hτ i, hB0]⟩
  · exact hRφ.speed hB hBn hin one_pos (Eventually.of_forall fun n =>
      (((hflow (φ n)).rescale_zero (hT _) (hlenpos _)).2).ge)

end RH.GravityLaw.BianchiNine
