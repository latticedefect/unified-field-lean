import AlpogeZeros.P.M20871
import Vendor.Whole.Dec13.AlpogeStatements.ZilberPinkConjecture
import Vendor.Whole.Dec25.InputJoins.ZilberPinkInput

/-!
# E5, second half. What the bundle feeds in Alpöge's Zilber–Pink proof

In project-zilber-pink (`.lake/alpoge_dl/tar/Arithmetic_part12..14of14.tar.gz`) the bundle `v648205.v724991` is used by
exactly one theorem, `w001137.w002222 (H : v648205.v724991) : w386345.w632332` (`P/M06673.lean`), and its two halves:

1. `w386345.w632332.w733844 : w386345.w280036`, a zero-free strip `1 − δ < Re s` for every `(s − 1) ζ_K`, taken with
   `δ = ½` from the bundle's ERH field. Proved here: `zeroFreeStrip`, their term, from `RH.InputJoins.ZilberPinkInput.erh`.
2. `w386345.w632332.ch : w386345.w722121`, a prime of norm `≤ (n_L + log |d_L| + log r + 2)^24`, prime to `r`, with any
   given Frobenius `σ` in any Galois `L/K`. Their proof is `w001137.w418043 (v648205.w085756 H)`:
   - `w001137.w418043 : v648205.w713539 2 → w386345.w722121` (`P/M45190.lean`): ported here line for line as
     `smallFrobenius_of_chebotarev` (its cone, `M45190`, `M50461`, `M62015`, is not in `Ports/AlpogeZeros`; the rest,
     `M20871` and `M33870`, is). Proved, nothing assumed.
   - `v648205.w085756 : v648205.v724991 → v648205.w713539 2` (`P/M90265.lean`): the effective Chebotarev density theorem
     with constant `2` (GRH form) from the bundle. Its cone has 128 modules, 113 of them (12,678 lines) not in
     `Ports/AlpogeZeros`, so it is not built here: it is named `ChebotarevOfBundle`, and is the one input left.

Their Zilber–Pink proof (`Statements/ZilberPinkConjectureProvedC.lean`, `w078528.w765667`) reaches the analytic side only
through `w001137.both : w386345.w632332` (every use in `P/M06008`, `P/M08372`, `P/M90928` is `… _root_.w001137.both`);
its cone has 12,518 modules, 8,798 not in `Ports/AlpogeZeros`. That step is named `ZilberPinkOfInput`. The tree's
`Alpoge.ZilberPinkConjecture.Statement` (`Vendor/Whole/Dec13/AlpogeStatements/ZilberPinkConjecture.lean`) is their
`ZilberPinkConjecture.Statement` word for word (checked by `diff`; only the `Alpoge` namespace differs).

The definitions `li`, `logDisc`, `conjDensity`, `ChebotarevBound` are their `v648205.w670450`, `w025156`, `w732168`,
`w713539` (`P/M62015.lean`); `ZeroFreeStrip`, `SmallFrobenius`, `AnalyticInput` are their `w386345.w280036`, `w722121`,
`w632332` (`P/M50461.lean`), copied verbatim since those files are not in the port. `w092037` (prime count) and
`w698405` (primes with Frobenius `σ`) are the port's own (`P/M20871.lean`).

Triviality: `ZilberPinkOfInput` is implied by `Alpoge.ZilberPinkConjecture.Statement` itself, so `zilberPink` below adds
nothing beyond naming where the inputs enter; the content here is `bundle`, `zeroFreeStrip`, `smallFrobenius_of_chebotarev`
and `analyticInput`, whose one named input `ChebotarevOfBundle` is a real theorem of theirs (GRH-effective Chebotarev), not
the conclusion restated.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.ZilberPinkInput

open NumberField IsDedekindDomain

/-- Their `v648205.w670450`: the logarithmic integral `∫₂ˣ dt / log t`. -/
def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- Their `v648205.w025156`: `log |d_K|`. -/
def logDisc (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(discr K : ℝ)|

/-- Their `v648205.w732168`: the density `|C(σ)| / |G|` of the conjugacy class of `σ`. -/
def conjDensity {G : Type} [Group G] (σ : G) : ℝ :=
  ({τ | IsConj σ τ}.ncard : ℝ) / (Nat.card G : ℝ)

/-- Their `v648205.w713539 C`: effective Chebotarev with constant `C`, the GRH form: the number of unramified primes of
`K` of norm `≤ x` with Frobenius `σ` is `(|C(σ)|/|G|) li(x)` up to `C (|C(σ)|/|G|) √x (log |d_L| + n_L log x)`. -/
def ChebotarevBound (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(v648205.w092037 (v648205.w698405 σ) x : ℝ) - conjDensity σ * li x| ≤
      C * conjDensity σ * √x * (logDisc L + Module.finrank ℚ L * Real.log x)

/-- Their `w386345.w280036`: a strip `1 − δ < Re s` free of zeros of a continuation of every `(s − 1) ζ_K`. -/
def ZeroFreeStrip : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

/-- Their `w386345.w722121`: in every Galois `L/K`, every `σ` is the Frobenius of a prime of degree one, prime to any
given `r > 0`, of norm `≤ (n_L + log |d_L| + log r + 2)^24`. -/
def SmallFrobenius : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (σ : L ≃ₐ[K] L) (r : ℕ), 0 < r → ∃ (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ r ∧ Q.IsMaximal ∧
    Ideal.absNorm (Q.under (𝓞 K)) = p ∧ IsArithFrobAt (𝓞 K) σ Q ∧
    (p : ℝ) ≤ (Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2) ^ 24

/-- Their `w386345.w632332`: the whole analytic input of the Zilber–Pink proof. -/
structure AnalyticInput : Prop where
  w733844 : ZeroFreeStrip
  ch : SmallFrobenius

/-- The zero-free strip with `δ = ½`, from the bundle's ERH field: their first half of `w001137.w002222`, term for term. -/
theorem zeroFreeStrip_of_bundle (H : v648205.v724991) : ZeroFreeStrip :=
  ⟨1 / 2, one_half_pos, fun K _ _ =>
    let ⟨Z, a, b, c⟩ := H.w535623 K
    ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩

/-- The zero-free strip, with nothing assumed. -/
theorem zeroFreeStrip : ZeroFreeStrip := zeroFreeStrip_of_bundle bundle

section Ported
-- project-zilber-pink `P/M45190.lean` (namespace `w001137`), line for line; only the names of the definitions above changed.
variable {K : Type} [Field K] [NumberField K]

private lemma w493268 (R : ℕ) : Ideal.absNorm (Ideal.span {(R : 𝓞 K)}) = R ^ Module.finrank ℚ K := by
  have h : (R : 𝓞 K) = algebraMap ℤ (𝓞 K) (R : ℤ) := by simp
  rw [Ideal.absNorm_span_singleton, h, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private lemma v847862 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma w312980 (R : ℕ) (hR : R ≠ 0) (B : Finset (HeightOneSpectrum (𝓞 K))) (hB : ∀ v ∈ B, (R : 𝓞 K) ∈ v.asIdeal) :
    2 ^ B.card ≤ R ^ Module.finrank ℚ K := by
  have hd : ∏ v ∈ B, v.asIdeal ∣ Ideal.span {(R : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ (fun v w573381 => Ideal.dvd_span_singleton.mpr (hB v w573381))
    intro v _ w _ hvw
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (v.isMaximal.coprime_of_ne w.isMaximal (fun h => hvw (HeightOneSpectrum.ext h)))
  have h2 := map_dvd (Ideal.absNorm (S := 𝓞 K)) hd
  rw [map_prod, w493268] at h2
  refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hR)) h2)
  exact Finset.pow_card_le_prod B _ 2 (fun v _ => v847862 v)

private lemma w429696 (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    m ≠ 0 → (m : 𝓞 K) ∈ v.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  refine induction_on_primes (motive := fun m : ℕ => m ≠ 0 → (m : 𝓞 K) ∈ v.asIdeal →
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal) ?_ ?_ ?_ m
  · intro h; exact absurd rfl h
  · intro _ h
    exact absurd ((Ideal.eq_top_iff_one _).mpr (by simpa using h)) v.isPrime.ne_top
  · intro p a hp ih h0 h
    rw [Nat.cast_mul] at h
    rcases v.isPrime.mem_or_mem h with h | h
    · exact ⟨p, hp, h⟩
    · exact ih (fun ha => h0 (by rw [ha, mul_zero])) h

private lemma v032406 (v : HeightOneSpectrum (𝓞 K)) (h : ¬ (Ideal.absNorm v.asIdeal).Prime) :
    ∃ p : ℕ, 0 < p ∧ p ^ 2 ≤ Ideal.absNorm v.asIdeal ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  have h2 := v847862 v
  obtain ⟨p, hp, w573381⟩ := w429696 v _ (by omega) (Ideal.absNorm_mem v.asIdeal)
  have hd := map_dvd (Ideal.absNorm (S := 𝓞 K)) (Ideal.dvd_span_singleton.mpr w573381)
  rw [w493268] at hd
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨p, hp.pos, ?_, w573381⟩
  rw [hf] at h h2 ⊢
  refine Nat.pow_le_pow_right hp.pos ?_
  rcases f with _ | _ | f
  · simp at h2
  · exact absurd (by simpa using hp) h
  · omega

private lemma w118982 {x : ℝ} (hx : 2 ≤ x) : (x - 2) / Real.log x ≤ li x := by
  have hc : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc 2 x) := by
    rw [Set.uIcc_of_le hx]
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro t ht
      have := ht.1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · intro t ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ : ℝ => 1 / Real.log x)
    (g := fun t : ℝ => 1 / Real.log t) hx intervalIntegrable_const hc.intervalIntegrable (fun t ht =>
      one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1])) (Real.log_le_log (by linarith [ht.1]) ht.2))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at h
  exact h

private lemma w048952 {G : Type} [Group G] [Finite G] (σ : G) : 1 ≤ conjDensity σ * Nat.card G := by
  have h0 : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  unfold conjDensity
  rw [div_mul_cancel₀ _ h0.ne']
  have : 0 < {τ | IsConj σ τ}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨σ, IsConj.refl σ⟩
  exact_mod_cast this

private lemma v708517 (S : Set (HeightOneSpectrum (𝓞 K))) (r : ℕ) (hr : 0 < r) (z : ℝ) (hz : 1 ≤ z)
    (h : ∀ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ≤ z ^ 2 → (Ideal.absNorm v.asIdeal).Prime → Ideal.absNorm v.asIdeal ∣ r) :
    (v648205.w092037 S (z ^ 2) : ℝ) ≤ 2 * (Module.finrank ℚ K * (Real.log r + z * Real.log z)) := by
  have hlr : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have w475613 : 0 ≤ Real.log z := Real.log_nonneg hz
  have w333658 : 0 ≤ z := by linarith
  unfold v648205.w092037
  by_cases hf : {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ z ^ 2}.Finite
  swap
  · rw [Set.Infinite.ncard hf]
    push_cast
    positivity
  rw [Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = ⌊z⌋₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by rw [hy]; exact Nat.le_floor (by simpa using hz)
  have hyz : (y : ℝ) ≤ z := by rw [hy]; exact Nat.floor_le w333658
  have hF := w312980 (K := K) (r * y.factorial) (mul_ne_zero hr.ne' y.factorial_ne_zero) hf.toFinset (by
    intro v w573381
    obtain ⟨hS, hN⟩ := hf.mem_toFinset.mp w573381
    rw [Nat.cast_mul]
    by_cases hp : (Ideal.absNorm v.asIdeal).Prime
    · obtain ⟨t, ht⟩ := h v hS hN hp
      refine Ideal.mul_mem_right _ _ ?_
      rw [ht, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    · obtain ⟨p, hp0, hp2, w710571⟩ := v032406 v hp
      have h1 : (p : ℝ) ^ 2 ≤ z ^ 2 := le_trans (by exact_mod_cast hp2) hN
      have h2 : (p : ℝ) ≤ z := (pow_le_pow_iff_left₀ (Nat.cast_nonneg p) w333658 two_ne_zero).mp h1
      have h3 : p ≤ y := by rw [hy]; exact Nat.le_floor h2
      obtain ⟨t, ht⟩ := Nat.dvd_factorial hp0 h3
      refine Ideal.mul_mem_left _ _ ?_
      rw [ht, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ w710571)
  have hG : 2 ^ hf.toFinset.card ≤ (r * y ^ y) ^ Module.finrank ℚ K :=
    hF.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left r (Nat.factorial_le_pow y)) _)
  have hR : (2 : ℝ) ^ hf.toFinset.card ≤ ((r : ℝ) * (y : ℝ) ^ y) ^ Module.finrank ℚ K := by exact_mod_cast hG
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy1
  have hL := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow, Real.log_mul hr'.ne' (by positivity), Real.log_pow] at hL
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h3 : (y : ℝ) * Real.log y ≤ z * Real.log z :=
    mul_le_mul hyz (Real.log_le_log hy' hyz) (Real.log_natCast_nonneg y) w333658
  have h4 : (Module.finrank ℚ K : ℝ) * (Real.log r + y * Real.log y) ≤ Module.finrank ℚ K * (Real.log r + z * Real.log z) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h5 : (hf.toFinset.card : ℝ) * (1 / 2) ≤ hf.toFinset.card * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith

private lemma v952775 {T n d a l : ℝ} (hT : 3 ≤ T) (w143865 : 0 ≤ n) (hn : n ≤ T) (hd : d ≤ T) (ha0 : 0 ≤ a) (ha : a ≤ T) (w308160 : 0 < l)
    (hl : l ≤ T) : 2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l)) < ((T ^ 12) ^ 2 - 2) / (24 * l) := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  rw [lt_div_iff₀ (by positivity)]
  have h1 : 2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l)) ≤
      2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T)) := by gcongr
  have h2 : (2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l))) * (24 * l) ≤
      (2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T))) * (24 * T) :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  refine h2.trans_lt ?_
  have w694113 : T ^ 3 ≤ T ^ 15 := pow_le_pow_right₀ w857782 (by norm_num)
  have w155865 : T ^ 14 ≤ T ^ 15 := pow_le_pow_right₀ w857782 (by norm_num)
  have e0 : 1 ≤ T ^ 15 := one_le_pow₀ w857782
  have w089285 : (3 : ℝ) ^ 9 ≤ T ^ 9 := pow_le_pow_left₀ (by norm_num) hT 9
  have w463324 : (3 : ℝ) ^ 9 * T ^ 15 ≤ T ^ 9 * T ^ 15 := mul_le_mul_of_nonneg_right w089285 (by positivity)
  have w986238 : (2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T))) * (24 * T) =
      48 * T ^ 3 + 48 * T ^ 14 + 1728 * T ^ 15 := by ring
  have w779527 : (T ^ 12) ^ 2 = T ^ 9 * T ^ 15 := by ring
  rw [w986238, w779527]
  norm_num at w463324
  linarith

theorem smallFrobenius_of_chebotarev (H : ChebotarevBound 2) : SmallFrobenius := by
  intro K L _ _ _ _ _ _ σ r hr
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2 := ⟨_, rfl⟩
  rw [← hT]
  have hn : (1 : ℝ) ≤ Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have ha : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have w828013 : 3 ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have hz : T ≤ T ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : (2 : ℝ) ≤ (T ^ 12) ^ 2 := by nlinarith
  have w308160 : 0 < Real.log T := Real.log_pos (by linarith)
  have hl : Real.log T ≤ T := by have := Real.log_le_sub_one_of_pos w404670; linarith
  by_contra hno
  have hc := v708517 (v648205.w698405 σ) r hr (T ^ 12) (by linarith) (by
    rintro v ⟨Q, hQ, hu, -, hF⟩ hN hp
    by_contra hpr
    refine hno ⟨_, Q, hp, hpr, hQ, by rw [hu], hF, ?_⟩
    rw [← pow_mul] at hN
    exact hN)
  have hC := (abs_le.mp (H K L σ _ hx)).1
  have w467514 := w118982 hx
  have w463900 : Real.log ((T ^ 12) ^ 2) = 24 * Real.log T := by
    rw [← pow_mul, Real.log_pow]; norm_num
  have w406896 : Real.log (T ^ 12) = 12 * Real.log T := by
    rw [Real.log_pow]; norm_num
  rw [Real.sqrt_sq (by positivity), w463900] at hC
  rw [w463900] at w467514
  rw [w406896] at hc
  unfold logDisc at hC
  have hN := v952775 (n := Module.finrank ℚ L) (d := Real.log |(discr L : ℝ)|) (a := Real.log r) w828013 (by linarith) (by linarith)
    (by linarith) ha (by linarith) w308160 hl
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hδ := w048952 σ
  rw [IsGalois.card_aut_eq_finrank] at hδ
  have hmul : (Module.finrank ℚ K : ℝ) * Module.finrank K L = Module.finrank ℚ L := by
    exact_mod_cast Module.finrank_mul_finrank ℚ K L
  have hg : (0 : ℝ) ≤ Module.finrank K L := Nat.cast_nonneg _
  generalize conjDensity σ = δ at hC hδ
  generalize (v648205.w092037 (v648205.w698405 σ) ((T ^ 12) ^ 2) : ℝ) = c at hC hc
  generalize li ((T ^ 12) ^ 2) = I at hC w467514
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * T ^ 12 * (Real.log |(discr L : ℝ)| + Module.finrank ℚ L * (24 * Real.log T)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Real.log r + T ^ 12 * (12 * Real.log T) := ⟨_, rfl⟩
  have w547309 : 0 ≤ W := by rw [hW]; positivity
  rw [← hE, ← hW] at hN
  rw [← hW] at hc
  have h1 : δ * (I - E) ≤ c := by rw [hE]; linarith
  have h2 : 2 * (Module.finrank ℚ L * W) < I - E := by linarith
  have h3 : 0 ≤ I - E := le_trans (by positivity) h2.le
  have h4 : 1 * (I - E) ≤ δ * Module.finrank K L * (I - E) := mul_le_mul_of_nonneg_right hδ h3
  have h5 : δ * (I - E) * Module.finrank K L ≤ 2 * (Module.finrank ℚ K * W) * Module.finrank K L :=
    mul_le_mul_of_nonneg_right (h1.trans hc) hg
  rw [← hmul] at h2
  nlinarith


end Ported

/-- The step of their proof not built here: `v648205.w085756 : v648205.v724991 → v648205.w713539 2`
(project-zilber-pink `P/M90265.lean`, effective Chebotarev under GRH with constant `2`, through
`w122608.w219226` and `w122608.w256823`; 113 modules of its cone are not in `Ports/AlpogeZeros`). -/
def ChebotarevOfBundle : Prop := v648205.v724991 → ChebotarevBound 2

/-- The step of their proof not built here: project-zilber-pink's `w078528.w765667` with its one analytic input
`w001137.both : w386345.w632332` taken as the argument (8,798 modules of its cone are not in `Ports/AlpogeZeros`). -/
def ZilberPinkOfInput : Prop := AnalyticInput → Alpoge.ZilberPinkConjecture.Statement

/-- Their `w001137.w002222`: the bundle gives the analytic input, given the Chebotarev step. -/
theorem analyticInput_of_bundle (H : v648205.v724991) (hC : ChebotarevOfBundle) : AnalyticInput :=
  ⟨zeroFreeStrip_of_bundle H, smallFrobenius_of_chebotarev (hC H)⟩

/-- **The analytic input of Alpöge's Zilber–Pink proof**, with the bundle supplied by the tree: conditional only on the
Chebotarev step `ChebotarevOfBundle`. -/
theorem analyticInput (hC : ChebotarevOfBundle) : AnalyticInput := analyticInput_of_bundle bundle hC

/-- Small Frobenius primes from GRH-effective Chebotarev with constant `2`, no bundle needed. -/
theorem smallFrobenius (hC : ChebotarevBound 2) : SmallFrobenius := smallFrobenius_of_chebotarev hC

/-- **Zilber–Pink** (the tree's `Alpoge.ZilberPinkConjecture.Statement`), with the bundle supplied by the tree, from the two
named steps of their proof that are not built here. -/
theorem zilberPink (hC : ChebotarevOfBundle) (hZ : ZilberPinkOfInput) : Alpoge.ZilberPinkConjecture.Statement :=
  hZ (analyticInput hC)

end RH.InputJoins.ZilberPinkInput

end

#print axioms RH.InputJoins.ZilberPinkInput.zeroFreeStrip
#print axioms RH.InputJoins.ZilberPinkInput.smallFrobenius_of_chebotarev
#print axioms RH.InputJoins.ZilberPinkInput.analyticInput_of_bundle
#print axioms RH.InputJoins.ZilberPinkInput.analyticInput
#print axioms RH.InputJoins.ZilberPinkInput.smallFrobenius
#print axioms RH.InputJoins.ZilberPinkInput.zilberPink
