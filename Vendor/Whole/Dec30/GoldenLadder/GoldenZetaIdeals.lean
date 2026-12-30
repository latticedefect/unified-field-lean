import Vendor.Whole.Dec30.GoldenLadder.EveryElement

/-!
# The golden zeta series over all ideals: `Σ_𝔫 σ(𝔫) N𝔫^{−s} = ζ_K(s) ζ_K(s − 1)`

**What the tree had**, used here by name: the ideals of norm `n` and their number `c(n)` (`RH.GoldenResidue.S`, `S_finite`, `c`,
`c_eq_ncard`, `Vendor/Whole/Nov08/GoldenResidue.lean`), `ζ_K = ζ · L(χ₅)` (`dedekindZeta_eq`), the class number `1`
(`classNumber_K`); the summability of `Σ c(n) n^{−s}` and the shift `n ↦ n c(n)` (`c_summable`, `LSeries_shift`,
`LSeriesSummable_shift`, `DedekindWire.lean`); `ℤ[φ]` inside `𝓞 K` (`toO`, `toO_cm`, `toO_surjective`, `absNorm_toO`), the
Euler-product divisor sum `σ_K` with its local factor (`sigK`, `sigK_top`, `sigK_mul_pow`), and `#T(ν) = 120 σ_K(ν)` at every
totally positive `ν` (`count_tp`, `EveryElement.lean`).

* `divs I`, `sigD I = Σ_{J ∣ I} N J`: **the golden divisor sum, literally**, as a sum over the ideal divisors.
* **`zcoef_eq`**: `Σ_{N I = m} σ(I) = Σ_{d ∣ m} d c(d) c(m/d)`, by counting the multiples of each `J` (`card_multiples`).
* **`lseries_zcoef`**: `Σ_𝔫 σ(𝔫) N𝔫^{−s} = ζ_K(s) ζ_K(s − 1)` for `Re s > 2`, and **`lseries_zcoef_zeta`**: the same as
  `ζ(s) L(s, χ₅) ζ(s − 1) L(s − 1, χ₅)`.
* **`sigD_eq_sigK`**: the literal sum is the Euler product `σ_K` of the icosian count, at every nonzero ideal.
* **`exists_tp_gen`**: every nonzero ideal has a totally positive generator; **`count_tp_ideal`**: `#T(ν) = 120 σ((ν))`.
* **`lseries_icosian_ideals`**: `Σ_𝔫 #T(ν_𝔫) N𝔫^{−s} = 120 ζ_K(s) ζ_K(s − 1)`: the icosians, one totally positive generator per
  ideal, have the Dirichlet series of the parallel weight 2 Eisenstein series of `ℚ(√5)`.

**What it teaches.** The icosian theta series over the golden field is Eisenstein to the last coefficient, and its Dirichlet series
is the product of two shifted copies of the golden zeta function. The pole of `ζ_K(s − 1)` at `s = 2` carries the class number
formula residue `2 log φ / √5` (`RH.GoldenResidue.residue`), so the growth of the icosian counts over ideals is set by the
golden regulator `log φ` and the discriminant `5`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical

namespace RH.GoldenLadder

open NumberField GoldenIcosian RH.Connect.H4Fold RH.SeedShell
open scoped LSeries.notation

local notation "Kg" => RH.GoldenResidue.K

/-! ### The ideal divisors -/

theorem absNorm_ne_zero {I : Ideal (𝓞 Kg)} (hI : I ≠ ⊥) : Ideal.absNorm I ≠ 0 := by
  rwa [Ne, Ideal.absNorm_eq_zero_iff]

theorem absNorm_dvd_of_dvd {J I : Ideal (𝓞 Kg)} (h : J ∣ I) : Ideal.absNorm J ∣ Ideal.absNorm I :=
  Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h)

theorem ne_bot_of_dvd {J I : Ideal (𝓞 Kg)} (h : J ∣ I) (hI : I ≠ ⊥) : J ≠ ⊥ := by
  rintro rfl
  rw [← Ideal.zero_eq_bot, zero_dvd_iff, Ideal.zero_eq_bot] at h
  exact hI h

theorem ne_bot_of_mem {m : ℕ} (hm : m ≠ 0) {I : Ideal (𝓞 Kg)} (hI : I ∈ (RH.GoldenResidue.S_finite m).toFinset) : I ≠ ⊥ := by
  rw [Set.Finite.mem_toFinset] at hI
  rintro rfl
  change Ideal.absNorm (⊥ : Ideal (𝓞 Kg)) = m at hI
  rw [Ideal.absNorm_bot] at hI
  exact hm hI.symm

/-- The ideals whose norm divides `m`. -/
def upTo (m : ℕ) : Finset (Ideal (𝓞 Kg)) := m.divisors.biUnion (fun d => (RH.GoldenResidue.S_finite d).toFinset)

theorem mem_upTo {m : ℕ} {J : Ideal (𝓞 Kg)} : J ∈ upTo m ↔ Ideal.absNorm J ∣ m ∧ m ≠ 0 := by
  unfold upTo
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hJ⟩
    rw [Set.Finite.mem_toFinset] at hJ
    change Ideal.absNorm J = d at hJ
    rw [hJ]
    exact Nat.mem_divisors.1 hd
  · intro h
    exact ⟨_, Nat.mem_divisors.2 h, (Set.Finite.mem_toFinset _).2 rfl⟩

/-- **The ideal divisors of `I`.** -/
def divs (I : Ideal (𝓞 Kg)) : Finset (Ideal (𝓞 Kg)) :=
  if I = ⊥ then ∅ else (upTo (Ideal.absNorm I)).filter (· ∣ I)

theorem mem_divs {I J : Ideal (𝓞 Kg)} (hI : I ≠ ⊥) : J ∈ divs I ↔ J ∣ I := by
  rw [divs, if_neg hI, Finset.mem_filter, mem_upTo]
  exact ⟨fun h => h.2, fun h => ⟨⟨absNorm_dvd_of_dvd h, absNorm_ne_zero hI⟩, h⟩⟩

/-- **The golden divisor sum, literally**: `σ(I) = Σ_{J ∣ I} N J`. -/
def sigD (I : Ideal (𝓞 Kg)) : ℕ := ∑ J ∈ divs I, Ideal.absNorm J

/-! ### The coefficients of the series -/

/-- `#{I : N I = m, J ∣ I} = c(m / N J)`: the multiples of `J` of norm `m` are `J K` with `N K = m / N J`. -/
theorem card_multiples {J : Ideal (𝓞 Kg)} {m : ℕ} (hJm : Ideal.absNorm J ∣ m) (hm : m ≠ 0) :
    ((RH.GoldenResidue.S_finite m).toFinset.filter (J ∣ ·)).card = RH.GoldenResidue.c (m / Ideal.absNorm J) := by
  have hJ0 : J ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hJm; exact hm (Nat.eq_zero_of_zero_dvd hJm)
  have hJ0' : J ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
  obtain ⟨e, he⟩ := hJm
  have hd : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (absNorm_ne_zero hJ0)
  have hdiv : m / Ideal.absNorm J = e := by rw [he, Nat.mul_div_cancel_left _ hd]
  rw [hdiv, RH.GoldenResidue.c_eq_ncard, Set.ncard_eq_toFinset_card _ (RH.GoldenResidue.S_finite e)]
  symm
  apply Finset.card_bij (fun K _ => J * K)
  · intro K hK
    rw [Set.Finite.mem_toFinset] at hK
    change Ideal.absNorm K = e at hK
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨?_, dvd_mul_right J K⟩
    change Ideal.absNorm (J * K) = m
    rw [map_mul, he, hK]
  · intro K₁ _ K₂ _ h
    exact mul_left_cancel₀ hJ0' h
  · intro I hI
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hI
    obtain ⟨hIm, K, rfl⟩ := hI
    refine ⟨K, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset]
    change Ideal.absNorm K = e
    change Ideal.absNorm (J * K) = m at hIm
    rw [map_mul, he] at hIm
    exact Nat.eq_of_mul_eq_mul_left hd hIm

/-- The coefficient of `N^{−s}` in the series: `Σ_{N I = m} σ(I)`. -/
def zcoef (m : ℕ) : ℕ := ∑ I ∈ (RH.GoldenResidue.S_finite m).toFinset, sigD I

/-- **`Σ_{N I = m} σ(I) = Σ_{d ∣ m} d c(d) c(m/d)`.** -/
theorem zcoef_eq (m : ℕ) (hm : m ≠ 0) :
    zcoef m = ∑ d ∈ m.divisors, d * RH.GoldenResidue.c d * RH.GoldenResidue.c (m / d) := by
  have hcond : ∀ (I J : Ideal (𝓞 Kg)), I ∈ (RH.GoldenResidue.S_finite m).toFinset ∧ J ∈ divs I ↔
      I ∈ (RH.GoldenResidue.S_finite m).toFinset.filter (J ∣ ·) ∧ J ∈ upTo m := by
    intro I J
    constructor
    · rintro ⟨hI, hJ⟩
      have hI0 := ne_bot_of_mem hm hI
      rw [mem_divs hI0] at hJ
      refine ⟨Finset.mem_filter.2 ⟨hI, hJ⟩, mem_upTo.2 ⟨?_, hm⟩⟩
      rw [Set.Finite.mem_toFinset] at hI
      change Ideal.absNorm I = m at hI
      rw [← hI]
      exact absNorm_dvd_of_dvd hJ
    · rintro ⟨hI, -⟩
      rw [Finset.mem_filter] at hI
      exact ⟨hI.1, (mem_divs (ne_bot_of_mem hm hI.1)).2 hI.2⟩
  unfold zcoef sigD
  rw [Finset.sum_comm' hcond]
  simp only [Finset.sum_const, smul_eq_mul]
  unfold upTo
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.mem_divisors] at hd
    calc _ = ∑ J ∈ (RH.GoldenResidue.S_finite d).toFinset, RH.GoldenResidue.c (m / d) * d := by
            apply Finset.sum_congr rfl
            intro J hJ
            rw [Set.Finite.mem_toFinset] at hJ
            change Ideal.absNorm J = d at hJ
            rw [card_multiples (hJ ▸ hd.1) hm, hJ]
      _ = _ := by
            rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (RH.GoldenResidue.S_finite d),
              ← RH.GoldenResidue.c_eq_ncard]
            ring
  · intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro J h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact hne (h1.symm.trans h2)

/-! ### The series -/

/-- **The golden zeta series over all ideals**: `Σ_𝔫 σ(𝔫) N𝔫^{−s} = ζ_K(s) ζ_K(s − 1)` for `Re s > 2`. -/
theorem lseries_zcoef (s : ℂ) (hs : 2 < s.re) :
    LSeries (fun m => (zcoef m : ℂ)) s = dedekindZeta Kg s * dedekindZeta Kg (s - 1) := by
  have hs1 : 1 < (s - 1).re := by simp; linarith
  have hB : LSeriesSummable (fun n => (n : ℂ) * (RH.GoldenResidue.c n : ℂ)) s := LSeriesSummable_shift (c_summable hs1)
  have hC : LSeriesSummable (fun n => (RH.GoldenResidue.c n : ℂ)) s := c_summable (by linarith)
  have e1 : LSeries (fun m => (zcoef m : ℂ)) s =
      LSeries ((fun n => (n : ℂ) * (RH.GoldenResidue.c n : ℂ)) ⍟ (fun n => (RH.GoldenResidue.c n : ℂ))) s := by
    apply LSeries_congr
    intro n hn
    simp only [LSeries.convolution_def]
    rw [zcoef_eq n hn, Nat.sum_divisorsAntidiagonal (fun a b => (a : ℂ) * (RH.GoldenResidue.c a : ℂ) * (RH.GoldenResidue.c b : ℂ))]
    push_cast
    rfl
  rw [e1, LSeries_convolution' hB hC, LSeries_shift, mul_comm]
  rfl

/-- **The same with `ζ_K = ζ · L(χ₅)`**: `Σ_𝔫 σ(𝔫) N𝔫^{−s} = ζ(s) L(s, χ₅) ζ(s − 1) L(s − 1, χ₅)`. -/
theorem lseries_zcoef_zeta (s : ℂ) (hs : 2 < s.re) :
    LSeries (fun m => (zcoef m : ℂ)) s =
      riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s *
        (riemannZeta (s - 1) * DirichletCharacter.LFunction RH.Golden.chi5 (s - 1)) := by
  rw [lseries_zcoef s hs, RH.GoldenResidue.dedekindZeta_eq s (by linarith),
    RH.GoldenResidue.dedekindZeta_eq (s - 1) (by simp; linarith)]

/-- `ζ_K` is continuous at `2` along the reals: an `L`-series is holomorphic right of its abscissa, here `≤ 1`. -/
theorem tendsto_dedekindZeta_two :
    Filter.Tendsto (fun s : ℝ => dedekindZeta Kg s) (nhdsWithin 2 (Set.Ioi 2)) (nhds (dedekindZeta Kg 2)) := by
  have hab : LSeries.abscissaOfAbsConv (fun n => (RH.GoldenResidue.c n : ℂ)) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun y hy => c_summable (by simpa using hy))
  have hd : DifferentiableAt ℂ (dedekindZeta Kg) 2 := by
    apply (LSeries_differentiableOn (fun n => (RH.GoldenResidue.c n : ℂ))).differentiableAt
    apply (Complex.isOpen_re_gt_EReal _).mem_nhds
    show _ < (((2 : ℂ).re : ℝ) : EReal)
    refine lt_of_le_of_lt hab ?_
    rw [Complex.re_ofNat]
    exact_mod_cast (by norm_num : (1 : ℝ) < 2)
  have hc : ContinuousAt (fun s : ℝ => dedekindZeta Kg s) 2 := by
    apply ContinuousAt.comp (g := dedekindZeta Kg) _ Complex.continuous_ofReal.continuousAt
    rw [Complex.ofReal_ofNat]
    exact hd.continuousAt
  have := hc.tendsto
  simp only [Complex.ofReal_ofNat] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **The pole at `s = 2`**: `(s − 2) Σ_𝔫 σ(𝔫) N𝔫^{−s} → ζ_K(2) · 2 log φ / √5` as `s → 2⁺`: the class number formula residue of
`ζ_K(s − 1)`, times `ζ_K(2)`. -/
theorem tendsto_zcoef_residue :
    Filter.Tendsto (fun s : ℝ => (s - 2) * LSeries (fun m => (zcoef m : ℂ)) s) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (dedekindZeta Kg 2 * ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ))) := by
  have hshift : Filter.Tendsto (fun s : ℝ => s - 1) (nhdsWithin 2 (Set.Ioi 2)) (nhdsWithin 1 (Set.Ioi 1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := (continuous_sub_right (1 : ℝ)).tendsto 2
      norm_num at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_Ioi] at hs ⊢
      linarith
  refine (tendsto_dedekindZeta_two.mul (RH.GoldenResidue.tendsto_residue.comp hshift)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  simp only [Function.comp]
  rw [lseries_zcoef s (by simpa using hs)]
  push_cast
  ring

/-! ### The literal sum is the Euler product -/

theorem divs_top : divs (⊤ : Ideal (𝓞 Kg)) = {⊤} := by
  ext J
  rw [mem_divs top_ne_bot, Finset.mem_singleton, Ideal.dvd_iff_le, top_le_iff]

theorem sigD_top : sigD (⊤ : Ideal (𝓞 Kg)) = 1 := by
  rw [sigD, divs_top, Finset.sum_singleton, Ideal.absNorm_top]

theorem nf_pow_mul {P M : Ideal (𝓞 Kg)} (hP : Prime P) (hM : M ≠ ⊥) (k : ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (P ^ k * M) =
      k • ({P} : Multiset (Ideal (𝓞 Kg))) + UniqueFactorizationMonoid.normalizedFactors M := by
  have hM0 : M ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero k hP.ne_zero) hM0,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible, normalize_eq]

theorem count_pow_mul {P M : Ideal (𝓞 Kg)} (hP : Prime P) (hM : M ≠ ⊥) (hPM : ¬ P ∣ M) (k : ℕ) :
    (UniqueFactorizationMonoid.normalizedFactors (P ^ k * M)).count P = k := by
  have hPF : P ∉ UniqueFactorizationMonoid.normalizedFactors M :=
    fun h => hPM (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h)
  rw [nf_pow_mul hP hM, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
    Multiset.count_eq_zero.2 hPF]
  simp

/-- **The local factor of the literal sum**: `σ(𝔭^k M) = (1 + N𝔭 + ⋯ + N𝔭^k) σ(M)` for `𝔭 ∤ M`. -/
theorem sigD_mul_pow {P M : Ideal (𝓞 Kg)} (hP : Prime P) (hM : M ≠ ⊥) (hPM : ¬ P ∣ M) (k : ℕ) :
    sigD (P ^ k * M) = sigq (Ideal.absNorm P) k * sigD M := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hM0 : M ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
  have hPkM0 : P ^ k * M ≠ 0 := mul_ne_zero (pow_ne_zero k hP0) hM0
  have hPkM : P ^ k * M ≠ ⊥ := by rwa [Ne, ← Ideal.zero_eq_bot]
  unfold sigD sigq
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => P ^ x.1 * x.2)
  · rintro ⟨i, J⟩ hx
    rw [Finset.mem_product, Finset.mem_range, mem_divs hM] at hx
    rw [mem_divs hPkM]
    exact mul_dvd_mul (pow_dvd_pow P (by omega)) hx.2
  · rintro ⟨i, J⟩ hx ⟨i', J'⟩ hx' h
    rw [Finset.mem_product, mem_divs hM] at hx hx'
    have hJ0 : J ≠ ⊥ := ne_bot_of_dvd hx.2 hM
    have hJ0' : J' ≠ ⊥ := ne_bot_of_dvd hx'.2 hM
    have hPJ : ¬ P ∣ J := fun h => hPM (h.trans hx.2)
    have hPJ' : ¬ P ∣ J' := fun h => hPM (h.trans hx'.2)
    have hi : i = i' := by
      have := congrArg (fun I => (UniqueFactorizationMonoid.normalizedFactors I).count P) h
      simp only at this
      rwa [count_pow_mul hP hJ0 hPJ, count_pow_mul hP hJ0' hPJ'] at this
    subst hi
    have : J = J' := mul_left_cancel₀ (pow_ne_zero i hP0) h
    rw [this]
  · intro J hJ
    rw [mem_divs hPkM] at hJ
    have hJ0 : J ≠ 0 := by
      have := ne_bot_of_dvd hJ hPkM
      rwa [Ne, Ideal.zero_eq_bot]
    obtain ⟨n, J', hPJ', rfl⟩ := WfDvdMonoid.max_power_factor hJ0 hP.irreducible
    have hJ'0 : J' ≠ ⊥ := ne_bot_of_dvd (dvd_mul_left J' (P ^ n)) (by rwa [Ne, ← Ideal.zero_eq_bot])
    have hJ'0' : J' ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ0 hPkM0).1 hJ
    rw [nf_pow_mul hP hJ'0, nf_pow_mul hP hM] at hle
    have hPF' : P ∉ UniqueFactorizationMonoid.normalizedFactors J' :=
      fun h => hPJ' (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h)
    have hPF : P ∉ UniqueFactorizationMonoid.normalizedFactors M :=
      fun h => hPM (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h)
    refine ⟨(n, J'), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, mem_divs hM]
    constructor
    · have := Multiset.count_le_of_le P hle
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
        Multiset.count_singleton_self, Multiset.count_eq_zero.2 hPF', Multiset.count_eq_zero.2 hPF] at this
      simp at this
      omega
    · rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ'0' hM0, Multiset.le_iff_count]
      intro Q
      have := Multiset.le_iff_count.1 hle Q
      by_cases hQ : Q = P
      · subst hQ
        rw [Multiset.count_eq_zero.2 hPF']
        exact Nat.zero_le _
      · rw [Multiset.count_add, Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
          Multiset.count_singleton, if_neg hQ] at this
        simpa using this
  · rintro ⟨i, J⟩ _
    simp only
    rw [map_mul, map_pow]

/-- **`σ(I) = σ_K(I)` at every nonzero ideal**: the sum over the ideal divisors is the Euler product of the icosian count. -/
theorem sigD_eq_sigK : ∀ (I : Ideal (𝓞 Kg)), I ≠ ⊥ → sigD I = sigK I := by
  intro I
  induction h : Ideal.absNorm I using Nat.strong_induction_on generalizing I with
  | _ N ih =>
    intro hI
    by_cases htop : I = ⊤
    · subst htop; rw [sigD_top, sigK_top]
    obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal I htop
    have hQ0 : Q ≠ ⊥ := fun h0 => hI (le_bot_iff.1 (h0 ▸ hIQ))
    have hPr : Prime Q := Ideal.prime_of_isPrime hQ0 hQ.isPrime
    have hQI : Q ∣ I := Ideal.dvd_iff_le.2 hIQ
    have hI0 : I ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
    obtain ⟨n, M, hQM, rfl⟩ := WfDvdMonoid.max_power_factor hI0 hPr.irreducible
    have hM0 : M ≠ ⊥ := ne_bot_of_dvd (dvd_mul_left M (Q ^ n)) hI
    have hn : n ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hQI
      exact hQM hQI
    have hNQ : 2 ≤ Ideal.absNorm Q := by
      have h0 : Ideal.absNorm Q ≠ 0 := absNorm_ne_zero hQ0
      have h1 : Ideal.absNorm Q ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hQ.ne_top
      omega
    have hlt : Ideal.absNorm M < N := by
      rw [← h, map_mul, map_pow]
      have : 1 < Ideal.absNorm Q ^ n := Nat.one_lt_pow hn (by omega)
      have : 0 < Ideal.absNorm M := Nat.pos_of_ne_zero (absNorm_ne_zero hM0)
      nlinarith
    rw [sigD_mul_pow hPr hM0 hQM, sigK_mul_pow hPr hM0 hQM, ih _ hlt M rfl hM0]

/-! ### The icosians over every ideal -/

theorem span_ne_bot {ν : Z2} (hν : normN ν ≠ 0) : Ideal.span {toO ν} ≠ ⊥ := by
  intro h0
  have := absNorm_toO ν
  rw [h0, Ideal.absNorm_bot] at this
  exact hν (Int.natAbs_eq_zero.1 this.symm)

/-- **`#T(ν) = 120 σ((ν))`** for every totally positive `ν`, with `σ` the sum over the ideal divisors of `(ν)`. -/
theorem count_tp_ideal (ν : Z2) (h1 : 0 < gold ν) (h2 : 0 < gold' ν) :
    (Tn ν).card = 120 * sigD (Ideal.span {toO ν}) := by
  rw [count_tp ν h1 h2, sigD_eq_sigK _ (span_ne_bot (normN_pos_of_tp h1 h2).ne')]
  rfl

theorem span_unit_mul {u v : Z2} (huv : cm u v = (1, 0)) (ν : Z2) :
    Ideal.span {toO (cm u ν)} = Ideal.span {toO ν} := by
  rw [toO_cm]
  apply Ideal.span_singleton_mul_left_unit
  exact IsUnit.of_mul_eq_one (toO v) (by rw [← toO_cm, huv, toO_one])

/-- **Every nonzero ideal of the golden field has a totally positive generator** (class number `1`, units `−1` and `φ`). -/
theorem exists_tp_gen (I : Ideal (𝓞 Kg)) (hI : I ≠ ⊥) :
    ∃ ν : Z2, 0 < gold ν ∧ 0 < gold' ν ∧ Ideal.span {toO ν} = I := by
  have : IsPrincipalIdealRing (𝓞 Kg) :=
    (NumberField.classNumber_eq_one_iff (K := Kg)).1 RH.GoldenResidue.classNumber_K
  obtain ⟨ν, hν⟩ := toO_surjective (Submodule.IsPrincipal.generator I)
  have hspan : Ideal.span {toO ν} = I := by rw [hν]; exact Ideal.span_singleton_generator I
  subst hspan
  have hN : normN ν ≠ 0 := by
    intro h0
    apply hI
    rw [← Ideal.absNorm_eq_zero_iff, absNorm_toO, h0]
    rfl
  have hprod := gold_mul_gold' ν
  have hN' : (normN ν : ℝ) ≠ 0 := by exact_mod_cast hN
  have ha : gold ν ≠ 0 := fun h => hN' (by rw [← hprod, h, zero_mul])
  have hb : gold' ν ≠ 0 := fun h => hN' (by rw [← hprod, h, mul_zero])
  have hφ := Real.goldenRatio_pos
  have hψ := Real.goldenConj_neg
  have gm1 : gold (-1, 0) = -1 := by simp [gold]
  have gm1' : gold' (-1, 0) = -1 := by simp [gold']
  have g01 : gold (0, 1) = Real.goldenRatio := by simp [gold]
  have g01' : gold' (0, 1) = Real.goldenConj := by simp [gold']
  have g0m : gold (0, -1) = -Real.goldenRatio := by simp [gold]
  have g0m' : gold' (0, -1) = -Real.goldenConj := by simp [gold']
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · refine ⟨cm (-1, 0) ν, ?_, ?_, span_unit_mul (v := (-1, 0)) (by simp [cm]) ν⟩
    · rw [gold_cm, gm1]; linarith
    · rw [RH.GoldenLadder.gold'_cm, gm1']; linarith
  · refine ⟨cm (0, -1) ν, ?_, ?_, span_unit_mul (v := (1, -1)) (by simp [cm]) ν⟩
    · rw [gold_cm, g0m]; nlinarith
    · rw [RH.GoldenLadder.gold'_cm, g0m']; nlinarith
  · refine ⟨cm (0, 1) ν, ?_, ?_, span_unit_mul (v := (-1, 1)) (by simp [cm]) ν⟩
    · rw [gold_cm, g01]; nlinarith
    · rw [RH.GoldenLadder.gold'_cm, g01']; nlinarith
  · exact ⟨ν, ha, hb, rfl⟩

/-- A totally positive generator of each nonzero ideal. -/
def gen (I : Ideal (𝓞 Kg)) : Z2 := if h : I = ⊥ then (0, 0) else (exists_tp_gen I h).choose

/-- **`#T(ν_I) = 120 σ(I)`** at every nonzero ideal `I`, for its totally positive generator `ν_I`. -/
theorem count_gen (I : Ideal (𝓞 Kg)) (hI : I ≠ ⊥) : (Tn (gen I)).card = 120 * sigD I := by
  have hs := (exists_tp_gen I hI).choose_spec
  rw [gen, dif_neg hI, count_tp_ideal _ hs.1 hs.2.1, hs.2.2]

/-- **The icosians over all ideals of the golden field**: `Σ_𝔫 #T(ν_𝔫) N𝔫^{−s} = 120 ζ_K(s) ζ_K(s − 1)` for `Re s > 2`. -/
theorem lseries_icosian_ideals (s : ℂ) (hs : 2 < s.re) :
    LSeries (fun m => ((∑ I ∈ (RH.GoldenResidue.S_finite m).toFinset, (Tn (gen I)).card : ℕ) : ℂ)) s =
      120 * (dedekindZeta Kg s * dedekindZeta Kg (s - 1)) := by
  have e : LSeries (fun m => ((∑ I ∈ (RH.GoldenResidue.S_finite m).toFinset, (Tn (gen I)).card : ℕ) : ℂ)) s =
      LSeries ((120 : ℂ) • fun m => (zcoef m : ℂ)) s := by
    apply LSeries_congr
    intro n hn
    rw [Finset.sum_congr rfl (fun I hI => count_gen I (ne_bot_of_mem hn hI)), ← Finset.mul_sum]
    simp [zcoef]
  rw [e, LSeries_smul, lseries_zcoef s hs]

end RH.GoldenLadder

end
