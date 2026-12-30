import Vendor.Whole.Dec30.GoldenLadder.UnitarySquares

/-!
# The icosians of every totally positive norm, and the shells of `E₈` as golden divisor sums

**What the tree had**, used here by name: the golden ring of integers and its ideals (`RH.GoldenResidue.eZ`, `coe_ι`, `norm_eq`,
`maximal_inert`, `absNorm_span_nat`, `no_root_two`, `Vendor/Whole/Nov08/GoldenResidue.lean`); the Hecke recursion and the data at every
prime (`hecke`, `PData`, `pd_split`, `pd_inert'`, `pd_two`, `pd_ram`, `zdiv5`, `P5`, `exists_gprime`, `zdiv`, `normN_mod`); the units
(`tot_pos_unit`, `uscl`, `nrdZ`, `card_Tn_one`); the lattice coordinates (`vecOf`, `icoE`, `qi_vecOf`); and `E₈`'s shells,
`#{v : vᵀ E₈ v = 2n} = 240 σ₃(n)` (`RH.DLadder.rE8_eq_vendored`).

* `toO : ℤ[φ] → 𝓞 K`, multiplicative, bijective, with `N(span (toO z)) = |N z|`; `σ_K(ν) = ∏_{𝔭^e ∥ (ν)} (1 + N𝔭 + ⋯ + N𝔭^e)`, the sum
  of the norms of the ideal divisors of `(ν)` in Euler-product form (`sigK`, `sigmaK`), with `sigK_mul_pow`, the same local factor
  as `hecke` on the ideal side.
* `GPr π q`: a prime element of `ℤ[φ]`, with both sides' data; `gpr_split`, `gpr_ram`, `gpr_inert`, `gpr_two`; `exists_prime_dvd`:
  every totally positive `ν` of norm `> 1` has one of them as a factor.
* **`count_tp`**: `#T(ν) = 120 σ_K(ν)` for **every totally positive `ν ∈ ℤ[φ]`**.
* **`e8_shell_split`**: `240 σ₃(n) = Σ_b #T(n + bφ)`: `E₈`'s shell `n` split by the reduced norm. **`e8_shell_golden`**:
  `2 σ₃(n) = Σ_{b : n + bφ ≫ 0} σ_K(n + bφ)`: every shell of `E₈` is a sum of golden divisor sums.

**What it teaches.** `E₈`'s theta series `E₄` restricted from the golden field: the icosians of reduced norm `ν` number `120 σ_K(ν)`
at every `ν`, the theta series of the icosian ring over `ℚ(√5)` is the Hilbert Eisenstein series of parallel weight 2 coefficient by
coefficient, and summing it over the slice of first coordinate `n` gives back `240 σ₃(n)`: the diagonal restriction of the golden
Eisenstein series is `E₄`. So `2 σ₃(n)` is a sum of golden divisor sums `σ_K(n + bφ)` over the totally positive `n + bφ`; at `n = 2`
the terms are `1, 5, 6, 5, 1`, the tree's `second_shell`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical

namespace RH.GoldenLadder

open NumberField GoldenIcosian RH.Connect.H4Fold RH.SeedShell

local notation "Kg" => RH.GoldenResidue.K

/-! ### `ℤ[φ]` inside the golden ring of integers -/

/-- `a + bφ` in `𝓞 K`. -/
def toO (z : Z2) : 𝓞 Kg := RH.GoldenResidue.eZ ⟨z.1, z.2⟩

theorem toO_cm (x y : Z2) : toO (cm x y) = toO x * toO y := by
  unfold toO
  rw [← map_mul]
  congr 1
  ext <;> simp [cm] <;> ring

theorem toO_one : toO (1, 0) = 1 := by
  unfold toO
  rw [← map_one RH.GoldenResidue.eZ]
  congr 1

theorem toO_injective : Function.Injective toO := by
  intro x y h
  have := RH.GoldenResidue.eZ.injective h
  have h1 := congrArg QuadraticAlgebra.re this
  have h2 := congrArg QuadraticAlgebra.im this
  exact Prod.ext h1 h2

theorem toO_surjective : Function.Surjective toO := by
  intro t
  obtain ⟨w, hw⟩ := RH.GoldenResidue.eZ.surjective t
  exact ⟨(w.re, w.im), by rw [← hw]; rfl⟩

theorem coe_toO (z : Z2) : ((toO z : 𝓞 Kg) : Kg) = ⟨(z.1 : ℚ), (z.2 : ℚ)⟩ := by
  unfold toO
  rw [RH.GoldenResidue.eZ_apply, RH.GoldenResidue.coe_ι]

theorem norm_toO (z : Z2) : Algebra.norm ℤ (toO z) = normN z := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, coe_toO, RH.GoldenResidue.norm_eq]
  simp [normN]; ring

theorem absNorm_toO (z : Z2) : Ideal.absNorm (Ideal.span {toO z}) = (normN z).natAbs := by
  rw [Ideal.absNorm_span_singleton, norm_toO]

theorem span_dvd_iff (a b : Z2) : Ideal.span {toO a} ∣ Ideal.span {toO b} ↔ DvdZ a b := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨w, rfl⟩ := toO_surjective t
    exact ⟨w, toO_injective (by rw [toO_cm, ht])⟩
  · rintro ⟨w, rfl⟩
    exact ⟨toO w, toO_cm a w⟩

theorem span_cm (a b : Z2) : Ideal.span {toO (cm a b)} = Ideal.span {toO a} * Ideal.span {toO b} := by
  rw [toO_cm, Ideal.span_singleton_mul_span_singleton]

theorem span_zp (π : Z2) : ∀ k, Ideal.span {toO (zp π k)} = Ideal.span {toO π} ^ k
  | 0 => by simp [zp, toO_one]
  | k + 1 => by simp only [zp]; rw [span_cm, span_zp π k, pow_succ']

/-! ### The golden divisor sum -/

/-- `∏_{𝔭^e ∥ I} (1 + N𝔭 + ⋯ + N𝔭^e)`: the sum of the norms of the ideal divisors of `I`, in Euler-product form. -/
def sigK (I : Ideal (𝓞 Kg)) : ℕ :=
  ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
    sigq (Ideal.absNorm P) ((UniqueFactorizationMonoid.normalizedFactors I).count P)

/-- **The golden divisor sum** `σ_K(ν)` of `ν ∈ ℤ[φ]`. -/
def sigmaK (ν : Z2) : ℕ := sigK (Ideal.span {toO ν})

theorem sigK_top : sigK ⊤ = 1 := by
  simp [sigK, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]

/-- **The local factor on the ideal side**: `σ_K(𝔭^k M) = (1 + N𝔭 + ⋯ + N𝔭^k) σ_K(M)` for `𝔭 ∤ M`. -/
theorem sigK_mul_pow {P M : Ideal (𝓞 Kg)} (hP : Prime P) (hM : M ≠ ⊥) (hPM : ¬ P ∣ M) (k : ℕ) :
    sigK (P ^ k * M) = sigq (Ideal.absNorm P) k * sigK M := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hM0 : M ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sigq]
  have hnf : UniqueFactorizationMonoid.normalizedFactors (P ^ k * M) =
      k • ({P} : Multiset (Ideal (𝓞 Kg))) + UniqueFactorizationMonoid.normalizedFactors M := by
    rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero k hP0) hM0,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible, normalize_eq]
  set F := UniqueFactorizationMonoid.normalizedFactors M with hF
  have hPF : P ∉ F := fun h => hPM (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h)
  unfold sigK
  rw [hnf, ← hF, Multiset.toFinset_add, Multiset.toFinset_nsmul _ _ hk.ne', Multiset.toFinset_singleton,
    ← Finset.insert_eq, Finset.prod_insert (by simpa using hPF)]
  congr 1
  · rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self, Multiset.count_eq_zero.2 hPF]
    simp
  · apply Finset.prod_congr rfl
    intro Q hQ
    have hQP : Q ≠ P := by rintro rfl; exact hPF (Multiset.mem_toFinset.1 hQ)
    rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, if_neg hQP]
    simp

/-! ### The prime elements of `ℤ[φ]` -/

/-- **A prime element** `π` of `ℤ[φ]` of norm `q`, totally positive, with the data of both sides. -/
structure GPr (π : Z2) (q : ℕ) : Prop where
  pd : PData π q
  pos' : 0 < gold' π
  prime : Prime (Ideal.span {toO π})
  normq : Ideal.absNorm (Ideal.span {toO π}) = q

theorem prime_of_absNorm_prime {I : Ideal (𝓞 Kg)} {p : ℕ} (hp : p.Prime) (h : Ideal.absNorm I = p) : Prime I := by
  have hI : I ≠ ⊥ := by
    intro h0; rw [h0, Ideal.absNorm_bot] at h; exact hp.ne_zero h.symm
  exact Ideal.prime_of_isPrime hI (Ideal.isPrime_of_irreducible_absNorm (by rw [h]; exact Nat.prime_iff.1 hp |>.irreducible))

theorem gpr_split {p : ℕ} [Fact p.Prime] (P : GPrime p) (hp2 : p ≠ 2) (hp5 : p ≠ 5) : GPr P.q p where
  pd := pd_split P hp2 hp5
  pos' := P.hpos'
  prime := prime_of_absNorm_prime (p := p) (Fact.out) (by simp [norm_toO, P.hq])
  normq := by simp [norm_toO, P.hq]

theorem gpr_ram : GPr (2, 1) 5 where
  pd := pd_ram
  pos' := P5.hpos'
  prime := prime_of_absNorm_prime (p := 5) (by norm_num) (by rw [absNorm_toO]; norm_num [normN])
  normq := by rw [absNorm_toO]; norm_num [normN]

theorem toO_nat (l : ℕ) : toO ((l : ℤ), 0) = (l : 𝓞 Kg) := by
  unfold toO
  rw [← map_natCast RH.GoldenResidue.eZ l]
  congr 1

theorem prime_inert (l : ℕ) [Fact l.Prime] (hno : ∀ r : ZMod l, r * r ≠ (1 : ℤ) • 1 + (1 : ℤ) • r) :
    Prime (Ideal.span {toO ((l : ℤ), 0)}) := by
  rw [toO_nat]
  have hne : Ideal.span {(l : 𝓞 Kg)} ≠ ⊤ := by
    intro h
    have := RH.GoldenResidue.absNorm_span_nat l
    rw [h, Ideal.absNorm_top] at this
    have h1 := (Fact.out : l.Prime).one_lt
    nlinarith
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hlM : (l : 𝓞 Kg) ∈ M := hle (Ideal.subset_span rfl)
  have heq := RH.GoldenResidue.maximal_inert l hno M hlM
  have hbot : Ideal.span {(l : 𝓞 Kg)} ≠ ⊥ := by
    intro h0
    have := RH.GoldenResidue.absNorm_span_nat l
    rw [h0, Ideal.absNorm_bot] at this
    have h1 := (Fact.out : l.Prime).pos
    have : 0 < l ^ 2 := by positivity
    omega
  exact Ideal.prime_of_isPrime hbot (heq ▸ hM.isPrime)

theorem gpr_inert (l : ℕ) [Fact l.Prime] (h2 : l ≠ 2) (h5 : l % 5 = 2 ∨ l % 5 = 3) : GPr ((l : ℤ), 0) (l ^ 2) where
  pd := pd_inert' l h2 h5
  pos' := by simp [gold']; exact_mod_cast (Fact.out : l.Prime).pos
  prime := by
    apply prime_inert l
    intro r hr
    apply RH.IcosianPrimes.no_root_mod l h2 h5 r
    rw [one_smul, one_smul] at hr
    rw [sq, hr, add_comm]
  normq := by rw [absNorm_toO]; simp [normN]

theorem gpr_two : GPr (2, 0) 4 where
  pd := pd_two
  pos' := by simp [gold']
  prime := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := prime_inert 2 RH.GoldenResidue.no_root_two
    simpa using this
  normq := by rw [absNorm_toO]; norm_num [normN]

theorem GPr.natAbs_norm {π : Z2} {q : ℕ} (h : GPr π q) : (normN π).natAbs = q := by
  rw [← absNorm_toO, h.normq]

theorem GPr.two_le {π : Z2} {q : ℕ} (h : GPr π q) : 2 ≤ q := by
  have h0 : q ≠ 0 := fun hq => h.prime.ne_zero (by
    rw [Ideal.zero_eq_bot, ← Ideal.absNorm_eq_zero_iff, h.normq, hq])
  have h1 : q ≠ 1 := fun hq => h.prime.not_isUnit (by
    rw [Ideal.isUnit_iff, ← Ideal.absNorm_eq_one_iff, h.normq, hq])
  omega

/-! ### Every totally positive element of norm `> 1` has a prime factor -/

theorem inert_dvd (p : ℕ) [Fact p.Prime] (hno : ∀ r : ZMod p, r * r ≠ (1 : ℤ) • 1 + (1 : ℤ) • r) (ν : Z2)
    (h : (p : ℤ) ∣ normN ν) : DvdZ ((p : ℤ), 0) ν := by
  have hz : ((normN ν : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
  simp only [normN] at hz
  push_cast at hz
  set a : ZMod p := (ν.1 : ZMod p)
  set b : ZMod p := (ν.2 : ZMod p)
  have hb : b = 0 := by
    by_contra hb
    apply hno (-(a / b))
    rw [one_smul, one_smul]
    field_simp
    linear_combination hz
  have ha : a = 0 := by
    rw [hb] at hz; simpa using hz
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ha
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hb
  exact ⟨(u, v), Prod.ext (by simp [cm, hu]) (by simp [cm, hv])⟩

theorem exists_prime_dvd (ν : Z2) (hν : 1 < normN ν) : ∃ π q, GPr π q ∧ DvdZ π ν := by
  obtain ⟨p, hp, hdvd⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ normN ν :=
    ⟨_, Nat.minFac_prime (by omega), Int.natCast_dvd.2 (Nat.minFac_dvd (normN ν).natAbs)⟩
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((normN ν : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
  by_cases h5 : p = 5
  · subst h5
    refine ⟨(2, 1), 5, gpr_ram, ?_⟩
    apply zdiv5
    have hmod := normN_mod (r := P5.r) P5.hr ν
    rw [show (1 - P5.r : ZMod 5) = P5.r from rfl, hzero] at hmod
    exact mul_self_eq_zero.1 hmod.symm
  by_cases hs : p % 5 = 1 ∨ p % 5 = 4
  · have hp2 : p ≠ 2 := by rintro rfl; omega
    obtain ⟨P⟩ := exists_gprime p hs
    have hmod := normN_mod P.hr ν
    rw [hzero] at hmod
    rcases mul_eq_zero.1 hmod.symm with h | h
    · exact ⟨P.q, p, gpr_split P hp2 h5, zdiv p h5 P.hr P.hq P.hq0 h⟩
    · refine ⟨P.bar.q, p, gpr_split P.bar hp2 h5, zdiv p h5 P.bar.hr P.bar.hq P.bar.hq0 ?_⟩
      exact h
  · have hno : ∀ r : ZMod p, r * r ≠ (1 : ℤ) • 1 + (1 : ℤ) • r := by
      by_cases h2 : p = 2
      · subst h2; exact RH.GoldenResidue.no_root_two
      · have h5' : p % 5 = 2 ∨ p % 5 = 3 := by
          have hne : p % 5 ≠ 0 := by
            intro h0
            exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
          omega
        intro r hr
        apply RH.IcosianPrimes.no_root_mod p h2 h5' r
        rw [one_smul, one_smul] at hr
        rw [sq, hr, add_comm]
    have hd := inert_dvd p hno ν hdvd
    by_cases h2 : p = 2
    · subst h2
      exact ⟨(2, 0), 4, gpr_two, by simpa using hd⟩
    · have h5' : p % 5 = 2 ∨ p % 5 = 3 := by
        have hne : p % 5 ≠ 0 := by
          intro h0
          exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      exact ⟨((p : ℤ), 0), p ^ 2, gpr_inert p h2 h5', hd⟩

/-! ### The units -/

theorem nrdZ_uscl (k : ℤ) : gold (nrdZ (uscl k)) = (Real.goldenRatio ^ 2) ^ k := by
  rw [gold_nrdZ, coe_uscl, Quaternion.normSq_coe, sq_zpow_phi]

theorem card_mul_unit (k : ℤ) (z : Z2) : (Tn (cm (nrdZ (uscl k)) z)).card = (Tn z).card := by
  have hinv : uscl k * uscl (-k) = 1 := uscl_mul_neg k
  have hinv' : uscl (-k) * uscl k = 1 := by have := uscl_mul_neg (-k); rwa [neg_neg] at this
  have e : Tn (cm (nrdZ (uscl k)) z) = (Tn z).image (fun x => uscl k * x) := by
    ext y
    simp only [Finset.mem_image, mem_Tn]
    constructor
    · intro hy
      refine ⟨uscl (-k) * y, ?_, by rw [← mul_assoc, hinv, one_mul]⟩
      rw [nrdZ_mul, hy, ← cm_assoc, ← nrdZ_mul, hinv']
      have : nrdZ (1 : IR) = (1, 0) := by
        apply gold_injective; rw [gold_nrdZ]; simp [gold]
      rw [this, cm_one_left]
    · rintro ⟨x, hx, rfl⟩
      rw [nrdZ_mul, hx]
  rw [e, Finset.card_image_of_injective _ (fun a b h => by
    have := congrArg (fun t => uscl (-k) * t) h
    simp only [← mul_assoc, hinv', one_mul] at this
    exact this)]

theorem count_unit {ν : Z2} (h1 : normN ν = 1) (hpos : 0 < gold ν) : (Tn ν).card = 120 := by
  obtain ⟨k, hk⟩ := tot_pos_unit h1 hpos
  have e : ν = cm (nrdZ (uscl k)) (1, 0) := by
    rw [cm_one_right]; apply gold_injective; rw [nrdZ_uscl, hk]
  rw [e, card_mul_unit, card_Tn_one]

theorem sigmaK_unit {ν : Z2} (h1 : normN ν = 1) : sigmaK ν = 1 := by
  have : Ideal.span {toO ν} = ⊤ := by
    rw [← Ideal.absNorm_eq_one_iff, absNorm_toO, h1]; rfl
  rw [sigmaK, this, sigK_top]

/-! ### The count at every totally positive element -/

theorem normN_zp (π : Z2) : ∀ k, normN (zp π k) = normN π ^ k
  | 0 => by simp [zp, normN]
  | k + 1 => by simp only [zp]; rw [normN_cm, normN_zp π k, pow_succ']

theorem gold_zp (π : Z2) : ∀ k, gold (zp π k) = gold π ^ k
  | 0 => by simp [zp, gold]
  | k + 1 => by simp only [zp]; rw [gold_cm, gold_zp π k, pow_succ']

theorem gold'_zp (π : Z2) : ∀ k, gold' (zp π k) = gold' π ^ k
  | 0 => by simp [zp, gold']
  | k + 1 => by simp only [zp]; rw [RH.GoldenLadder.gold'_cm, gold'_zp π k, pow_succ']

theorem normN_pos_of_tp {ν : Z2} (h1 : 0 < gold ν) (h2 : 0 < gold' ν) : 0 < normN ν := by
  have := gold_mul_gold' ν
  have h : (0 : ℝ) < normN ν := by rw [← this]; positivity
  exact_mod_cast h

theorem pow_le_norm {π ν : Z2} {q : ℕ} (hG : GPr π q) (hν : 0 < normN ν) {m : ℕ} (h : DvdZ (zp π m) ν) :
    q ^ m ≤ (normN ν).natAbs := by
  obtain ⟨w, hw⟩ := h
  have hn : normN ν = normN π ^ m * normN w := by rw [hw, normN_cm, normN_zp]
  have hw0 : normN w ≠ 0 := by intro h0; rw [h0, mul_zero] at hn; omega
  have : (normN ν).natAbs = q ^ m * (normN w).natAbs := by
    rw [hn, Int.natAbs_mul, Int.natAbs_pow, hG.natAbs_norm]
  rw [this]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hw0)

/-- **`#T(ν) = 120 σ_K(ν)` for every totally positive `ν ∈ ℤ[φ]`.** -/
theorem count_tp : ∀ (ν : Z2), 0 < gold ν → 0 < gold' ν → (Tn ν).card = 120 * sigmaK ν := by
  intro ν
  induction h : (normN ν).natAbs using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    intro h1 h2
    have hN := normN_pos_of_tp h1 h2
    by_cases hN1 : normN ν = 1
    · rw [count_unit hN1 h1, sigmaK_unit hN1]
    obtain ⟨π, q, hG, hdvd⟩ := exists_prime_dvd ν (by omega)
    have hq2 := hG.two_le
    have hP1 : DvdZ (zp π 1) ν := by simpa [zp, cm_one_right] using hdvd
    have hB1 : 1 ≤ (normN ν).natAbs := by omega
    set k := Nat.findGreatest (fun k => DvdZ (zp π k) ν) (normN ν).natAbs with hk
    have hkspec : DvdZ (zp π k) ν := Nat.findGreatest_spec (P := fun k => DvdZ (zp π k) ν) hB1 hP1
    have hk1 : 1 ≤ k := Nat.le_findGreatest (P := fun k => DvdZ (zp π k) ν) hB1 hP1
    have hnext : ¬ DvdZ (zp π (k + 1)) ν := by
      intro hc
      by_cases hle : k + 1 ≤ (normN ν).natAbs
      · exact Nat.findGreatest_is_greatest (P := fun k => DvdZ (zp π k) ν) (Nat.lt_succ_self k) hle hc
      · have := pow_le_norm hG hN hc
        have h2k : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
        have : 2 ^ (k + 1) ≤ q ^ (k + 1) := Nat.pow_le_pow_left hq2 _
        omega
    obtain ⟨μ, hμ⟩ := hkspec
    have hπμ : ¬ DvdZ π μ := by
      rintro ⟨w, rfl⟩
      exact hnext ⟨w, by rw [hμ]; simp only [zp]; rw [← cm_assoc, cm_comm (zp π k) π]⟩
    have hgπ : 0 < gold π := hG.pd.hpos
    have hμ1 : 0 < gold μ := by
      have := gold_cm (zp π k) μ
      rw [← hμ, gold_zp] at this
      have hp : 0 < gold π ^ k := pow_pos hgπ k
      nlinarith
    have hμ2 : 0 < gold' μ := by
      have := RH.GoldenLadder.gold'_cm (zp π k) μ
      rw [← hμ, gold'_zp] at this
      have hp : 0 < gold' π ^ k := pow_pos hG.pos' k
      nlinarith
    have hμN : (normN μ).natAbs < N := by
      have hn : normN ν = normN π ^ k * normN μ := by rw [hμ, normN_cm, normN_zp]
      have hμN0 := normN_pos_of_tp hμ1 hμ2
      have e : N = q ^ k * (normN μ).natAbs := by
        rw [← h, hn, Int.natAbs_mul, Int.natAbs_pow, hG.natAbs_norm]
      rw [e]
      have : 1 < q ^ k := Nat.one_lt_pow (by omega) (by omega)
      have : 0 < (normN μ).natAbs := Int.natAbs_pos.2 hμN0.ne'
      nlinarith
    have ihμ := ih _ hμN μ rfl hμ1 hμ2
    have hμ0 : Ideal.span {toO μ} ≠ ⊥ := by
      intro h0
      have := absNorm_toO μ
      rw [h0, Ideal.absNorm_bot] at this
      have := normN_pos_of_tp hμ1 hμ2
      omega
    have hPM : ¬ Ideal.span {toO π} ∣ Ideal.span {toO μ} := by rw [span_dvd_iff]; exact hπμ
    rw [hμ, hecke hG.pd μ hπμ k, ihμ]
    unfold sigmaK
    rw [span_cm, span_zp, sigK_mul_pow hG.prime hμ0 hPM, hG.normq]
    ring

/-! ### The shells of `E₈` -/

theorem nrdZ_zero : nrdZ (0 : IR) = (0, 0) := by
  apply gold_injective; rw [gold_nrdZ]; simp [gold]

/-- `ν` is totally positive, in integers: `N ν > 0` and `Tr ν > 0`. -/
def tpZ (ν : Z2) : Prop := 0 < normN ν ∧ 0 < 2 * ν.1 + ν.2

theorem tpZ_iff (ν : Z2) : tpZ ν ↔ 0 < gold ν ∧ 0 < gold' ν := by
  have hprod := gold_mul_gold' ν
  have hsum : gold ν + gold' ν = 2 * ν.1 + ν.2 := by
    simp only [gold, gold']; push_cast; linear_combination (ν.2 : ℝ) * Real.goldenRatio_add_goldenConj
  constructor
  · rintro ⟨hN, hT⟩
    have hN' : (0 : ℝ) < normN ν := by exact_mod_cast hN
    have hT' : (0 : ℝ) < 2 * ν.1 + ν.2 := by exact_mod_cast hT
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor
    · exact normN_pos_of_tp h1 h2
    · have : (0 : ℝ) < 2 * ν.1 + ν.2 := by rw [← hsum]; linarith
      exact_mod_cast this

theorem nrdZ_tp {x : IR} (hx : x ≠ 0) : 0 < gold (nrdZ x) ∧ 0 < gold' (nrdZ x) := by
  constructor
  · rw [gold_nrdZ]; exact normSq_pos' (fun h => hx (Subtype.ext h))
  · rw [gold'_nrdZ]; exact normSq_pos' (fun h => sig_ne_zero hx h)

theorem phi_gt : (3 : ℝ) / 2 < Real.goldenRatio := by
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

theorem b_bound {n b : ℤ} (hn : 1 ≤ n) (h1 : 0 < gold (n, b)) (h2 : 0 < gold' (n, b)) : -(2 * n) ≤ b ∧ b ≤ 2 * n := by
  simp only [gold, gold'] at h1 h2
  have hφ := phi_gt
  have hψ : Real.goldenConj = 1 - Real.goldenRatio := by linarith [Real.goldenRatio_add_goldenConj]
  rw [hψ] at h2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hφ0 := Real.goldenRatio_pos
  constructor
  · by_contra hc
    push Not at hc
    have hb : (b : ℝ) ≤ -(2 * n) - 1 := by exact_mod_cast (by omega : b ≤ -(2 * n) - 1)
    have := mul_le_mul_of_nonneg_right hb hφ0.le
    nlinarith
  · by_contra hc
    push Not at hc
    have hb : (2 * n : ℝ) + 1 ≤ b := by exact_mod_cast (by omega : 2 * n + 1 ≤ b)
    have hneg : 1 - Real.goldenRatio ≤ 0 := by linarith
    have := mul_le_mul_of_nonpos_right hb hneg
    nlinarith

/-- The icosians whose reduced norm has first coordinate `n`, as a union over `b`. -/
def slice (n : ℕ) : Finset IR := (Finset.Icc (-(2 * (n : ℤ))) (2 * n)).biUnion (fun b => Tn ((n : ℤ), b))

/-- **`E₈`'s shell `n` split by the reduced norm**: `240 σ₃(n) = Σ_b #T(n + bφ)`. -/
theorem e8_shell_split (n : ℕ) (hn : 1 ≤ n) :
    240 * ArithmeticFunction.sigma 3 n = ∑ b ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * n), (Tn ((n : ℤ), b)).card := by
  rw [← RH.DLadder.rE8_eq_vendored n hn, RH.DLadder.rE8]
  have hdisj : Set.PairwiseDisjoint ((Finset.Icc (-(2 * (n : ℤ))) (2 * n)) : Set ℤ) (fun b => Tn ((n : ℤ), b)) := by
    intro b _ b' _ hbb'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [mem_Tn] at hx hx'
    exact hbb' (congrArg Prod.snd (hx.symm.trans hx'))
  rw [← Finset.card_biUnion hdisj]
  have e : Nat.card {v : Fin 8 → ℤ // RH.DLadder.Qi v = 2 * (n : ℤ)} = Nat.card {x : IR // x ∈ slice n} := by
    apply Nat.card_congr
    refine ⟨fun v => ⟨icoE v.1, ?_⟩, fun x => ⟨vecOf x.1, ?_⟩, fun v => ?_, fun x => ?_⟩
    · have hq := qi_vecOf (icoE v.1)
      rw [vecOf_icoE] at hq
      have hv := v.2
      have h1 : (nrdZ (icoE v.1)).1 = n := by
        have : RH.DLadder.Qi v.1 = 2 * (nrdZ (icoE v.1)).1 := hq
        omega
      have hx0 : icoE v.1 ≠ 0 := by
        intro h0
        rw [h0, nrdZ_zero] at h1
        simp at h1; omega
      obtain ⟨g1, g2⟩ := nrdZ_tp hx0
      have hp : nrdZ (icoE v.1) = ((n : ℤ), (nrdZ (icoE v.1)).2) := Prod.ext h1 rfl
      rw [hp] at g1 g2
      have hb := b_bound (n := (n : ℤ)) (b := (nrdZ (icoE v.1)).2) (by exact_mod_cast hn) g1 g2
      exact Finset.mem_biUnion.2 ⟨(nrdZ (icoE v.1)).2, Finset.mem_Icc.2 hb, mem_Tn.2 (Prod.ext h1 rfl)⟩
    · obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.1 x.2
      have h1 : (nrdZ x.1).1 = n := by rw [mem_Tn.1 hb]
      have := qi_vecOf x.1
      show RH.DLadder.Qi (vecOf x.1) = _
      rw [show RH.DLadder.Qi (vecOf x.1) = 2 * (nrdZ x.1).1 from this, h1]
    · exact Subtype.ext (vecOf_icoE v.1)
    · exact Subtype.ext (icoE_vecOf x.1)
  rw [e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- **Every shell of `E₈` is a sum of golden divisor sums**: `2 σ₃(n) = Σ_{b : n + bφ ≫ 0} σ_K(n + bφ)`. -/
theorem e8_shell_golden (n : ℕ) (hn : 1 ≤ n) :
    2 * ArithmeticFunction.sigma 3 n =
      ∑ b ∈ (Finset.Icc (-(2 * (n : ℤ))) (2 * n)).filter (fun b => tpZ ((n : ℤ), b)), sigmaK ((n : ℤ), b) := by
  have h := e8_shell_split n hn
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun b => tpZ ((n : ℤ), b))] at h
  have h0 : ∑ b ∈ (Finset.Icc (-(2 * (n : ℤ))) (2 * n)).filter (fun b => ¬ tpZ ((n : ℤ), b)), (Tn ((n : ℤ), b)).card = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    apply hb.2
    rw [mem_Tn] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [nrdZ_zero] at hx
      have := congrArg Prod.fst hx
      simp at this; omega
    rw [tpZ_iff, ← hx]
    exact nrdZ_tp hx0
  rw [h0, add_zero] at h
  have h1 : ∑ b ∈ (Finset.Icc (-(2 * (n : ℤ))) (2 * n)).filter (fun b => tpZ ((n : ℤ), b)), (Tn ((n : ℤ), b)).card =
      ∑ b ∈ (Finset.Icc (-(2 * (n : ℤ))) (2 * n)).filter (fun b => tpZ ((n : ℤ), b)), 120 * sigmaK ((n : ℤ), b) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_filter, tpZ_iff] at hb
    exact count_tp _ hb.2.1 hb.2.2
  rw [h1, ← Finset.mul_sum] at h
  omega

end RH.GoldenLadder

end
