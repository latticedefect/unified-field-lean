import Vendor.Whole.Dec25.NumberFieldAbc.TripleNF
import OAI.NumberTheory.ABC.Rational.ProbesGrouping
import OAI.NumberTheory.ABC.Rational.ProbesDivisor

/-!
# Factors of the triple: ideals, representatives, the scaling `λ`, and the divisor ideals

Step 2 of the number-field form of OpenAI's `build` (`NOTES.md`). For a triple `t : NFTriple x` over a field with one
infinite place and an exponent cutoff `E`:

* `exists_factors_ideal`: OpenAI's `group_powers` (`Rational/ProbesGrouping.lean`, any commutative monoid) on the
  prime factorization of a nonzero ideal: `𝔞 = ∏ₓ 𝔤ₓ^{x+1}` with `E ∑ log N 𝔤ₓ ≤ E ∑_{𝔭 ∣ 𝔞} log N 𝔭 + log N 𝔞`.
* `NFFactors t E`: the factors `𝔤 ℓ x` of `𝔞 ℓ`; Minkowski representatives `ρ ℓ x ∈ 𝔤 ℓ x` (`x ≠ 0`) with
  `N (ρ) ≤ √|D| N 𝔤`; the rational integer `λ = ∏_{ℓ, x ≠ 0} (N 𝔠 ℓ x)^{x+1}` (the cofactors `(ρ) = 𝔤 𝔠`); the
  exponent-one factor `ρ ℓ 0`, so that `∏ₓ (ρ ℓ x)^{x+1} = λ a ℓ`. This is the plan fix: the cofactor of
  `a ℓ / ∏_{x ≠ 0} (ρ ℓ x)^{x+1}` is not integral in general, but becomes integral after scaling the whole triple by
  `λ`, since `N 𝔠 ∈ 𝔠` (`Ideal.absNorm_mem`).
* `NFFactors.J`: the divisor ideals `𝔍 ℓ = ∏ₓ (𝔤 ℓ x)^{remain x}` (OpenAI's `remain`), pairwise coprime, with OpenAI's
  lower bound `T ((1/2 − 3ε) log N 𝔞 − (1/2) ∑ log N 𝔤) ≤ log N 𝔍` (`log_J_lb`, the ideal form of
  `Factors.log_divisor_lb`), and `span {∏ₓ (ρ ℓ x)^{remain x}} ≤ 𝔍 ℓ` (`span_prod_le_J`).
-/

set_option autoImplicit false

noncomputable section

open Real NumberField NumberField.InfinitePlace Module Ideal IsDedekindDomain
open OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open scoped nonZeroDivisors

namespace RH.NumberFieldAbc

variable {F : Type} [Field F] [NumberField F]

/-! ## Grouping the prime factorization of an ideal -/

theorem prod_primesOf_pow_count {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ 0) :
    ∏ v ∈ primesOf 𝔞, v.asIdeal ^ (Associates.mk v.asIdeal).count (Associates.mk 𝔞).factors = 𝔞 := by
  classical
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.maxPowDividing 𝔞) ⊆
      ↑(primesOf 𝔞) := by
    intro v hv
    rw [Finset.mem_coe, mem_primesOf h𝔞]
    by_contra h
    apply hv
    have : (Associates.mk v.asIdeal).count (Associates.mk 𝔞).factors = 0 := by
      by_contra h'
      exact h ((Associates.count_ne_zero_iff_dvd h𝔞 v.irreducible).mp h')
    change v.asIdeal ^ _ = 1
    rw [this, pow_zero]
  exact (finprod_eq_prod_of_mulSupport_subset _ hsub).symm.trans
    (Ideal.finprod_heightOneSpectrum_factorization h𝔞)

theorem absNorm_pos {I : Ideal (𝓞 F)} (hI : I ≠ 0) : 0 < absNorm I :=
  Nat.pos_of_ne_zero (by rwa [Ne, absNorm_eq_zero_iff])

theorem one_le_absNorm {I : Ideal (𝓞 F)} (hI : I ≠ 0) : (1 : ℝ) ≤ (absNorm I : ℝ) := by
  exact_mod_cast absNorm_pos hI

theorem log_absNorm_nonneg (I : Ideal (𝓞 F)) : 0 ≤ Real.log (absNorm I : ℝ) :=
  Real.log_natCast_nonneg _

theorem log_absNorm_prod_pow {ι : Type*} (s : Finset ι) (g : ι → Ideal (𝓞 F)) (e : ι → ℕ)
    (hg : ∀ i ∈ s, g i ≠ 0) :
    Real.log (absNorm (∏ i ∈ s, g i ^ e i) : ℝ) = ∑ i ∈ s, (e i : ℝ) * Real.log (absNorm (g i) : ℝ) := by
  rw [map_prod (Ideal.absNorm (S := 𝓞 F)), Nat.cast_prod, Real.log_prod (fun i hi => by
    rw [map_pow]; exact_mod_cast (pow_pos (absNorm_pos (hg i hi)) _).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, Nat.cast_pow, Real.log_pow]

/-- **Grouping by exponent** (OpenAI's `group_powers` on the factorization of an ideal). -/
theorem exists_factors_ideal {E : ℕ} (hE : 0 < E) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ 0) :
    ∃ g : Fin E → Ideal (𝓞 F), ∏ y, g y ^ powIdx y = 𝔞 ∧
      (E : ℝ) * ∑ y, Real.log (absNorm (g y) : ℝ) ≤
        E * ∑ v ∈ primesOf 𝔞, Real.log (absNorm v.asIdeal : ℝ) + Real.log (absNorm 𝔞 : ℝ) := by
  classical
  obtain ⟨g, hg, hd⟩ := group_powers hE (primesOf 𝔞) (fun v => v.asIdeal)
    (fun v => (Associates.mk v.asIdeal).count (Associates.mk 𝔞).factors)
  rw [prod_primesOf_pow_count h𝔞] at hg hd
  refine ⟨g, hg, ?_⟩
  have hg0 : ∀ y, g y ≠ 0 := by
    intro y h
    apply h𝔞
    rw [← hg]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by rw [h, zero_pow (powIdx_pos y).ne'])
  have hv0 : ∀ v ∈ primesOf 𝔞, (v.asIdeal : Ideal (𝓞 F)) ≠ 0 := fun v _ => v.ne_bot
  have hN := Nat.le_of_dvd (by
      rw [map_mul, map_pow]
      exact Nat.mul_pos (pow_pos (by
        rw [map_prod]; exact Finset.prod_pos fun v hv => absNorm_pos (hv0 v hv)) _)
        (absNorm_pos h𝔞))
    (map_dvd absNorm hd)
  have hNr : ((absNorm ((∏ y, g y) ^ E) : ℕ) : ℝ) ≤
      ((absNorm ((∏ v ∈ primesOf 𝔞, v.asIdeal) ^ E * 𝔞) : ℕ) : ℝ) := by exact_mod_cast hN
  have hp1 : (0 : ℝ) < ((absNorm ((∏ y, g y) ^ E) : ℕ) : ℝ) := by
    rw [map_pow, map_prod]
    exact_mod_cast pow_pos (Finset.prod_pos fun y _ => absNorm_pos (hg0 y)) _
  have hl := Real.log_le_log hp1 hNr
  rw [map_mul (Ideal.absNorm (S := 𝓞 F)), Nat.cast_mul,
    Real.log_mul (by rw [map_pow, map_prod]; exact_mod_cast (pow_pos (Finset.prod_pos fun v hv =>
      absNorm_pos (hv0 v hv)) _).ne') (by exact_mod_cast (absNorm_pos h𝔞).ne')] at hl
  have e1 : (∏ y, g y) ^ E = ∏ y, g y ^ (fun _ => E) y := by rw [Finset.prod_pow]
  have e2 : (∏ v ∈ primesOf 𝔞, v.asIdeal) ^ E = ∏ v ∈ primesOf 𝔞, v.asIdeal ^ (fun _ => E) v := by
    rw [Finset.prod_pow]
  rw [e1, e2, log_absNorm_prod_pow _ _ _ (fun y _ => hg0 y),
    log_absNorm_prod_pow _ _ _ hv0] at hl
  simp only [← Finset.mul_sum] at hl
  exact hl

/-! ## The factored, scaled triple -/

/-- The factors of the triple, their representatives, and the scaling `λ`. -/
structure NFFactors {x : F} (t : NFTriple x) (E : ℕ) where
  g : Fin 3 → Fin E → Ideal (𝓞 F)
  prod_g : ∀ ℓ, ∏ y, g ℓ y ^ powIdx y = t.𝔞 ℓ
  overhead : ∀ ℓ, (E : ℝ) * ∑ y, Real.log (absNorm (g ℓ y) : ℝ) ≤
    E * ∑ v ∈ primesOf (t.𝔞 ℓ), Real.log (absNorm v.asIdeal : ℝ) + Real.log (absNorm (t.𝔞 ℓ) : ℝ)
  lam : ℕ
  lam_pos : 0 < lam
  lam_le : (lam : ℝ) ≤ √|(discr F : ℝ)| ^ (3 * ∑ y : Fin E, powIdx y)
  ρ : Fin 3 → Fin E → 𝓞 F
  ρ_ne : ∀ ℓ y, ρ ℓ y ≠ 0
  ρ_mem : ∀ ℓ y, y.val ≠ 0 → ρ ℓ y ∈ g ℓ y
  ρ_norm : ∀ ℓ y, y.val ≠ 0 →
    (absNorm (span {ρ ℓ y} : Ideal (𝓞 F)) : ℝ) ≤ √|(discr F : ℝ)| * absNorm (g ℓ y)
  prod_ρ : ∀ ℓ, ∏ y, ρ ℓ y ^ powIdx y = (lam : 𝓞 F) * t.a ℓ

theorem one_le_sqrt_abs_discr : (1 : ℝ) ≤ √|(discr F : ℝ)| := by
  rw [Real.one_le_sqrt]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

/-- **The factored, scaled triple exists.** -/
theorem exists_factors (hF : Fintype.card (InfinitePlace F) = 1) {x : F} (t : NFTriple x) {E : ℕ}
    (hE : 0 < E) : Nonempty (NFFactors t E) := by
  classical
  have hg := fun ℓ => exists_factors_ideal (F := F) hE (t.𝔞_ne ℓ)
  choose g hgprod hgover using hg
  have hg0 : ∀ ℓ y, g ℓ y ≠ ⊥ := by
    intro ℓ y h
    apply t.𝔞_ne ℓ
    rw [← hgprod ℓ]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by rw [h, ← Ideal.zero_eq_bot,
      zero_pow (powIdx_pos y).ne'])
  have hrep := fun ℓ y => exists_mem_mul_absNorm_le hF (g ℓ y) (hg0 ℓ y)
  choose γ 𝔠 hγ0 hγ h𝔠 using hrep
  let y₀ : Fin E := ⟨0, hE⟩
  let S : Finset (Fin E) := Finset.univ.erase y₀
  have hy₀ : ∀ y : Fin E, y.val ≠ 0 ↔ y ∈ S := by
    intro y
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, y₀]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'; exact h (Fin.ext h')
  have h𝔠0 : ∀ ℓ y, 𝔠 ℓ y ≠ 0 := by
    intro ℓ y h
    have := hγ ℓ y
    rw [h, mul_zero, Ideal.zero_eq_bot, span_singleton_eq_bot] at this
    exact hγ0 ℓ y this
  let lam : ℕ := ∏ ℓ, ∏ y ∈ S, absNorm (𝔠 ℓ y) ^ powIdx y
  have hlam_pos : 0 < lam := Finset.prod_pos fun ℓ _ => Finset.prod_pos fun y _ =>
    pow_pos (absNorm_pos (h𝔠0 ℓ y)) _
  -- `λ ∈ ∏_{y ∈ S} 𝔠 ℓ y ^ (y+1)` for each `ℓ`
  have hlam_mem : ∀ ℓ, (lam : 𝓞 F) ∈ ∏ y ∈ S, 𝔠 ℓ y ^ powIdx y := by
    intro ℓ
    have e : (lam : 𝓞 F) = (∏ y ∈ S, ((absNorm (𝔠 ℓ y) : ℕ) : 𝓞 F) ^ powIdx y) *
        ∏ ℓ' ∈ Finset.univ.erase ℓ, ((∏ y ∈ S, absNorm (𝔠 ℓ' y) ^ powIdx y : ℕ) : 𝓞 F) := by
      simp only [lam]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
      push_cast
      rfl
    rw [e]
    refine Ideal.mul_mem_right _ _ (Ideal.prod_mem_prod fun y _ => Ideal.pow_mem_pow ?_ _)
    exact Ideal.absNorm_mem _
  -- the cofactor
  have hdvd : ∀ ℓ, (∏ y ∈ S, γ ℓ y ^ powIdx y) ∣ (lam : 𝓞 F) * t.a ℓ := by
    intro ℓ
    rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      t.span_eq ℓ, ← hgprod ℓ]
    have hL : span {∏ y ∈ S, γ ℓ y ^ powIdx y} =
        (∏ y ∈ S, 𝔠 ℓ y ^ powIdx y) * ∏ y ∈ S, g ℓ y ^ powIdx y := by
      rw [← Ideal.prod_span_singleton, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y _ => ?_
      rw [← Ideal.span_singleton_pow, hγ, mul_pow, mul_comm]
    rw [hL]
    refine Ideal.mul_mono ((span_singleton_le_iff_mem _).mpr (hlam_mem ℓ)) ?_
    calc t.𝔡 * ∏ y, g ℓ y ^ powIdx y ≤ ∏ y, g ℓ y ^ powIdx y := Ideal.mul_le_right
      _ = g ℓ y₀ ^ powIdx y₀ * ∏ y ∈ S, g ℓ y ^ powIdx y :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y₀)).symm
      _ ≤ ∏ y ∈ S, g ℓ y ^ powIdx y := Ideal.mul_le_right
  choose c hc using hdvd
  let ρ : Fin 3 → Fin E → 𝓞 F := fun ℓ y => if y = y₀ then c ℓ else γ ℓ y
  have hρ₀ : ∀ ℓ, ρ ℓ y₀ = c ℓ := fun ℓ => if_pos rfl
  have hρS : ∀ ℓ y, y ∈ S → ρ ℓ y = γ ℓ y := fun ℓ y hy => if_neg (Finset.ne_of_mem_erase hy)
  have hprod : ∀ ℓ, ∏ y, ρ ℓ y ^ powIdx y = (lam : 𝓞 F) * t.a ℓ := by
    intro ℓ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y₀), hρ₀,
      show powIdx y₀ = 1 from rfl, pow_one, hc ℓ, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun y hy => by rw [hρS ℓ y hy]
  have hρ_ne : ∀ ℓ y, ρ ℓ y ≠ 0 := by
    intro ℓ y
    by_cases hy : y = y₀
    · rw [hy, hρ₀]
      intro h0
      have : (lam : 𝓞 F) * t.a ℓ = 0 := by rw [hc ℓ, h0, mul_zero]
      rcases mul_eq_zero.mp this with h | h
      · exact hlam_pos.ne' (by exact_mod_cast h)
      · exact t.ne ℓ h
    · rw [hρS ℓ y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)]
      exact hγ0 ℓ y
  have hlam_le : (lam : ℝ) ≤ √|(discr F : ℝ)| ^ (3 * ∑ y : Fin E, powIdx y) := by
    have hs1 := one_le_sqrt_abs_discr (F := F)
    have h1 : (lam : ℝ) ≤ ∏ _ℓ : Fin 3, ∏ y ∈ S, √|(discr F : ℝ)| ^ powIdx y := by
      simp only [lam]
      push_cast
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun ℓ _ =>
        Finset.prod_le_prod (fun _ _ => by positivity) fun y _ => ?_
      exact pow_le_pow_left₀ (by positivity) (h𝔠 ℓ y) _
    refine h1.trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
      ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ hs1 (Nat.mul_le_mul_left _
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))
  refine ⟨⟨g, hgprod, hgover, lam, hlam_pos, hlam_le, ρ, hρ_ne, ?_, ?_, hprod⟩⟩
  · intro ℓ y hy
    rw [hρS ℓ y ((hy₀ y).mp hy)]
    have : span {γ ℓ y} ≤ g ℓ y := by rw [hγ]; exact Ideal.mul_le_left
    exact this (mem_span_singleton_self _)
  · intro ℓ y hy
    rw [hρS ℓ y ((hy₀ y).mp hy), hγ, map_mul, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h𝔠 ℓ y) (Nat.cast_nonneg _)

/-! ## The divisor ideals -/

namespace NFFactors

variable {x : F} {t : NFTriple x} {E : ℕ} (f : NFFactors t E)

theorem g_ne (ℓ : Fin 3) (y : Fin E) : f.g ℓ y ≠ 0 := by
  intro h
  apply t.𝔞_ne ℓ
  rw [← f.prod_g ℓ]
  exact Finset.prod_eq_zero (Finset.mem_univ y) (by rw [h, zero_pow (powIdx_pos y).ne'])

theorem g_dvd (ℓ : Fin 3) (y : Fin E) : f.g ℓ y ∣ t.𝔞 ℓ := by
  rw [← f.prod_g ℓ]
  exact (dvd_pow_self _ (powIdx_pos y).ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ y))

/-- The divisor ideal of block `ℓ`: `∏ₓ (𝔤 ℓ x)^{remain x}`. -/
def J (ε : ℝ) (T Jt : ℕ) (ℓ : Fin 3) : Ideal (𝓞 F) := ∏ y, f.g ℓ y ^ remain ε T Jt y

theorem J_ne (ε : ℝ) (T Jt : ℕ) (ℓ : Fin 3) : f.J ε T Jt ℓ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (f.g_ne ℓ y)

theorem J_coprime (ε : ℝ) (T Jt : ℕ) : Pairwise fun i j => IsCoprime (f.J ε T Jt i) (f.J ε T Jt j) := by
  intro i j hij
  have h := t.cop hij
  refine IsCoprime.prod_left fun y _ => IsCoprime.pow_left (IsCoprime.prod_right fun y' _ =>
    IsCoprime.pow_right ?_)
  exact (h.of_isCoprime_of_dvd_left (f.g_dvd i y)).of_isCoprime_of_dvd_right (f.g_dvd j y')

theorem remain_first {ε : ℝ} (hε : 0 ≤ ε) {T Jt : ℕ} (y : Fin E) (hy : y.val = 0) :
    remain ε T Jt y = 0 := by
  have hq : quota ε T y = 0 := by
    unfold quota
    apply Nat.floor_eq_zero.mpr
    have : (powIdx y : ℝ) = 1 := by simp [powIdx, hy]
    rw [this]
    have : (T : ℝ) * ((1 - 1) / 2 - 2 * ε * 1) ≤ 0 := by
      have : (0 : ℝ) ≤ T * (2 * ε) := by positivity
      nlinarith
    linarith
  unfold remain quota'
  rw [hq]
  simp

/-- The product of the representatives to the `remain` powers lies in the divisor ideal. -/
theorem span_prod_le_J {ε : ℝ} (hε : 0 ≤ ε) (T Jt : ℕ) (ℓ : Fin 3) :
    span {∏ y, f.ρ ℓ y ^ remain ε T Jt y} ≤ f.J ε T Jt ℓ := by
  rw [span_singleton_le_iff_mem]
  refine Ideal.prod_mem_prod fun y _ => ?_
  by_cases hy : y.val = 0
  · rw [remain_first hε y hy, pow_zero, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · exact Ideal.pow_mem_pow (f.ρ_mem ℓ y hy) _

/-- **Log size of the divisor ideal** (the ideal form of OpenAI's `Factors.log_divisor_lb`). -/
theorem log_J_lb {ε : ℝ} (hε : 0 ≤ ε) {T Jt : ℕ} (hJ : 3 * (Jt : ℝ) + 1 ≤ ε * T) (ℓ : Fin 3) :
    T * ((1 / 2 - 3 * ε) * Real.log (absNorm (t.𝔞 ℓ) : ℝ) -
        1 / 2 * ∑ y, Real.log (absNorm (f.g ℓ y) : ℝ)) ≤
      Real.log (absNorm (f.J ε T Jt ℓ) : ℝ) := by
  have hsum : Real.log (absNorm (t.𝔞 ℓ) : ℝ) = ∑ y, (powIdx y : ℝ) * Real.log (absNorm (f.g ℓ y)) := by
    rw [← f.prod_g ℓ, log_absNorm_prod_pow _ _ _ (fun y _ => f.g_ne ℓ y)]
  have hJl : Real.log (absNorm (f.J ε T Jt ℓ) : ℝ) =
      ∑ y, (remain ε T Jt y : ℝ) * Real.log (absNorm (f.g ℓ y)) := by
    unfold J
    rw [log_absNorm_prod_pow _ _ _ (fun y _ => f.g_ne ℓ y)]
  rw [hsum, hJl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := remain_lb (E := E) hε hJ y
  have hl := log_absNorm_nonneg (f.g ℓ y)
  nlinarith

/-- `log λ ≤ 3 (∑ₓ (x+1)) · log √|D|`. -/
theorem log_lam_le : Real.log (f.lam : ℝ) ≤
    (3 * ∑ y : Fin E, (powIdx y : ℝ)) * Real.log √|(discr F : ℝ)| := by
  have h := Real.log_le_log (by exact_mod_cast f.lam_pos) f.lam_le
  rw [Real.log_pow] at h
  push_cast at h
  exact h

end NFFactors

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.exists_factors
#print axioms RH.NumberFieldAbc.NFFactors.log_J_lb
#print axioms RH.NumberFieldAbc.NFFactors.J_coprime
