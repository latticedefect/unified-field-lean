import Vendor.Whole.Jan01.EichlerTrace.PartD3h

/-!
# Part D3u1: the ramified place in the existence statement

At the place `v` over `p`, for **any** `x_v ∈ B_v^×`: `x_v⁻¹ ω x_v` is integral and `ℤ_p[x_v⁻¹ ω x_v]` is optimal in
`Λ_v`, when `ω` is a root of `X² − t₀X + n`, `e = 4n − t₀²`, `p` odd, `p² ∤ e` and (`p ∤ e` ⟹ `−e` not a square mod `p`).
`Λ_v = {nrd integral}` (FLT's `IsMaximalOrder.mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit`),
normalised by `x_v` (`localBox_conj_of_ramified`, D2a), and `4 nrd(S + Tω) = (2S + t₀T)² + eT²` (`norm_le_one_of_sq_add`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3

/-! ## `p`-adic arithmetic -/

section Padic

variable {q : ℕ} [hq : Fact q.Prime]

theorem norm_le_inv_of_dvd (y : ℚ_[q]) (hy : ‖y‖ < 1) : ‖y‖ ≤ (q : ℝ)⁻¹ := by
  set y' : ℤ_[q] := ⟨y, hy.le⟩
  have hd : (q : ℤ_[q]) ∣ y' := (PadicInt.norm_lt_one_iff_dvd y').1 hy
  obtain ⟨d, hd⟩ := hd
  have : y = (q : ℚ_[q]) * d := by
    have := congrArg (fun z : ℤ_[q] => (z : ℚ_[q])) hd
    simpa [y'] using this
  rw [this, norm_mul, Padic.norm_p]
  calc (q : ℝ)⁻¹ * ‖(d : ℚ_[q])‖ ≤ (q : ℝ)⁻¹ * 1 := by
        gcongr
        exact d.norm_le_one
    _ = _ := mul_one _

/-- **`A² + eT²` integral forces `A, T` integral** when `p² ∤ e` and, for `p ∤ e`, `−e` is not a square mod `p`. -/
theorem norm_le_one_of_sq_add (e : ℕ) (hqe : ¬ q ^ 2 ∣ e)
    (hres : ¬ q ∣ e → ∀ x y : ZMod q, x ^ 2 + (e : ZMod q) * y ^ 2 = 0 → x = 0 ∧ y = 0)
    (A T : ℚ_[q]) (h : ‖A ^ 2 + (e : ℚ_[q]) * T ^ 2‖ ≤ 1) : ‖A‖ ≤ 1 ∧ ‖T‖ ≤ 1 := by
  by_contra hne
  have hx : ![A, T, 0, 0] ≠ 0 := by
    intro h0
    apply hne
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    simp at e0 e1
    simp [e0, e1]
  obtain ⟨c, hc0, hle, i₀, hi₀⟩ := RH.CdData.exists_scaled _ hx
  have hle0 : ‖c * A‖ ≤ 1 := by simpa using hle 0
  have hle1 : ‖c * T‖ ≤ 1 := by simpa using hle 1
  have hc1 : ‖c‖ < 1 := by
    rw [not_and_or, not_le, not_le] at hne
    by_contra hc
    push_neg at hc
    rcases hne with h1 | h1
    · rw [norm_mul] at hle0
      nlinarith [norm_nonneg A]
    · rw [norm_mul] at hle1
      nlinarith [norm_nonneg T]
  have hcq := norm_le_inv_of_dvd c hc1
  have hq1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.out.one_lt)
  have hq0 : (0 : ℝ) < (q : ℝ)⁻¹ := by
    have : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
    positivity
  set a' : ℤ_[q] := ⟨c * A, hle0⟩ with ha'
  set b' : ℤ_[q] := ⟨c * T, hle1⟩ with hb'
  have hYe : ((a' ^ 2 + (e : ℤ_[q]) * b' ^ 2 : ℤ_[q]) : ℚ_[q]) = c ^ 2 * (A ^ 2 + (e : ℚ_[q]) * T ^ 2) := by
    rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow, PadicInt.coe_natCast]
    show (c * A) ^ 2 + (e : ℚ_[q]) * (c * T) ^ 2 = _
    ring
  have hY : ‖((a' ^ 2 + (e : ℤ_[q]) * b' ^ 2 : ℤ_[q]) : ℚ_[q])‖ ≤ (q : ℝ)⁻¹ ^ 2 := by
    rw [hYe, norm_mul, norm_pow]
    calc ‖c‖ ^ 2 * ‖A ^ 2 + (e : ℚ_[q]) * T ^ 2‖ ≤ ((q : ℝ)⁻¹) ^ 2 * 1 := by
          gcongr
      _ = _ := mul_one _
  have hY1 : PadicInt.toZMod (a' ^ 2 + (e : ℤ_[q]) * b' ^ 2) = 0 := by
    rw [RH.CdData.toZMod_eq_zero_iff, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def]
    calc _ ≤ _ := hY
      _ < 1 := by nlinarith
  simp only [map_add, map_mul, map_pow, map_natCast] at hY1
  have hz : ∀ y : ℤ_[q], PadicInt.toZMod y = 0 → ‖(y : ℚ_[q])‖ < 1 := fun y hy => by
    rw [← PadicInt.norm_def]
    exact (PadicInt.norm_lt_one_iff_dvd y).2 ((RH.CdData.toZMod_eq_zero_iff y).1 hy)
  have hab : ‖c * A‖ < 1 ∧ ‖c * T‖ < 1 := by
    by_cases hqe' : q ∣ e
    · have he0 : (e : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff e q).2 hqe'
      rw [he0, zero_mul, add_zero, pow_eq_zero_iff two_ne_zero] at hY1
      have ha : ‖c * A‖ < 1 := hz a' hY1
      refine ⟨ha, ?_⟩
      have ha2 := norm_le_inv_of_dvd _ ha
      obtain ⟨k, hk⟩ := hqe'
      have hkq : ¬ q ∣ k := fun hd => hqe (by rw [hk, pow_two]; exact mul_dvd_mul_left q hd)
      have hkn : ‖(k : ℚ_[q])‖ = 1 :=
        (Padic.norm_natCast_eq_one_iff (p := q) (n := k)).2 ((Nat.Prime.coprime_iff_not_dvd hq.out).2 hkq)
      have hen : ‖(e : ℚ_[q])‖ = (q : ℝ)⁻¹ := by
        rw [hk]; push_cast; rw [norm_mul, Padic.norm_p, hkn, mul_one]
      have hsub : (e : ℚ_[q]) * (c * T) ^ 2 =
          ((a' ^ 2 + (e : ℤ_[q]) * b' ^ 2 : ℤ_[q]) : ℚ_[q]) + (-((c * A) ^ 2)) := by
        rw [hYe]; ring
      have hbd : ‖(e : ℚ_[q]) * (c * T) ^ 2‖ ≤ (q : ℝ)⁻¹ ^ 2 := by
        rw [hsub]
        refine le_trans (Padic.nonarchimedean _ _) (max_le hY ?_)
        rw [norm_neg, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ha2 2
      rw [norm_mul, hen, norm_pow] at hbd
      have h3 : ‖c * T‖ ^ 2 ≤ (q : ℝ)⁻¹ :=
        le_of_mul_le_mul_left (by rwa [pow_two ((q : ℝ)⁻¹)] at hbd) hq0
      nlinarith [norm_nonneg (c * T)]
    · obtain ⟨h1, h2⟩ := hres hqe' _ _ hY1
      exact ⟨hz a' h1, hz b' h2⟩
  fin_cases i₀
  · simp at hi₀
    rw [hi₀, norm_one] at hab
    exact lt_irrefl _ hab.1
  · simp at hi₀
    rw [hi₀, norm_one] at hab
    exact lt_irrefl _ hab.2
  · simp at hi₀
  · simp at hi₀

/-- **`nrd(S + Tω)` integral forces `S, T` integral**, `ω² = t₀ω − n`, `e = 4n − t₀²`. -/
theorem norm_le_one_of_nrd (hq2 : q ≠ 2) (e : ℕ) (hqe : ¬ q ^ 2 ∣ e)
    (hres : ¬ q ∣ e → ∀ x y : ZMod q, x ^ 2 + (e : ZMod q) * y ^ 2 = 0 → x = 0 ∧ y = 0)
    (t₀ n : ℤ) (he : 4 * n - t₀ ^ 2 = e) (s t : ℚ_[q])
    (h : ‖s ^ 2 + s * t * (t₀ : ℚ_[q]) + t ^ 2 * (n : ℚ_[q])‖ ≤ 1) : ‖s‖ ≤ 1 ∧ ‖t‖ ≤ 1 := by
  have heq : (e : ℚ_[q]) = 4 * (n : ℚ_[q]) - (t₀ : ℚ_[q]) ^ 2 := by
    have : ((e : ℤ) : ℚ_[q]) = ((4 * n - t₀ ^ 2 : ℤ) : ℚ_[q]) := by rw [he]
    push_cast at this
    exact this
  have key : (2 * s + t * (t₀ : ℚ_[q])) ^ 2 + (e : ℚ_[q]) * t ^ 2 =
      4 * (s ^ 2 + s * t * (t₀ : ℚ_[q]) + t ^ 2 * (n : ℚ_[q])) := by
    rw [heq]; ring
  have h4 : ‖(4 : ℚ_[q])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := q) 4
  obtain ⟨hA, hT⟩ := norm_le_one_of_sq_add e hqe hres (2 * s + t * (t₀ : ℚ_[q])) t (by
    rw [key, norm_mul]
    exact mul_le_one₀ h4 (norm_nonneg _) h)
  refine ⟨?_, hT⟩
  have h2 : ‖(2 : ℚ_[q])‖ = 1 := by
    have := (Padic.norm_natCast_eq_one_iff (p := q) (n := 2)).2 ((Nat.coprime_primes hq.out Nat.prime_two).2 hq2)
    simpa using this
  have hs : s = ((2 * s + t * (t₀ : ℚ_[q])) + (-(t * (t₀ : ℚ_[q])))) / 2 := by ring
  rw [hs, norm_div, h2, div_one]
  refine le_trans (Padic.nonarchimedean _ _) (max_le hA ?_)
  rw [norm_neg, norm_mul]
  exact mul_le_one₀ hT (norm_nonneg _) (Padic.norm_int_le_one _)

end Padic

/-! ## The place over `p` -/

open Rat.HeightOneSpectrum Tr

variable {a b : ℚ}

/-- **At the place over `p` every `x_v` gives an integral, optimal embedding.** -/
theorem ram_local (p : ℕ) [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    (ω : ℍ[ℚ, a, b]) (t₀ n : ℤ) (htr : trd ω = t₀) (hnr : nrd ω = n) (e : ℕ) (he : 4 * n - t₀ ^ 2 = e)
    (hp2 : p ≠ 2) (hpe : ¬ p ^ 2 ∣ e)
    (hres : ¬ p ∣ e → ∀ x y : ZMod p, x ^ 2 + (e : ZMod p) * y ^ 2 = 0 → x = 0 ∧ y = 0)
    (xv : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ) :
    ((xv⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) *
        (ω ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) * (xv : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) ∈
      Submodule.localBox Λ v ∧
    ∀ S T : v.adicCompletion ℚ, (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] S + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] T) *
        (((xv⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) *
          (ω ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) * (xv : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)) ∈
        Submodule.localBox Λ v →
      S ∈ v.adicCompletionIntegers ℚ ∧ T ∈ v.adicCompletionIntegers ℚ := by
  classical
  have hq := (RH.CdData.mem_asIdeal_iff v p (Fact.out)).1 hpv
  subst hq
  set K := v.adicCompletion ℚ
  have hdiv : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] K, z ≠ 0 → IsUnit z := (hdef.2.2 v).mpr hpv
  obtain ⟨φ, -, hφ⟩ := QuaternionAlgebra.exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv
    (R := ℚ) (S := K) (c₁ := a) (c₂ := (0 : ℚ)) (c₃ := b) (d₁ := algebraMap ℚ K a) (d₂ := (0 : K))
    (d₃ := algebraMap ℚ K b) rfl (map_zero _) rfl
    (AlgEquiv.refl : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b] ≃ₐ[K] ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b])
  have hφ' : ∀ (z : ℍ[ℚ, a, b]) (r : K),
      φ (z ⊗ₜ[ℚ] r) = r • (⟨algebraMap ℚ K z.re, algebraMap ℚ K z.imI, algebraMap ℚ K z.imJ, algebraMap ℚ K z.imK⟩ :
        ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) := by
    intro z r; rw [hφ]; rfl
  have hbox := fun z => QuaternionAlgebra.IsMaximalOrder.mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit
    hΛ v hdiv φ hφ' z
  have hcm : ∀ (c : K) (y : ℍ[ℚ, a, b] ⊗[ℚ] K), y * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) * y :=
    fun c y => RH.OggTheorem.one_tmul_comm v c y
  obtain ⟨r, x, y, z⟩ := ω
  have htr' : 2 * r = t₀ := by rw [← htr, trd_mk]
  have hnr' : r ^ 2 - a * x ^ 2 - b * y ^ 2 + a * b * z ^ 2 = n := by rw [← hnr, nrd_mk]
  set W : ℍ[ℚ, a, b] ⊗[ℚ] K := (⟨r, x, y, z⟩ : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : K) with hW
  set M := ((xv⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * W * (xv : ℍ[ℚ, a, b] ⊗[ℚ] K) with hM
  have key : ∀ S T : K, (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] S + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] T) * M ∈ Submodule.localBox Λ v ↔
      ‖eK v S ^ 2 + eK v S * eK v T * (t₀ : ℚ_[(primesEquiv v : ℕ)]) +
        eK v T ^ 2 * (n : ℚ_[(primesEquiv v : ℕ)])‖ ≤ 1 := by
    intro S T
    rw [localBox_conj_of_ramified _ hdef Λ hΛ v hpv xv]
    have hc : (xv : ℍ[ℚ, a, b] ⊗[ℚ] K) * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] S + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] T) * M) *
        ((xv⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) =
        (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] S + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] T) * W := by
      rw [mul_add, add_mul, hcm S, hM, ← mul_assoc (xv : ℍ[ℚ, a, b] ⊗[ℚ] K), hcm T]
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    rw [hc, hbox, ← eK_mem_iff v, map_add, map_mul, φ_one_tmul v φ hφ', φ_one_tmul v φ hφ', hW, hφ', one_smul]
    have hel : S • (1 : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) + T • (1 : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) *
        (⟨algebraMap ℚ K r, algebraMap ℚ K x, algebraMap ℚ K y, algebraMap ℚ K z⟩ :
          ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) =
        ⟨S + T * algebraMap ℚ K r, T * algebraMap ℚ K x, T * algebraMap ℚ K y, T * algebraMap ℚ K z⟩ := by
      ext <;> simp
    rw [hel, nrd_mk]
    have hr : ∀ q : ℚ, eK v (algebraMap ℚ K q) = (q : ℚ_[(primesEquiv v : ℕ)]) := fun q => eK_algebraMap v q
    simp only [map_add, map_sub, map_mul, map_pow, eK_algebraMap, hr]
    have h1 : (2 : ℚ_[(primesEquiv v : ℕ)]) * ((r : ℚ) : ℚ_[(primesEquiv v : ℕ)]) = (t₀ : ℚ_[(primesEquiv v : ℕ)]) := by
      have := congrArg (fun q : ℚ => (q : ℚ_[(primesEquiv v : ℕ)])) htr'
      push_cast at this
      exact this
    have h2 : ((r : ℚ) : ℚ_[(primesEquiv v : ℕ)]) ^ 2 - ((a : ℚ) : ℚ_[(primesEquiv v : ℕ)]) * ((x : ℚ) : ℚ_[(primesEquiv v : ℕ)]) ^ 2 -
        ((b : ℚ) : ℚ_[(primesEquiv v : ℕ)]) * ((y : ℚ) : ℚ_[(primesEquiv v : ℕ)]) ^ 2 +
        ((a : ℚ) : ℚ_[(primesEquiv v : ℕ)]) * ((b : ℚ) : ℚ_[(primesEquiv v : ℕ)]) * ((z : ℚ) : ℚ_[(primesEquiv v : ℕ)]) ^ 2 =
        (n : ℚ_[(primesEquiv v : ℕ)]) := by
      have := congrArg (fun q : ℚ => (q : ℚ_[(primesEquiv v : ℕ)])) hnr'
      push_cast at this
      exact this
    have hfin : (eK v S + eK v T * ((r : ℚ) : ℚ_[(primesEquiv v : ℕ)])) ^ 2 -
        ((a : ℚ) : ℚ_[(primesEquiv v : ℕ)]) * (eK v T * ((x : ℚ) : ℚ_[(primesEquiv v : ℕ)])) ^ 2 -
        ((b : ℚ) : ℚ_[(primesEquiv v : ℕ)]) * (eK v T * ((y : ℚ) : ℚ_[(primesEquiv v : ℕ)])) ^ 2 +
        ((a : ℚ) : ℚ_[(primesEquiv v : ℕ)]) * ((b : ℚ) : ℚ_[(primesEquiv v : ℕ)]) *
          (eK v T * ((z : ℚ) : ℚ_[(primesEquiv v : ℕ)])) ^ 2 =
        eK v S ^ 2 + eK v S * eK v T * (t₀ : ℚ_[(primesEquiv v : ℕ)]) + eK v T ^ 2 * (n : ℚ_[(primesEquiv v : ℕ)]) := by
      linear_combination (eK v S * eK v T) * h1 + (eK v T) ^ 2 * h2
    rw [hfin]
  refine ⟨?_, fun S T hST => ?_⟩
  · have h0 : M = (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (0 : K) + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : K)) * M := by
      rw [TensorProduct.tmul_zero, zero_add, ← Algebra.TensorProduct.one_def, one_mul]
    rw [h0, key]
    simpa using Padic.norm_int_le_one (p := (primesEquiv v : ℕ)) n
  · obtain ⟨hS, hT⟩ := norm_le_one_of_nrd hp2 e hpe hres t₀ n he _ _ ((key S T).1 hST)
    exact ⟨(eK_mem_iff v S).1 hS, (eK_mem_iff v T).1 hT⟩

end RH.EichlerTrace.D3
