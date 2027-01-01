import GroundTheory.AutomorphicForms.CuspidalDiscreteness.ExistsNormRconvLeSiegel
import GroundTheory.AutomorphicForms.ReductionSiegel

/-!
# The cusp bridge: Gelfand and Piatetski-Shapiro, smoothed cuspidal `L²` functions are bounded

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4: to show that the `L²`-closure of a
gln cuspidal representation is irreducible, a closed invariant subspace `S ≠ 0` must contain a genuine gln cusp form, the
convolution `α * f` of some `f ∈ S`; gln's `IsCuspForm.bdd` asks it to be bounded).

**The theorem (every number field `K`, every `n ≥ 2`; so `GL₂` over `ℚ` in particular).** Let `G¹ = normOneGL K n` be the
adelic points `g ∈ GL_n(𝔸_K)` with `|det g|_𝔸 = 1` (so `G(𝔸) = G¹ × A_G`, `A_G = ℝ_{>0}` the split centre, and
`Γ\G¹ = Γ A_G \ G(𝔸)`), `Γ₁ = GL_n(K)` inside it, `μ` a Haar measure on `G¹` and `quotientMeasure Γ₁ μ` the invariant
measure it induces on `Γ₁\G¹` (Alpöge's, `GroundTheory.Automorphic.RightCosetSpace.quotientMeasure`). For

* `φ ∈ L²(Γ₁\G¹)` cuspidal: every constant term `∫_{N_r(K)\N_r(𝔸)} φ(n y) dn` along the maximal parabolics vanishes for
  almost every `y` (Alpöge's `cuspidalL2`),
* the smoothing `f = β ⋆_∞ (U-average of g)`: `g ∈ C_c(G¹)` averaged on the left over an open subgroup `U` of
  `∏_v GL_n(𝒪_v)`, then convolved at the real places with a smooth compactly supported `β` on `GL_n(K ⊗ ℝ)`
  (Alpöge's `archConv ν β (finAvg U g)`),

the function `x ↦ (f ⋆ φ)(x) = ∫ f(x⁻¹ y) φ(y) dy = ∫ f(h) φ(x h) dh` (`rconv`) is continuous and **bounded on all of
`G¹`, by `C ‖φ‖₂` with `C` independent of `φ`** (`exists_bound_rconv`, `bounded_continuous_rconv`).

**Proof.** Reduction theory (Alpöge's `exists_siegelSet`): every point of `G(𝔸)` is a rational translate of a point
`b a k` of one Siegel set, `b` in a compact set of the Borel, `a = diag(ρ₀, …, ρ_{n-1})` at the real places with
`ρ_{i}/ρ_{i+1} ≥ t`, `k ∈ K_max`. On the Siegel set Alpöge proves (`exists_norm_rconv_le_siegel`, from the vanishing constant
term, the smoothness at `∞` and the counting of rational points) for every simple root `r` and every `k`:
`|f ⋆ φ(bak)| ≤ C_{r,k} (ρ_r/ρ_{r-1})^k √(R^N) ‖φ‖` whenever `ρ_i/ρ_j ≤ R` for `i < j`. Here we take `r` to be the simple
root with the **largest** ratio `M = ρ_{r-1}/ρ_r`: then every `ρ_i/ρ_j ≤ max(1,M)^{n-1} =: R`, and with `k = (n-1)N` the
factor `M^{-k} √(R^N)` is at most `max(1, 1/t)^k` (`factor_le`): at most `1` when `M ≥ 1`, at most `t^{-k}` when
`t ≤ M < 1`. A sum over the simple roots gives one constant. `Γ₁`-invariance of `f ⋆ φ` (`rconv_mul_left`) moves every
point into the Siegel set.

Here from the tree: nothing beyond Alpöge's `CuspidalDiscreteness` and `ReductionSiegel` (Levent Alpöge, alpo.ge,
2026-11-20; `Ports/AlpogeRow0b`, compiled on this pin), joined; `GPSLift.lean` puts the statement on `G(𝔸)` with a
character of the split centre, for gln's `IsCuspForm` fields `cont`, `inv`, `bdd`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.GPS

open MeasureTheory Set Filter Topology Function
open NumberField
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.RightCosetSpace

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-! ## 1. Ratios along the diagonal -/

/-- If every consecutive ratio `ρ_i / ρ_{i+1}` is at most `M ≥ 1`, then every ratio `ρ_i / ρ_j`, `i < j`, is at most
`M ^ (n - 1)`. -/
theorem ratio_le_pow (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → ρ i / ρ j ≤ M) :
    ∀ i j : Fin n, i < j → ρ i / ρ j ≤ M ^ (n - 1) := by
  have step : ∀ d : ℕ, ∀ i j : Fin n, (j : ℕ) = i + d → ρ i / ρ j ≤ M ^ d := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have : i = j := Fin.ext (by omega)
      subst this
      rw [div_self (hρ i).ne', pow_zero]
    | succ d ih =>
      intro i j hij
      set m : Fin n := ⟨(i : ℕ) + d, by omega⟩
      have h1 := ih i m rfl
      have h2 := h m j (by simp [m]; omega)
      have hsplit : ρ i / ρ j = (ρ i / ρ m) * (ρ m / ρ j) := by
        field_simp [(hρ m).ne', (hρ j).ne']
      rw [hsplit, pow_succ]
      exact mul_le_mul h1 h2 (div_nonneg (hρ m).le (hρ j).le) (pow_nonneg (by linarith) _)
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  refine (step ((j : ℕ) - i) i j (by omega)).trans ?_
  exact pow_le_pow_right₀ hM (by omega)

/-- The factor of Alpöge's Siegel bound, at the simple root with the largest ratio `M = ρ_{r-1}/ρ_r`, is bounded:
`(1/M)^((n-1)N) · √(max(1,M)^((n-1)N)) ≤ max(1, 1/t)^((n-1)N)` when `t ≤ M`. -/
theorem factor_le {t M : ℝ} (ht : 0 < t) (htM : t ≤ M) (a N : ℕ) :
    M⁻¹ ^ (a * N) * √((max 1 M ^ a) ^ N) ≤ max 1 t⁻¹ ^ (a * N) := by
  have hM0 : 0 < M := ht.trans_le htM
  rcases le_or_gt 1 M with hM1 | hM1
  · rw [max_eq_right hM1, ← pow_mul]
    have hpow : 1 ≤ M ^ (a * N) := one_le_pow₀ hM1
    have hsq : √(M ^ (a * N)) ≤ M ^ (a * N) := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    calc M⁻¹ ^ (a * N) * √(M ^ (a * N)) ≤ M⁻¹ ^ (a * N) * M ^ (a * N) :=
          mul_le_mul_of_nonneg_left hsq (pow_nonneg (inv_nonneg.2 hM0.le) _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hM0.ne', one_pow]
      _ ≤ _ := one_le_pow₀ (le_max_left _ _)
  · rw [max_eq_left hM1.le, one_pow, one_pow, Real.sqrt_one, mul_one]
    refine pow_le_pow_left₀ (inv_nonneg.2 hM0.le) ?_ _
    exact (inv_anti₀ ht htM).trans (le_max_right _ _)

/-! ## 2. The bound at one simple root -/

variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]

/-- The root-wise bound: at a point `b a k` of a Siegel set whose largest simple ratio sits at the root `r`,
`|f ⋆ φ| ≤ C_r ‖φ‖`. -/
theorem exists_bound_at_root {β : ArchMatrix K n → ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (hωB : ω ⊆ ((adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) : Set (AdelicGLn.AdelicGL K n)))
    {t : ℝ} (ht : 0 < t) (r : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ hr : 0 < (r : ℕ), ∀ φ ∈ cuspidalL2 μ, ∀ b ∈ ω,
      ∀ (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i),
      (∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) →
      ∀ kk ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)), ∀ x : normOneGL K n,
      (x : AdelicGLn.AdelicGL K n) = b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * kk →
      (∀ r' : Fin n, ∀ hr' : 0 < (r' : ℕ),
        ρ ⟨(r' : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r'.isLt⟩ / ρ r' ≤ ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r) →
      ‖rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x‖ ≤
        C * ‖φ‖ := by
  by_cases hr : 0 < (r : ℕ)
  swap
  · exact ⟨0, le_rfl, fun h => absurd h hr⟩
  obtain ⟨N, hN⟩ := exists_norm_rconv_le_siegel μ ν hβ hβc hβu U hU g hω hωB ht hr r.isLt
  obtain ⟨C, hC⟩ := hN ((n - 1) * N)
  refine ⟨max C 0 * max 1 t⁻¹ ^ ((n - 1) * N), mul_nonneg (le_max_right _ _)
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _), ?_⟩
  intro _ φ hφ b hb ρ hρ hsieg kk hkk x hx hmax
  set M := ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r with hMdef
  have htM : t ≤ M := by
    have := hsieg ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ r (by simp; omega)
    rw [hMdef, le_div_iff₀ (hρ r)]
    exact this
  have hM0 : 0 < M := ht.trans_le htM
  set R := max 1 M ^ (n - 1)
  have hR1 : 1 ≤ R := one_le_pow₀ (le_max_left _ _)
  have hR : ∀ i j : Fin n, i < j → ρ i / ρ j ≤ R := by
    refine ratio_le_pow ρ hρ (le_max_left _ _) fun i j hij => ?_
    have hj : 0 < (j : ℕ) := by omega
    have := hmax j hj
    have hi : (⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n) = i := Fin.ext (by simp; omega)
    rw [hi] at this
    exact this.trans (le_max_right _ _)
  have h := hC φ hφ b hb ρ hρ hsieg kk hkk x hx R hR1 hR
  have hgain : ρ ⟨(r : ℕ), r.isLt⟩ / ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ = M⁻¹ := by
    rw [hMdef, inv_div]
  rw [hgain] at h
  have hfac := factor_le ht htM (n - 1) N
  have hX0 : 0 ≤ M⁻¹ ^ ((n - 1) * N) * √(R ^ N) :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 hM0.le) _) (Real.sqrt_nonneg _)
  calc _ ≤ C * M⁻¹ ^ ((n - 1) * N) * √(R ^ N) * ‖φ‖ := h
    _ = C * (M⁻¹ ^ ((n - 1) * N) * √(R ^ N)) * ‖φ‖ := by ring
    _ ≤ max C 0 * (M⁻¹ ^ ((n - 1) * N) * √(R ^ N)) * ‖φ‖ := by
        gcongr
        exact le_max_left _ _
    _ ≤ max C 0 * max 1 t⁻¹ ^ ((n - 1) * N) * ‖φ‖ := by
        gcongr

/-- The decay factor: for `M ≥ 1`, `(1/M)^(k + aN) · √((M^a)^N) ≤ (1/M)^k`. -/
theorem decay_factor_le {M : ℝ} (hM1 : 1 ≤ M) (a N k : ℕ) :
    M⁻¹ ^ (k + a * N) * √((max 1 M ^ a) ^ N) ≤ M⁻¹ ^ k := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  rw [max_eq_right hM1, ← pow_mul]
  have hpow : 1 ≤ M ^ (a * N) := one_le_pow₀ hM1
  have hsq : √(M ^ (a * N)) ≤ M ^ (a * N) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  calc M⁻¹ ^ (k + a * N) * √(M ^ (a * N)) ≤ M⁻¹ ^ (k + a * N) * M ^ (a * N) :=
        mul_le_mul_of_nonneg_left hsq (pow_nonneg (inv_nonneg.2 hM0.le) _)
    _ = M⁻¹ ^ k * (M⁻¹ * M) ^ (a * N) := by rw [pow_add, mul_pow, mul_assoc]
    _ = M⁻¹ ^ k := by rw [inv_mul_cancel₀ hM0.ne', one_pow, mul_one]

/-- The root-wise decay: at a point `b a k` of a Siegel set whose largest simple ratio `M ≥ 1` sits at the root `r`,
`|f ⋆ φ| ≤ C_{r,k} M^{-k} ‖φ‖`, for every `k`. -/
theorem exists_decay_at_root {β : ArchMatrix K n → ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (hωB : ω ⊆ ((adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) : Set (AdelicGLn.AdelicGL K n)))
    {t : ℝ} (ht : 0 < t) (k : ℕ) (r : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ hr : 0 < (r : ℕ), ∀ φ ∈ cuspidalL2 μ, ∀ b ∈ ω,
      ∀ (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i),
      (∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) →
      ∀ kk ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)), ∀ x : normOneGL K n,
      (x : AdelicGLn.AdelicGL K n) = b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * kk →
      (∀ r' : Fin n, ∀ hr' : 0 < (r' : ℕ),
        ρ ⟨(r' : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r'.isLt⟩ / ρ r' ≤
          ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r) →
      1 ≤ ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r →
      ‖rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x‖ ≤
        C * (ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r)⁻¹ ^ k * ‖φ‖ := by
  by_cases hr : 0 < (r : ℕ)
  swap
  · exact ⟨0, le_rfl, fun h => absurd h hr⟩
  obtain ⟨N, hN⟩ := exists_norm_rconv_le_siegel μ ν hβ hβc hβu U hU g hω hωB ht hr r.isLt
  obtain ⟨C, hC⟩ := hN (k + (n - 1) * N)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro _ φ hφ b hb ρ hρ hsieg kk hkk x hx hmax hM1
  set M := ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r with hMdef
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  set R := max 1 M ^ (n - 1)
  have hR1 : 1 ≤ R := one_le_pow₀ (le_max_left _ _)
  have hR : ∀ i j : Fin n, i < j → ρ i / ρ j ≤ R := by
    refine ratio_le_pow ρ hρ (le_max_left _ _) fun i j hij => ?_
    have hj : 0 < (j : ℕ) := by omega
    have := hmax j hj
    have hi : (⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n) = i :=
      Fin.ext (by simp; omega)
    rw [hi] at this
    exact this.trans (le_max_right _ _)
  have h := hC φ hφ b hb ρ hρ hsieg kk hkk x hx R hR1 hR
  have hgain : ρ ⟨(r : ℕ), r.isLt⟩ / ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ = M⁻¹ := by
    rw [hMdef, inv_div]
  rw [hgain] at h
  have hfac := decay_factor_le hM1 (n - 1) N k
  calc _ ≤ C * M⁻¹ ^ (k + (n - 1) * N) * √(R ^ N) * ‖φ‖ := h
    _ = C * (M⁻¹ ^ (k + (n - 1) * N) * √(R ^ N)) * ‖φ‖ := by ring
    _ ≤ max C 0 * (M⁻¹ ^ (k + (n - 1) * N) * √(R ^ N)) * ‖φ‖ := by
        gcongr
        exact le_max_left _ _
    _ ≤ max C 0 * M⁻¹ ^ k * ‖φ‖ := by
        gcongr

/-! ## 3. Gelfand and Piatetski-Shapiro -/

/-- **Gelfand and Piatetski-Shapiro, boundedness.** For `n ≥ 2`, the smoothing `f = β ⋆_∞ (U-average of g)` of a cuspidal
`φ ∈ L²(GL_n(K)\G¹)` is bounded on all of `G¹`, by `C ‖φ‖` with `C` depending on `f` only. -/
theorem exists_bound_rconv (hn : 2 ≤ n) {β : ArchMatrix K n → ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ cuspidalL2 μ, ∀ x : normOneGL K n,
      ‖rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x‖ ≤
        C * ‖φ‖ := by
  obtain ⟨ω, hω, hωB, t, ht, hcov⟩ := exists_siegelSet (K := K) n
  choose C hC0 hC using fun r : Fin n => exists_bound_at_root μ ν hβ hβc hβu U hU g hω hωB ht r
  refine ⟨∑ r, C r, Finset.sum_nonneg fun r _ => hC0 r, ?_⟩
  intro φ hφ x
  obtain ⟨γ, b, hb, a, ⟨ρ, hρ, hsieg, rfl⟩, kk, hkk, heq⟩ := hcov (x : AdelicGLn.AdelicGL K n)
  set γ₁ : normOneGL K n := ⟨AdelicGLn.diagonal K n γ, rationalGL_le_normOneGL ⟨γ, rfl⟩⟩
  have hγ₁ : γ₁ ∈ rationalGLOne K n := Subgroup.mem_subgroupOf.2 ⟨γ, rfl⟩
  rw [← RightCosetSpace.rconv_mul_left (rationalGLOne K n) μ _ φ hγ₁ x]
  have hx' : ((γ₁ * x : normOneGL K n) : AdelicGLn.AdelicGL K n) =
      b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * kk := by
    rw [Subgroup.coe_mul]
    exact heq
  obtain ⟨r, hrmem, hrmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun r : Fin n => 0 < (r : ℕ))
    (fun r : Fin n => ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r)
    ⟨⟨1, by omega⟩, by simp⟩
  have hr : 0 < (r : ℕ) := (Finset.mem_filter.1 hrmem).2
  have hb' := hC r hr φ hφ b hb ρ hρ hsieg kk hkk (γ₁ * x) hx'
    (fun r' hr' => hrmax r' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr'⟩))
  refine hb'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (fun r _ => hC0 r) (Finset.mem_univ r)

/-- **Gelfand and Piatetski-Shapiro, rapid decay in the cusp.** There is one Siegel set `ω·A_t·K_max` whose rational
translates cover `GL_n(𝔸_K)`, and on it, for every `k`, `|f ⋆ φ(x)| ≤ C_k M(x)^{-k} ‖φ‖` with `M(x) ≥ 1` the largest simple
ratio `ρ_{r-1}/ρ_r` of the torus part of `x`: the smoothed cuspidal function decays faster than every power of the height. -/
theorem exists_decay_rconv {β : ArchMatrix K n → ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) :
    ∃ ω : Set (AdelicGLn.AdelicGL K n), IsCompact ω ∧
      ω ⊆ ((adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) : Set (AdelicGLn.AdelicGL K n)) ∧
      ∃ t : ℝ, 0 < t ∧
      (∀ x : AdelicGLn.AdelicGL K n, ∃ γ : GL (Fin n) K, AdelicGLn.diagonal K n γ * x ∈ siegelSet n ω t) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ cuspidalL2 μ, ∀ b ∈ ω,
        ∀ (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i),
        (∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) →
        ∀ kk ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)), ∀ x : normOneGL K n,
        (x : AdelicGLn.AdelicGL K n) = b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * kk →
        ∀ r : Fin n, ∀ hr : 0 < (r : ℕ),
        (∀ r' : Fin n, ∀ hr' : 0 < (r' : ℕ),
          ρ ⟨(r' : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r'.isLt⟩ / ρ r' ≤
            ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r) →
        1 ≤ ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r →
        ‖rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x‖ ≤
          C * (ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r)⁻¹ ^ k * ‖φ‖ := by
  obtain ⟨ω, hω, hωB, t, ht, hcov⟩ := exists_siegelSet (K := K) n
  refine ⟨ω, hω, hωB, t, ht, hcov, fun k => ?_⟩
  choose C hC0 hC using fun r : Fin n => exists_decay_at_root μ ν hβ hβc hβu U hU g hω hωB ht k r
  refine ⟨∑ r, C r, Finset.sum_nonneg fun r _ => hC0 r, ?_⟩
  intro φ hφ b hb ρ hρ hsieg kk hkk x hx r hr hmax hM1
  refine (hC r hr φ hφ b hb ρ hρ hsieg kk hkk x hx hmax hM1).trans ?_
  have hM0 : 0 < ρ ⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ / ρ r :=
    zero_lt_one.trans_le hM1
  gcongr
  exact Finset.single_le_sum (fun r _ => hC0 r) (Finset.mem_univ r)

/-- **Gelfand and Piatetski-Shapiro**, with continuity: `f ⋆ φ` is continuous and bounded on `G¹`, left
`GL_n(K)`-invariant, for every cuspidal `φ ∈ L²(GL_n(K)\G¹)`. -/
theorem bounded_continuous_rconv (hn : 2 ≤ n) {β : ArchMatrix K n → ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {φ : Lp ℂ 2 (RightCosetSpace.quotientMeasure
      (rationalGLOne K n) μ)} (hφ : φ ∈ cuspidalL2 μ) :
    Continuous (rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ) ∧
      (∃ C : ℝ, ∀ x, ‖rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x‖ ≤ C) ∧
      ∀ γ ∈ rationalGLOne K n, ∀ x,
        rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ (γ * x) =
          rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x := by
  obtain ⟨C, -, hC⟩ := exists_bound_rconv μ ν hn hβ hβc hβu U hU g
  exact ⟨RightCosetSpace.continuous_rconv _ μ _ φ, ⟨C * ‖φ‖, fun x => hC φ hφ x⟩,
    fun γ hγ x => RightCosetSpace.rconv_mul_left _ μ _ φ hγ x⟩

end RH.CuspBridge.GPS

end

#print axioms RH.CuspBridge.GPS.exists_bound_rconv
#print axioms RH.CuspBridge.GPS.bounded_continuous_rconv
#print axioms RH.CuspBridge.GPS.exists_decay_rconv
