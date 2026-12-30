import Vendor.Whole.Dec30.KissingSlope.EulerPoisson
import Vendor.Whole.Dec30.EnergyLP.Universal
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.EqualityCaseVanishing
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.FiniteShells

/-!
# One kissing law: on every lattice where the Cohn–Elkies bound is tight, `N · (slope at the first shell) = −d · f(0)`

Tom, 2026-12-30: "connect them.. they are the same thing it proves the math". The Leech slope (`leech_euler`, join 511)
and the `E₈` slope (`e8_euler`, join 529) are one theorem, proved here once for every lattice in every dimension; both
are now proved from it (`Leech.lean`, `E8Slope.lean`).

**`kissing_law`.** Let `Λ ⊂ ℝ^d` be a lattice and `f` a real Schwartz function with real transform such that
`Re f ≤ 0` where `‖x‖² ≥ m`, `m` a lower bound for the norms of `Λ ∖ 0`, and `Re 𝓕f ≥ 0`: the Cohn–Elkies conditions.
If the bound is tight on `Λ`, `covol(Λ) · f(0) = 𝓕f(0)`, then

`Σ_{v ∈ Λ, ‖v‖² = m} (E f)(v) = −d · f(0)`,

with `E = x · ∇`: the vectors of norm `m` carry all the dilation, and it is minus the dimension.

1. **`tight_vanish`**: tightness forces `f = 0` on `Λ ∖ 0` and `𝓕f = 0` on `Λ* ∖ 0`. Poisson summation
   (`RH.EnergyLP.tsum_re_eq_dual`) equates `Σ_{Λ∖0} Re f ≤ 0` with `covol⁻¹ Σ_{Λ*∖0} Re 𝓕f ≥ 0`, so both vanish term by
   term. This is the equality case of Cohn–Elkies for a lattice, from the two signs alone.
2. A real function at a zero where it keeps one sign has no dilation (**`euler_eq_zero_of_isLocalExtr`**): `E𝓕f = 0` on
   `Λ* ∖ 0`, and `Ef = 0` on every shell of `Λ` beyond `m`. So the double zeros are consequences, not inputs.
3. Poisson summation for the dilation operator (`euler_poisson`): `Σ_Λ Ef = −covol⁻¹ Σ_{Λ*} (d 𝓕f + E𝓕f)`, and the dual
   side is `d 𝓕f(0) = d · covol · f(0)`.

On a self-dual lattice with `𝓕𝓕f = f` this is zero dilation charge (`dilation_charge_zero`) for the `+1` part `f + 𝓕f`,
the theorem of the `d/4` law; both come from `euler_poisson`. **`kissing_law_profile`**: for radial `f = p(‖x‖²)`,
`N · 2m · p′(m) = −d · f(0)`, `N` the number of vectors of norm `m` (the shell is finite, **`shell_finite`**).

**Instances.** `RH.KissingSlope.leech_euler` (`r_Λ(2) · 2 f′(2) = −24`) and `RH.KissingSlope.e8_euler`
(`240 · 4 g_u′(2) = −8`). What they use of the magic functions is their signs, realness and `f(0) = 𝓕f(0) = 1`; the
zeros at the lattice radii, single and double, are derived.
-/

set_option autoImplicit false

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace Topology
open FourierTransform

namespace RH.KissingSlope

/-! ## 1. Dilation at the origin, at one-signed zeros, and of radial functions -/

section General

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- The dilation operator is the derivative of the dilation flow at unit scale. -/
theorem euler_hasDerivAt (g : 𝓢(ℝᵈ, ℂ)) (x : ℝᵈ) :
    HasDerivAt (fun t : ℝ => g (t • x)) (euler g x) 1 := by
  rw [euler_apply]
  have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h := (g.differentiableAt (x := (1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hl
  simpa using! h

/-- The dilation operator vanishes at the origin. -/
theorem euler_origin (h : 𝓢(ℝᵈ, ℂ)) : euler h 0 = 0 := by
  rw [euler_apply, map_zero]

/-- The dilation operator respects linear relations: `c g = h + k` pointwise gives `c Eg = Eh + Ek`. -/
theorem euler_lin (g h k : 𝓢(ℝᵈ, ℂ)) (c : ℂ) (hlin : ∀ x, c * g x = h x + k x) (x : ℝᵈ) :
    c * euler g x = euler h x + euler k x := by
  have h1 := (euler_hasDerivAt g x).const_mul c
  have h2 := (euler_hasDerivAt h x).add (euler_hasDerivAt k x)
  have hfun : (fun t : ℝ => c * g (t • x)) = fun t => h (t • x) + k (t • x) := funext fun t => hlin _
  rw [hfun] at h1
  exact h1.unique h2

/-- **No dilation at a one-signed zero**: if `h` is real-valued and `t ↦ h(t v)` has a local extremum at `t = 1`, then
`(E h)(v) = 0`. -/
theorem euler_eq_zero_of_isLocalExtr (h : 𝓢(ℝᵈ, ℂ)) (hreal : ∀ x, ((h x).re : ℂ) = h x)
    (v : ℝᵈ) (hext : IsLocalExtr (fun t : ℝ => (h (t • v)).re) 1) : euler h v = 0 := by
  have hd := euler_hasDerivAt h v
  have hre : HasDerivAt (fun t : ℝ => (h (t • v)).re) (euler h v).re 1 := by
    exact (Complex.reCLM.hasFDerivAt (x := h ((1 : ℝ) • v))).comp_hasDerivAt (1 : ℝ) hd
  have h0 : (euler h v).re = 0 := hext.hasDerivAt_eq_zero hre
  have hc : HasDerivAt (fun t : ℝ => (((h (t • v)).re : ℝ) : ℂ)) (((euler h v).re : ℝ) : ℂ) 1 := hre.ofReal_comp
  have heq : (fun t : ℝ => (((h (t • v)).re : ℝ) : ℂ)) = fun t => h (t • v) := funext fun t => hreal _
  rw [heq] at hc
  rw [hd.unique hc, h0, Complex.ofReal_zero]

/-- The dilation of a radial function with profile `p` in `u = ‖x‖²`: `(E h)(x) = 2‖x‖² p′(‖x‖²)`, where `p` is
differentiable. -/
theorem euler_of_profile_at (h : 𝓢(ℝᵈ, ℂ)) (p : ℝ → ℂ) (hp : ∀ x, h x = p (‖x‖ ^ 2)) (x : ℝᵈ)
    (hpd : DifferentiableAt ℝ p (‖x‖ ^ 2)) : euler h x = ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) * deriv p (‖x‖ ^ 2) := by
  have h1 := euler_hasDerivAt h x
  have hfun : (fun t : ℝ => h (t • x)) = fun t : ℝ => p (t ^ 2 * ‖x‖ ^ 2) := by
    funext t
    rw [hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hin : HasDerivAt (fun t : ℝ => t ^ 2 * ‖x‖ ^ 2) (2 * ‖x‖ ^ 2) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖x‖ ^ 2)
  have hout : HasDerivAt p (deriv p (‖x‖ ^ 2)) ((1 : ℝ) ^ 2 * ‖x‖ ^ 2) := by
    rw [one_pow, one_mul]
    exact hpd.hasDerivAt
  have h2 := hout.scomp (1 : ℝ) hin
  rw [hfun] at h1
  rw [h1.unique h2, Complex.real_smul]

/-- `euler_of_profile_at` for a Schwartz profile. -/
theorem euler_of_profile (h : 𝓢(ℝᵈ, ℂ)) (p : 𝓢(ℝ, ℂ)) (hp : ∀ x, h x = p (‖x‖ ^ 2))
    (x : ℝᵈ) : euler h x = ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) * deriv p (‖x‖ ^ 2) :=
  euler_of_profile_at h p hp x p.differentiableAt

/-- A shell `‖v‖² = m` of a lattice is finite (`finite_shell_norm_le`, since `‖v‖ ≤ ‖v‖² + 1`). -/
theorem shell_finite (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] (m : ℝ) :
    {v : ℝᵈ | v ∈ Λ ∧ ‖v‖ ^ 2 = m}.Finite := by
  refine (SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.finite_shell_norm_le Λ (m + 1)).subset ?_
  rintro v ⟨hv, hm⟩
  refine ⟨hv, ?_⟩
  nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]

/-! ## 2. Tightness: the function vanishes on the lattice, its transform on the dual -/

/-- **The equality case of Cohn–Elkies for a lattice, from the signs**: if `Re f ≤ 0` beyond the minimal norm,
`Re 𝓕f ≥ 0` and `covol(Λ) · f(0) = 𝓕f(0)`, then `f = 0` on `Λ ∖ 0` and `𝓕f = 0` on `Λ* ∖ 0`. -/
theorem tight_vanish (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (f : 𝓢(ℝᵈ, ℂ))
    (hreal : ∀ x, ((f x).re : ℂ) = f x) (hFreal : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x)
    {m : ℝ} (hmin : ∀ v ∈ Λ, v ≠ 0 → m ≤ ‖v‖ ^ 2)
    (hneg : ∀ x : ℝᵈ, m ≤ ‖x‖ ^ 2 → (f x).re ≤ 0) (hpos : ∀ x, 0 ≤ (𝓕 f x).re)
    (htight : (ZLattice.covolume Λ : ℂ) * f 0 = 𝓕 f 0) :
    (∀ v ∈ Λ, v ≠ 0 → f v = 0) ∧
      (∀ w ∈ SPPort.SchwartzMap.dualLattice (d := d) Λ, w ≠ 0 → 𝓕 f w = 0) := by
  classical
  have hc : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ _
  have hP := RH.EnergyLP.tsum_re_eq_dual Λ f
  have ht : ZLattice.covolume Λ * (f 0).re = (𝓕 f 0).re := by
    have := congrArg Complex.re htight
    rwa [Complex.re_ofReal_mul] at this
  have hsf : Summable fun v : Λ => (f v).re :=
    Complex.reCLM.summable (by
      simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate Λ f 0)
  have hsF : Summable fun w : SPPort.SchwartzMap.dualLattice (d := d) Λ => (𝓕 f w).re :=
    Complex.reCLM.summable (by
      simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate
        (SPPort.SchwartzMap.dualLattice (d := d) Λ) (𝓕 f) 0)
  have hI : ∀ (L : Submodule ℤ ℝᵈ) (c0 : ℝ), Summable (fun v : L => if (v : ℝᵈ) = 0 then c0 else 0) ∧
      ∑' v : L, (if (v : ℝᵈ) = 0 then c0 else 0) = c0 := by
    intro L c0
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun v hv => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hv
      rw [if_neg (by simpa using hv)]
    · simp_rw [Submodule.coe_eq_zero]
      exact tsum_ite_eq (0 : L) (fun _ => c0)
  set Df : Λ → ℝ := fun v => (f v).re - if (v : ℝᵈ) = 0 then (f 0).re else 0 with hDf
  set DF : SPPort.SchwartzMap.dualLattice (d := d) Λ → ℝ :=
    fun w => (𝓕 f w).re - if (w : ℝᵈ) = 0 then (𝓕 f 0).re else 0 with hDF
  have hDfs : Summable Df := hsf.sub (hI Λ _).1
  have hDFs : Summable DF := hsF.sub (hI _ _).1
  have hDf_np : ∀ v, Df v ≤ 0 := by
    intro v
    simp only [hDf]
    by_cases h0 : (v : ℝᵈ) = 0
    · rw [if_pos h0, h0, sub_self]
    · rw [if_neg h0, sub_zero]
      exact hneg _ (hmin _ v.2 h0)
  have hDF_nn : ∀ w, 0 ≤ DF w := by
    intro w
    simp only [hDF]
    by_cases h0 : (w : ℝᵈ) = 0
    · rw [if_pos h0, h0, sub_self]
    · rw [if_neg h0, sub_zero]
      exact hpos _
  have hsumDf : ∑' v, Df v = ∑' v : Λ, (f v).re - (f 0).re := by
    rw [hsf.tsum_sub (hI Λ _).1, (hI Λ _).2]
  have hsumDF : ∑' w, DF w = ∑' w : SPPort.SchwartzMap.dualLattice (d := d) Λ, (𝓕 f w).re - (𝓕 f 0).re := by
    rw [hsF.tsum_sub (hI _ _).1, (hI _ _).2]
  have hc0 : ZLattice.covolume Λ ≠ 0 := hc.ne'
  have hrel : ∑' v, Df v = (1 / ZLattice.covolume Λ) * ∑' w, DF w := by
    rw [hsumDf, hsumDF, hP, ← ht, mul_sub, one_div, inv_mul_cancel_left₀ hc0]
  have hle : ∑' v, Df v ≤ 0 := tsum_nonpos hDf_np
  have hge : 0 ≤ ∑' w, DF w := tsum_nonneg hDF_nn
  have hc' : 0 < 1 / ZLattice.covolume Λ := one_div_pos.2 hc
  have hDF0 : ∑' w, DF w = 0 :=
    le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero, ← hrel]; exact hle) hc') hge
  have hDf0 : ∑' v, Df v = 0 := by rw [hrel, hDF0, mul_zero]
  refine ⟨fun v hv h0 => ?_, fun w hw h0 => ?_⟩
  · have hz := SPPort.SpherePacking.CohnElkies.term_eq_zero_of_tsum_eq_zero_of_nonpos hDfs hDf_np ⟨v, hv⟩ hDf0
    have hre : (f v).re = 0 := by simpa [hDf, h0] using hz
    rw [← hreal v, hre, Complex.ofReal_zero]
  · have hz := SPPort.SpherePacking.CohnElkies.term_eq_zero_of_tsum_eq_zero_of_nonpos hDFs.neg
      (fun w => neg_nonpos.2 (hDF_nn w)) ⟨w, hw⟩ (by rw [tsum_neg, hDF0, neg_zero])
    have hre : (𝓕 f w).re = 0 := by simpa [hDF, h0] using hz
    rw [← hFreal w, hre, Complex.ofReal_zero]

/-- **No dilation off the first shell**: where the bound is tight, `Ef = 0` at every vector of `Λ` beyond the norm `m`
and `E𝓕f = 0` at every nonzero vector of `Λ*` (one-signed zeros, `euler_eq_zero_of_isLocalExtr`). -/
theorem tight_euler_vanish (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (f : 𝓢(ℝᵈ, ℂ))
    (hreal : ∀ x, ((f x).re : ℂ) = f x) (hFreal : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x)
    {m : ℝ} (hmin : ∀ v ∈ Λ, v ≠ 0 → m ≤ ‖v‖ ^ 2)
    (hneg : ∀ x : ℝᵈ, m ≤ ‖x‖ ^ 2 → (f x).re ≤ 0) (hpos : ∀ x, 0 ≤ (𝓕 f x).re)
    (htight : (ZLattice.covolume Λ : ℂ) * f 0 = 𝓕 f 0) :
    (∀ v ∈ Λ, v ≠ 0 → m < ‖v‖ ^ 2 → euler f v = 0) ∧
      (∀ w ∈ SPPort.SchwartzMap.dualLattice (d := d) Λ, w ≠ 0 → euler (𝓕 f) w = 0) := by
  obtain ⟨hf0, hF0⟩ := tight_vanish Λ f hreal hFreal hmin hneg hpos htight
  refine ⟨fun v hv h0 hgt => ?_, fun w hw h0 => ?_⟩
  · apply euler_eq_zero_of_isLocalExtr f hreal
    refine Or.inr ?_
    have hopen : {t : ℝ | m < t ^ 2 * ‖v‖ ^ 2} ∈ 𝓝 (1 : ℝ) :=
      IsOpen.mem_nhds (isOpen_lt continuous_const (by fun_prop)) (by simpa using hgt)
    filter_upwards [hopen] with t ht
    show (f (t • v)).re ≤ (f ((1 : ℝ) • v)).re
    rw [one_smul, hf0 v hv h0, Complex.zero_re]
    apply hneg
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact ht.le
  · apply euler_eq_zero_of_isLocalExtr _ hFreal
    refine Or.inl (Filter.Eventually.of_forall fun t => ?_)
    show (𝓕 f ((1 : ℝ) • w)).re ≤ (𝓕 f (t • w)).re
    rw [one_smul, hF0 w hw h0, Complex.zero_re]
    exact hpos _

/-! ## 3. The kissing law -/

/-- **The kissing law**: on a lattice where the Cohn–Elkies bound is tight for `f`, the vectors of norm `m` carry all
the dilation, `Σ_{‖v‖² = m} (E f)(v) = −d · f(0)`. -/
theorem kissing_law (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (f : 𝓢(ℝᵈ, ℂ))
    (hreal : ∀ x, ((f x).re : ℂ) = f x) (hFreal : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x)
    {m : ℝ} (hmin : ∀ v ∈ Λ, v ≠ 0 → m ≤ ‖v‖ ^ 2)
    (hneg : ∀ x : ℝᵈ, m ≤ ‖x‖ ^ 2 → (f x).re ≤ 0) (hpos : ∀ x, 0 ≤ (𝓕 f x).re)
    (htight : (ZLattice.covolume Λ : ℂ) * f 0 = 𝓕 f 0) :
    ∑' v : Λ, (if ‖(v : ℝᵈ)‖ ^ 2 = m then euler f v else 0) = -(d : ℂ) * f 0 := by
  obtain ⟨hf0, hF0⟩ := tight_vanish Λ f hreal hFreal hmin hneg hpos htight
  obtain ⟨hEf, hEF⟩ := tight_euler_vanish Λ f hreal hFreal hmin hneg hpos htight
  have hP := euler_poisson Λ f
  have hdual : ∀ w : SPPort.SchwartzMap.dualLattice (d := d) Λ, (d : ℂ) * 𝓕 f w + euler (𝓕 f) w =
      if (w : ℝᵈ) = 0 then (d : ℂ) * 𝓕 f 0 else 0 := by
    intro w
    by_cases h0 : (w : ℝᵈ) = 0
    · rw [if_pos h0, h0, euler_origin, add_zero]
    rw [if_neg h0, hF0 w w.2 h0, mul_zero, zero_add]
    exact hEF w w.2 h0
  have hlat : ∀ v : Λ, euler f v = if ‖(v : ℝᵈ)‖ ^ 2 = m then euler f v else 0 := by
    intro v
    by_cases hs : ‖(v : ℝᵈ)‖ ^ 2 = m
    · rw [if_pos hs]
    rw [if_neg hs]
    by_cases h0 : (v : ℝᵈ) = 0
    · rw [h0, euler_origin]
    exact hEf v v.2 h0 (lt_of_le_of_ne (hmin v v.2 h0) (Ne.symm hs))
  rw [tsum_congr hlat, tsum_congr hdual, tsum_origin, ← htight] at hP
  have hc0 : (ZLattice.covolume Λ : ℂ) ≠ 0 := by exact_mod_cast (ZLattice.covolume_pos Λ _).ne'
  have hcc : (ZLattice.covolume Λ : ℂ)⁻¹ * (ZLattice.covolume Λ : ℂ) = 1 := inv_mul_cancel₀ hc0
  linear_combination hP + (-(d : ℂ) * f 0) * hcc

/-- **The kissing law for a radial function** `f = p(‖x‖²)`: `N · 2m · p′(m) = −d · f(0)`, `N` the number of vectors
of norm `m`. -/
theorem kissing_law_profile (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (f : 𝓢(ℝᵈ, ℂ))
    (hreal : ∀ x, ((f x).re : ℂ) = f x) (hFreal : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x)
    {m : ℝ} (hmin : ∀ v ∈ Λ, v ≠ 0 → m ≤ ‖v‖ ^ 2)
    (hneg : ∀ x : ℝᵈ, m ≤ ‖x‖ ^ 2 → (f x).re ≤ 0) (hpos : ∀ x, 0 ≤ (𝓕 f x).re)
    (htight : (ZLattice.covolume Λ : ℂ) * f 0 = 𝓕 f 0)
    (p : ℝ → ℂ) (hp : ∀ x, f x = p (‖x‖ ^ 2)) (hpd : DifferentiableAt ℝ p m) :
    ({v : ℝᵈ | v ∈ Λ ∧ ‖v‖ ^ 2 = m}.ncard : ℂ) * (2 * m * deriv p m) = -(d : ℂ) * f 0 := by
  have h := kissing_law Λ f hreal hFreal hmin hneg hpos htight
  have hshell : ∀ v : Λ, (if ‖(v : ℝᵈ)‖ ^ 2 = m then euler f v else 0) =
      (if ‖(v : ℝᵈ)‖ ^ 2 = m then ((2 * m : ℝ) : ℂ) * deriv p m else 0) := by
    intro v
    by_cases hs : ‖(v : ℝᵈ)‖ ^ 2 = m
    · rw [if_pos hs, if_pos hs, euler_of_profile_at f p hp v (by rw [hs]; exact hpd), hs]
    · rw [if_neg hs, if_neg hs]
  rw [tsum_congr hshell, tsum_shell_ncard Λ m _ (shell_finite Λ m)] at h
  push_cast at h
  linear_combination h

end General

end RH.KissingSlope
