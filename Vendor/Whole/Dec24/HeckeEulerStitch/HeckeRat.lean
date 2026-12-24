import Vendor.Whole.Dec24.HeckeEulerStitch.EulerDictionary
import Vendor.Whole.Dec22.HartnollAdelic.DirichletHecke
import Vendor.Whole.Dec14.ProofStitch.ProofStitch

/-!
# OpenAI's Hecke statement over `ℚ` is Dirichlet GRH

`HeckeCriticalStripRat` is OpenAI's `HeckeCriticalStrip` at `K = ℚ`: for every finite-order Hecke character `ψ` of `ℚ`
there are Euler denominators `D` and, for every finite set `S` of omitted primes, an `L`-function analytic in the open
strip with no zero or pole off the critical line there.

* `dirichletCriticalLine_of_heckeCriticalStripRat`: with `HeckeOfDirichlet`, it gives `DirichletCriticalLine` (the
  argument of `RH.OpenAIERH.dirichletCriticalLine_of_heckeCriticalStrip`, using the `ℚ` instance only).
* `heckeCriticalStripRat_of_dirichletCriticalLine`: `DirichletCriticalLine` gives it. For `ψ` take `D = heckeEulerDen ψ`
  and the Dirichlet character `χ` mod `N` of `RH.BilliardBound.dirichlet_of_hecke`; for `S` the `L`-function is the
  normal form of `L(χ, s) · ∏_{v ∈ T} (1 − χ(p_v) p_v^{−s}) / (1 − a_v p_v^{−s})`, `T = S ∪ {v : p_v ∣ N}`, where
  `a_v` is grh-compact's `heckeCoeff` of `finPart ψ` with `S` and the ramified places removed.
* `heckeCriticalStripRat_iff_dirichletCriticalLine`, and `heckeCriticalStripRat_grhCompact`: grh-compact's GRH
  (`RH.ProofStitch.dirichletCriticalLine_of_alpoge`) gives OpenAI's Hecke statement over `ℚ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeEulerStitch

open NumberField IsDedekindDomain Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis (HeckeCharacter FinitePrime HasHeckeEulerFactors IsLFunction
  RegularOffCriticalLine)
open scoped Classical

/-- OpenAI's `HeckeCriticalStrip` at `K = ℚ`. -/
def HeckeCriticalStripRat : Prop :=
  ∀ ψ : HeckeCharacter ℚ, ∃ D, HasHeckeEulerFactors ψ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L

/-- OpenAI's `HeckeCriticalStrip` gives its `ℚ` instance. -/
theorem heckeCriticalStripRat_of_heckeCriticalStrip (h : RH.OpenAIERH.HeckeCriticalStrip) :
    HeckeCriticalStripRat :=
  fun ψ => h ℚ ψ

/-- **OpenAI's Hecke statement over `ℚ` with `HeckeOfDirichlet` gives `DirichletCriticalLine`.** For `χ` mod `N` take
the Hecke character `ψ` of `HeckeOfDirichlet` and the continuation `L` that omits the primes dividing `N`: on `Re s > 1`
its Euler product is Mathlib's for `L(χ, s)`, so `L = L(χ, ·)` on `ℂ ∖ {1}`, and `L` has no zero off the line in the
strip. On the path: the Hecke door to Dirichlet GRH needs OpenAI's statement at `ℚ` only. -/
theorem dirichletCriticalLine_of_heckeCriticalStripRat (hH : HeckeCriticalStripRat)
    (hC : RH.OpenAIERH.HeckeOfDirichlet) : RH.OpenAIERH.DirichletCriticalLine := by
  intro N _ χ s h0 h1 hz
  by_contra hne
  obtain ⟨ψ, hψ⟩ := hC N χ
  obtain ⟨D, hD, hL⟩ := hH ψ
  have hfin : {v : FinitePrime ℚ | Ideal.absNorm v.asIdeal ∣ N}.Finite := by
    have := (N.divisors.finite_toSet).preimage (f := fun v : FinitePrime ℚ => Ideal.absNorm v.asIdeal)
      (fun v _ w _ hvw => RH.OpenAIERH.primeEquiv.injective (Subtype.ext hvw))
    refine this.subset fun v hv => ?_
    simpa [Nat.mem_divisors, NeZero.ne N] using hv
  obtain ⟨L, hLf, -, hreg⟩ := hL hfin.toFinset
  have hfac : ∀ w : ℂ, (fun v => if v ∈ hfin.toFinset then 1 else (D v w)⁻¹) =
      (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-w))⁻¹) ∘ RH.OpenAIERH.primeEquiv := by
    intro w; funext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Function.comp_apply]
    show _ = (1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))⁻¹
    by_cases hv : Ideal.absNorm v.asIdeal ∣ N
    · rw [if_pos hv, MulChar.map_nonunit χ ?_, zero_mul, sub_zero, inv_one]
      rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (RH.OpenAIERH.absNorm_prime v)]
      exact fun h => h hv
    · have hu : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (RH.OpenAIERH.absNorm_prime v)]; exact hv
      rw [if_neg hv, hψ D hD v w hu]
  have heq : ∀ w : ℂ, 1 < w.re → L w = DirichletCharacter.LFunction χ w := by
    intro w hw
    have h1 := hLf.euler w hw
    rw [hfac w, RH.OpenAIERH.primeEquiv.hasProd_iff] at h1
    rw [h1.unique (DirichletCharacter.LSeries_eulerProduct_hasProd χ hw),
      DirichletCharacter.LFunction_eq_LSeries χ hw]
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  have hLχ : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ (DirichletCharacter.LFunction χ) z := fun z hz =>
    DifferentiableOn.analyticAt (fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w
      (Or.inl hw)).differentiableWithinAt) (isOpen_compl_singleton.mem_nhds hz)
  have hmer : MeromorphicOn (L - DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := fun z hz =>
    (hLf.nf.meromorphicOn z (Set.mem_univ z)).sub (hLχ z hz).meromorphicAt
  have htop2 : meromorphicOrderAt (L - DirichletCharacter.LFunction χ) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with w hw
    simp [heq w hw]
  have htops : meromorphicOrderAt (L - DirichletCharacter.LFunction χ) s = ⊤ := by
    by_contra hne'
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hs1
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) hne' htop2
  have hev : L =ᶠ[𝓝[≠] s] DirichletCharacter.LFunction χ := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htops] with w hw
    exact sub_eq_zero.1 hw
  obtain ⟨hLa, hLne⟩ := hreg s h0 h1 hne
  have hLs : L s = DirichletCharacter.LFunction χ s :=
    tendsto_nhds_unique ((hLa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      ((hLχ s hs1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact hLne (hLs.trans hz)

/-! ## From the Dirichlet `L`-functions to OpenAI's Hecke `L`-functions over `ℚ` -/

/-- `1 − c q^{−s} ≠ 0` for `‖c‖ ≤ 1`, an integer `q > 1` and `Re s > 0`. -/
theorem one_sub_mul_cpow_ne_zero {c : ℂ} (hc : ‖c‖ ≤ 1) {q : ℕ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    1 - c * (q : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : c * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
  have hlt : (q : ℝ) ^ (-s).re < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) (by simpa using hs)
  have h2 : ‖c * (q : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    exact (mul_le_of_le_one_left (by positivity) hc).trans_lt hlt
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- `s ↦ 1 − c q^{−s}` is entire for `q ≠ 0`. -/
theorem analyticAt_one_sub_mul_cpow (c : ℂ) {q : ℕ} (hq : q ≠ 0) (x : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => 1 - c * (q : ℂ) ^ (-s)) x := by
  have h : AnalyticAt ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) x :=
    analyticAt_const.cpow analyticAt_id.neg (Complex.natCast_mem_slitPlane.2 hq)
  exact analyticAt_const.sub (analyticAt_const.mul h)

/-- Mathlib's `L(χ, ·)` is meromorphic at every point: analytic off `1`, and `(s − 1)⁻¹` times the entire
`LFunctionTrivChar₁` near `1` for the trivial character. -/
theorem meromorphicAt_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℂ) :
    MeromorphicAt (DirichletCharacter.LFunction χ) x := by
  rcases eq_or_ne x 1 with rfl | hx
  · rcases eq_or_ne χ 1 with rfl | hχ
    · have hA : AnalyticAt ℂ (DirichletCharacter.LFunctionTrivChar₁ N) 1 :=
        (DirichletCharacter.differentiable_LFunctionTrivChar₁ N).analyticAt 1
      have hB : AnalyticAt ℂ (fun s : ℂ => s - 1) 1 := analyticAt_id.sub analyticAt_const
      refine (hA.meromorphicAt.div hB.meromorphicAt).congr ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : s ≠ 1 := hs
      have hs' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
      simp only [Pi.div_apply, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_div_cancel_left₀ _ hs'
    · exact ((DirichletCharacter.differentiable_LFunction hχ).analyticAt 1).meromorphicAt
  · exact (DifferentiableOn.analyticAt (fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w
      (Or.inl hw)).differentiableWithinAt) (isOpen_compl_singleton.mem_nhds hx)).meromorphicAt

/-- The finite correction `(1 − α q^{−s}) / (1 − β q^{−s})` of an Euler factor. -/
def corrFactor (α β : ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  (1 - α * (q : ℂ) ^ (-s)) / (1 - β * (q : ℂ) ^ (-s))

/-- **`DirichletCriticalLine` gives OpenAI's Hecke statement over `ℚ`.** For every finite-order Hecke character `ψ` of
`ℚ`, with `D = heckeEulerDen ψ` (grh-compact's coefficients) and every finite `S`, the normal form of
`L(χ, s) · ∏_{v ∈ T} corrFactor` is an OpenAI `L`-function, analytic in the open strip, with no zero or pole off the
critical line there. On the path: Dirichlet GRH reaches OpenAI's Hecke node at `ℚ`; the Euler denominators are
grh-compact's. -/
theorem heckeCriticalStripRat_of_dirichletCriticalLine (h : RH.OpenAIERH.DirichletCriticalLine) :
    HeckeCriticalStripRat := by
  intro ψ
  refine ⟨heckeEulerDen ψ, hasHeckeEulerFactors_heckeEulerDen ψ, fun S => ?_⟩
  obtain ⟨N, hN, χ, hχ⟩ := RH.BilliardBound.dirichlet_of_hecke ψ
  have hfin : {v : FinitePrime ℚ | Ideal.absNorm v.asIdeal ∣ N}.Finite := by
    have := (N.divisors.finite_toSet).preimage (f := fun v : FinitePrime ℚ => Ideal.absNorm v.asIdeal)
      (fun v _ w _ hvw => RH.OpenAIERH.primeEquiv.injective (Subtype.ext hvw))
    refine this.subset fun v hv => ?_
    simpa [Nat.mem_divisors, NeZero.ne N] using hv
  -- the coefficients: grh-compact's `a`, Dirichlet's `b`
  let T : Finset (FinitePrime ℚ) := S ∪ hfin.toFinset
  let a : FinitePrime ℚ → ℂ := heckeCoeff (finPart ψ) (↑S ∪ ramifiedPlaces ψ)
  let b : FinitePrime ℚ → ℂ := fun v => χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N)
  have hq : ∀ v : FinitePrime ℚ, 1 < Ideal.absNorm v.asIdeal := fun v =>
    (RH.OpenAIERH.absNorm_prime v).one_lt
  have hq0 : ∀ v : FinitePrime ℚ, Ideal.absNorm v.asIdeal ≠ 0 := fun v => by have := hq v; omega
  have hna : ∀ v, ‖a v‖ ≤ 1 := norm_heckeCoeff_finPart_le ψ _
  have hnb : ∀ v, ‖b v‖ ≤ 1 := fun v => DirichletCharacter.norm_le_one χ _
  have hab : ∀ v ∉ T, a v = b v := by
    intro v hv
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or] at hv
    have hu : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) := by
      rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (RH.OpenAIERH.absNorm_prime v)]
      exact hv.2
    obtain ⟨hun, hval⟩ := hχ v hu
    have hR : v ∉ (↑S ∪ ramifiedPlaces ψ : Set (FinitePrime ℚ)) := by
      rintro (h' | h')
      · exact hv.1 h'
      · exact h' ((isUnramifiedAt_iff_charUnramifiedAt ψ v).1 hun)
    change heckeCoeff (finPart ψ) (↑S ∪ ramifiedPlaces ψ) v = _
    rw [heckeCoeff_finPart_of_notMem ψ hR]
    exact hval _ (v_uniformizer v)
  -- the correction and the function
  let g : ℂ → ℂ := fun s => ∏ v ∈ T, corrFactor (b v) (a v) (Ideal.absNorm v.asIdeal) s
  let L₀ : ℂ → ℂ := fun s => DirichletCharacter.LFunction χ s * g s
  have hg_an : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ g s := fun s hs =>
    Finset.analyticAt_fun_prod _ fun v _ =>
      (analyticAt_one_sub_mul_cpow (b v) (hq0 v) s).div (analyticAt_one_sub_mul_cpow (a v) (hq0 v) s)
        (one_sub_mul_cpow_ne_zero (hna v) (hq v) hs)
  have hg_ne : ∀ s : ℂ, 0 < s.re → g s ≠ 0 := fun s hs =>
    Finset.prod_ne_zero_iff.2 fun v _ =>
      div_ne_zero (one_sub_mul_cpow_ne_zero (hnb v) (hq v) hs) (one_sub_mul_cpow_ne_zero (hna v) (hq v) hs)
  have hLχ : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ (DirichletCharacter.LFunction χ) z := fun z hz =>
    DifferentiableOn.analyticAt (fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w
      (Or.inl hw)).differentiableWithinAt) (isOpen_compl_singleton.mem_nhds hz)
  have hL₀an : ∀ s : ℂ, 0 < s.re → s ≠ 1 → AnalyticAt ℂ L₀ s := fun s hs hs1 =>
    (hLχ s hs1).mul (hg_an s hs)
  have hL₀m : MeromorphicOn L₀ Set.univ := fun x _ =>
    (meromorphicAt_LFunction χ x).mul (MeromorphicAt.fun_prod fun v _ =>
      (analyticAt_one_sub_mul_cpow (b v) (hq0 v) x).meromorphicAt.div
        (analyticAt_one_sub_mul_cpow (a v) (hq0 v) x).meromorphicAt)
  have hagree : ∀ x, AnalyticAt ℂ L₀ x → toMeromorphicNFOn L₀ Set.univ =ᶠ[𝓝 x] L₀ := fun x hx => by
    have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hL₀m (Set.mem_univ x)
    rwa [toMeromorphicNFAt_eq_self.2 hx.meromorphicNFAt] at h1
  -- the Euler product of `L₀` on `Re s > 1`
  have heuler : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (1 - a v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹) (L₀ s) := by
    intro s hs
    have hs0 : 0 < s.re := by linarith
    have hM : HasProd (fun v : FinitePrime ℚ => (1 - b v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹)
        (DirichletCharacter.LFunction χ s) := by
      have := (RH.OpenAIERH.primeEquiv.hasProd_iff
        (f := fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-s))⁻¹)).2
        (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs)
      rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at this
      exact this
    have hh : HasProd (fun v => corrFactor (b v) (a v) (Ideal.absNorm v.asIdeal) s) (g s) :=
      hasProd_prod_of_ne_finset_one fun v hv => by
        rw [corrFactor, hab v hv, div_self (one_sub_mul_cpow_ne_zero (hnb v) (hq v) hs0)]
    have hfun : (fun v => (1 - a v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹) =
        fun v => (1 - b v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ *
          corrFactor (b v) (a v) (Ideal.absNorm v.asIdeal) s := by
      funext v
      rw [corrFactor, div_eq_mul_inv, inv_mul_cancel_left₀ (one_sub_mul_cpow_ne_zero (hnb v) (hq v) hs0)]
    rw [hfun]
    exact hM.mul hh
  refine ⟨toMeromorphicNFOn L₀ Set.univ, ⟨meromorphicNFOn_toMeromorphicNFOn _ _, fun s hs => ?_, fun s hs => ?_⟩,
    fun s h0 h1 => ?_, fun s h0 h1 hhalf => ?_⟩
  · -- the Euler product
    have hs0 : 0 < s.re := by linarith
    have hs1 : s ≠ 1 := fun e => by rw [e] at hs; norm_num at hs
    rw [(hagree s (hL₀an s hs0 hs1)).eq_of_nhds]
    convert heuler s hs using 1
    funext v
    split_ifs with hv
    · change (1 : ℂ) = (1 - heckeCoeff (finPart ψ) (↑S ∪ ramifiedPlaces ψ) v * _)⁻¹
      rw [heckeCoeff_of_mem _ (Or.inl hv), zero_mul, sub_zero, inv_one]
    · change (heckeEulerDen ψ v s)⁻¹ = (1 - heckeCoeff (finPart ψ) (↑S ∪ ramifiedPlaces ψ) v * _)⁻¹
      rw [heckeEulerDen, heckeCoeff_union_of_notMem _ hv]
  · -- no zero right of `1`
    have hs0 : 0 < s.re := by linarith
    have hs1 : s ≠ 1 := fun e => by rw [e] at hs; norm_num at hs
    rw [(hagree s (hL₀an s hs0 hs1)).eq_of_nhds]
    exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hs.le) (hg_ne s hs0)
  · -- analytic in the strip
    have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
    exact (hL₀an s h0 hs1).congr (hagree s (hL₀an s h0 hs1)).symm
  · -- regular off the line
    have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
    refine ⟨(hL₀an s h0 hs1).congr (hagree s (hL₀an s h0 hs1)).symm, ?_⟩
    rw [(hagree s (hL₀an s h0 hs1)).eq_of_nhds]
    exact mul_ne_zero (fun hz => hhalf (h N χ s h0 h1 hz)) (hg_ne s h0)

/-- **OpenAI's Hecke statement over `ℚ` is Dirichlet GRH**: `HeckeCriticalStripRat ↔ DirichletCriticalLine`. On the
path: the two forms of the strip statement over `ℚ`, OpenAI's idèlic one and Mathlib's Dirichlet one, are one open
input. -/
theorem heckeCriticalStripRat_iff_dirichletCriticalLine :
    HeckeCriticalStripRat ↔ RH.OpenAIERH.DirichletCriticalLine :=
  ⟨fun hH => dirichletCriticalLine_of_heckeCriticalStripRat hH RH.BilliardBound.heckeOfDirichlet,
    heckeCriticalStripRat_of_dirichletCriticalLine⟩

/-- **grh-compact's GRH gives OpenAI's Hecke statement over `ℚ`**: `HeckeCriticalStripRat` from
`RH.ProofStitch.dirichletCriticalLine_of_alpoge` (`New.grh`). On the path: Alpöge's proof closes OpenAI's Hecke node at
`ℚ` through Dirichlet GRH. -/
theorem heckeCriticalStripRat_grhCompact : HeckeCriticalStripRat :=
  heckeCriticalStripRat_of_dirichletCriticalLine RH.ProofStitch.dirichletCriticalLine_of_alpoge

end RH.HeckeEulerStitch
