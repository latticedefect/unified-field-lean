import Vendor.Whole.Dec27.SyntheticRR.ArtinBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# OpenAI's Artin order is the order of Alpöge's Artin `L`-function, for every representation; every block of the Artin
# operator (2026-12-27)

Tom, 2026-12-27: "why not join it", "we have apoge artin as well", on the non-abelian blocks of `ArtinHP`.

**The Euler factors.** For `K/ℚ` Galois, `ρ` a finite-dimensional representation of `Gal(K/ℚ)` and `j : K → ℚ̄`, OpenAI's
`Factors` of `inflate ρ j` give at their canonical prolongation of each finite place `v` the factor
`det(1 − p^{−s} F | W)^{−1}`, `W` the invariants of the inertia group of `Gal(ℚ̄/ℚ)` at `v`, `F` arithmetic Frobenius. OpenAI's
`LocalGlobal.lean` restricts both to the prime `v.over j` of `𝓞 K`: the global inertia maps **onto** the finite inertia
group (`FPlace.map_inertia`), and the restricted Frobenius is an arithmetic Frobenius there (`quotient_arithFrob_spec`). So
`W` is Alpöge's `inertiaInvariants ρ Q` and the factor is an Alpöge `IsEulerFactor` of `ρ` at `v` (`euler_alpoge`).

**The order.** With those factors Alpöge's ERH (`RH.AlpogePortTargets.artinERH`) gives an entire `f`, every zero right of
`0` on the line, with `∏_v P_v(p^{−s})^{−1} = f(s)/(s − 1)^m` on `Re s > 1`. OpenAI's `ξ` is entire and equals
`(s(s − 1))^a Γ_D(s) L_D(s)` there, so `ξ(s)(s − 1)^m = (s(s − 1))^a Γ_D(s) f(s)` on `Re s > 0`, and **`Artin.order ρ s = ord_s f`
in the strip, for every `ρ`** (`order_eq_alpoge`).

**Every block.** For an irreducible character `ψ` of `Gal(K/ℚ)` realised by `ρ`, OpenAI's multiplicity is that order
(`mult_eq_order`), so the `ψ`-block of the Artin Hilbert–Pólya operator of `K` is in ordinate-preserving bijection with
(zeros of `f` in the strip) `× Fin d × Fin d`, `d = ψ(1)` (`psiBlock_equiv`); relabelling intertwines the generators, and the
block's eigenvalues are the `t` with `f(½ + it) = 0` (**`psiBlock_eq_alpoge_sac`**, outright from OpenAI's proof). The
operator of `K` is the sum over `ψ` of `ψ(1)²` copies of the operator of Alpöge's `L(ρ_ψ, s)`.
-/

open Filter Topology NumberField IsDedekindDomain
open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Alpoge.ArtinHolomorphy.ArtinLSeries

namespace RH.SyntheticRR.ArtinAlpoge

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

section Euler

variable (ρ : Representation ℂ Gal(K/ℚ) V) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

/-- `j` with the algebra structure of `AlgebraicClosure ℚ` that OpenAI's `GalAbs.quotient` and `FPlace.over` use. -/
noncomputable def jb : @AlgHom ℚ K (AlgebraicClosure ℚ) _ _ _ _ (AlgebraicClosure.instAlgebra ℚ) :=
  ⟨j.toRingHom, fun r => by simp only [RingHom.toFun_eq_coe, eq_ratCast, map_ratCast]⟩

theorem jb_apply (x : K) : jb j x = j x := rfl

/-- The restriction in `inflate` is OpenAI's `GalAbs.quotient`. -/
theorem restrictNormal_eq_quotient (g : BSDSpec.Artin.G ℚ) :
    (letI := j.toRingHom.toAlgebra; AlgEquiv.restrictNormalHom K g) = GalAbs.quotient (jb j) g := by
  letI := j.toRingHom.toAlgebra
  apply AlgEquiv.ext
  intro x
  apply j.injective
  show j (AlgEquiv.restrictNormalHom K g x) = jb j (GalAbs.quotient (jb j) g x)
  rw [GalAbs.quotient_apply]
  exact AlgEquiv.restrictNormal_commutes g K x

theorem inflate_apply (g : BSDSpec.Artin.G ℚ) :
    BSDSpec.Artin.inflate ρ j g = ρ (GalAbs.quotient (jb j) g) := by
  unfold BSDSpec.Artin.inflate
  rw [← restrictNormal_eq_quotient]
  rfl

/-- **Every Euler factor of OpenAI's `Factors` is an Alpöge Euler factor**: at the prime `v.over j` of `𝓞 K`, with the
restricted arithmetic Frobenius, on the invariants of the finite inertia group. -/
theorem euler_alpoge (D : BSDSpec.Artin.Factors (BSDSpec.Artin.inflate ρ j)) (v : FPlace ℚ) :
    ∃ P : ℂ → ℂ, IsEulerFactor ρ v.toPrime P ∧
      ∀ s : ℂ, D.finite v.toPrime s = (P ((Ideal.absNorm v.toPrime.asIdeal : ℂ) ^ (-s)))⁻¹ := by
  letI : Places K := Places.canonical K
  obtain ⟨W, F, hW, hF, he⟩ :=
    D.euler (ArtinBridge.prolonged v) v.arithFrob (ArtinBridge.prolonged_arithmetic v)
  set Q := (v.over (jb j)).asIdeal with hQ
  have hWeq : W = inertiaInvariants ρ Q := by
    ext x
    rw [hW, inertiaInvariants, Representation.mem_invariants]
    constructor
    · intro h τ
      have hτ : (τ : Gal(K/ℚ)) ∈ v.inertia.map (GalAbs.quotient (jb j)).toMonoidHom := by
        rw [FPlace.map_inertia]; exact τ.2
      obtain ⟨g, hg, hgτ⟩ := hτ
      have := h g ((ArtinBridge.prolonged_inertia v g).mpr hg)
      rw [inflate_apply] at this
      show ρ (τ : Gal(K/ℚ)) x = x
      rw [← hgτ]
      exact this
    · intro h g hg
      rw [inflate_apply]
      have hmem : GalAbs.quotient (jb j) g ∈ Q.inertia Gal(K/ℚ) := by
        have : GalAbs.quotient (jb j) g ∈ v.inertia.map (GalAbs.quotient (jb j)).toMonoidHom :=
          ⟨g, (ArtinBridge.prolonged_inertia v g).mp hg, rfl⟩
        rw [FPlace.map_inertia] at this
        exact this
      exact h ⟨_, hmem⟩
  subst hWeq
  refine ⟨fun z => LinearMap.det (1 - z • F), ⟨Q, (v.over (jb j)).toPrime.isPrime, ?_, GalAbs.quotient (jb j) v.arithFrob,
    ?_, F, fun x => by rw [hF x, inflate_apply], fun z => rfl⟩, fun s => he s⟩
  · have h1 := FPlace.asIdeal_below (w := v.over (jb j)) (K := ℚ)
    rw [FPlace.below_over] at h1
    exact h1.symm
  · intro x
    have h := (FPlace.isArithFrobAt_iff (v.over (jb j)) (GalAbs.quotient (jb j) v.arithFrob)).mp
      (FPlace.quotient_arithFrob_spec v (jb j)) x
    rw [FPlace.below_over, FPlace.q_eq, Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
    exact h

end Euler

/-! ## OpenAI's Artin order is the order of Alpöge's Artin function -/

/-- `Γ_D` is differentiable on `Re s > 0`. -/
theorem differentiableAt_Gamma {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (BSDSpec.Artin.G ℚ) W} (D : BSDSpec.Artin.Factors ρ) {t : ℂ} (ht : 0 < t.re) :
    DifferentiableAt ℂ (BSDSpec.Artin.Gamma D) t := by
  unfold BSDSpec.Artin.Gamma
  have h1 := ArtinBridge.differentiableAt_Gammaℝ ht
  have h2 : DifferentiableAt ℂ (fun t => Complex.Gammaℝ (t + 1)) t :=
    (ArtinBridge.differentiableAt_Gammaℝ (by simp; linarith)).comp t (differentiableAt_id.add_const 1)
  exact (h1.pow _).mul (h2.pow _)

theorem Gamma_ne_zero {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (BSDSpec.Artin.G ℚ) W} (D : BSDSpec.Artin.Factors ρ) {t : ℂ} (ht : 0 < t.re) :
    BSDSpec.Artin.Gamma D t ≠ 0 := by
  unfold BSDSpec.Artin.Gamma
  exact mul_ne_zero (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos ht))
    (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)))

/-- **OpenAI's Artin order of `ρ` is the order of Alpöge's Artin function of `ρ`** in the critical strip, for every
finite-dimensional representation `ρ` of `Gal(K/ℚ)`: there are Alpöge Euler factors `P` of `ρ` and an entire `f`, every
zero right of `0` on the line, with `∏_v P_v(p^{−s})^{−1} = f(s)/(s − 1)^m` on `Re s > 1` and `order ρ s = ord_s f`. -/
theorem order_eq_alpoge (ρ : Representation ℂ Gal(K/ℚ) V) :
    ∃ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ) (_ : ∀ v, IsEulerFactor ρ v (P v)) (f : ℂ → ℂ),
      Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        ((BSDSpec.Artin.order ρ s : ℕ) : ℕ∞) = analyticOrderAt f s := by
  classical
  obtain ⟨hH, hO, -⟩ := BSDSpec.Artin.headline
  obtain ⟨⟨j⟩, hO'⟩ := hO K
  obtain ⟨hopen, hord⟩ := hO' V ρ j
  obtain ⟨-, -, hρ⟩ := hH ℚ
  obtain ⟨⟨D⟩, hD⟩ := hρ V (BSDSpec.Artin.inflate ρ j) hopen
  obtain ⟨hprodne, hxi, -⟩ := hD D
  obtain ⟨ξ, hξ, -⟩ := hxi 0
  have hP : ∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P ∧
      ∀ s : ℂ, D.finite v s = (P ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ := by
    intro v
    obtain ⟨P, hP, he⟩ := euler_alpoge ρ j D (FPlace.equivPrime.symm v)
    have hwv : (FPlace.equivPrime.symm v).toPrime = v := FPlace.equivPrime.apply_symm_apply v
    rw [hwv] at hP he
    exact ⟨P, hP, he⟩
  choose P hP hDP using hP
  obtain ⟨f, hf, hfz, hprod⟩ := RH.AlpogePortTargets.artinERH ℚ K V ρ P hP
  refine ⟨P, hP, f, hf, hfz, hprod, fun s hs0 hs1 => ?_⟩
  rw [← hord D 0 ξ hξ s]
  set m := Module.finrank ℂ ρ.invariants
  -- `L_D = f/(s − 1)^m` on `Re s > 1`
  have hL : ∀ t : ℂ, 1 < t.re → BSDSpec.Artin.L D t = f t / (t - 1) ^ m := by
    intro t ht
    have h1 := (hprodne t ht).1
    have hfun : (fun v => D.finite v t) = fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t)))⁻¹ :=
      funext fun v => hDP v t
    rw [hfun] at h1
    exact h1.unique (hprod t ht)
  -- `ξ(t)(t − 1)^m = (t(t − 1))^a Γ_D(t) f(t)` on `Re t > 0`
  set u : ℂ → ℂ := fun t => (t * (t - 1)) ^ BSDSpec.Artin.a (BSDSpec.Artin.inflate ρ j) * BSDSpec.Artin.Gamma D t
    with hu
  have hudiff : ∀ {t : ℂ}, 0 < t.re → DifferentiableAt ℂ u t := fun ht =>
    ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).pow _).mul (differentiableAt_Gamma D ht)
  have hU : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLan : AnalyticOnNhd ℂ (fun t => ξ t * (t - 1) ^ m) {t : ℂ | 0 < t.re} :=
    DifferentiableOn.analyticOnNhd (fun t _ =>
      ((hξ.1 t).mul ((differentiableAt_id.sub_const 1).pow m)).differentiableWithinAt) hU
  have hRan : AnalyticOnNhd ℂ (fun t => u t * f t) {t : ℂ | 0 < t.re} :=
    DifferentiableOn.analyticOnNhd (fun t ht => ((hudiff ht).mul (hf t)).differentiableWithinAt) hU
  have heq : ∀ t : ℂ, 1 < t.re → ξ t * (t - 1) ^ m = u t * f t := by
    intro t ht
    have ht1 : (t - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 fun h => by rw [h] at ht; simp at ht)
    rw [hξ.2 t ht, hL t ht]
    simp only [hu, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    field_simp
  have hEq := hLan.eqOn_of_preconnected_of_eventuallyEq hRan ArtinBridge.isPreconnected_re_pos
    (show (2 : ℂ) ∈ {t : ℂ | 0 < t.re} by simp)
    (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)) fun t ht => heq t ht)
  have hloc : (fun t => ξ t * (t - 1) ^ m) =ᶠ[𝓝 s] fun t => u t * f t :=
    Filter.eventually_of_mem (hU.mem_nhds hs0) fun t ht => hEq ht
  have hξan : AnalyticAt ℂ ξ s := hξ.1.analyticAt s
  have hpan : AnalyticAt ℂ (fun t : ℂ => (t - 1) ^ m) s := (differentiable_id.sub_const 1).pow m |>.analyticAt s
  have huan : AnalyticAt ℂ u s :=
    DifferentiableOn.analyticAt (fun t ht => (hudiff ht).differentiableWithinAt) (hU.mem_nhds hs0)
  have hfan : AnalyticAt ℂ f s := hf.analyticAt s
  have hs1' : s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1
  have hpne : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs1')
  have hune : u s ≠ 0 := by
    have h1 : s * (s - 1) ≠ 0 := mul_ne_zero (fun h => by rw [h] at hs0; simp at hs0) (sub_ne_zero.2 hs1')
    exact mul_ne_zero (pow_ne_zero _ h1) (Gamma_ne_zero D hs0)
  have h1 := analyticOrderAt_congr hloc
  rw [show (fun t => ξ t * (t - 1) ^ m) = ξ * fun t : ℂ => (t - 1) ^ m from rfl,
    show (fun t => u t * f t) = u * f from rfl, analyticOrderAt_mul hξan hpan, analyticOrderAt_mul huan hfan,
    hpan.analyticOrderAt_eq_zero.mpr hpne, huan.analyticOrderAt_eq_zero.mpr hune, add_zero, zero_add] at h1
  exact h1

/-! ## Every block of the Artin operator -/

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

/-- **OpenAI's multiplicity at `ψ` is the Artin order of any irreducible `ρ` with character `ψ`.** -/
theorem mult_eq_order {w : Weights} (hF : Spectral.Formula w K) (ψ : Spectral.Character K)
    (ρ : Representation ℂ Gal(K/ℚ) V) (hirr : ρ.IsIrreducible) (hchar : ρ.character = ψ.fn) (z : ℂ) :
    Spectral.mult ψ z = BSDSpec.Artin.order ρ z :=
  ((hF.multiplicity ψ z).1 V ρ hirr hchar).symm

/-- The `ψ`-block of the Artin index. -/
def psiBlock (M : ∀ φ : Spectral.Character K, Spectral.Model φ) (ψ : Spectral.Character K) :=
  {x : artinIdx M // x.1.1.1 = ψ}

/-- The zeros of `f` in the strip. -/
def zerosF (f : ℂ → ℂ) : Type := {s : ℂ // f s = 0 ∧ 0 < s.re ∧ s.re < 1}

/-- **The `ψ`-block is (zeros of `f`) `× Fin d × Fin d`, ordinates kept**, for any entire `f` whose zeros right of `0` are
on the line and whose order is OpenAI's multiplicity at `ψ` in the strip. -/
theorem psiBlock_equiv (M : ∀ φ : Spectral.Character K, Spectral.Model φ) (ψ : Spectral.Character K) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hfz : ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2)
    (hmult : ∀ s : ℂ, 0 < s.re → s.re < 1 → ((Spectral.mult ψ s : ℕ) : ℕ∞) = analyticOrderAt f s) :
    ∃ e : psiBlock M ψ ≃ zerosF f × Fin (M ψ).d × Fin (M ψ).d, ∀ x, (e x).1.1.im = artinOrd M x.1 := by
  have hcrit : ∀ v : ℝ, (Spectral.critical v).re = 1 / 2 := fun v => by simp [Spectral.critical]
  have hiff : ∀ v : ℝ, Spectral.mult ψ (Spectral.critical v) ≠ 0 ↔ f (Spectral.critical v) = 0 := by
    intro v
    have h := hmult (Spectral.critical v) (by rw [hcrit]; norm_num) (by rw [hcrit]; norm_num)
    rw [← (hf.analyticAt (Spectral.critical v)).analyticOrderAt_ne_zero, ← h]
    exact_mod_cast Iff.rfl
  let g : psiBlock M ψ → zerosF f × Fin (M ψ).d × Fin (M ψ).d := fun x =>
    (⟨Spectral.critical x.1.1.1.2, (hiff _).mp (by have hm := x.1.1.2; rw [x.2] at hm; exact hm),
        by rw [hcrit]; norm_num, by rw [hcrit]; norm_num⟩,
      Fin.cast (congrArg (fun φ => (M φ).d) x.2) x.1.2.1, Fin.cast (congrArg (fun φ => (M φ).d) x.2) x.1.2.2)
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun p => ?_⟩
    · obtain ⟨⟨a, i⟩, ha⟩ := x
      obtain ⟨⟨b, k⟩, hb⟩ := y
      have hv : a.1.2 = b.1.2 := by
        have := congrArg (fun z : zerosF f × Fin (M ψ).d × Fin (M ψ).d => z.1.1.im) hxy
        simpa [g, Spectral.critical] using this
      have hab : a = b := Subtype.ext (Prod.ext (ha.trans hb.symm) hv)
      subst hab
      have h2 := congrArg (fun z : zerosF f × Fin (M ψ).d × Fin (M ψ).d => z.2) hxy
      simp only [g, Prod.mk.injEq] at h2
      have hik : i = k := Prod.ext (Fin.cast_injective _ h2.1) (Fin.cast_injective _ h2.2)
      subst hik
      rfl
    · obtain ⟨s, i, k⟩ := p
      have hline : s.1 = Spectral.critical s.1.im := by
        have := hfz s.1 s.2.2.1 s.2.1
        apply Complex.ext <;> simp [Spectral.critical, this]
      have hm : Spectral.mult ψ (Spectral.critical s.1.im) ≠ 0 := by
        rw [hiff, ← hline]; exact s.2.1
      refine ⟨⟨⟨⟨(ψ, s.1.im), hm⟩, (i, k)⟩, rfl⟩, ?_⟩
      simp only [g]
      refine Prod.ext (Subtype.ext hline.symm) (Prod.ext ?_ ?_) <;> rfl
  exact ⟨Equiv.ofBijective g hg, fun x => by simp [Equiv.ofBijective, g, Spectral.critical, artinOrd]⟩

/-- **Every block of OpenAI's Artin Hilbert–Pólya operator is `ψ(1)²` copies of the operator of Alpöge's Artin
`L`-function.** For `K/ℚ` Galois, an irreducible character `ψ` of `Gal(K/ℚ)` realised by `ρ`, and any models `M`: there
are Alpöge Euler factors of `ρ` and an entire `f` with `∏_v P_v(p^{−s})^{−1} = f(s)/(s − 1)^m` on `Re s > 1`, every zero
right of `0` on the line, an ordinate-preserving bijection of the `ψ`-block with (zeros of `f` in the strip)
`× Fin d × Fin d`, the relabelling a unitary intertwining the generators, and the block's eigenvalues are the `t` with
`f(½ + it) = 0`; outright from OpenAI's proof. -/
theorem psiBlock_eq_alpoge_sac (M : ∀ φ : Spectral.Character K, Spectral.Model φ) (ψ : Spectral.Character K)
    (ρ : Representation ℂ Gal(K/ℚ) V) (hirr : ρ.IsIrreducible) (hchar : ρ.character = ψ.fn) :
    ∃ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ) (_ : ∀ v, IsEulerFactor ρ v (P v)) (f : ℂ → ℂ),
      Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) ∧
      ∃ e : psiBlock M ψ ≃ zerosF f × Fin (M ψ).d × Fin (M ψ).d,
        (∀ x, (e x).1.1.im = artinOrd M x.1) ∧
        Function.Bijective (ArtinBridge.reindex e) ∧ (∀ g, ‖ArtinBridge.reindex e g‖ = ‖g‖) ∧
        (∀ g : (Generic.gGen fun p : zerosF f × Fin (M ψ).d × Fin (M ψ).d => p.1.1.im).domain,
          ∃ hg : ArtinBridge.reindex e (g : Generic.HI _) ∈
              (Generic.gGen fun x : psiBlock M ψ => artinOrd M x.1).domain,
            (Generic.gGen (fun x : psiBlock M ψ => artinOrd M x.1) ⟨_, hg⟩ : Generic.HI _) =
              ArtinBridge.reindex e (Generic.gGen (fun p : zerosF f × Fin (M ψ).d × Fin (M ψ).d => p.1.1.im) g :
                Generic.HI _)) ∧
        ∀ t : ℝ, Generic.GIsEigenvalue (fun x : psiBlock M ψ => artinOrd M x.1) t ↔
          f (1 / 2 + (t : ℂ) * Complex.I) = 0 := by
  obtain ⟨w, A, hA⟩ := OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.result
  have hF := hA.energy K
  obtain ⟨P, hP, f, hf, hfz, hprod, hord⟩ := order_eq_alpoge ρ
  have hmult : ∀ s : ℂ, 0 < s.re → s.re < 1 → ((Spectral.mult ψ s : ℕ) : ℕ∞) = analyticOrderAt f s :=
    fun s h0 h1 => by rw [mult_eq_order hF ψ ρ hirr hchar s]; exact hord s h0 h1
  obtain ⟨e, he⟩ := psiBlock_equiv M ψ hf hfz hmult
  refine ⟨P, hP, f, hf, hfz, hprod, e, he, ArtinBridge.reindex_bijective e, ArtinBridge.norm_reindex e,
    fun g => ArtinBridge.reindex_gGen e _ _ he g, fun t => ?_⟩
  have hd : 0 < (M ψ).d := model_d_pos ψ (M ψ)
  rw [Generic.gIsEigenvalue_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hline : (e x).1.1 = 1 / 2 + ((e x).1.1.im : ℂ) * Complex.I := by
      have := hfz _ (e x).1.2.2.1 (e x).1.2.1
      apply Complex.ext <;> simp [this]
    rw [← he x, ← hline]
    exact (e x).1.2.1
  · intro h
    refine ⟨e.symm (⟨_, h, by simp, by simp; norm_num⟩, ⟨0, hd⟩, ⟨0, hd⟩), ?_⟩
    rw [← he, Equiv.apply_symm_apply]
    simp

end RH.SyntheticRR.ArtinAlpoge
