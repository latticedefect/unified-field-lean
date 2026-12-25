import Vendor.Whole.Dec25.InputJoins.ArtinSeedRoots
import Vendor.Whole.Dec13.AlpogeStatements.ArtinHolomorphy
import Vendor.Whole.Dec12.VonKoch.FFVonKoch
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaRungs
import Vendor.Whole.Dec24.AlpogePortTargets.ArtinDedekind

/-!
# D3: an Artin representation is a rung on the unit circle with no photon

Alpöge's Euler factor of an Artin representation (`Alpoge.ArtinHolomorphy.ArtinLSeries.IsEulerFactor`,
`Vendor/Whole/Dec13/AlpogeStatements/ArtinHolomorphy.lean:36`, the statement Alpöge's `ArtinHolomorphy.Statement` is about,
proved in the tree as `RH.AlpogePortTargets.artinHolomorphy`, `Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean`)
is `P z = det (1 − z A)` with `A` the Frobenius `ρ σ` on the inertia invariants at a prime `Q` over `v`.

Since `Gal(L/K)` is finite, `σ` has finite order `n`, so `A ^ n = 1` and, by `RH.InputJoins.ArtinSeed.finiteOrder_rung`
(`ArtinSeedRoots.lean`), `P z = ∏ (1 − α z)` over `dim` roots of unity.

In dimension two at a prime where `ρ` is unramified: `P z = 1 − (α + β) z + α β z²`, the rung's Hecke polynomial in the
variable `z = N(v)^(−s)`, with Satake pair `α = satake 1 θ`, `β = satake 1 θ'` (`RH.ShtukaRungs.satake`,
`Vendor/Whole/Dec13/ShtukaRungs/ShtukaRungs.lean:117`, at `q = 1`: weight zero) and `θ, θ'` rational multiples of `2π`.
Every rung value `RH.FFVonKoch.rung α β m = α^m + β^m` (`Vendor/Whole/Dec12/VonKoch/FFVonKoch.lean:67`) has modulus at
most `2`: the Ramanujan bound at weight zero, with nothing assumed. There is no photon: the photon of a rung at `q > 1` has
roots `{1, q}` (`RH.ShtukaRungs.photon_hecke_poly`), and no `α, β` is a natural number `q > 1`.

Used by name: `Alpoge.ArtinHolomorphy.ArtinLSeries.IsEulerFactor`, `inertiaInvariants`; `RH.ShtukaRungs.satake`;
`RH.FFVonKoch.rung`; `RH.InputJoins.ArtinSeed.finiteOrder_rung`. New: `eulerFactor_rung`, `artin_rung_two`, `satake_one`.

Nothing is assumed beyond the data of `IsEulerFactor`: the theorems hold for every Euler factor in Alpöge's sense, so
they apply to the factors in the hypothesis and conclusion of `Alpoge.ArtinHolomorphy.Statement`.
-/

set_option autoImplicit false

namespace RH.InputJoins.ArtinSeed

open NumberField IsDedekindDomain Alpoge.ArtinHolomorphy.ArtinLSeries Module Complex

/-- The rung's Satake point at `q = 1` is `e^{iθ}`. -/
theorem satake_one (θ : ℝ) : RH.ShtukaRungs.satake 1 θ = exp ((θ : ℂ) * I) := by
  apply Complex.ext <;> simp [RH.ShtukaRungs.satake, Complex.exp_re, Complex.exp_im]

private theorem rat_phase_satake (a : ℚ) :
    exp (2 * Real.pi * I * (a : ℂ)) = RH.ShtukaRungs.satake 1 (2 * Real.pi * (a : ℝ)) := by
  rw [satake_one]
  congr 1
  push_cast
  ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Every Artin Euler factor is a product over roots of unity.** For every Euler factor `P` of `ρ` at `v` in Alpöge's
sense there are a prime `Q` over `v` and a multiset of `dim V^{I_Q}` complex numbers, each of modulus `1` and of the form
`satake 1 (2π a)` with `a` rational, such that `P z = ∏ (1 − α z)`. -/
theorem eulerFactor_rung (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) {P : ℂ → ℂ}
    (hP : IsEulerFactor ρ v P) :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
      ∃ s : Multiset ℂ, Multiset.card s = finrank ℂ (inertiaInvariants ρ Q) ∧
        (∀ α ∈ s, ‖α‖ = 1 ∧ ∃ a : ℚ, α = RH.ShtukaRungs.satake 1 (2 * Real.pi * (a : ℝ))) ∧
        ∀ z : ℂ, P z = (s.map fun α => 1 - α * z).prod := by
  obtain ⟨Q, hQ, hQv, σ, -, A, hA, hPA⟩ := hP
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hn : 0 < orderOf σ := hfin.orderOf_pos
  have hpow : ∀ k : ℕ, ∀ x, ((A ^ k) x : V) = ρ (σ ^ k) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, hA, ih, pow_succ', map_mul, Module.End.mul_apply]
  have hAn : A ^ orderOf σ = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [hpow, pow_orderOf_eq_one, map_one]
    rfl
  obtain ⟨s, hs, hroots, hdet⟩ := finiteOrder_rung A hn hAn
  refine ⟨Q, hQ, hQv, s, hs, fun α hα => ⟨(hroots α hα).2.1, ?_⟩, fun z => by rw [hPA, hdet]⟩
  obtain ⟨a, ha⟩ := (hroots α hα).2.2
  exact ⟨a, ha.trans (rat_phase_satake a)⟩

/-- **D3. A two-dimensional Artin representation is a rung with no photon, Ramanujan with nothing assumed.** Let `ρ` be
a representation of `Gal(L/K)` on a complex space of dimension `2`, unramified at `v` (trivial inertia at every prime
over `v`), and `P` an Euler factor of `ρ` at `v` in Alpöge's sense. Then
`P z = 1 − (α + β) z + α β z²` with Satake pair `α = satake 1 (2π a)`, `β = satake 1 (2π b)`, `a, b` rational;
`|α| = |β| = |α β| = 1`; `|α + β| ≤ 2` and every rung value `|α^m + β^m| ≤ 2`; and neither root is a natural number
`q > 1` (no photon). -/
theorem artin_rung_two (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (hV : finrank ℂ V = 2)
    (hur : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal →
      inertiaInvariants ρ Q = ⊤)
    {P : ℂ → ℂ} (hP : IsEulerFactor ρ v P) :
    ∃ α β : ℂ, (∀ z : ℂ, P z = 1 - (α + β) * z + α * β * z ^ 2) ∧
      (∃ a b : ℚ, α = RH.ShtukaRungs.satake 1 (2 * Real.pi * (a : ℝ)) ∧
        β = RH.ShtukaRungs.satake 1 (2 * Real.pi * (b : ℝ))) ∧
      ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖α * β‖ = 1 ∧ ‖α + β‖ ≤ 2 ∧
      (∀ m : ℕ, ‖RH.FFVonKoch.rung α β m‖ ≤ 2) ∧
      (∀ q : ℕ, 1 < q → α ≠ q ∧ β ≠ q) := by
  obtain ⟨Q, hQ, hQv, s, hs, hroots, hPs⟩ := eulerFactor_rung ρ v hP
  have hcard : Multiset.card s = 2 := by
    rw [hs, hur Q hQ hQv, finrank_top, hV]
  obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.1 hcard
  have hα := hroots α (by simp)
  have hβ := hroots β (by simp)
  obtain ⟨a, ha⟩ := hα.2
  obtain ⟨b, hb⟩ := hβ.2
  have nα := hα.1
  have nβ := hβ.1
  refine ⟨α, β, fun z => ?_, ⟨a, b, ha, hb⟩, nα, nβ, by rw [norm_mul, nα, nβ, one_mul], ?_, fun m => ?_,
    fun q hq => ⟨?_, ?_⟩⟩
  · rw [hPs]
    simp
    ring
  · calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ = 2 := by rw [nα, nβ]; norm_num
  · calc ‖RH.FFVonKoch.rung α β m‖ ≤ ‖α ^ m‖ + ‖β ^ m‖ := norm_add_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, nα, nβ]; norm_num
  · rintro rfl
    rw [Complex.norm_natCast] at nα
    exact absurd nα (by exact_mod_cast hq.ne')
  · rintro rfl
    rw [Complex.norm_natCast] at nβ
    exact absurd nβ (by exact_mod_cast hq.ne')

end RH.InputJoins.ArtinSeed

#print axioms RH.InputJoins.ArtinSeed.satake_one
#print axioms RH.InputJoins.ArtinSeed.eulerFactor_rung
#print axioms RH.InputJoins.ArtinSeed.artin_rung_two
#print axioms RH.AlpogePortTargets.artinHolomorphy
