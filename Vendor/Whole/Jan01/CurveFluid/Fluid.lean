import Vendor.Whole.Jan01.CurveFluid.Eigen
import Vendor.Whole.Jan01.FrictionJoin.Networks

/-!
# One curve, one set of speeds, one fluid at every prime: the viscosity at `ℓ` is `(ℓ + 1)/#E(𝔽_ℓ)`

**In plain words.** The gas of `RH.Friction` (join 809): quanta sit on the supersingular points of characteristic `p`, run along a line
with speed `c · u(x)` at the point `x`, and hop by the Hecke walk of the prime `ℓ` at the rate `r`. Its slow mode is a shear wave with a
viscosity (`RH.Friction.kinetic_limit`). For a curve `E` of conductor `p`, at a level with one wave, there is **one** choice of speeds `u`
that is an eigenfunction of the walk of **every** prime `ℓ ≠ p`, and then the viscosity of the `ℓ`-gas is
`(c²/r) ⟨u²⟩ · (ℓ + 1)/#E(𝔽_ℓ)` (`curve_fluid`). The mean `⟨u²⟩ = Σ u(x)²/w(x) / Σ 1/w(x)` (weights `1/w(x)`, `w` the width of the
point) does not depend on `ℓ`. So **one curve is one fluid seen at every prime**, thicker at the primes where the curve has few points,
thinner where it has many, and Ramanujan's bound (Hasse's, here) keeps it within `(ℓ + 1)/(√ℓ ± 1)²`.

**The product over the primes** (`viscosity_product`): for any finite set `S` of primes `ℓ ≠ p`,
`Π_{ℓ∈S} η_ℓ = Π_{ℓ∈S} (1 + 1/ℓ) / Π_{ℓ∈S} (#E(𝔽_ℓ)/ℓ)`, `η_ℓ` the viscosity at `ℓ` over `(c²/r)⟨u²⟩`. The denominator is the product
of Birch and Swinnerton-Dyer's first form; the numerator is elementary (Mertens: it grows like `(6e^γ/π²) log x` over the primes up to `x`,
not proved here).

**What it teaches.** The speeds are the curve and the primes are the fluids: the friction at `ℓ` is the reciprocal of the density of
points of the curve mod `ℓ` (relative to `ℓ + 1`), so the Euler product of the curve is, prime by prime, a product of frictions.

**Triviality check.** `viscosity_product` is algebra once `curve_fluid` is known: `(ℓ + 1)/N = (1 + 1/ℓ)/(N/ℓ)`. What carries content
is `curve_fluid`: that the same `u` works at every `ℓ` and that its eigenvalue at `ℓ` is the curve's `a_ℓ` (`curve_speeds`:
Jacquet–Langlands from the tree and OpenAI's modularity), and that the number in the formula is the decay rate of the slow mode
(`RH.Friction.kinetic_limit`, used through `family_eigen`).

**What it is not.** Not the growth of the product: that `Π_{ℓ ≤ x} #E(𝔽_ℓ)/ℓ ~ C (log x)^r` is Birch and Swinnerton-Dyer's original
conjecture, stronger than the rank statement and not in the tree; `Rank.lean` states what the tree does give. The line, the speed `c` and
the rate `r` are put in by hand, as in join 809.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveFluid

open CongruenceSubgroup ModularCurve Matrix YangMills RH.Friction Finset

/-- A real eigenvector from a complex one, for an integer matrix and a real eigenvalue. -/
theorem real_eigen {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) (v : ι → ℂ) (a : ℝ)
    (h : (M.map (Int.cast : ℤ → ℂ)) *ᵥ v = (a : ℂ) • v) :
    (∀ i, ∑ j, (M i j : ℝ) * (v j).re = a * (v i).re) ∧ (∀ i, ∑ j, (M i j : ℝ) * (v j).im = a * (v i).im) := by
  have hi : ∀ i, ∑ j, (M i j : ℂ) * v j = a * v i := fun i => by
    have := congrFun h i
    simpa [Matrix.mulVec, dotProduct] using this
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := congrArg Complex.re (hi i)
    simpa [Complex.re_sum] using this
  · have := congrArg Complex.im (hi i)
    simpa [Complex.im_sum] using this

/-- From an eigenvector of `B` of sum zero, an eigenvector of the walk (`Bᵀ` with the masses) of mass-sum zero: divide by the masses. -/
theorem walk_eigen {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (M : Matrix ι ι ℤ) (hc : ∀ i j, (F.count i j : ℤ) = M j i)
    (w : ι → ℝ) (a : ℝ) (hw : ∀ i, ∑ j, (M i j : ℝ) * w j = a * w i) :
    ∀ i, ∑ j, (F.count i j : ℝ) * (w j / F.mass j) = a * (w i / F.mass i) := by
  intro i
  have hm := F.mass_pos i
  have key : ∀ j, (F.count i j : ℝ) * (w j / F.mass j) = (M i j : ℝ) * w j / F.mass i := by
    intro j
    have hb := F.balance i j
    have hmj := F.mass_pos j
    have hcji : (F.count j i : ℝ) = (M i j : ℝ) := by exact_mod_cast hc j i
    rw [hcji] at hb
    field_simp
    linear_combination w j * hb
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.sum_div, hw i]
  ring

/-- The mean of the squared speed for the walk of a family is `Σ m u² / Σ m`: the masses only. -/
theorem meanSq_eq {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (u : ι → ℝ) :
    meanSq F.walk u = (∑ i, F.mass i * u i ^ 2) / ∑ i, F.mass i := by
  simp only [meanSq, Walk.ip, Walk.total, sq]
  rfl

/-- **One curve, one fluid at every prime.** At a prime level `p` with one wave and for every elliptic curve `E` of conductor `p`: one
real speed `u ≠ 0` on the supersingular points such that, for every prime `ℓ ≠ p`, on the supersingular network of `ℓ` (Ramanujan's
family of `RH.FltInputs.ramanujan_every_level`) the gas with speeds `u` has one echo `ψ`, `E` has points mod `ℓ`, and the viscosity is
`(c²/r) · (Σ u²/w / Σ 1/w) · (ℓ + 1)/#E(𝔽_ℓ)`. -/
theorem curve_fluid (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (hE : PrimeConductor E p)
    (hdim : Module.finrank ℂ (CuspForm (Gamma0 p) 2) = 1)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    ∃ u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ, u ≠ 0 ∧
      ∀ (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
        (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
        (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral),
        ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
          F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
          (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧ F.Ramanujan ∧ 0 < pts E ℓ ∧
          ∃ ψ, Echo F.walk u ψ ∧ (∀ χ, Echo F.walk u χ → χ = ψ) ∧ ∀ r c : ℝ,
            viscosity F.walk r c u ψ = c ^ 2 / r *
              ((∑ i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), u i ^ 2 / (placeWidthChar p 1 i.1 : ℝ)) /
                ∑ i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), 1 / (placeWidthChar p 1 i.1 : ℝ)) *
              ((((ℓ : ℕ) : ℝ) + 1) / pts E ℓ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv0, hsum, hv⟩ := curve_speeds E hp hE hdim A hA
  set wd : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ := fun i => (placeWidthChar p 1 i.1 : ℝ) with hwd
  -- the real or the imaginary part of `v`
  have hre_im : (fun i => (v i).re) ≠ 0 ∨ (fun i => (v i).im) ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext fun i => Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  obtain ⟨w, hw0, hwsum, hweig⟩ : ∃ w : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ, w ≠ 0 ∧ ∑ i, w i = 0 ∧
      ∀ ℓ : RH.BrandtCommute.Good p, ∀ i, ∑ j, ((RH.BrandtCommute.B (IsLocalRing.ResidueField A) p ℓ) i j : ℝ) * w j =
        (((ℓ.1 : ℕ) : ℝ) + 1 - pts E ⟨ℓ.1, ℓ.2.1⟩) * w i := by
    have hv' : ∀ ℓ : RH.BrandtCommute.Good p, ((RH.BrandtCommute.B (IsLocalRing.ResidueField A) p ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v =
        ((((ℓ.1 : ℕ) : ℝ) + 1 - pts E ⟨ℓ.1, ℓ.2.1⟩ : ℝ) : ℂ) • v := fun ℓ => by rw [hv ℓ]; push_cast; rfl
    rcases hre_im with h | h
    · refine ⟨_, h, ?_, fun ℓ => (real_eigen _ v _ (hv' ℓ)).1⟩
      have := congrArg Complex.re hsum
      simpa [Complex.re_sum] using this
    · refine ⟨_, h, ?_, fun ℓ => (real_eigen _ v _ (hv' ℓ)).2⟩
      have := congrArg Complex.im hsum
      simpa [Complex.im_sum] using this
  -- the widths are positive: read them off the network of any one prime
  have hwd0 : ∀ i, 0 < wd i := by
    obtain ⟨ℓ₀, hℓ₀, hℓ₀p⟩ := Nat.exists_infinite_primes (p + 1)
    haveI : NeZero ((⟨ℓ₀, hℓ₀p⟩ : Nat.Primes) : ℕ) := ⟨hℓ₀p.ne_zero⟩
    obtain ⟨F, -, -, hm, -⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ⟨ℓ₀, hℓ₀p⟩ (by show ℓ₀ ≠ p; omega)
      (heckeAlphaCIntegral_unconditional _ 1 _) (heckeBetaCIntegral_unconditional _ 1 _)
    intro i
    have := F.mass_pos i
    rw [hm i] at this
    exact one_div_pos.1 this
  set u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ := fun i => w i * wd i with hu
  have hu0 : u ≠ 0 := by
    intro h
    apply hw0
    funext i
    have := congrFun h i
    simp only [hu, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_right (hwd0 i).ne'
  haveI : Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hu0 (funext fun i => (h.false i).elim)
  refine ⟨u, hu0, fun ℓ hℓp _ hαc hβc => ?_⟩
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have hℓg : (ℓ : ℕ).Prime ∧ (ℓ : ℕ) ≠ p := ⟨ℓ.2, hℓp⟩
  have hB := hweig ⟨ℓ, hℓg⟩
  have hcB : ∀ i j, (F.count i j : ℤ) = RH.BrandtCommute.B (IsLocalRing.ResidueField A) p ⟨ℓ, hℓg⟩ j i := hc
  have hmu : ∀ i, w i / F.mass i = u i := fun i => by rw [hm i, div_div_eq_mul_div, div_one]
  have heig := walk_eigen F _ hcB w _ hB
  simp only [hmu] at heig
  have hsum0 : ∑ i, F.mass i * u i = 0 := by
    rw [← hwsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hmu i]
    field_simp [(F.mass_pos i).ne']
  have h2 : 2 ≤ F.q := hq ▸ ℓ.2.two_le
  have hmix := family_mixes hR h2
  have hpts : (pts E ℓ : ℝ) ≠ 0 := by
    intro h0
    apply hu0
    refine hmix u hsum0 ?_
    have e : F.walk.step u = u := funext fun i => by
      have hq1 : (F.q : ℝ) + 1 ≠ 0 := by positivity
      rw [walk_step, heig i, h0, hq, sub_zero, mul_div_cancel_left₀ _ (by rw [← hq]; exact hq1)]
    rw [loss_ip, e, sub_self]
  obtain ⟨ψ, h1, h3⟩ := family_eigen (F := F) hsum0 (lam := ((ℓ : ℕ) : ℝ) + 1 - pts E ℓ)
    (fun h => hpts (by rw [hq] at h; linarith)) (fun i => by rw [heig i])
  obtain ⟨ψ', -, huniq⟩ := exists_echo F.walk hmix hsum0
  refine ⟨F, hq, hc, hm, hR, Nat.pos_of_ne_zero (fun h => hpts (by exact_mod_cast h)), ψ, h1,
    fun χ hχ => (huniq χ hχ).trans (huniq ψ h1).symm, fun r c => ?_⟩
  rw [h3, meanSq_eq, hq]
  congr 2
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [hm i]; ring
    · exact Finset.sum_congr rfl fun i _ => by rw [hm i]
  · ring_nf

/-- **The product of the viscosities is the product of Birch and Swinnerton-Dyer, up to the elementary product**: for any finite set of
primes, `Π (ℓ + 1)/N_ℓ = Π (1 + 1/ℓ) / Π (N_ℓ/ℓ)`. Algebra. -/
theorem viscosity_product (S : Finset Nat.Primes) (N : Nat.Primes → ℕ) (hN : ∀ ℓ ∈ S, 0 < N ℓ) :
    ∏ ℓ ∈ S, ((((ℓ : ℕ) : ℝ) + 1) / N ℓ) = (∏ ℓ ∈ S, (1 + 1 / ((ℓ : ℕ) : ℝ))) / ∏ ℓ ∈ S, ((N ℓ : ℝ) / (ℓ : ℕ)) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  have h1 : ((ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ℓ.2.ne_zero
  have h2 : (N ℓ : ℝ) ≠ 0 := by exact_mod_cast (hN ℓ hℓ).ne'
  field_simp

end RH.CurveFluid

#print axioms RH.CurveFluid.curve_fluid
#print axioms RH.CurveFluid.viscosity_product
