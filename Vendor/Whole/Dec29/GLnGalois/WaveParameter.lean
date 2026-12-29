import Vendor.Whole.Dec29.GLnGalois.SatoTate

/-!
# Every wave of the billiard is a representation of one Langlands group

Tom, 2026-12-29: "go for it.. don't they have langlands as well".

The tree's open list asks, for the waves, for "a group that contains the wave's angles". constantterm/gln's Langlands group `L` is one (on
`LanglandsGroup`, `EigenformRepresentation`, `RepresentationRamanujan`, hypotheses here, `Statement.lean`):

* `one_group`: one `L` for every wave. Each wave `ψ` is an irreducible unitary representation `ρ_ψ` of `L` on `ℂ²`. At almost every prime
  `p` its Frobenius elements have eigenvalues `e^{± iθ_p}`, where `λ_p = 2√p cos θ_p` (`HasSystem ρ (wavePhases lam)`). At infinity its
  exponents are `± i Im s`, the wave's energy (`HasExponents`).
* `energy_at_infinity` (no hypothesis): an element of the Weil group of `ℝ` with value `e^ζ` acts in such a representation with eigenvalues
  `e^{∓ 2i t Re ζ}`. A dilation by `e^ζ` is a phase rotation at frequency `t`, where `s(1 − s) = ¼ + t²`.

So the finite places of the group carry the wave's Hecke angles and the infinite place carries its energy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open RH.BilliardBound RH.PrimeLayer Complex
open RamanujanSelberg GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Params
open RH.GLnWaves (Kind unit)
open scoped ComplexConjugate

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The prime of a place of `ℚ`. -/
def placePrime (v : Pl ℚ) : Nat.Primes := ⟨Ideal.absNorm v.asIdeal, absNorm_prime v⟩

/-- The wave's phases at a place: `{e^{iθ_p}, e^{−iθ_p}}`. -/
def wavePhases (lam : ℕ → ℂ) (v : Pl ℚ) : Multiset ℂ :=
  {exp (satakeAngle lam (placePrime v) * I), exp (-(satakeAngle lam (placePrime v) * I))}

/-- The roots of the wave's Hecke polynomial at `p` are `e^{± iθ_p}`. -/
theorem wave_roots (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {χ : DirichletCharacter ℂ 1}
    {b : ℕ → ℂ} (hb : ∀ p : ℕ, p.Prime → b p = unit lam p) (p : Nat.Primes) :
    RH.GLnWaves.roots χ b p = {exp (satakeAngle lam p * I), exp (-(satakeAngle lam p * I))} := by
  have hbp : b p = exp (satakeAngle lam p * I) + exp (-(satakeAngle lam p * I)) := by
    rw [hb p p.2, unit]
    have hlr : lam (p : ℕ) = ((lam (p : ℕ)).re : ℂ) := Complex.ext rfl (by simp [h.lam_real p.2])
    have hc := coneCoeff_eq_two_cos hcone p
    rw [coneCoeff] at hc
    rw [hlr, ← Complex.ofReal_div, hc, ← neg_mul, ← Complex.two_cos]
    push_cast
    rfl
  have hone : exp (satakeAngle lam p * I) * exp (-(satakeAngle lam p * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [RH.GLnWaves.roots, Subsingleton.elim (((p : ℕ) : ℕ) : ZMod 1) 1, map_one, hbp, ← hone, two_eq,
    Multiset.filter_eq_self.2 (by simp [Complex.exp_ne_zero])]

/-- **One Langlands group for every wave of the billiard**, on constantterm/gln's theorems. -/
theorem one_group (hG : LanglandsGroup) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) :
    ∃ L : Langlands, ∀ (ε : ℚ →+* Qbar) (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
      ∃ (d : ℕ) (ρ : UnitaryRep (L.sub ε) d), d = 2 ∧ Simple (fun z => (ρ z).val) ∧ HasSystem ρ (wavePhases lam) ∧
        HasExponents ρ (fun _ => {(s.im : ℂ) * I, -((s.im : ℂ) * I)}) := by
  obtain ⟨L, hL⟩ := hG
  refine ⟨L, fun ε ψ s lam h => ?_⟩
  have hcone := ramanujanPetersson_of_representation hR hT ψ s lam h
  obtain ⟨M, χ, g, b, e, η, hS⟩ := hR _ _ _ _ _ (RH.GLnWaves.isEigenform h)
  obtain ⟨hM, -⟩ := hS.character
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  obtain ⟨σ, hn, he, hv⟩ := hS.representation
  have hroots : σ.roots = wavePhases lam := funext fun v => by
    rw [(hv v).1, wavePhases]
    exact wave_roots h hcone (fun p hp => (hS.eigenvalues p hp fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)).symm) (placePrime v)
  have hexp : σ.exponents = fun _ => {(s.im : ℂ) * I, -((s.im : ℂ) * I)} := funext fun τ => by rw [he τ]; rfl
  obtain ⟨ρ, hsimp, hsys⟩ := (hL ℚ ε).cuspidal σ hn.le
  have hx := (hL ℚ ε).exponents σ σ.n ρ hsys
  rw [hroots] at hsys
  rw [hexp] at hx
  exact ⟨σ.n, ρ, hn, hsimp, hsys, hx⟩

theorem phase_plus (t : ℝ) (ζ : ℂ) : conj ((t : ℂ) * I) * ζ - (t : ℂ) * I * conj ζ = ((-(2 * t * ζ.re) : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp <;> ring

theorem phase_minus (t : ℝ) (ζ : ℂ) : conj (-((t : ℂ) * I)) * ζ - -((t : ℂ) * I) * conj ζ = ((2 * t * ζ.re : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp <;> ring

/-- **The infinite place acts by the energy.** In a representation with exponents `± it` at infinity, an element of the Weil group of `ℝ`
with value `e^ζ` acts with eigenvalues `e^{∓ 2i t Re ζ}`. -/
theorem energy_at_infinity {L : Langlands} {ε : ℚ →+* Qbar} {d : ℕ} {ρ : UnitaryRep (L.sub ε) d} {t : ℝ}
    (h : HasExponents ρ (fun _ => {(t : ℂ) * I, -((t : ℂ) * I)})) (x : L.Z) (w : WeilReal) (ζ : ℂ) (z : L.sub ε)
    (hw : w.1.val = ((exp ζ : ℂ) : Quaternion ℝ)) (hz : L.inf w = x * z * x⁻¹) :
    unitaryMatrixEigenvalues (ρ z) = {exp (((-(2 * t * ζ.re)) : ℝ) * I), exp (((2 * t * ζ.re) : ℝ) * I)} := by
  rw [h x w ζ z hw hz]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [phase_plus, phase_minus]

/-- **The wave's group at both kinds of place**, on constantterm/gln's theorems: one `L`; for each wave a two-dimensional irreducible `ρ`
whose Frobenius at `p` has eigenvalues `e^{± iθ_p}`, and in which a dilation by `e^ζ` at infinity has eigenvalues `e^{∓ 2i t ζ}`, `t = Im s`,
`s(1 − s) = ¼ + t²`. -/
theorem wave_langlands (hG : LanglandsGroup) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) :
    ∃ L : Langlands, ∀ (ε : ℚ →+* Qbar) (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
      RH.SelbergHalf.lap 2 s = 1 / 4 + ((s.im : ℝ) : ℂ) ^ 2 ∧
      ∃ (d : ℕ) (ρ : UnitaryRep (L.sub ε) d), d = 2 ∧ Simple (fun z => (ρ z).val) ∧ HasSystem ρ (wavePhases lam) ∧
        ∀ (x : L.Z) (w : WeilReal) (ζ : ℝ) (z : L.sub ε), w.1.val = ((exp (ζ : ℂ) : ℂ) : Quaternion ℝ) → L.inf w = x * z * x⁻¹ →
          unitaryMatrixEigenvalues (ρ z) = {exp (((-(2 * s.im * ζ)) : ℝ) * I), exp (((2 * s.im * ζ) : ℝ) * I)} := by
  obtain ⟨L, hL⟩ := one_group hG hR hT
  refine ⟨L, fun ε ψ s lam h => ⟨RH.GLnWaves.eigenvalue_eq h, ?_⟩⟩
  obtain ⟨d, ρ, hd, hsimp, hsys, hx⟩ := hL ε ψ s lam h
  refine ⟨d, ρ, hd, hsimp, hsys, fun x w ζ z hw hz => ?_⟩
  have := energy_at_infinity hx x w (ζ : ℂ) z hw hz
  simpa using this

end RH.GLnGalois
