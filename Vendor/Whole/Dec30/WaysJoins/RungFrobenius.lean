import Vendor.Whole.Dec30.WaysJoins.RungEigen
import Vendor.Whole.Dec30.OneRule.Rule
import Vendor.Nov02.DLadderFour

/-!
# The number of a prime rung is a trace of Frobenius

Tom, 2026-12-30: "the split is frobius around the circle", "that how anything moves", "prove if its not".

* **`prime_split`** (nothing assumed): on the rung of an odd prime `p`, in every direction `n`, waves of the law at `1 + s q²`, `s` going to `s₀`, have `|s₀| = |N(p)/4| / (p (p + 1)) · split3 n`.
* **`rung_galois`**: for every prime `ℓ` there is a continuous representation of the Galois group of `ℚ` on a plane over `ℚ̄_ℓ` in which, at all but finitely many `p`, every Frobenius element at `p` has the characteristic polynomial `X² − (N(p)/4) X + p⁵`: the trace `N(p)/4` and the determinant `p⁵`.
* **`rung_circle`**: at every odd prime that polynomial has a root `α`, not real, with `|α|² = p⁵`, and `N(p)/4 = α + ᾱ`: a turn, by the one rule `x² = P x − Q` (`RH.OneRule.turn`) with `P = N(p)/4`, `Q = p⁵`. `rung_bound`: `|N(p)| ≤ 8 p^{5/2}`.
* **`split_is_frobenius`**: the first and the third put together: `|s₀| = |α + ᾱ| / (p (p + 1)) · split3 n`, with one `α` for the rung.
* `rung_isEigenform` (nothing assumed): `η(2z)¹²` is an eigenform in constantterm/gln's sense. `four_prime` (nothing assumed): a prime rung has `8 (p + 1)` sites of the square grid.

**What these rest on.** `rung_bound`, `rung_circle`, `split_is_frobenius` take `EigenformRepresentation` and `RepresentationRamanujan`, `rung_galois` takes `LanglandsGroup` and `EigenformRepresentation` (`GLnGalois/Statement.lean`): consequences, with conjuncts dropped, of the accepted Lean of constantterm/gln, named here and not built here.

**What it teaches.** The splitting is what is seen of a turn. At all but finitely many primes the two eigenvalues of Frobenius are `α` and `ᾱ`, of size `p^{5/2}`; the splitting sees the size of their sum, `2 p^{5/2} |cos θ|`. In the words of `RH.OneRule`, Frobenius here is on the side `P² < 4Q`, where a root turns.

**Followed.** `RH.GLnGalois`: `heckeT_eq_smul`, `isUnit_lowerRight`, `isEigenform_levelTwo` (`LevelTwo.lean`), `polynomial_coeff_one`, `deligneDelta_of_compatible` (`Representation.lean`), here at level 4 and weight 6, and with the whole characteristic polynomial. The same pattern: `shell_frobenius` (`Dec29/ThroatNodes/GaloisThroat.lean`), `isEigenform_of_rel` (`Dec29/DimensionVelocity/DeligneMoments.lean`).
**Triviality check.** `rung_galois` and `rung_circle` are the general theorems at one eigenform; the work is `rung_eigenform`.
**Not shown.** That the law of an odd prime rung has waves at `1 + s q²` at all (they are there in the numbers, on the rungs 3 to 13, at both signs). The primes left out in `rung_galois`. The sign of `N(p)` in the motion.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.WaysJoins

open CongruenceSubgroup ModularFormClass Filter Topology
open UpperHalfPlane hiding I
open scoped MatrixGroups
open RH.EichlerLink (IsNormalizedEigenformWt)
open RH.GLnWaves (Kind IsEigenform)
open RH.GLnGalois

/-! ## 1. The form in constantterm/gln's sense -/

theorem odd_prime {p : ℕ} (hp : p.Prime) (h : Odd p) : ¬ p ∣ 4 := fun d => by
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from d))
  subst this; exact absurd h (by decide)

variable {g : CuspForm (Gamma0 4) (((4 : ℕ) : ℤ) + 2)}

/-- `T_p g = (N(p)/4) g` as functions on the upper half plane. -/
theorem heckeT_rung (hg : ∀ m, qCoeff g m = rungNum m / 4) {p : ℕ} (hp : p.Prime) (hp4 : ¬ p ∣ 4) (τ : ℍ) : ModularForm.heckeT (((4 : ℕ) : ℤ) + 2) p g τ = qCoeff g p * g τ := by
  have : Fact (IsCusp OnePoint.infty G4) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_period⟩
  have hcoeff : ∀ m : ℕ, (qExpansion 1 (CuspForm.heckeTLin (((4 : ℕ) : ℤ) + 2) hp hp4 g)).coeff m = qCoeff g p * qCoeff g m := fun m => by
    have h1 := UpperHalfPlane.qCoeff_heckeT (SlashInvariantFormClass.periodic_comp_ofComplex g one_period) (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) (((4 : ℕ) : ℤ) + 2) hp.ne_zero m
    rw [CuspForm.coe_heckeTLin_apply]
    exact h1.trans (hecke_rung g hg hp hp4 m)
  have h1 := ModularForm.hasSum_qExpansion one_pos (f := CuspForm.heckeTLin (((4 : ℕ) : ℤ) + 2) hp hp4 g) one_period τ
  have h2 := (ModularForm.hasSum_qExpansion one_pos (f := g) one_period τ).mul_left (qCoeff g p)
  simp only [hcoeff, mul_assoc] at h1
  exact h1.unique h2

theorem lowerRight_four {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) : IsUnit ((γ 1 1 : ℤ) : ZMod 4) := by
  have h1 : ((γ 1 0 : ℤ) : ZMod 4) = 0 := Gamma0_mem.1 hγ
  have h2 : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have h3 := congrArg (Int.cast : ℤ → ZMod 4) h2
  push_cast at h3
  rw [h1, mul_zero, sub_zero] at h3
  exact IsUnit.of_mul_eq_one_right _ h3

/-- **The form of the rungs is an eigenform in constantterm/gln's sense**, of weight 6, level 4 and trivial character. -/
theorem rung_isEigenform (hg : ∀ m, qCoeff g m = rungNum m / 4) : IsEigenform (.hol 5) (1 : DirichletCharacter ℂ 4) g (fun p => qCoeff g p / (√(p : ℝ) : ℂ) ^ 5) where
  pos := by norm_num
  form := by
    refine ⟨exists_restrict (Subgroup.map_mono (Gamma1_in_Gamma0 4)) (by norm_num) g, fun γ hγ z => ?_⟩
    rw [MulChar.one_apply (lowerRight_four hγ), one_mul]
    have h1 := SlashInvariantForm.slash_action_eqn g (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, hγ, rfl⟩
    have h2 := (ModularForm.slash_action_eq'_iff (((4 : ℕ) : ℤ) + 2) (⇑g) γ z).mp (congrFun h1 z)
    have he : ∀ w : ℂ, w ^ (((4 : ℕ) : ℤ) + 2) = w ^ (5 + 1) := fun w => by
      rw [show (((4 : ℕ) : ℤ) + 2) = ((5 + 1 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact h2.trans (by rw [he])
  ne h0 := by
    have h1 : qCoeff g 1 = 1 := by rw [hg, rung_one]; norm_num
    rw [qCoeff, h0, qExpansion_zero] at h1
    simp at h1
  eigen p hp hp4 := by
    funext z
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hu : IsUnit ((p : ℕ) : ZMod 4) := (ZMod.isUnit_iff_coprime p 4).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hp4)
    have e1 : (ofComplex ((p : ℂ) * z) : ℍ) = ModularForm.heckeDiagMatrix p • z := by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hp0 z.im_pos), ModularForm.coe_heckeDiagMatrix_smul hp.ne_zero]
    have e2 : ∀ j : ℕ, (ofComplex (((z : ℂ) + j) / p) : ℍ) = ModularForm.heckeMatrix p j • z := fun j => by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa [Complex.div_natCast_im] using div_pos z.im_pos hp0), ModularForm.coe_heckeMatrix_smul hp.ne_zero]
    have h1 := heckeT_rung hg hp hp4 z
    rw [ModularForm.heckeT_apply _ hp.ne_zero] at h1
    rw [RH.GLnWaves.hecke, MulChar.one_apply hu, one_mul, e1]
    simp only [e2, Kind.k, Pi.smul_apply, smul_eq_mul]
    rw [show ((5 : ℕ) : ℤ) + 1 - 1 = ((5 : ℕ) : ℤ) by ring, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, ← h1, show (((4 : ℕ) : ℤ) + 2 - 1) = ((5 : ℕ) : ℤ) by norm_num, zpow_natCast]
    congr 1
    rw [div_eq_inv_mul, add_comm]

/-! ## 2. The circle -/

/-- **Deligne's bound on every prime rung**: `|N(p)| ≤ 8 p^{5/2}`, on constantterm/gln's theorems. -/
theorem rung_bound (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) (ho : Odd p) : |(rungNum p : ℝ)| ≤ 8 * √(p : ℝ) ^ 5 := by
  obtain ⟨g, -, hg⟩ := rung_cusp
  have h := eigenvalue_le_two hR hT (rung_isEigenform hg) hp (odd_prime hp ho)
  have hs : (0 : ℝ) < √(p : ℝ) ^ 5 := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)) _
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hs, hg, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_intCast] at h
  linarith

/-- **On every prime rung the number is the shadow of a point on a circle.** For every odd prime `p` there is `α`, not real, with `|α|² = p⁵` and `α + ᾱ = N(p)/4`: a turn, by the one rule `x² = P x − Q` with `P = N(p)/4` and `Q = p⁵` (`RH.OneRule.turn`). -/
theorem rung_circle (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ α : ℂ, α.im ≠ 0 ∧ Complex.normSq α = (p : ℝ) ^ 5 ∧ α + (starRingEnd ℂ) α = rungNum p / 4 ∧ α ^ 2 - (rungNum p / 4 : ℂ) * α + (p : ℂ) ^ 5 = 0 := by
  have b := rung_bound hR hT hp ho
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have s2 : (√(p : ℝ) ^ 5) ^ 2 = (p : ℝ) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt p0.le]
  have le : (rungNum p : ℝ) ^ 2 ≤ 64 * (p : ℝ) ^ 5 := by
    rw [← sq_abs, ← s2]; nlinarith [abs_nonneg (rungNum p : ℝ), pow_nonneg (Real.sqrt_nonneg (p : ℝ)) 5]
  -- `64 p⁵` is not a square
  have ne : (rungNum p : ℝ) ^ 2 ≠ 64 * (p : ℝ) ^ 5 := fun e => by
    have e : (rungNum p).natAbs ^ 2 = 64 * p ^ 5 := by
      have : (rungNum p) ^ 2 = 64 * (p : ℤ) ^ 5 := by exact_mod_cast e
      have h : (((rungNum p).natAbs ^ 2 : ℕ) : ℤ) = ((64 * p ^ 5 : ℕ) : ℤ) := by push_cast; rw [sq_abs]; exact this
      exact_mod_cast h
    have f := congrArg (fun n => n.factorization p) e
    have h64 : (64 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun d => odd_prime hp ho ((hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 from d)).trans (by norm_num))
    simp only [Nat.factorization_pow, Nat.factorization_mul (show (64 : ℕ) ≠ 0 by norm_num) (pow_ne_zero 5 hp.ne_zero), Finsupp.smul_apply, Finsupp.add_apply, h64, hp.factorization_self, smul_eq_mul] at f
    omega
  have lt : ((rungNum p : ℝ) / 4) ^ 2 < 4 * (p : ℝ) ^ 5 := by have := lt_of_le_of_ne le ne; linarith [show ((rungNum p : ℝ) / 4) ^ 2 = (rungNum p : ℝ) ^ 2 / 16 by ring]
  obtain ⟨α, β, -, hs, hm⟩ := two_pair ((rungNum p : ℂ) / 4) ((p : ℂ) ^ 5)
  have root : α ^ 2 - (((rungNum p : ℝ) / 4 : ℝ) : ℂ) * α + (((p : ℝ) ^ 5 : ℝ) : ℂ) = 0 := by
    push_cast; rw [← hs, ← hm]; ring
  obtain ⟨i, -, n, s⟩ := RH.OneRule.turn lt root
  exact ⟨α, i, n, by rw [s]; push_cast; rfl, by push_cast at root; exact root⟩

/-! ## 3. Frobenius -/

/-- The Frobenius polynomial of weight 5 of two numbers with the product 1. -/
theorem poly_five {a : RamanujanSelberg.Pl ℚ → Multiset ℂ} {v : RamanujanSelberg.Pl ℚ} {p : ℕ} (hp : p.Prime) (hv : Ideal.absNorm v.asIdeal = p) {t : ℂ} (ha : ∃ α β : ℂ, a v = {α, β} ∧ α + β = t / (√(p : ℝ) : ℂ) ^ 5 ∧ α * β = 1) :
    GeneralLinearForms.MainStatements₂.Recip.polynomial a 5 v = Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C ((p : ℂ) ^ 5) := by
  obtain ⟨α, β, h, hs, hm⟩ := ha
  have hq : RamanujanSelberg.q v = (p : ℝ) := by rw [RamanujanSelberg.q, hv]
  have hs0 : (√(p : ℝ) : ℂ) ^ 5 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne')
  have s2 : (√(p : ℝ) : ℂ) ^ 2 = p := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  have e1 : (√(p : ℝ) : ℂ) ^ 5 * (α + β) = t := by rw [hs, mul_div_cancel₀ _ hs0]
  have e2 : (√(p : ℝ) : ℂ) ^ 5 * α * ((√(p : ℝ) : ℂ) ^ 5 * β) = (p : ℂ) ^ 5 := by rw [← s2]; linear_combination ((√(p : ℝ) : ℂ) ^ 10) * hm
  rw [← e1, ← e2, GeneralLinearForms.MainStatements₂.Recip.polynomial, h, hq]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Polynomial.C_mul, Polynomial.C_add]
  ring

/-- **The numbers of the rungs are traces of Frobenius.** For every prime `ℓ` there is a continuous representation `ρ` of the Galois group of `ℚ` on a plane over `ℚ̄_ℓ` such that, at all but finitely many primes `p`, every Frobenius element at `p` has the characteristic polynomial `X² − (N(p)/4) X + p⁵`; so its trace is `N(p)/4` and its determinant `p⁵`. On constantterm/gln's theorems. -/
theorem rung_galois (hG : LanglandsGroup) (hR : EigenformRepresentation) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ), Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
      ∀ p, p.Prime → p ∉ S → ∀ σ, RH.GluedGenus.IsFrobeniusAt σ p →
        (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).charpoly = Polynomial.X ^ 2 - Polynomial.C ((rungNum p : PadicAlgCl ℓ) / 4) * Polynomial.X + Polynomial.C ((p : PadicAlgCl ℓ) ^ 5) ∧
        Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = (rungNum p : PadicAlgCl ℓ) / 4 ∧ (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = (p : PadicAlgCl ℓ) ^ 5 := by
  obtain ⟨g, -, hg⟩ := rung_cusp
  obtain ⟨M, ψ, g', b, e, η, hS⟩ := hR _ _ _ _ _ (rung_isEigenform hg)
  obtain ⟨σ₀, hn, he, hv⟩ := hS.representation
  obtain ⟨E, f, hE, hf, hr⟩ := (compatible_of_cuspidal hG hn 5 fun τ => by simpa [kindS] using he τ).2
  let μ : E →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl ℓ)).toRingHom
  obtain ⟨r, hrv⟩ := hr ℓ μ
  have hfin : {v : RamanujanSelberg.Pl ℚ | ¬ ((f v).map E.subtype = GeneralLinearForms.MainStatements₂.Recip.polynomial σ₀.roots 5 v ∧ GeneralLinearForms.MainStatements₂.HasPolynomial r v ((f v).map μ))}.Finite := (hf.and hrv)
  refine ⟨r.toMonoidHom, insert 2 (hfin.toFinset.image fun v => Ideal.absNorm v.asIdeal), Units.continuous_val.comp r.continuous_toFun, fun p hp hpS σ hσ => ?_⟩
  have p2 : p ≠ 2 := fun h => hpS (Finset.mem_insert.2 (Or.inl h))
  have ho : ¬ p ∣ 4 := odd_prime hp (hp.odd_of_ne_two p2)
  obtain ⟨v, hpv, hpn⟩ := exists_place hp
  have hgood : (f v).map E.subtype = GeneralLinearForms.MainStatements₂.Recip.polynomial σ₀.roots 5 v ∧ GeneralLinearForms.MainStatements₂.HasPolynomial r v ((f v).map μ) := by
    by_contra hbad
    exact hpS (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨v, hfin.mem_toFinset.2 hbad, hpn⟩))
  obtain ⟨𝔓, h𝔓, hover, hfrob⟩ := exists_prime_of_isFrobeniusAt hp hσ hpv hpn
  have hchar := (hgood.2 𝔓 h𝔓 hover σ).2 hfrob
  -- the two roots at `p`; the character is trivial, so their product is 1
  have hab : ∃ α β : ℂ, σ₀.roots v = {α, β} ∧ α + β = ((rungNum p : ℂ) / 4) / (√(p : ℝ) : ℂ) ^ 5 ∧ α * β = 1 := by
    obtain ⟨α, β, h, hs, hm⟩ := two_pair (b p) (ψ p)
    have hψ : ψ p = 1 := by
      obtain ⟨hM, hc⟩ := hS.character
      have u4 : IsUnit ((p : ℕ) : ZMod 4) := (ZMod.isUnit_iff_coprime p 4).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 ho)
      have c := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hM u4.unit
      rw [hc, MulChar.one_apply u4.unit.isUnit, IsUnit.unit_spec, ZMod.cast_natCast hM] at c
      exact c.symm
    rw [hψ] at hm
    have hα : α ≠ 0 := left_ne_zero_of_mul (hm ▸ one_ne_zero)
    have hβ : β ≠ 0 := right_ne_zero_of_mul (hm ▸ one_ne_zero)
    refine ⟨α, β, ?_, ?_, hm⟩
    · rw [(hv v).1, hpn, RH.GLnWaves.roots, h, Multiset.filter_eq_self.2 (by simp [hα, hβ])]
    · rw [hs, ← hS.eigenvalues p hp ho, hg]
  have hE1 : f v = Polynomial.X ^ 2 - Polynomial.C ((rungNum p : E) / 4) * Polynomial.X + Polynomial.C ((p : E) ^ 5) := by
    apply Polynomial.map_injective E.subtype E.subtype.injective
    rw [hgood.1, poly_five hp hpn hab]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_div₀, map_intCast, map_ofNat, map_pow, map_natCast, Polynomial.map_natCast]
  have cp : (r σ).val.charpoly = Polynomial.X ^ 2 - Polynomial.C ((rungNum p : PadicAlgCl ℓ) / 4) * Polynomial.X + Polynomial.C ((p : PadicAlgCl ℓ) ^ 5) := by
    rw [hchar, hE1]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_div₀, map_intCast, map_ofNat, map_pow, map_natCast, Polynomial.map_natCast]
  refine ⟨cp, ?_, ?_⟩
  · show (r σ).val.trace = _
    rw [Matrix.trace_eq_neg_charpoly_coeff, cp]
    simp only [Fintype.card_fin, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_C]
    norm_num
  · show (r σ).val.det = _
    rw [Matrix.det_eq_sign_charpoly_coeff, cp]
    simp only [Fintype.card_fin, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
    norm_num

/-! ## 4. The splitting -/

/-- Jacobi: a prime rung has `8 (p + 1)` sites of the square grid. -/
theorem four_prime {p : ℕ} (hp : p.Prime) : (four p).card = 8 * (p + 1) := by
  have j := RH.DLadder.Four.jacobi_four_squares_vendored p hp.pos
  have d : ∑ d ∈ p.divisors.filter (fun d => ¬ 4 ∣ d), d = p + 1 := by
    rw [Nat.Prime.divisors hp, Finset.filter_eq_self.2 fun x hx => ?_, Finset.sum_pair hp.one_lt.ne, add_comm]
    rcases Finset.mem_insert.1 hx with rfl | h
    · norm_num
    · rw [Finset.mem_singleton.1 h]; intro d
      have : (4 : ℕ) = 1 ∨ 4 = p := (Nat.dvd_prime hp).1 d
      rcases this with h | h
      · omega
      · rw [← h] at hp; exact absurd hp (by norm_num)
  rw [d] at j; rw [← j, show (four p).card = Nat.card (four p) from (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm]
  refine Nat.card_congr ⟨fun x => ⟨(x.1 0, x.1 1, x.1 2, x.1 3), mem_four.1 x.2⟩, fun v => ⟨![v.1.1, v.1.2.1, v.1.2.2.1, v.1.2.2.2], mem_four.2 v.2⟩, fun x => ?_, fun v => rfl⟩
  ext i; fin_cases i <;> rfl

/-- **The splitting on a prime rung**, with nothing assumed: if waves of the law of the odd prime rung `p` run in the direction `n` at `1 + s q²` with `s` going to `s0`, then `|s0| = |N(p)/4| / (p (p + 1)) · split3 n`. -/
theorem prime_split {p : ℕ} (hp : p.Prime) (ho : Odd p) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {s : ℝ → ℝ} {s0 : ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 s0))
    (w : ∀ᶠ q in 𝓝[>] (0 : ℝ), (rungLaw p ho).Wave (inTime (q * (1 + s q * q ^ 2)) (ray q n))) : |s0| = |(rungNum p : ℝ) / 4| / (p * (p + 1)) * split3 n := by
  have h := rung_split ho hn hs w
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have c0 : 0 ≤ split3 n := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  rw [← abs_of_nonneg c0, ← abs_of_nonneg (show 0 ≤ (p : ℝ) * (p + 1) by positivity), ← abs_div, ← abs_mul]
  refine (sq_eq_sq_iff_abs_eq_abs _ _).1 (h.trans ?_)
  rw [four_prime hp]; push_cast; congr 2
  field_simp; ring

/-- **The splitting on a prime rung is `|α + ᾱ|`, up to its size.** For every odd prime `p` there is one `α`, not real, a root of `x² − (N(p)/4) x + p⁵` (at all but finitely many `p` the characteristic polynomial of Frobenius, `rung_galois`), with `|α|² = p⁵`, such that in every direction waves of the law of the rung at `1 + s q²`, `s` going to `s0`, have `|s0| = |α + ᾱ| / (p (p + 1)) · split3 n`. On constantterm/gln's theorems, which put `α` on the circle. -/
theorem split_is_frobenius (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ α : ℂ, α.im ≠ 0 ∧ Complex.normSq α = (p : ℝ) ^ 5 ∧ α ^ 2 - (rungNum p / 4 : ℂ) * α + (p : ℂ) ^ 5 = 0 ∧
      ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → ∀ (s : ℝ → ℝ) (s0 : ℝ), Tendsto s (𝓝[>] 0) (𝓝 s0) →
        (∀ᶠ q in 𝓝[>] (0 : ℝ), (rungLaw p ho).Wave (inTime (q * (1 + s q * q ^ 2)) (ray q n))) → |s0| = ‖α + (starRingEnd ℂ) α‖ / (p * (p + 1)) * split3 n := by
  obtain ⟨α, i, m, t, e⟩ := rung_circle hR hT hp ho
  refine ⟨α, i, m, e, fun n hn s s0 hs w => ?_⟩
  rw [t, prime_split hp ho hn hs w, abs_div, norm_div, Complex.norm_intCast]; norm_num

end RH.WaysJoins
