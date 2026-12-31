import Vendor.Whole.Dec31.GLnHasseWeil.Statement
import Vendor.Whole.Dec29.SymPower.SymPower

/-!
# Every symmetric power of an elliptic curve, at every level, over every number field

Tom, 2026-12-31: "join everything". `docs/record/open.md` had: "The symmetric powers of `L(E, s)`, whose Riemann hypothesis OpenAI claimed on 19 December without Lean, are not stated".

* `CurveLike ρ S a`: a continuous `ρ : Gal(F̄/F) → GL₂(ℚ̄_ℓ)`, unramified outside `S`, whose geometric Frobenius at `𝔭 ∉ S` has integer trace `a 𝔭`, determinant `N𝔭`, and `a² ≤ 4 N𝔭`. The dual of the Tate module of an elliptic curve over `F` is one, with `a 𝔭 = N𝔭 + 1 − #E(𝔽_𝔭)`: the trace is in the tree
  (`WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub`, `RH.FrobeniusCount.trace_frobenius_tateModule`), the bound is Hasse's. It is a hypothesis on `ρ` here.
* `symP m a q`: the polynomial `∏_{i ≤ m} (X − αⁱ β^{m−i})`, `α + β = a`, `αβ = q`, with integer coefficients: the characteristic polynomial of the tree's `RH.SymPower.symPow` at the companion matrix.
* **`curve_symPow_hasL`**: on constantterm/gln's theorem, for every `m` the `m`-th symmetric power of `ρ` has an entire completed `L`-function with its Euler product, its functional equation, and **every zero on `Re s = ½`**. **`curve_symPow_zeros`**: the same in short, with no pole for odd `m`.

**What was here.** `RH.GLnGalois.symmetricPower_zeros` has the symmetric powers of classical forms of squarefree level over `ℚ`, and `wave_symmetricPower_zeros`, `delta_symmetricPower_zeros` those of the waves and of `Δ`. New: every level and every number field, from Frobenius at the good primes alone.
-/

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial Matrix RH.SymPower
open scoped ComplexConjugate

namespace RH.GLnHasseWeil

/-! ## The polynomials -/

/-- The companion matrix of `X² − a X + q`. -/
def comp2 (a q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, -q; 1, 0]

theorem comp2_trace (a q : ℤ) : (comp2 a q).trace = a := by simp [comp2, Matrix.trace_fin_two]
theorem comp2_det (a q : ℤ) : (comp2 a q).det = q := by simp [comp2, Matrix.det_fin_two]

/-- The `m`-th symmetric power of `X² − a X + q`. -/
def symP (m : ℕ) (a q : ℤ) : ℤ[X] := (symPow m (comp2 a q)).charpoly

theorem symP_map {L : Type} [Field L] (m : ℕ) (a q : ℤ) (α β : L) (h1 : α + β = a) (h2 : α * β = q) :
    (symP m a q).map (Int.castRingHom L) = ∏ i ∈ Finset.range (m + 1), (X - C (α ^ i * β ^ (m - i))) :=
  charpoly_symPow (Int.castRingHom L) m (comp2 a q) α β (by rw [comp2_trace]; exact h1) (by rw [comp2_det]; exact h2)

/-- The symmetric power of a matrix with trace `a` and determinant `q` has that polynomial. -/
theorem charpoly_sym {L : Type} [Field L] [IsAlgClosed L] (m : ℕ) (a q : ℤ) (g : Matrix (Fin 2) (Fin 2) L) (h1 : g.trace = a) (h2 : g.det = q) : (symPow m g).charpoly = (symP m a q).map (Int.castRingHom L) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 2 - C (a : L) * X + C (q : L)) (by
    rw [show X ^ 2 - C (a : L) * X + C (q : L) = C 1 * X ^ 2 + C (-(a : L)) * X + C (q : L) by rw [C_1, C_neg]; ring, degree_quadratic one_ne_zero]; norm_num)
  have h3 : α ^ 2 - a * α + q = 0 := by simpa [IsRoot] using hα
  have e1 : α + (a - α) = a := by ring
  have e2 : α * (a - α) = q := by linear_combination -h3
  have h4 := charpoly_symPow (RingHom.id L) m g α (a - α) (by rw [e1, h1]; rfl) (by rw [e2, h2]; rfl)
  rw [Polynomial.map_id] at h4
  rw [h4, symP_map m a q α (a - α) e1 e2]

/-- With `a² ≤ 4q` its roots have absolute value `q^{m/2}`. -/
theorem symP_roots {m : ℕ} {a q : ℤ} (hq : 0 ≤ q) (h : a ^ 2 ≤ 4 * q) {z : ℂ} (hz : z ∈ ((symP m a q).map (Int.castRingHom ℂ)).roots) : ‖z‖ = (q : ℝ) ^ ((m : ℝ) / 2) := by
  set b : ℝ := √(4 * q - a ^ 2) with hb
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hb2 : b ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt (sub_nonneg.2 (by exact_mod_cast h))
  set α : ℂ := ⟨a / 2, b / 2⟩ with hα
  have e1 : α + conj α = a := by apply Complex.ext <;> simp [hα]
  have e2 : α * conj α = q := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    have : (a : ℝ) / 2 * (a / 2) + b / 2 * (b / 2) = q := by linear_combination hb2 / 4
    show (((a : ℝ) / 2 * (a / 2) + b / 2 * (b / 2) : ℝ) : ℂ) = q
    rw [this]; norm_cast
  have hn : ‖α‖ = √q := by
    have h3 : ‖α‖ ^ 2 = q := by
      have h4 := congrArg norm e2
      rw [norm_mul, Complex.norm_conj, ← sq] at h4
      rw [h4]; simp [abs_of_nonneg hq']
    rw [← h3, Real.sqrt_sq (norm_nonneg _)]
  rw [symP_map m a q α (conj α) e1 e2] at hz
  have hz' := (mem_roots'.1 hz).2
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz'
  obtain ⟨i, hi, h5⟩ := hz'
  have h6 : z = α ^ i * conj α ^ (m - i) := by simpa [sub_eq_zero] using h5
  have hi' : i + (m - i) = m := by have := Finset.mem_range.1 hi; omega
  rw [h6, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add, hi', hn, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq']
  congr 1; ring

/-! ## The representation -/

variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **A two-dimensional representation with the Frobenius data of an elliptic curve.** -/
structure CurveLike (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ)) (S : Finset (HeightOneSpectrum (𝓞 F))) (a : HeightOneSpectrum (𝓞 F) → ℤ) : Prop where
  continuous : Continuous ρ
  unramified : ∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1
  frobenius : ∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ∀ σ : Gal(AlgebraicClosure F/F),
    (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → (ρ σ⁻¹).val.trace = (a 𝔭 : PadicAlgCl ℓ) ∧ (ρ σ⁻¹).val.det = ((Ideal.absNorm 𝔭.asIdeal : ℤ) : PadicAlgCl ℓ)
  hasse : ∀ 𝔭 ∉ S, a 𝔭 ^ 2 ≤ 4 * (Ideal.absNorm 𝔭.asIdeal : ℤ)

variable {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ)} {S : Finset (HeightOneSpectrum (𝓞 F))} {a : HeightOneSpectrum (𝓞 F) → ℤ}

/-- **Every symmetric power of an elliptic curve has its completed `L`-function, with every zero on the line**, on constantterm/gln's theorem. -/
theorem curve_symPow_hasL (h : HasseWeilWithTrueFactors) (hρ : CurveLike ρ S a) (ι : PadicAlgCl ℓ →+* ℂ) (m : ℕ) : HasL ι m (m + 1) ((symPowGL m).comp ρ) := by
  refine hasL_of h (algebraMap ℚ (PadicAlgCl ℓ)) ι m (m + 1) _ S (fun 𝔭 => (symP m (a 𝔭) (Ideal.absNorm 𝔭.asIdeal : ℤ)).map (Int.castRingHom ℚ)) ((continuous_symPowGL m).comp hρ.continuous) (fun 𝔭 h𝔭 𝔓 h1 h2 => ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩) (fun 𝔭 _ n => ?_) fun 𝔭 h𝔭 e α hα => ?_
  · rw [MonoidHom.comp_apply, hρ.unramified 𝔭 h𝔭 𝔓 h1 h2 σ hσ, map_one]
  · obtain ⟨h3, h4⟩ := hρ.frobenius 𝔭 h𝔭 𝔓 h1 h2 σ hσ
    rw [Polynomial.map_map, RingHom.eq_intCast' ((algebraMap ℚ (PadicAlgCl ℓ)).comp (Int.castRingHom ℚ))]
    exact charpoly_sym m _ _ _ h3 h4
  · rw [coeff_map]; exact isIntegral_algebraMap (R := ℤ) (A := ℚ)
  · rw [Polynomial.map_map, RingHom.eq_intCast' (e.comp (Int.castRingHom ℚ))] at hα
    have := symP_roots (Int.natCast_nonneg _) (hρ.hasse 𝔭 h𝔭) hα
    rwa [Int.cast_natCast] at this

/-- **In short**: an entire function with the functional equation and every zero on `Re s = ½`, equal on `Re s > 1` to the Euler product of the `m`-th symmetric power times its Gamma and conductor factors and `(s(s − 1))^k`, with `k = 0` for odd `m`. -/
theorem curve_symPow_zeros (h : HasseWeilWithTrueFactors) (hρ : CurveLike ρ S a) (ι : PadicAlgCl ℓ →+* ℂ) (m : ℕ) : ∃ (ξ : ℂ → ℂ) (ε : ℂ) (k : ℕ), Differentiable ℂ ξ ∧ ‖ε‖ = 1 ∧
    (∀ s, ξ s = ε * conj (ξ (1 - conj s))) ∧ (∀ s, ξ s = 0 → s.re = 1 / 2) ∧ (Odd m → k = 0) := by
  obtain ⟨_, _, _, _, k, ε, ξ, _, _, _, _, h1, h2, _, h3, h4, h5, _⟩ := curve_symPow_hasL h hρ ι m
  exact ⟨ξ, ε, k, h2, h1, h3, h4, h5⟩

end RH.GLnHasseWeil

end

#print axioms RH.GLnHasseWeil.charpoly_sym
#print axioms RH.GLnHasseWeil.symP_roots
#print axioms RH.GLnHasseWeil.curve_symPow_hasL
#print axioms RH.GLnHasseWeil.curve_symPow_zeros
