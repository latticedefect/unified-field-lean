import Vendor.Whole.Dec31.WavePowers.PairUnitary
import Vendor.Whole.Dec31.WavePowers.WavePowers

/-!
# The product of two different waves is one wave

Fourth file of `WavePowers`. Two waves of the billiard that are not multiples of each other.

* `exists_free_place`: some prime gives the two waves angles `θ, θ'` with `kθ + lθ' ∉ πℤ` for every small `(k, l) ≠ (0, 0)`. The two waves' links are independent (`distinct_waves_independent`), so the mean over the primes of a function that vanishes exactly at the other primes is an integral over `SU(2)²`, which is positive.
* **`wave_products`**: for all `m, n` there is a cuspidal representation of `GL_{(m+1)(n+1)}` over `ℚ`, unramified at every prime, whose roots at `p` are the products `e^{iθ_p(2k − m)} e^{iθ'_p(2l − n)}`. With `m = n = 1`: `wave_times_wave`, a cusp form on `GL₄`.

On the same four named statements of constantterm/gln as `wave_powers`. For the same wave twice it is false: `ψ ⊗ ψ` contains the trivial representation (`RH.DistinctWaves.sq_lift` with its trace).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WavePowers

open NumberField Filter Matrix Finset MeasureTheory Topology
open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Sato2 (HasMean)
open RH.DistinctWaves RH.SU3Form RH.BilliardBound RH.PrimeLayer
open StatementsV3 (SUN sunHaar)
open YMCentre.Compactified (halfReTr cartan)
open scoped ComplexConjugate

/-! ## 1. Two angles with no small relation -/

/-- The pairs `(k, l) ≠ (0, 0)` with entries at most `M`. -/
def box (M : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).erase (0, 0)

/-- Zero exactly where the angles of the two links have a relation in the box. -/
def relation (M : ℕ) (y : Fin 2 → ℝ) : ℝ := ∏ c ∈ box M, (1 - Real.cos (2 * (c.1 : ℝ) * Real.arccos (y 0) + 2 * (c.2 : ℝ) * Real.arccos (y 1)))

theorem relation_continuous (M : ℕ) : Continuous (relation M) := by
  refine continuous_finsetProd _ fun c _ => continuous_const.sub (Real.continuous_cos.comp ?_)
  exact (continuous_const.mul (Real.continuous_arccos.comp (continuous_apply 0))).add (continuous_const.mul (Real.continuous_arccos.comp (continuous_apply 1)))

theorem relation_nonneg (M : ℕ) (y : Fin 2 → ℝ) : 0 ≤ relation M y := Finset.prod_nonneg fun _ _ => sub_nonneg.2 (Real.cos_le_one _)

theorem eq_exp_of_trace {z : ℂ} {θ : ℝ} (ht : z + conj z = ((2 * Real.cos θ : ℝ) : ℂ)) (hn : z * conj z = 1) : ∃ e : ℤ, |e| = 1 ∧ z = Complex.exp (((e * θ : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [← Complex.two_cos]; push_cast; ring
  have h2 : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
  have h3 : (z - Complex.exp (θ * Complex.I)) * (z - Complex.exp (-θ * Complex.I)) = 0 := by linear_combination -z * h1 + z * ht + h2 - hn
  rcases mul_eq_zero.1 h3 with h | h
  · exact ⟨1, by simp, by rw [sub_eq_zero.1 h]; simp⟩
  · exact ⟨-1, by simp, by rw [sub_eq_zero.1 h]; simp⟩

/-- Where `relation` does not vanish the two links are free of each other. -/
theorem free_of_relation {M : ℕ} {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (hφ : φ ∈ Set.Icc 0 Real.pi) {y : Fin 2 → ℝ} (y0 : y 0 = Real.cos θ) (y1 : y 1 = Real.cos φ) (h : relation M y ≠ 0) {z w : ℂ}
    (tz : z + conj z = ((2 * Real.cos θ : ℝ) : ℂ)) (nz : z * conj z = 1) (tw : w + conj w = ((2 * Real.cos φ : ℝ) : ℂ)) (nw : w * conj w = 1) : Free M z w := by
  obtain ⟨e, he, rfl⟩ := eq_exp_of_trace tz nz
  obtain ⟨f, hf, rfl⟩ := eq_exp_of_trace tw nw
  intro k l hk hl hne heq
  have e0 : e ≠ 0 := fun h => by simp [h] at he
  have f0 : f ≠ 0 := fun h => by simp [h] at hf
  have hmem : (k * e, l * f) ∈ box M := by
    refine Finset.mem_erase.2 ⟨fun h => hne ?_, Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 ?_), Finset.mem_Icc.2 (abs_le.1 ?_)⟩⟩
    · have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      simp only [mul_eq_zero, e0, f0, or_false] at a b
      rw [a, b]
    · show |k * e| ≤ _; rw [abs_mul, he, mul_one]; exact hk
    · show |l * f| ≤ _; rw [abs_mul, hf, mul_one]; exact hl
  refine h (Finset.prod_eq_zero hmem ?_)
  rw [y0, y1, Real.arccos_cos hθ.1 hθ.2, Real.arccos_cos hφ.1 hφ.2, sub_eq_zero]
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add] at heq
  have h4 : ((2 * k : ℤ) : ℂ) * (((e * θ : ℝ) : ℂ) * Complex.I) + ((2 * l : ℤ) : ℂ) * (((f * φ : ℝ) : ℂ) * Complex.I) = ((2 * ((k * e : ℤ) : ℝ) * θ + 2 * ((l * f : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h4] at heq
  have h5 := congrArg Complex.re heq
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h5
  exact h5.symm

/-- Two angles with no relation in the box. -/
theorem relation_cos (M : ℕ) : relation M ![Real.cos (Real.pi / (2 * M + 1) ^ 2), Real.cos (Real.pi / (2 * M + 1))] ≠ 0 := by
  have hD : (1 : ℝ) ≤ 2 * M + 1 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith
  have hD0 : (0 : ℝ) < 2 * M + 1 := by linarith
  have hpi := Real.pi_pos
  have a1 : Real.pi / (2 * M + 1) ^ 2 ≤ Real.pi := div_le_self hpi.le (one_le_pow₀ hD)
  have a2 : Real.pi / (2 * M + 1) ≤ Real.pi := div_le_self hpi.le hD
  refine Finset.prod_ne_zero_iff.2 fun c hc h => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [Real.arccos_cos (by positivity) a1, Real.arccos_cos (by positivity) a2, sub_eq_zero] at h
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h.symm
  obtain ⟨hne, hb⟩ := Finset.mem_erase.1 hc
  obtain ⟨b1, b2⟩ := Finset.mem_product.1 hb
  rw [Finset.mem_Icc] at b1 b2
  have h1 : (n : ℝ) * (2 * M + 1) ^ 2 = c.1 + c.2 * (2 * M + 1) := by
    field_simp at hn
    linear_combination hn
  have h2 : n * (2 * (M : ℤ) + 1) ^ 2 = c.1 + c.2 * (2 * M + 1) := by exact_mod_cast h1
  have hM : (0 : ℤ) ≤ M := Int.natCast_nonneg _
  have n0 : n = 0 := by
    have u1 : n * (2 * (M : ℤ) + 1) ^ 2 < 1 * (2 * (M : ℤ) + 1) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right b2.2 (by linarith : (0 : ℤ) ≤ 2 * M + 1)]
    have u2 : (-1) * (2 * (M : ℤ) + 1) ^ 2 < n * (2 * (M : ℤ) + 1) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right b2.1 (by linarith : (0 : ℤ) ≤ 2 * M + 1)]
    have := lt_of_mul_lt_mul_right u1 (sq_nonneg _)
    have := lt_of_mul_lt_mul_right u2 (sq_nonneg _)
    omega
  rw [n0, zero_mul] at h2
  have c2 : c.2 = 0 := by
    have u1 : c.2 * (2 * (M : ℤ) + 1) < 1 * (2 * (M : ℤ) + 1) := by linarith [b1.1]
    have u2 : (-1) * (2 * (M : ℤ) + 1) < c.2 * (2 * (M : ℤ) + 1) := by linarith [b1.2]
    have := lt_of_mul_lt_mul_right u1 (by linarith : (0 : ℤ) ≤ 2 * M + 1)
    have := lt_of_mul_lt_mul_right u2 (by linarith : (0 : ℤ) ≤ 2 * M + 1)
    omega
  rw [c2, zero_mul, add_zero] at h2
  exact hne (Prod.ext h2.symm c2)

theorem relation_integral_pos (M : ℕ) : 0 < ∫ U : Fin 2 → SUN 2, relation M (fun i => halfReTr (U i)) ∂Measure.pi fun _ => sunHaar 2 := by
  have : (sunHaar 2).IsOpenPosMeasure := by unfold sunHaar; infer_instance
  have hc : Continuous fun U : Fin 2 → SUN 2 => relation M fun i => halfReTr (U i) :=
    (relation_continuous M).comp (continuous_pi fun i => YMCentre.Toy2D.continuous_halfReTr.comp (continuous_apply i))
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun U => relation_nonneg M _) (x := ![cartan (Real.pi / (2 * M + 1) ^ 2), cartan (Real.pi / (2 * M + 1))]) ?_
  have e : (fun i => halfReTr ((![cartan (Real.pi / (2 * M + 1) ^ 2), cartan (Real.pi / (2 * M + 1))] : Fin 2 → SUN 2) i)) = ![Real.cos (Real.pi / (2 * M + 1) ^ 2), Real.cos (Real.pi / (2 * M + 1))] := by
    funext i
    fin_cases i
    · exact YMCentre.Toy2D.halfReTr_cartan _
    · exact YMCentre.Toy2D.halfReTr_cartan _
  show relation M (fun i => halfReTr _) ≠ 0
  rw [e]
  exact relation_cos M

/-! ## 2. A prime where the two waves are free -/

variable {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ}

/-- **Some prime gives two different waves angles with no small relation.** -/
theorem exists_free_place (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂) (hnp : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z)
    (hnp' : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₁ z = c * ψ₂ z) (M : ℕ) : ∃ v : Pl ℚ, relation M ![waveCos lam₁ v, waveCos lam₂ v] ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hd : Distinct ![ψ₁, ψ₂] := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hnp
    · exact hnp'
    · exact absurd rfl hij
  have h := distinct_waves_independent (Ψ := ![ψ₁, ψ₂]) (S := ![s₁, s₂]) (Λ := ![lam₁, lam₂]) hG hF hR hT (fun i => by fin_cases i; exacts [h₁, h₂]) hd (relation_continuous M)
  have e : ∀ v : Pl ℚ, (fun i => waveCos ((![lam₁, lam₂] : Fin 2 → ℕ → ℂ) i) v) = ![waveCos lam₁ v, waveCos lam₂ v] := fun v => by
    funext i; fin_cases i <;> rfl
  simp only [e, hcon, HasMean, Complex.ofReal_zero, finsum_zero, zero_div] at h
  have h0 := tendsto_nhds_unique h tendsto_const_nhds
  exact (relation_integral_pos M).ne' (Complex.ofReal_injective h0)

/-! ## 3. The lift of two forms -/

variable {K : Type} [Field K] [NumberField K] {L : Langlands} {ε : K →+* Qbar}

/-- **The lift of several forms through a representation of the product of their groups**: its trace on the group, and its roots. -/
theorem lift_many (hF : Functoriality) (hR : ReciprocityClauses L K ε) {s k : ℕ} {π : Fin s → CuspidalRep K} {d : Fin s → ℕ} (hd : (fun i => (π i).n) = d) {ρ : ∀ i, UnitaryRep (L.sub ε) (d i)} (hP : ∀ i, L.IsParameter ε {π i} (ρ i))
    (r : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (d i)) k) :
    ∃ P : Isobaric K, (∀ z : L.sub ε, L.χ ε P z = (r fun i => ρ i z).val.trace) ∧
      ∀ v, (∀ i, (π i).conductor v = 0) → ∀ U : ∀ i, ComplexUnitaryGroup₂ (d i), (∀ i, unitaryMatrixEigenvalues (U i) = (π i).roots v) → Satake P v (unitaryMatrixEigenvalues (r U)) := by
  subst hd
  obtain ⟨P, hlift, -⟩ := hF.lift K s k π r
  exact ⟨P, hR.lift s k π r P ρ hlift hP, fun v hv U hU => hlift v U fun i => ⟨by simp [Isobaric.conductor, hv i], by rw [roots_single, hU i]⟩⟩

/-! ## 4. The product -/

/-- The roots at a place of the product of two symmetric powers: all products of the roots. -/
def productPhases (m n : ℕ) (lam₁ lam₂ : ℕ → ℂ) (v : Pl ℚ) : Multiset ℂ := (powerPhases m lam₁ v).bind fun x => (powerPhases n lam₂ v).map fun y => x * y

/-- **For two different waves of the billiard, `Sym^m` of one times `Sym^n` of the other is one cusp form on `GL_{(m+1)(n+1)}`**, unramified at every prime. On constantterm/gln's theorems. -/
theorem wave_products (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂) (hnp : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z)
    (hnp' : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₁ z = c * ψ₂ z) (m n : ℕ) :
    ∃ π : CuspidalRep ℚ, π.n = (m + 1) * (n + 1) ∧ ∀ v, π.conductor v = 0 ∧ π.roots v = productPhases m n lam₁ lam₂ v := by
  obtain ⟨v₀, hv₀⟩ := exists_free_place hG hF hR hT h₁ h₂ hnp hnp' (max (max m n) 4)
  obtain ⟨L, hC, hl, hL⟩ := hG
  let ε : ℚ →+* Qbar := algebraMap ℚ Qbar
  have hRec : ∀ ε : ℚ →+* Qbar, ReciprocityClauses L ℚ ε := fun ε => (hL ℚ ε).1
  obtain ⟨σ₁, ρ₁, n1, r1, c1, P1, d1, N1⟩ := wave_rep hF hl (hRec ε) hR hT h₁
  obtain ⟨σ₂, ρ₂, n2, r2, c2, P2, d2, N2⟩ := wave_rep hF hl (hRec ε) hR hT h₂
  have hs1 : Simple fun z => (ρ₁ z).val := ((hRec ε).bijection.cuspidal {σ₁} 2 ρ₁ P1).1 (Multiset.card_singleton _)
  have hs2 : Simple fun z => (ρ₂ z).val := ((hRec ε).bijection.cuspidal {σ₂} 2 ρ₂ P2).1 (Multiset.card_singleton _)
  obtain ⟨x, hx⟩ := hC.frobenius ℚ ε v₀
  have hsimp := pair_simple hs1 hs2 d1 d2 (generic_wave (hL ℚ ε).2 hR hT h₁ r1 P1 N1) (generic_wave (hL ℚ ε).2 hR hT h₂ r2 P2 N2) (m := m) (n := n) (M := max (max m n) 4) (by omega) (by omega) (by omega)
    ⟨x, fun z w tz nz tw nw => by
      rw [trace_frobenius hRec P1 (c1 v₀) hx, r1, wave_sum] at tz
      rw [trace_frobenius hRec P2 (c2 v₀) hx, r2, wave_sum] at tw
      exact free_of_relation (satakeAngle_mem _ _) (satakeAngle_mem _ _) rfl rfl hv₀ tz nz tw nw⟩
  obtain ⟨P, hχ, hroots⟩ := lift_many (π := ![σ₁, σ₂]) (d := fun _ => 2) hF (hRec ε) (by funext i; fin_cases i; exacts [n1, n2]) (ρ := ![ρ₁, ρ₂]) (fun i => by fin_cases i; exacts [P1, P2]) (pairRep m n)
  let ρ' : UnitaryRep (L.sub ε) ((m + 1) * (n + 1)) :=
    { toFun := fun z => pairRep m n fun i => (![ρ₁, ρ₂] : Fin 2 → UnitaryRep (L.sub ε) 2) i z
      map_one' := by simp only [map_one]; exact map_one (pairRep m n)
      map_mul' := fun z w => by simp only [map_mul]; exact map_mul (pairRep m n) _ _
      continuous_toFun := (pairRep m n).continuous_toFun.comp (continuous_pi fun i => ((![ρ₁, ρ₂] : Fin 2 → UnitaryRep (L.sub ε) 2) i).continuous_toFun) }
  have hP' : L.IsParameter ε P ρ' := hχ
  have hsimp' : Simple fun z => (ρ' z).val := by
    have e : (fun z => (ρ' z).val) = fun z => (pairRep m n ![ρ₁ z, ρ₂ z]).val := by
      funext z
      show (pairRep m n fun i => (![ρ₁, ρ₂] : Fin 2 → UnitaryRep (L.sub ε) 2) i z).val = _
      congr 2
      funext i; fin_cases i <;> rfl
    rw [e]; exact hsimp
  obtain ⟨π, hπ⟩ := Multiset.card_eq_one.1 (((hRec ε).bijection.cuspidal P _ ρ' hP').2 hsimp')
  subst hπ
  refine ⟨π, ?_, fun v => ?_⟩
  · obtain ⟨ρ₀, h0⟩ := (hRec ε).bijection.parameter {π}
    have h1 := (h0 1).symm.trans (hP' 1)
    rw [map_one, map_one] at h1
    have tr : ∀ d : ℕ, ((1 : ComplexUnitaryGroup₂ d).val).trace = d := fun d => by show (1 : Matrix (Fin d) (Fin d) ℂ).trace = d; simp
    rw [tr, tr] at h1
    have h2 : Isobaric.rank ({π} : Isobaric ℚ) = (m + 1) * (n + 1) := by exact_mod_cast h1
    simpa [Isobaric.rank] using h2
  · obtain ⟨b1, b2⟩ := hroots v (fun i => by fin_cases i; exacts [c1 v, c2 v]) ![link (satakeAngle lam₁ (placePrime v)), link (satakeAngle lam₂ (placePrime v))] (fun i => by
      fin_cases i
      · show unitaryMatrixEigenvalues (link _) = σ₁.roots v
        rw [link_eigenvalues, r1]; rfl
      · show unitaryMatrixEigenvalues (link _) = σ₂.roots v
        rw [link_eigenvalues, r2]; rfl)
    refine ⟨by simpa [Isobaric.conductor] using b1, ?_⟩
    rw [← roots_single, b2, pair_eigenvalues]
    show (unitaryMatrixEigenvalues (usym m (link _))).bind (fun x => (unitaryMatrixEigenvalues (usym n (link _))).map fun y => x * y) = _
    rw [powerPhases_eq, powerPhases_eq]; rfl

/-- **Two different waves multiply to one cusp form on `GL₄`.** -/
theorem wave_times_wave (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂) (hnp : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z)
    (hnp' : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₁ z = c * ψ₂ z) : ∃ π : CuspidalRep ℚ, π.n = 4 ∧ ∀ v, π.conductor v = 0 ∧ π.roots v = productPhases 1 1 lam₁ lam₂ v :=
  wave_products hG hF hR hT h₁ h₂ hnp hnp' 1 1

end RH.WavePowers

#print axioms RH.WavePowers.exists_free_place
#print axioms RH.WavePowers.wave_products
#print axioms RH.WavePowers.wave_times_wave
