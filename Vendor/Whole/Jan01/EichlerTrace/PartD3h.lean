import Vendor.Whole.Jan01.EichlerTrace.PartD3e
import Vendor.Whole.Jan01.EichlerTrace.PartD3g

/-!
# Part D3h: **transitivity** — two optimal embeddings of one type at `p` differ by `Ẑ` and `Λ̂^×`

For `x, y ∈ X_f` with `τ x = τ y` (`PartD3f`): at `p` by the type; at `w ∤ p` by `local_trans_split` (`PartD3g`) applied
to the generator `ω = (c + α₀)/f` of `K ∩ O_x = K ∩ O_y` (`exists_gen_of_conductor`, `gen_mem_of_gen`); at almost every
place `x_w, y_w ∈ Λ_w^×` and the local factor is `1`; the local factors are glued into an idele of `Ẑ`
(`exists_unit_of_local`, from FLT's `Submodule.exists_forall_finiteAdeleEvalAt_eq`, `eq_of_forall_finiteAdeleEvalAt_eq`).
Also proved here: `local_optimal` — `ℤ_w[x_w⁻¹ ω x_w]` is optimal in `Λ_w` when `K ∩ O_x = ℤ + ℤ ω`
(approximate `s, t ∈ ℚ_w` by `ℤ[1/ℓ]`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-! ## The generator is common to all of `X_f` -/

theorem gen_mem_of_gen {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {s m : ℤ} (hs : s ^ 2 < 4 * m)
    {α₀ : ℍ[ℚ, a, b]} (hα₀ : IsQuadraticDatum s m α₀) {f : ℕ} (hf : 0 < f) {c c' : ℤ}
    (hc : ((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀ ∈ O)
    (hT : ∃ T : ℤ, (T : ℚ) = trd (((c' : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀))
    (hM : ∃ M : ℤ, (M : ℚ) = nrd (((c' : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀)) :
    ((c' : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀ ∈ O := by
  obtain ⟨⟨M₀, hM₀⟩, ⟨T₀, hT₀⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hc
  obtain ⟨T, hT⟩ := hT
  obtain ⟨M, hM⟩ := hM
  rw [(nrd_trd_span hs hα₀ _ _).1] at hM₀ hM
  rw [(nrd_trd_span hs hα₀ _ _).2] at hT₀ hT
  obtain ⟨k, hk⟩ := int_of_two_mul_of_sq_add (r := (c' : ℚ) / f - c / f) (s := T₀) ⟨T - T₀, by push_cast; rw [hT, hT₀]; ring⟩
    ⟨M - M₀, by push_cast; rw [hM, hM₀, hT₀]; ring⟩
  have : ((c' : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀ =
      (((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀) + k • (1 : ℍ[ℚ, a, b]) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, hk]
    module
  rw [this]
  exact add_mem hc (Submodule.smul_mem _ _ hO.one_mem)

/-- `K ∩ O = ℤ + ℤ ω` for the generator `ω = (c + α₀)/f` of conductor `f`. -/
theorem mem_span_gen_of_conductor {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {s m : ℤ} (hs : s ^ 2 < 4 * m)
    {α₀ : ℍ[ℚ, a, b]} (hα₀ : IsQuadraticDatum s m α₀) {f : ℕ} (hf : 0 < f) (hcond : HasEmbeddingConductor O α₀ f)
    {c : ℤ} (hc : ((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀ ∈ O) (y : ℍ[ℚ, a, b]) (hy : y ∈ O)
    (hyK : ∃ u t : ℚ, y = u • (1 : ℍ[ℚ, a, b]) + t • (((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀)) :
    ∃ u t : ℤ, y = (u : ℚ) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • (((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀) := by
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  obtain ⟨u, t, rfl⟩ := hyK
  have e : u • (1 : ℍ[ℚ, a, b]) + t • (((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀) =
      (u + t * c / f) • (1 : ℍ[ℚ, a, b]) + (t / f) • α₀ := by module
  obtain ⟨P, Q, hPQ⟩ := hcond.1 _ hy ⟨_, _, e⟩
  rw [e, smul_add, smul_smul, smul_smul] at hPQ
  have hco := (coords_eq hs hα₀ hPQ).2
  have htQ : t = Q := by field_simp at hco; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℚ) = u := by
    apply int_of_smul_one_mem hO
    have := sub_mem hy (Submodule.smul_mem O Q hc)
    convert this using 1
    rw [← Int.cast_smul_eq_zsmul ℚ, ← htQ]
    abel
  exact ⟨k, Q, by rw [hk, ← htQ]⟩

/-! ## Local facts -/

theorem conj_mem_localBox {Λ : Submodule ℤ ℍ[ℚ, a, b]} (x : (𝔸H)ˣ) {γ : ℍ[ℚ, a, b]}
    (hγ : γ ∈ Submodule.conjByFiniteIdele Λ x) (w : HeightOneSpectrum (𝓞 ℚ)) :
    (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      (γ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
        ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
      Submodule.localBox Λ w := by
  have h := RH.OggTheorem.finiteAdeleEvalAt_mem_localBox w Λ ((PartA.mem_conj_iff Λ x γ).1 hγ)
  rw [map_mul, map_mul, finiteAdeleEvalAt_tmul_one, ← coe_unitAt, ← coe_unitAt, unitAt_inv] at h
  exact h

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- **`ℚ_ℓ = ℤ[1/ℓ] + ℤ_ℓ`.** -/
theorem exists_rat_sub_mem (w : HeightOneSpectrum (𝓞 ℚ)) (s : w.adicCompletion ℚ) :
    ∃ q : ℚ, (∀ w' : HeightOneSpectrum (𝓞 ℚ), w' ≠ w → w'.valuation ℚ q ≤ 1) ∧
      s - algebraMap ℚ (w.adicCompletion ℚ) q ∈ w.adicCompletionIntegers ℚ := by
  set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv w : ℕ) with hℓ
  have hℓp : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv w).2
  set e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv w s
  have h1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓp.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖e‖ h1
  have hnorm : ‖((ℓ : ℚ_[ℓ]) ^ k) * e‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p]
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ k := by positivity
    rw [inv_pow, inv_mul_le_iff₀ hpos, mul_one]
    exact hk.le
  set y : ℤ_[ℓ] := ⟨(ℓ : ℚ_[ℓ]) ^ k * e, hnorm⟩
  have hspec := PadicInt.appr_spec k y
  rw [Ideal.mem_span_singleton] at hspec
  obtain ⟨z, hz⟩ := hspec
  refine ⟨(PadicInt.appr y k : ℚ) / (ℓ : ℚ) ^ k, ?_, ?_⟩
  · intro w' hw'
    have hℓw' : (ℓ : 𝓞 ℚ) ∉ w'.asIdeal := by
      intro h
      apply hw'
      rw [eq_place_of_mem ℓ hℓp w' h, eq_place_of_mem ℓ hℓp w ((natCast_mem_asIdeal_iff w ℓ).2 (by
        rw [Rat.HeightOneSpectrum.natGenerator]; exact dvd_rfl))]
    rw [map_div₀, map_pow, valuation_natCast_eq_one_of_notMem w' ℓ hℓw', one_pow, div_one]
    have : ((PadicInt.appr y k : ℕ) : ℚ) = algebraMap (𝓞 ℚ) ℚ ((PadicInt.appr y k : ℕ) : 𝓞 ℚ) := by simp
    rw [this]
    exact HeightOneSpectrum.valuation_le_one w' _
  · rw [RH.OggTheorem.mem_adicCompletionIntegers_iff_norm, map_sub, eq_ratCast (algebraMap ℚ _), map_ratCast]
    have hℓ0 : (ℓ : ℚ_[ℓ]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓp.ne_zero)
    have hez : e - (((PadicInt.appr y k : ℚ) / (ℓ : ℚ) ^ k : ℚ) : ℚ_[ℓ]) = (z : ℚ_[ℓ]) := by
      have hyv : (y : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) ^ k * e := rfl
      have := congrArg (fun t : ℤ_[ℓ] => (t : ℚ_[ℓ])) hz
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at this
      rw [hyv] at this
      push_cast
      field_simp
      linear_combination this
    rw [hez]
    exact z.norm_le_one

/-- **Local optimality (statement).** If `K ∩ O_x = ℤ + ℤω` then `ℤ_w[x_w⁻¹ ω x_w]` is optimal in `Λ_w`: write
`s = s₀ + s₁`, `t = t₀ + t₁` with `s₀, t₀ ∈ ℤ[1/ℓ]` and `s₁, t₁ ∈ ℤ_w`; then `s₀ + t₀ ω ∈ O_x` (at `w` by difference,
elsewhere `s₀, t₀` are integral), hence `s₀, t₀ ∈ ℤ`. -/
theorem local_optimal (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) (x : (𝔸H)ˣ) (ω : ℍ[ℚ, a, b])
    (hω : ω ∈ Submodule.conjByFiniteIdele Λ x) (hωQ : ¬ ∃ q : ℚ, ω = q • (1 : ℍ[ℚ, a, b]))
    (hK : ∀ y ∈ Submodule.conjByFiniteIdele Λ x, (∃ u t : ℚ, y = u • (1 : ℍ[ℚ, a, b]) + t • ω) →
      ∃ u t : ℤ, y = (u : ℚ) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • ω)
    (w : HeightOneSpectrum (𝓞 ℚ)) (s t : w.adicCompletion ℚ)
    (hst : (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] t) *
        ((((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
          (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
            ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) ∈
        Submodule.localBox Λ w) :
    s ∈ w.adicCompletionIntegers ℚ ∧ t ∈ w.adicCompletionIntegers ℚ := by
  have hOx := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ x
  obtain ⟨s₀, hs₀, hs₁⟩ := exists_rat_sub_mem w s
  obtain ⟨t₀, ht₀, ht₁⟩ := exists_rat_sub_mem w t
  set M := (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
    (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
      ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) with hM
  have hMΛ : M ∈ Submodule.localBox Λ w := conj_mem_localBox x hω w
  -- `y = s₀ + t₀ ω ∈ O_x`
  have hy : s₀ • (1 : ℍ[ℚ, a, b]) + t₀ • ω ∈ Submodule.conjByFiniteIdele Λ x := by
    rw [mem_iff_forall_tmul_one_mem_localBox _ hOx.fg hOx.spanTop]
    intro w'
    by_cases hw' : w' = w
    · subst hw'
      rw [Submodule.mem_localBox_conjByFiniteIdele_iff Λ hΛ.fg hΛ.spanTop]
      refine ⟨((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] t) * M) -
        ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (s - algebraMap ℚ _ s₀) + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (t - algebraMap ℚ _ t₀)) * M),
        sub_mem hst (add_mem (tmul_mem_localBox Λ w' hΛ.one_mem hs₁)
          (one_tmul_mul_mem_localBox Λ w' hMΛ ht₁)), ?_⟩
      rw [← coe_unitAt, ← coe_inv_unitAt]
      have hc : ∀ c : w'.adicCompletion ℚ, ∀ y : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ,
          y * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) * y :=
        fun c y => RH.OggTheorem.one_tmul_comm w' c y
      have e1 : (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] t) * M -
          ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (s - algebraMap ℚ _ s₀) +
            ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (t - algebraMap ℚ _ t₀)) * M) =
          (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ _ s₀) + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ _ t₀)) * M := by
        rw [TensorProduct.tmul_sub, TensorProduct.tmul_sub, sub_mul]
        abel
      rw [e1, hM, mul_add, add_mul]
      have e2 : ∀ c : w'.adicCompletion ℚ, ((unitAt w' x : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) :
          ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) *
            (((unitAt w' x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) =
          (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c := by
        intro c
        rw [hc c, mul_assoc, Units.mul_inv, mul_one]
      rw [e2]
      have e3 : ((unitAt w' x : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) *
          (((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ _ t₀)) *
            ((((unitAt w' x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) *
              (ω ⊗ₜ[ℚ] (1 : w'.adicCompletion ℚ)) *
                ((unitAt w' x : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ))) *
            (((unitAt w' x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) =
          ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ _ t₀)) * (ω ⊗ₜ[ℚ] (1 : w'.adicCompletion ℚ)) := by
        rw [← mul_assoc, hc]
        simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
      rw [e3, TensorProduct.add_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TensorProduct.smul_tmul (R := ℚ) s₀ (1 : ℍ[ℚ, a, b]), TensorProduct.smul_tmul (R := ℚ) t₀ ω,
        Algebra.smul_def (A := w'.adicCompletion ℚ) s₀, Algebra.smul_def (A := w'.adicCompletion ℚ) t₀, mul_one,
        mul_one]
    · rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
      exact add_mem (ratCast_smul_mem_localBox _ w' (tmul_one_mem_localBox _ w' hOx.one_mem) _ (hs₀ w' hw'))
        (ratCast_smul_mem_localBox _ w' (tmul_one_mem_localBox _ w' hω) _ (ht₀ w' hw'))
  -- so `s₀, t₀ ∈ ℤ`
  obtain ⟨u, v, huv⟩ := hK _ hy ⟨s₀, t₀, rfl⟩
  have hind : ∀ A B A' B' : ℚ, A • (1 : ℍ[ℚ, a, b]) + B • ω = A' • (1 : ℍ[ℚ, a, b]) + B' • ω → B = B' := by
    intro A B A' B' h
    by_contra hne
    apply hωQ
    refine ⟨(A' - A) / (B - B'), ?_⟩
    have hne' : B - B' ≠ 0 := sub_ne_zero.2 hne
    have : (B - B') • ω = (A' - A) • (1 : ℍ[ℚ, a, b]) := by
      rw [sub_smul, sub_smul]
      rw [← sub_eq_zero] at h ⊢
      rw [← h]; abel
    calc ω = (B - B')⁻¹ • ((B - B') • ω) := by rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
      _ = _ := by rw [this, smul_smul, div_eq_inv_mul]
  have htv : t₀ = v := hind _ _ _ _ huv
  have hsu : s₀ = u := by
    rw [htv] at huv
    have := congrArg QuaternionAlgebra.re huv
    have h2 := congrArg (fun z => z - (v : ℚ) • ω) huv
    simp only [add_sub_cancel_right] at h2
    have h3 := congrArg QuaternionAlgebra.re h2
    simpa using h3
  have hint : ∀ (r : w.adicCompletion ℚ) (q : ℚ) (k : ℤ), (q : ℚ) = k →
      r - algebraMap ℚ _ q ∈ w.adicCompletionIntegers ℚ → r ∈ w.adicCompletionIntegers ℚ := by
    intro r q k hq h
    have : r = (r - algebraMap ℚ _ q) + (k : w.adicCompletion ℚ) := by rw [hq, map_intCast]; ring
    rw [this]
    exact add_mem h (intCast_mem _ k)
  exact ⟨hint s s₀ u hsu hs₁, hint t t₀ v htv ht₁⟩

/-! ## Gluing local units -/

theorem exists_unit_of_local (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (z : (w : HeightOneSpectrum (𝓞 ℚ)) → (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ)
    (hz : ∀ᶠ w in Filter.cofinite, z w ∈ Submodule.localBoxUnits Λ w) :
    ∃ Z : (𝔸H)ˣ, ∀ w, unitAt w Z = z w := by
  obtain ⟨y, hy⟩ := Submodule.exists_forall_finiteAdeleEvalAt_eq Λ hΛ.fg hΛ.spanTop
    (fun w => ((z w : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ))
    (hz.mono fun w hw => hw.1)
  obtain ⟨y', hy'⟩ := Submodule.exists_forall_finiteAdeleEvalAt_eq Λ hΛ.fg hΛ.spanTop
    (fun w => (((z w)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ))
    (hz.mono fun w hw => hw.2)
  have h1 : y * y' = 1 := Submodule.eq_of_forall_finiteAdeleEvalAt_eq _ _ fun w => by
    rw [map_mul, map_one, hy, hy', Units.mul_inv]
  have h2 : y' * y = 1 := Submodule.eq_of_forall_finiteAdeleEvalAt_eq _ _ fun w => by
    rw [map_mul, map_one, hy, hy', Units.inv_mul]
  exact ⟨⟨y, y', h1, h2⟩, fun w => Units.ext (by rw [coe_unitAt]; exact hy w)⟩

theorem eventually_unitAt_mem (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) (x : (𝔸H)ˣ) :
    ∀ᶠ w in Filter.cofinite, unitAt w x ∈ Submodule.localBoxUnits Λ w := by
  filter_upwards [Submodule.eventually_finiteAdeleEvalAt_mem_localBox Λ hΛ.fg hΛ.spanTop (x : 𝔸H),
    Submodule.eventually_finiteAdeleEvalAt_mem_localBox Λ hΛ.fg hΛ.spanTop ((x⁻¹ : (𝔸H)ˣ) : 𝔸H)] with w h1 h2
  exact ⟨by rw [coe_unitAt]; exact h1, by rw [coe_inv_unitAt]; exact h2⟩

/-- Commuting with `ω = (c + α₀)/f` is commuting with `α₀`. -/
theorem comm_alpha_of_comm_gen (w : HeightOneSpectrum (𝓞 ℚ)) {α₀ : ℍ[ℚ, a, b]} {f : ℕ} (hf : 0 < f) (c : ℤ)
    (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)
    (h : z * ((((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) =
      ((((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * z) :
    z * (α₀ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) = (α₀ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * z := by
  have hf' : (1 / (f : ℚ)) ≠ 0 := by
    have : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
    exact one_div_ne_zero this
  exact (centralizer_rescale w _ _ hf' α₀ z).1 h

/-! ## Transitivity -/

/-- **Transitivity.** -/
theorem exists_eq_mul_mul_of_tau_eq' {p : ℕ} [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α₀ : ℍ[ℚ, a, b]}
    (hα₀ : IsQuadraticDatum s m α₀) (f : ℕ) (hf : 0 < f) {e : ℕ} (_hN : 4 * m - s ^ 2 = f * f * e)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal) {x y : (𝔸H)ˣ}
    (hx : x ∈ condSet Λ α₀ f) (hy : y ∈ condSet Λ α₀ f)
    (hxy : tau Λ hΛ.isOrder α₀ v x = tau Λ hΛ.isOrder α₀ v y) :
    ∃ z ∈ Zc α₀, ∃ u ∈ Submodule.finiteIdeleStabilizer Λ, y = z * x * u := by
  classical
  have hΛo := hΛ.isOrder
  have hOx := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛo x
  have hOy := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛo y
  -- the common generator `ω`
  obtain ⟨c, hc⟩ := exists_gen_of_conductor hOx hs hα₀ hx.1 hf hx.2
  obtain ⟨c', hc'⟩ := exists_gen_of_conductor hOy hs hα₀ hy.1 hf hy.2
  set ω : ℍ[ℚ, a, b] := ((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀ with hωdef
  have hωy : ω ∈ Submodule.conjByFiniteIdele Λ y := by
    obtain ⟨⟨M, hM⟩, ⟨T, hT⟩⟩ := hOx.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hc
    exact gen_mem_of_gen hOy hs hα₀ hf hc' ⟨T, hT⟩ ⟨M, hM⟩
  have hKx := mem_span_gen_of_conductor hOx hs hα₀ hf hx.2 hc
  have hωQ : ¬ ∃ q : ℚ, ω = q • (1 : ℍ[ℚ, a, b]) := by
    rintro ⟨q, hq⟩
    have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
    have h := (coords_eq hs hα₀ (A := (c : ℚ) / f) (B := 1 / (f : ℚ)) (A' := q) (B' := 0) (by
      rw [← hωdef, hq, zero_smul, add_zero])).2
    simp [hf'] at h
  have hKy := mem_span_gen_of_conductor hOy hs hα₀ hf hy.2 hωy
  -- the local factors
  have hloc : ∀ w : HeightOneSpectrum (𝓞 ℚ), ∃ zw : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ,
      (zw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * (α₀ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) =
        (α₀ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * zw ∧
      (unitAt w x ∈ Submodule.localBoxUnits Λ w → unitAt w y ∈ Submodule.localBoxUnits Λ w → zw = 1) ∧
      (unitAt w x)⁻¹ * zw⁻¹ * unitAt w y ∈ Submodule.localBoxUnits Λ w := by
    intro w
    by_cases hxyw : unitAt w x ∈ Submodule.localBoxUnits Λ w ∧ unitAt w y ∈ Submodule.localBoxUnits Λ w
    · refine ⟨1, by simp, fun _ _ => rfl, ?_⟩
      rw [inv_one, mul_one]
      exact (Kv Λ hΛo w).mul_mem ((Kv Λ hΛo w).inv_mem hxyw.1) hxyw.2
    have hne : ∀ zw : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ,
        (unitAt w x ∈ Submodule.localBoxUnits Λ w → unitAt w y ∈ Submodule.localBoxUnits Λ w → zw = 1) :=
      fun _ h1 h2 => absurd ⟨h1, h2⟩ hxyw
    by_cases hw : w = v
    · subst hw
      obtain ⟨h, hh, k, hk, hyk⟩ := (DoubleCoset.eq _ _ _ _).1 hxy
      refine ⟨h, hh, hne h, ?_⟩
      rw [hyk]
      have : (unitAt w x)⁻¹ * h⁻¹ * (h * unitAt w x * k) = k := by group
      rw [this]; exact hk
    · have hpw : (p : 𝓞 ℚ) ∉ w.asIdeal := by
        intro hpw
        apply hw
        rw [eq_place_of_mem p Fact.out w hpw, eq_place_of_mem p Fact.out v hpv]
      obtain ⟨zw, hzw, u, hu, hyzu⟩ := local_trans_split hdef Λ hΛ w hpw ω (unitAt w x) (unitAt w y)
        (conj_mem_localBox x hc w) (conj_mem_localBox y hωy w)
        (fun s t hst => local_optimal Λ hΛo x ω hc hωQ hKx w s t hst)
        (fun s t hst => local_optimal Λ hΛo y ω hωy hωQ hKy w s t hst)
      refine ⟨zw, comm_alpha_of_comm_gen w hf c _ hzw, hne zw, ?_⟩
      rw [hyzu]
      have : (unitAt w x)⁻¹ * zw⁻¹ * (zw * unitAt w x * u) = u := by group
      rw [this]; exact hu
  choose z hzc hz1 hzu using hloc
  have hev : ∀ᶠ w in Filter.cofinite, z w ∈ Submodule.localBoxUnits Λ w := by
    filter_upwards [eventually_unitAt_mem Λ hΛo x, eventually_unitAt_mem Λ hΛo y] with w h1 h2
    rw [hz1 w h1 h2]
    exact (Kv Λ hΛo w).one_mem
  obtain ⟨Z, hZ⟩ := exists_unit_of_local Λ hΛo z hev
  have hZc : Z ∈ Zc α₀ := by
    rw [mem_cUnits]
    refine Submodule.eq_of_forall_finiteAdeleEvalAt_eq _ _ fun w => ?_
    rw [map_mul, map_mul, finiteAdeleEvalAt_tmul_one, ← coe_unitAt, hZ]
    exact hzc w
  refine ⟨Z, hZc, (Z * x)⁻¹ * y, ?_, by group⟩
  rw [QuaternionAlgebra.IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits Λ hΛo]
  intro w
  have : unitAt w ((Z * x)⁻¹ * y) = (unitAt w x)⁻¹ * (z w)⁻¹ * unitAt w y := by
    rw [unitAt_mul, unitAt_inv, unitAt_mul, hZ]; group
  show unitAt w ((Z * x)⁻¹ * y) ∈ _
  rw [this]
  exact hzu w

end RH.EichlerTrace.D3
