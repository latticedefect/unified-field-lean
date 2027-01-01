import Vendor.Whole.Jan01.EichlerTrace.PartD3u2

/-!
# Part D3u: **existence** — every local type at `p` carries an optimal embedding of conductor `f`

`exists_mem_condSet_tau'`: for `t ∈ ℚ_p(α₀)^× \ B_p^× / Λ_p^×` there is `x ∈ X_f` with `τ x = t`.

Let `t₀ = e mod 2`, `2c = f t₀ − s`, `4n = t₀ + e` and `ω = (c + α₀)/f`, a root of `X² − t₀X + n` (`e = 4n − t₀²`).
Place by place: at `v` (over `p`) `x_v = t.out` (`ram_local`, PartD3u1: every `x_v` is integral and optimal, since
`p² ∤ e` and `(−e/p) ≠ 1`); at `w ∤ p` the companion-matrix embedding of `split_local` (PartD3u2), a unit of `Λ_w` at
almost every `w` (`ω ⊗ 1 ∈ Λ_w`, `w ∤ e`). Glued by `exists_unit_of_local` (PartD3h) to `X`: `ω ∈ O_X`, and
`u + tω ∈ O_X` forces `u, t` integral at every place, hence in `ℤ` (`int_of_forall_mem`); so `K ∩ O_X = ℤ + ℤω` and
`α₀ = fω − c` has conductor `f` in `O_X` (`coords_eq`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-- **A rational number integral at every place is an integer.** -/
theorem int_of_forall_mem {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) (q : ℚ)
    (hq : ∀ w : HeightOneSpectrum (𝓞 ℚ), algebraMap ℚ (w.adicCompletion ℚ) q ∈ w.adicCompletionIntegers ℚ) :
    ∃ k : ℤ, (k : ℚ) = q := by
  apply int_of_smul_one_mem hΛ
  rw [mem_iff_forall_tmul_one_mem_localBox Λ hΛ.fg hΛ.spanTop]
  intro w
  rw [TensorProduct.smul_tmul, Algebra.smul_def (A := w.adicCompletion ℚ), mul_one]
  exact tmul_mem_localBox Λ w hΛ.one_mem (hq w)

theorem smul_tmul_one_eq (K : Type*) [Field K] [Algebra ℚ K] (q : ℚ) (z : ℍ[ℚ, a, b]) :
    (q • z) ⊗ₜ[ℚ] (1 : K) = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ K q)) * (z ⊗ₜ[ℚ] (1 : K)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]

theorem quad_re' (α : ℍ[ℚ, a, b]) (s m : ℚ) :
    (α * α - s • α + m • (1 : ℍ[ℚ, a, b])).re =
      α.re ^ 2 + a * α.imI ^ 2 + b * α.imJ ^ 2 - a * b * α.imK ^ 2 - s * α.re + m := by
  simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul]
  simp; ring

theorem quad_imI' (α : ℍ[ℚ, a, b]) (s m : ℚ) :
    (α * α - s • α + m • (1 : ℍ[ℚ, a, b])).imI = (2 * α.re - s) * α.imI := by
  simp only [QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_mul]
  simp; ring

theorem quad_imJ' (α : ℍ[ℚ, a, b]) (s m : ℚ) :
    (α * α - s • α + m • (1 : ℍ[ℚ, a, b])).imJ = (2 * α.re - s) * α.imJ := by
  simp only [QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_mul]
  simp; ring

theorem quad_imK' (α : ℍ[ℚ, a, b]) (s m : ℚ) :
    (α * α - s • α + m • (1 : ℍ[ℚ, a, b])).imK = (2 * α.re - s) * α.imK := by
  simp only [QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_mul]
  simp; ring

/-- An element of trace `t` and norm `n` is a root of `X² − tX + n` (Cayley–Hamilton). -/
theorem isQuadraticDatum_of_trd_nrd {t n : ℤ} (α : ℍ[ℚ, a, b]) (ht : trd α = t) (hn : nrd α = n) :
    IsQuadraticDatum t n α := by
  have ht' : 2 * α.re = t := ht
  rw [RH.CdBalance.nrd_eq_def] at hn
  unfold IsQuadraticDatum
  ext
  · rw [quad_re']; show _ = (0 : ℚ); linear_combination α.re * ht' - hn
  · rw [quad_imI']; show _ = (0 : ℚ); linear_combination α.imI * ht'
  · rw [quad_imJ']; show _ = (0 : ℚ); linear_combination α.imJ * ht'
  · rw [quad_imK']; show _ = (0 : ℚ); linear_combination α.imK * ht'

/-- **Existence.** Every local type at `p` carries an optimal embedding of conductor `f`. -/
theorem exists_mem_condSet_tau' {p : ℕ} [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α₀ : ℍ[ℚ, a, b]}
    (hα₀ : IsQuadraticDatum s m α₀) (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e)
    (he4 : e % 4 = 0 ∨ e % 4 = 3) (hpe : ¬ p ^ 2 ∣ e) (hsplit : eulerSym p (-(e : ℤ)) ≠ 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal) (t : localFactor Λ α₀ v) :
    ∃ x ∈ condSet Λ α₀ f, tau Λ hΛ.isOrder α₀ v x = t := by
  classical
  have hΛo := hΛ.isOrder
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at hN; push_cast at hN; nlinarith
    · exact h
  -- the generator `ω = (c + α₀)/f`, a root of `X² − t₀X + n`
  obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : ℤ, t₀ = ((e % 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hpar := rescale_parity s m f e hN
  rw [← ht₀def] at hpar
  obtain ⟨c, hc2⟩ : (2 : ℤ) ∣ f * t₀ - s :=
    dvd_neg.1 (by rw [neg_sub]; exact Int.dvd_of_emod_eq_zero hpar)
  obtain ⟨n, hn4⟩ : ∃ n : ℤ, 4 * n = t₀ + e := ⟨(t₀ + e) / 4, by omega⟩
  have ht01 : t₀ = 0 ∨ t₀ = 1 := by omega
  have hsq0 : t₀ ^ 2 = t₀ := by rcases ht01 with h | h <;> rw [h] <;> norm_num
  have he' : 4 * n - t₀ ^ 2 = e := by rw [hsq0]; omega
  set ω : ℍ[ℚ, a, b] := ((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀ with hωdef
  have hnt := nrd_trd_span hs hα₀ ((c : ℚ) / f) (1 / (f : ℚ))
  have hc2' : (f : ℚ) * t₀ - s = 2 * c := by exact_mod_cast hc2
  have htr : trd ω = t₀ := by
    rw [hnt.2]
    calc 2 * ((c : ℚ) / f) + 1 / (f : ℚ) * s = (2 * c + s) / f := by ring
      _ = (f * t₀) / f := by rw [show (2 * (c : ℚ) + s) = f * t₀ by linarith]
      _ = t₀ := by field_simp
  have hnr : nrd ω = n := by
    rw [hnt.1]
    have hN' : 4 * (m : ℚ) - s ^ 2 = f * f * e := by exact_mod_cast hN
    have hn4' : 4 * (n : ℚ) = t₀ + e := by exact_mod_cast hn4
    have hsq0' : (t₀ : ℚ) ^ 2 = t₀ := by exact_mod_cast hsq0
    have h1 : 2 * (c : ℚ) + s = f * t₀ := by linarith
    have key : (c : ℚ) ^ 2 + c * s + m = (f : ℚ) ^ 2 * n := by
      linear_combination ((2 * (c : ℚ) + s + f * t₀) / 4) * h1 + (1 / 4 : ℚ) * hN' + ((f : ℚ) ^ 2 / 4) * hsq0' -
        ((f : ℚ) ^ 2 / 4) * hn4'
    have : ((c : ℚ) / f) ^ 2 + (c : ℚ) / f * (1 / (f : ℚ)) * s + (1 / (f : ℚ)) ^ 2 * m =
        ((c : ℚ) ^ 2 + c * s + m) / (f : ℚ) ^ 2 := by ring
    rw [this, key]
    field_simp
  have hquad : IsQuadraticDatum t₀ n ω :=
    isQuadraticDatum_of_trd_nrd ω htr hnr
  have hsqω : ω * ω = (t₀ : ℚ) • ω - (n : ℚ) • (1 : ℍ[ℚ, a, b]) := by
    have h := hquad
    unfold IsQuadraticDatum at h
    rw [← sub_eq_zero, ← h]
    abel
  have hts : t₀ ^ 2 < 4 * n := by rw [hsq0]; omega
  have hns := imag_ne_zero hts hquad
  have hfω : (f : ℚ) • ω = (c : ℚ) • (1 : ℍ[ℚ, a, b]) + α₀ := by
    rw [hωdef, smul_add, smul_smul, smul_smul, show (f : ℚ) * ((c : ℚ) / f) = c by field_simp,
      show (f : ℚ) * (1 / (f : ℚ)) = 1 by field_simp, one_smul]
  -- `p` is odd, and `−e` is not a square mod `p` unless `p ∣ e`
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hsplit
    unfold eulerSym
    have h0 : ¬ (((-(e : ℤ)) : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hd
      apply hpe
      have : e % 4 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero (by norm_num; exact this)
    rw [if_neg h0, if_pos (by norm_num)]
  have hres : ¬ p ∣ e → ∀ x y : ZMod p, x ^ 2 + (e : ZMod p) * y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro hpe' x y hxy
    have hz : (((-(e : ℤ)) : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
      exact_mod_cast hpe'
    have hpow : ¬ (((-(e : ℤ)) : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
      intro h
      apply hsplit
      unfold eulerSym
      rw [if_neg hz, if_pos h]
    have hodd : p % 2 = 1 := Nat.odd_iff.1 ((Fact.out : p.Prime).odd_of_ne_two hp2)
    by_cases hy : y = 0
    · subst hy
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        pow_eq_zero_iff] at hxy
      exact ⟨hxy, rfl⟩
    · exfalso
      apply hpow
      have hsq : (x * y⁻¹) ^ 2 = (((-(e : ℤ)) : ℤ) : ZMod p) := by
        field_simp
        push_cast at hxy ⊢
        linear_combination hxy
      have hsu0 : x * y⁻¹ ≠ 0 := by
        intro h0
        rw [h0] at hsq
        exact hz (by rw [← hsq]; ring)
      rw [← hsq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hsu0]
  -- the local embeddings
  have hloc : ∀ w : HeightOneSpectrum (𝓞 ℚ), ∃ xw : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ,
      (w = v → HEq xw (Quotient.out t)) ∧
      ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
          (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
        Submodule.localBox Λ w ∧
      (∀ S T : w.adicCompletion ℚ, (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] S + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] T) *
          (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
            (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) ∈
          Submodule.localBox Λ w →
        S ∈ w.adicCompletionIntegers ℚ ∧ T ∈ w.adicCompletionIntegers ℚ) ∧
      (w ≠ v → ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) ∈ Submodule.localBox Λ w →
        (w.adicCompletionIntegers ℚ).valuation
            ((t₀ : w.adicCompletion ℚ) ^ 2 - 4 * (n : w.adicCompletion ℚ)) = 1 →
        xw ∈ Submodule.localBoxUnits Λ w) := by
    intro w
    rcases eq_or_ne w v with rfl | hw
    · obtain ⟨h1, h2⟩ := ram_local p hdef Λ hΛ w hpv ω t₀ n htr hnr e he' hp2 hpe hres (Quotient.out t)
      exact ⟨Quotient.out t, fun _ => HEq.rfl, h1, h2, fun h => absurd rfl h⟩
    · have hpw : (p : 𝓞 ℚ) ∉ w.asIdeal := by
        intro hpw
        apply hw
        rw [eq_place_of_mem p Fact.out w hpw, eq_place_of_mem p Fact.out v hpv]
      obtain ⟨xw, h1, h2, h3⟩ := split_local hdef Λ hΛ w hpw ω t₀ n hsqω hns
      exact ⟨xw, fun h => absurd h hw, h1, h2, fun _ => h3⟩
  choose x hxv hM hopt hunit using hloc
  -- almost every `x_w` is a unit of `Λ_w`
  have hfinE : {w : HeightOneSpectrum (𝓞 ℚ) | (e : 𝓞 ℚ) ∈ w.asIdeal}.Finite := by
    have hne : Ideal.span {(e : 𝓞 ℚ)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast he0.ne'
    exact (Ideal.finite_factors hne).subset (fun w hw => Ideal.dvd_span_singleton.2 hw)
  have hev : ∀ᶠ w in Filter.cofinite, x w ∈ Submodule.localBoxUnits Λ w := by
    have hω1 := Submodule.eventually_finiteAdeleEvalAt_mem_localBox Λ hΛo.fg hΛo.spanTop
      (ω ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ))
    filter_upwards [hω1, Filter.eventually_cofinite_ne v, hfinE.eventually_cofinite_notMem] with w h1 h2 h3
    rw [finiteAdeleEvalAt_tmul_one] at h1
    refine hunit w h2 h1 ?_
    have hd : ((t₀ : w.adicCompletion ℚ) ^ 2 - 4 * (n : w.adicCompletion ℚ)) = -((e : ℕ) : w.adicCompletion ℚ) := by
      have := congrArg (Int.cast : ℤ → w.adicCompletion ℚ) he'
      push_cast at this
      linear_combination -this
    rw [hd, Valuation.map_neg, RH.OggTheorem.valuation_natCast_eq_one_iff]
    intro hdv
    apply h3
    rw [natCast_mem_asIdeal_iff]
    exact hdv
  obtain ⟨X, hX⟩ := exists_unit_of_local Λ hΛo x hev
  have hOX := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛo X
  -- `ω ∈ O_X`
  have hωX : ω ∈ Submodule.conjByFiniteIdele Λ X := by
    rw [mem_iff_forall_tmul_one_mem_localBox _ hOX.fg hOX.spanTop]
    intro w
    rw [Submodule.mem_localBox_conjByFiniteIdele_iff Λ hΛo.fg hΛo.spanTop]
    refine ⟨_, hM w, ?_⟩
    rw [← coe_unitAt, ← coe_inv_unitAt, hX w]
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  -- `K ∩ O_X = ℤ + ℤ ω`
  have hK : ∀ y ∈ Submodule.conjByFiniteIdele Λ X, (∃ u t : ℚ, y = u • (1 : ℍ[ℚ, a, b]) + t • ω) →
      ∃ u t : ℤ, y = (u : ℚ) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • ω := by
    rintro y hy ⟨u, t', rfl⟩
    have hloc' : ∀ w : HeightOneSpectrum (𝓞 ℚ), algebraMap ℚ (w.adicCompletion ℚ) u ∈ w.adicCompletionIntegers ℚ ∧
        algebraMap ℚ (w.adicCompletion ℚ) t' ∈ w.adicCompletionIntegers ℚ := by
      intro w
      have h := conj_mem_localBox X hy w
      rw [hX w] at h
      apply hopt w
      have hc : ∀ (c : w.adicCompletion ℚ) (y : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ),
          y * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) * y :=
        fun c y => RH.OggTheorem.one_tmul_comm w c y
      have e1 : (u • (1 : ℍ[ℚ, a, b]) + t' • ω) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) =
          (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ (w.adicCompletion ℚ) u) +
            ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ (w.adicCompletion ℚ) t')) * (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) := by
        rw [TensorProduct.add_tmul, smul_tmul_one_eq, smul_tmul_one_eq, ← Algebra.TensorProduct.one_def, mul_one]
      rw [e1, mul_add, add_mul, hc, ← mul_assoc ((((x w)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) :
        ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)), hc] at h
      simpa only [mul_assoc, Units.inv_mul, mul_one] using h
    obtain ⟨ku, hku⟩ := int_of_forall_mem hΛo u fun w => (hloc' w).1
    obtain ⟨kt, hkt⟩ := int_of_forall_mem hΛo t' fun w => (hloc' w).2
    exact ⟨ku, kt, by rw [hku, hkt]⟩
  -- `α₀ = fω − c ∈ O_X`
  have hα₀X : α₀ ∈ Submodule.conjByFiniteIdele Λ X := by
    have : α₀ = (f : ℚ) • ω - (c : ℚ) • (1 : ℍ[ℚ, a, b]) := by rw [hfω]; abel
    rw [this]
    rw [Nat.cast_smul_eq_nsmul ℚ f ω, Int.cast_smul_eq_zsmul ℚ c (1 : ℍ[ℚ, a, b])]
    exact sub_mem (nsmul_mem hωX f) (zsmul_mem hOX.one_mem c)
  refine ⟨X, ⟨hα₀X, ?_⟩, ?_⟩
  · rw [hasEmbeddingConductor_iff]
    refine ⟨?_, ?_⟩
    · rintro y hy ⟨c', e', rfl⟩
      obtain ⟨U, T, hUT⟩ := hK _ hy ⟨c' - e' * c, e' * f, by rw [mul_smul, hfω]; module⟩
      refine ⟨f * U + T * c, T, ?_⟩
      rw [hUT, smul_add, smul_comm (f : ℚ) (T : ℚ) ω, hfω]
      push_cast
      module
    · intro g hg hgf hcond
      obtain ⟨P, Q, hPQ⟩ := hcond ω hωX ⟨(c : ℚ) / f, 1 / (f : ℚ), rfl⟩
      have hco := (coords_eq hs hα₀ (A := (g : ℚ) * ((c : ℚ) / f)) (B := (g : ℚ) * (1 / (f : ℚ))) (A' := P) (B' := Q)
        (by rw [← hPQ, hωdef, smul_add, smul_smul, smul_smul])).2
      have hQ : (g : ℚ) = Q * f := by
        rw [← hco]; field_simp
      have hQ' : (g : ℤ) = Q * f := by exact_mod_cast hQ
      have hg' : (0 : ℤ) < g := by exact_mod_cast hg
      have hgf' : (g : ℤ) < f := by exact_mod_cast hgf
      have hf0 : (0 : ℤ) < f := by exact_mod_cast hf
      rcases le_or_gt Q 0 with hQ0 | hQ0
      · nlinarith
      · nlinarith
  · unfold tau
    rw [hX v, eq_of_heq (hxv v rfl)]
    exact Quotient.out_eq t

end RH.EichlerTrace.D3
