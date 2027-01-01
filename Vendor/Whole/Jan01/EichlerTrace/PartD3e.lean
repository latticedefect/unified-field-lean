import Vendor.Whole.Jan01.EichlerTrace.PartD3c

/-!
# Part D3e: the order `K ∩ O` of conductor `f`, and **V1** (`p` dividing the conductor embeds nothing)

* `nrd_trd_span`: `nrd(u + wα) = u² + uws + w²m`, `trd(u + wα) = 2u + ws` for a root `α` of `X² − sX + m`.
* `coords_eq`: `1, α` are independent (`s² < 4m`).
* `exists_gen_of_conductor`: if `α ∈ O` has conductor `f` (FLT's `HasEmbeddingConductor`), then `(c + α)/f ∈ O` for an
  integer `c`: `K ∩ O = ℤ + ℤ (c + α)/f`, the order of discriminant `−(4m − s²)/f²` (the α-coefficients of `K ∩ O` are
  `(g/f)ℤ` by `Int.subgroup_cyclic`, and `(f/g)(K ∩ O) ⊆ ℤ[α]` forces `g = 1` by the minimality in the conductor).
* `not_hasEmbeddingConductor_of_sq_dvd'` (**V1**): if `p² ∣ e = (4m − s²)/f²`, then `((c + α)/f − c')/p ∈ O_x`
  (at `p` by the reduced norm, FLT's `IsMaximalOrder.mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit`;
  at `ℓ ≠ p` since `1/p` is a unit), against the conductor `f`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

/-! ## Arithmetic -/

theorem int_of_two_mul_of_sq_add {r : ℚ} {s : ℤ} (h2 : ∃ T : ℤ, (T : ℚ) = 2 * r) (h : ∃ M : ℤ, (M : ℚ) = r ^ 2 + r * s) :
    ∃ k : ℤ, (k : ℚ) = r := by
  obtain ⟨T, hT⟩ := h2
  obtain ⟨M, hM⟩ := h
  have h4 : (T : ℚ) ^ 2 + 2 * T * s = 4 * M := by rw [hT, hM]; ring
  have h4' : T ^ 2 + 2 * T * s = 4 * M := by exact_mod_cast h4
  rcases Int.even_or_odd T with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, ?_⟩
    have : (T : ℚ) = 2 * k := by rw [hk]; push_cast; ring
    linarith
  · exfalso
    subst hk
    have : (2 * k + 1) ^ 2 + 2 * (2 * k + 1) * s = 2 * (2 * k ^ 2 + 2 * k + (2 * k + 1) * s) + 1 := by ring
    omega

theorem int_of_smul_one_mem {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {q : ℚ} (hq : q • (1 : ℍ[ℚ, a, b]) ∈ O) :
    ∃ k : ℤ, (k : ℚ) = q := by
  obtain ⟨⟨M, hM⟩, ⟨T, hT⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hq
  have e : q • (1 : ℍ[ℚ, a, b]) = ⟨q, 0, 0, 0⟩ := by ext <;> simp
  rw [e, nrd_mk] at hM
  rw [e, trd_mk] at hT
  exact int_of_two_mul_of_sq_add (s := 0) ⟨T, hT⟩ ⟨M, by rw [hM]; ring⟩

/-! ## The span of `1` and `α` -/

section Span

variable {s m : ℤ} (hs : s ^ 2 < 4 * m) {α : ℍ[ℚ, a, b]} (hα : IsQuadraticDatum s m α)

include hs hα in
theorem nrd_trd_span (u w : ℚ) :
    nrd (u • (1 : ℍ[ℚ, a, b]) + w • α) = u ^ 2 + u * w * s + w ^ 2 * m ∧
      trd (u • (1 : ℍ[ℚ, a, b]) + w • α) = 2 * u + w * s := by
  have he4 : (((4 * m - s ^ 2).toNat : ℕ) : ℤ) = 4 * m - s ^ 2 := Int.toNat_of_nonneg (by omega)
  obtain ⟨-, hπ⟩ := D2.quadraticDatum_pure s m α hα (4 * m - s ^ 2).toNat he4 (by omega)
  have hre := (nrd_re_of_datum hα hs).2
  have he4' : ((((4 * m - s ^ 2).toNat : ℕ) : ℚ)) = 4 * m - s ^ 2 := by exact_mod_cast he4
  rw [he4', nrd_mk] at hπ
  obtain ⟨r, x, y, z⟩ := α
  simp only at hre hπ
  have e : u • (1 : ℍ[ℚ, a, b]) + w • (⟨r, x, y, z⟩ : ℍ[ℚ, a, b]) = ⟨u + w * r, w * x, w * y, w * z⟩ := by
    ext <;> simp
  rw [e, nrd_mk, trd_mk, hre]
  constructor
  · linear_combination w ^ 2 * hπ
  · ring

include hs hα in
theorem imag_ne_zero : ¬ (α.imI = 0 ∧ α.imJ = 0 ∧ α.imK = 0) := by
  have he4 : (((4 * m - s ^ 2).toNat : ℕ) : ℤ) = 4 * m - s ^ 2 := Int.toNat_of_nonneg (by omega)
  obtain ⟨-, hπ⟩ := D2.quadraticDatum_pure s m α hα (4 * m - s ^ 2).toNat he4 (by omega)
  rintro ⟨h1, h2, h3⟩
  rw [nrd_mk, h1, h2, h3] at hπ
  have : (0 : ℚ) < (((4 * m - s ^ 2).toNat : ℕ) : ℚ) / 4 := by
    have : (0 : ℚ) < (((4 * m - s ^ 2).toNat : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < (4 * m - s ^ 2).toNat)
    positivity
  rw [← hπ] at this
  norm_num at this

include hs hα in
/-- `1, α` are independent over `ℚ`. -/
theorem coords_eq {A B A' B' : ℚ} (h : A • (1 : ℍ[ℚ, a, b]) + B • α = A' • (1 : ℍ[ℚ, a, b]) + B' • α) :
    A = A' ∧ B = B' := by
  have hI := congrArg QuaternionAlgebra.imI h
  have hJ := congrArg QuaternionAlgebra.imJ h
  have hK := congrArg QuaternionAlgebra.imK h
  have hR := congrArg QuaternionAlgebra.re h
  simp at hI hJ hK hR
  have hB : B = B' := by
    by_contra hne
    apply imag_ne_zero hs hα
    exact ⟨hI.resolve_left hne, hJ.resolve_left hne, hK.resolve_left hne⟩
  subst hB
  exact ⟨by linarith, rfl⟩

end Span

/-! ## The generator of `K ∩ O` -/

/-- **`K ∩ O ∋ (c + α)/f`** when `α` has conductor `f` in the order `O`. -/
theorem exists_gen_of_conductor {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {s m : ℤ} (hs : s ^ 2 < 4 * m)
    {α : ℍ[ℚ, a, b]} (hα : IsQuadraticDatum s m α) (hαO : α ∈ O) {f : ℕ} (hf : 0 < f)
    (hcond : HasEmbeddingConductor O α f) :
    ∃ c : ℤ, ((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α ∈ O := by
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  -- the α-coefficients, times `f`
  let J : AddSubgroup ℤ :=
    { carrier := {k | ∃ u : ℚ, u • (1 : ℍ[ℚ, a, b]) + ((k : ℚ) / f) • α ∈ O}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro k k' ⟨u, hu⟩ ⟨u', hu'⟩
        refine ⟨u + u', ?_⟩
        have := add_mem hu hu'
        convert this using 1
        push_cast
        rw [add_div, add_smul, add_smul]
        abel
      neg_mem' := by
        rintro k ⟨u, hu⟩
        refine ⟨-u, ?_⟩
        have := neg_mem hu
        convert this using 1
        push_cast
        rw [neg_div, neg_smul, neg_smul, neg_add] }
  have hJ : ∀ k : ℤ, k ∈ J ↔ ∃ u : ℚ, u • (1 : ℍ[ℚ, a, b]) + ((k : ℚ) / f) • α ∈ O := fun k => Iff.rfl
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic J
  have hdvdJ : ∀ k ∈ J, g ∣ k := by
    intro k hk
    rw [hg, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨n, rfl⟩ := hk
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have hgJ : g ∈ J := by rw [hg]; exact AddSubgroup.subset_closure rfl
  have hfJ : (f : ℤ) ∈ J := ⟨0, by rw [zero_smul, zero_add, Int.cast_natCast, div_self hf', one_smul]; exact hαO⟩
  -- `g' = |g|`, a positive divisor of `f` in `J`
  set g' : ℕ := g.natAbs with hg'
  have hg'J : (g' : ℤ) ∈ J := by
    rcases Int.natAbs_eq g with h | h
    · rw [← h]; exact hgJ
    · have : (g' : ℤ) = -g := by rw [h, neg_neg]
      rw [this]; exact J.neg_mem hgJ
  have hg'dvd : ∀ k ∈ J, (g' : ℤ) ∣ k := fun k hk => (Int.natAbs_dvd.2 (hdvdJ k hk))
  have hg'f : g' ∣ f := by exact_mod_cast hg'dvd _ hfJ
  obtain ⟨d, hd⟩ := hg'f
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd; omega
    · exact h
  have hg'0 : 0 < g' := by
    rcases Nat.eq_zero_or_pos g' with h | h
    · rw [h, zero_mul] at hd; omega
    · exact h
  obtain ⟨u₀, hu₀⟩ := (hJ _).1 hg'J
  -- `d u₀ ∈ ℤ`
  have hfd : ((g' : ℤ) : ℚ) / f = 1 / d := by
    rw [hd]; push_cast
    field_simp
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hr : ∃ k : ℤ, (k : ℚ) = d * u₀ := by
    obtain ⟨⟨M, hM⟩, ⟨T, hT⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hu₀
    obtain ⟨hn, ht⟩ := nrd_trd_span hs hα u₀ (((g' : ℤ) : ℚ) / f)
    rw [hn] at hM
    rw [ht] at hT
    rw [hfd] at hM hT
    refine int_of_two_mul_of_sq_add (s := s) ⟨d * T - s, ?_⟩ ⟨d ^ 2 * M - m, ?_⟩
    · push_cast; rw [hT]; field_simp; ring
    · push_cast; rw [hM]; field_simp; ring
  obtain ⟨r, hrd⟩ := hr
  -- `CondAt O α d`
  have hCd : CondAt O α d := by
    rintro x hx ⟨c, e, rfl⟩
    obtain ⟨p, q, hpq⟩ := hcond.1 _ hx ⟨c, e, rfl⟩
    have hcoef := coords_eq hs hα (A := f * c) (B := f * e) (A' := p) (B' := q) (by
      rw [← hpq, smul_add, smul_smul, smul_smul])
    have he : e = (q : ℚ) / f := by field_simp; linarith [hcoef.2]
    have hqJ : q ∈ J := ⟨c, by rw [← he]; exact hx⟩
    obtain ⟨j, hj⟩ := hg'dvd q hqJ
    -- `x − j y₀` is rational, hence integral
    have hk : ∃ k : ℤ, (k : ℚ) = c - j * u₀ := by
      apply int_of_smul_one_mem hO
      have hmem := sub_mem hx (Submodule.smul_mem O j hu₀)
      have e2 : (c - j * u₀) • (1 : ℍ[ℚ, a, b]) = c • (1 : ℍ[ℚ, a, b]) + e • α -
          j • (u₀ • (1 : ℍ[ℚ, a, b]) + (((g' : ℤ) : ℚ) / f) • α) := by
        rw [he, hj, ← Int.cast_smul_eq_zsmul ℚ]
        push_cast
        module
      rw [e2]; exact hmem
    obtain ⟨k, hk⟩ := hk
    refine ⟨d * k + j * r, j, ?_⟩
    have hc : (c : ℚ) = k + j * u₀ := by linarith
    have hf'' : (f : ℚ) = g' * d := by rw [hd]; push_cast; ring
    have hg'' : (g' : ℚ) ≠ 0 := by exact_mod_cast hg'0.ne'
    have e3 : (d : ℚ) * (((g' : ℚ) * j) / ((g' : ℚ) * d)) = j := by field_simp
    rw [he, hj, hc, hf'', smul_add, smul_smul, smul_smul]
    push_cast
    rw [e3, hrd]
    congr 2
    ring
  -- minimality forces `g' = 1`, `d = f`
  have hdf : ¬ d < f := fun hlt => hcond.2 d hd0 hlt hCd
  have hg1 : g' = 1 := by
    rcases Nat.lt_or_ge g' 2 with h | h
    · omega
    · exfalso; apply hdf; rw [hd]; nlinarith
  rw [hg1, one_mul] at hd
  refine ⟨r, ?_⟩
  have : u₀ = (r : ℚ) / f := by rw [hrd, hd]; field_simp
  rw [← this]
  rw [hg1] at hu₀
  have h1f : (((1 : ℕ) : ℤ) : ℚ) / f = 1 / f := by push_cast; rfl
  rw [h1f] at hu₀
  exact hu₀

/-! ## V1 -/

theorem sq_dvd_of_four_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {X Y : ℤ} (h : 4 * X = (p : ℤ) ^ 2 * Y) :
    (p : ℤ) ^ 2 ∣ X := by
  have hc : IsCoprime ((p : ℤ) ^ 2) 4 := by
    have h1 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
    have h2 : Nat.Coprime (p ^ 2) (2 ^ 2) := Nat.Coprime.pow 2 2 h1
    have := Nat.isCoprime_iff_coprime.2 h2
    push_cast at this
    norm_num at this
    exact this
  exact hc.dvd_of_dvd_mul_left ⟨Y, by rw [h]⟩

/-- **V1.** When `p` divides the conductor of `O_e` (`p² ∣ e`) nothing of conductor `f` embeds in a maximal order. -/
theorem not_hasEmbeddingConductor_of_sq_dvd' (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hdef : IsDefiniteRamifiedExactlyAt a b p) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α : ℍ[ℚ, a, b]}
    (hα : α ∈ Submodule.conjByFiniteIdele Λ x) (hαd : IsQuadraticDatum s m α)
    (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e) (hpe : p ^ 2 ∣ e) :
    ¬ HasEmbeddingConductor (Submodule.conjByFiniteIdele Λ x) α f := by
  intro hcond
  have hOmax : IsMaximalOrder (Submodule.conjByFiniteIdele Λ x) := QuaternionAlgebra.IsMaximalOrder.conjByFiniteIdele hΛ x
  have hO : IsOrder (Submodule.conjByFiniteIdele Λ x) := hOmax.isOrder
  have hp2 : p ≠ 2 := by omega
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨c, hc⟩ := exists_gen_of_conductor hO hs hαd hα hf hcond
  obtain ⟨hnw, htw⟩ := nrd_trd_span hs hαd ((c : ℚ) / f) (1 / (f : ℚ))
  obtain ⟨⟨M, hM⟩, ⟨T, hT⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hc
  rw [hnw] at hM
  rw [htw] at hT
  have hN' : 4 * (m : ℚ) - s ^ 2 = f * f * e := by exact_mod_cast hN
  have hdisc : (T : ℚ) ^ 2 - 4 * M = -e := by
    rw [hT, hM]
    field_simp
    linear_combination (-1 : ℚ) * hN'
  have hdisc' : T ^ 2 - 4 * M = -(e : ℤ) := by exact_mod_cast hdisc
  obtain ⟨e', he'⟩ := hpe
  -- the shift `c'` with `2c' ≡ T (mod p²)`
  have hodd : (p ^ 2 + 1) % 2 = 0 := by
    have : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
    have : (p ^ 2) % 2 = 1 := by rw [Nat.pow_mod, this]
    omega
  set c' : ℤ := T * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) with hc'
  have h2c' : 2 * c' - T = (p : ℤ) ^ 2 * T := by
    have : (2 : ℤ) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 + 1 := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hodd)
      exact_mod_cast this
    rw [hc']
    linear_combination T * this
  have hX : (p : ℤ) ^ 2 ∣ M - c' * T + c' ^ 2 := by
    refine sq_dvd_of_four_mul hp.out hp2 (Y := (p : ℤ) ^ 2 * T ^ 2 + e') ?_
    have : 4 * (M - c' * T + c' ^ 2) = (2 * c' - T) ^ 2 - (T ^ 2 - 4 * M) := by ring
    rw [this, h2c', hdisc', he']
    push_cast
    ring
  obtain ⟨K₀, hK₀⟩ := hX
  -- `z = (w − c')/p`
  set w : ℍ[ℚ, a, b] := ((c : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α with hw
  set z : ℍ[ℚ, a, b] := (1 / (p : ℚ)) • (w - (c' : ℚ) • (1 : ℍ[ℚ, a, b])) with hz
  have hz' : z = (((c : ℚ) / f - c') / p) • (1 : ℍ[ℚ, a, b]) + (1 / ((f : ℚ) * p)) • α := by
    rw [hz, hw]
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
    rw [show (1 / (p : ℚ)) * ((c : ℚ) / f) = ((c : ℚ) / f) / p by ring,
      show (1 / (p : ℚ)) * (1 / (f : ℚ)) = 1 / ((f : ℚ) * p) by ring,
      show (1 / (p : ℚ)) * (c' : ℚ) = (c' : ℚ) / p by ring]
    rw [sub_div, sub_smul]
    abel
  have hnz : nrd z = K₀ := by
    rw [hz', (nrd_trd_span hs hαd _ _).1]
    have hK : ((M : ℚ) - c' * T + c' ^ 2) = (p : ℚ) ^ 2 * K₀ := by exact_mod_cast hK₀
    rw [hM, hT] at hK
    have hp2' : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
    field_simp
    field_simp at hK
    linear_combination hK
  have hwO : w - (c' : ℚ) • (1 : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x := by
    refine sub_mem hc ?_
    have : (c' : ℚ) • (1 : ℍ[ℚ, a, b]) = c' • (1 : ℍ[ℚ, a, b]) := by
      rw [← Int.cast_smul_eq_zsmul ℚ]
    rw [this]
    exact Submodule.smul_mem _ _ hO.one_mem
  have hzO : z ∈ Submodule.conjByFiniteIdele Λ x := by
    rw [mem_iff_forall_tmul_one_mem_localBox _ hO.fg hO.spanTop]
    intro v
    by_cases hpv : (p : 𝓞 ℚ) ∈ v.asIdeal
    · have hdiv : ∀ y : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ, y ≠ 0 → IsUnit y := (hdef.2.2 v).mpr hpv
      obtain ⟨φ, -, hφ⟩ := QuaternionAlgebra.exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv
        (R := ℚ) (S := v.adicCompletion ℚ) (c₁ := a) (c₂ := (0 : ℚ)) (c₃ := b)
        (d₁ := algebraMap ℚ (v.adicCompletion ℚ) a) (d₂ := (0 : v.adicCompletion ℚ))
        (d₃ := algebraMap ℚ (v.adicCompletion ℚ) b) rfl (map_zero _) rfl
        (AlgEquiv.refl : ℍ[v.adicCompletion ℚ, algebraMap ℚ (v.adicCompletion ℚ) a,
          algebraMap ℚ (v.adicCompletion ℚ) b] ≃ₐ[v.adicCompletion ℚ]
          ℍ[v.adicCompletion ℚ, algebraMap ℚ (v.adicCompletion ℚ) a, algebraMap ℚ (v.adicCompletion ℚ) b])
      have hφ' : ∀ (y : ℍ[ℚ, a, b]) (r : v.adicCompletion ℚ),
          φ (y ⊗ₜ[ℚ] r) = r • (⟨algebraMap ℚ (v.adicCompletion ℚ) y.re, algebraMap ℚ (v.adicCompletion ℚ) y.imI,
            algebraMap ℚ (v.adicCompletion ℚ) y.imJ, algebraMap ℚ (v.adicCompletion ℚ) y.imK⟩ :
            ℍ[v.adicCompletion ℚ, algebraMap ℚ (v.adicCompletion ℚ) a, algebraMap ℚ (v.adicCompletion ℚ) b]) := by
        intro y r; rw [hφ]; rfl
      rw [QuaternionAlgebra.IsMaximalOrder.mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit hOmax v
        hdiv φ hφ', Tr.nrd_φ_tmul v φ hφ', one_pow, one_mul, hnz, map_intCast]
      exact intCast_mem _ K₀
    · have e1 : z ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ) =
          (1 / (p : ℚ)) • ((w - (c' : ℚ) • (1 : ℍ[ℚ, a, b])) ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) := by
        rw [hz, TensorProduct.smul_tmul']
      rw [e1]
      refine ratCast_smul_mem_localBox _ v (tmul_one_mem_localBox _ v hwO) _ ?_
      rw [one_div, map_inv₀, valuation_natCast_eq_one_of_notMem v p hpv, inv_one]
  -- the conductor `f` forbids `α`-coefficient `1/(fp)`
  obtain ⟨P, Q, hPQ⟩ := hcond.1 z hzO ⟨_, _, hz'⟩
  rw [hz', smul_add, smul_smul, smul_smul] at hPQ
  have hco := (coords_eq hs hαd hPQ).2
  have : (Q : ℚ) * p = 1 := by
    rw [← hco]; field_simp
  have hQ : (Q : ℤ) * p = 1 := by exact_mod_cast this
  have := Int.eq_one_or_neg_one_of_mul_eq_one' hQ
  rcases this with ⟨-, h1⟩ | ⟨-, h1⟩
  · have : (p : ℤ) = 1 := h1
    have : p = 1 := by exact_mod_cast this
    exact hp.out.one_lt.ne' this
  · have : (p : ℤ) = -1 := h1
    omega

end RH.EichlerTrace.D3
