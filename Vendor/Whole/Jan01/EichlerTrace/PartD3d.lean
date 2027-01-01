import Vendor.Whole.Jan01.EichlerTrace.PartD3c

/-!
# Part D3d: **V2**, a split prime embeds nothing

If `(−e/p) = 1` and `4m − s² = f² e`, no root of `X² − sX + m` lies in `B`: its pure part `π` has
`a π₁² + b π₂² − ab π₃² = −(4m − s²)/4 = (f z/2)²` with `z² = −e` in `ℚ_p` (Hensel), so `ℍ[ℚ_p, a, b]` is isotropic
(`RH.CdData.not_aniso_of_sq`), against `B_p` being a division algebra (`IsDefiniteRamifiedExactlyAt`,
`RH.CdData.forall_isUnit_tensor_iff`, `aniso_adicCompletion_iff`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

/-- A nonzero square mod `q` is a square in `ℤ_q`. -/
theorem exists_padic_sqrt {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (d : ℤ) (c : ZMod q) (hc : c ^ 2 = (d : ZMod q))
    (hd : (d : ZMod q) ≠ 0) : ∃ z : ℤ_[q], z ^ 2 = (d : ℤ_[q]) := by
  have hc0 : c ≠ 0 := by rintro rfl; apply hd; rw [← hc]; ring
  set a₀ : ℤ_[q] := ((c.val : ℕ) : ℤ_[q])
  have hta : PadicInt.toZMod a₀ = c := by simp [a₀]
  have h2 : ‖(2 : ℤ_[q]) * a₀‖ = 1 := by
    apply D2.norm_eq_one_of_toZMod_ne_zero
    rw [map_mul, hta, map_ofNat]
    refine mul_ne_zero ?_ hc0
    intro h2
    have : (q : ℕ) ∣ 2 := by
      exact (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h2)
    have hle := Nat.le_of_dvd (by norm_num) this
    have := (Fact.out : q.Prime).two_le
    omega
  refine RH.CdData.exists_sq_eq_of_norm (d : ℤ_[q]) a₀ ?_
  rw [h2, one_pow]
  apply (PadicInt.norm_lt_one_iff_dvd _).2
  apply (RH.CdData.toZMod_eq_zero_iff _).1
  rw [map_sub, map_pow, hta, hc, map_intCast, sub_self]

/-- **V2, the core over `ℚ_q`.** -/
theorem false_of_split_core {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hAn : RH.CdData.Aniso ℚ_[q] (a : ℚ_[q]) (b : ℚ_[q])) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α : ℍ[ℚ, a, b]}
    (hαd : IsQuadraticDatum s m α) (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e)
    (c : ZMod q) (hc : c ^ 2 = ((-(e : ℤ) : ℤ) : ZMod q)) (he : ((-(e : ℤ) : ℤ) : ZMod q) ≠ 0) : False := by
  obtain ⟨z₀, hz₀⟩ := exists_padic_sqrt hq2 (-(e : ℤ)) c hc he
  have he4 : (((4 * m - s ^ 2).toNat : ℕ) : ℤ) = 4 * m - s ^ 2 := Int.toNat_of_nonneg (by omega)
  obtain ⟨-, hπ⟩ := D2.quadraticDatum_pure s m α hαd (4 * m - s ^ 2).toNat he4 (by omega)
  rw [nrd_mk] at hπ
  have he4' : ((((4 * m - s ^ 2).toNat : ℕ) : ℚ)) = f * f * e := by
    have : ((((4 * m - s ^ 2).toNat : ℕ) : ℤ) : ℚ) = ((f * f * e : ℤ) : ℚ) := by rw [he4, hN]
    push_cast at this
    exact this
  rw [he4'] at hπ
  set z : ℚ_[q] := (f : ℚ_[q]) * (z₀ : ℚ_[q]) / 2
  have hz0 : z ≠ 0 := by
    have hf' : (f : ℚ_[q]) ≠ 0 := by exact_mod_cast hf.ne'
    have hz₀0 : (z₀ : ℚ_[q]) ≠ 0 := by
      intro h0
      have : z₀ = 0 := PadicInt.ext (by rw [h0]; rfl)
      rw [this, zero_pow two_ne_zero] at hz₀
      apply he
      have := congrArg PadicInt.toZMod hz₀
      rw [map_zero, map_intCast] at this
      exact this.symm
    exact div_ne_zero (mul_ne_zero hf' hz₀0) two_ne_zero
  have hzsq : (z₀ : ℚ_[q]) ^ 2 = ((-(e : ℤ) : ℤ) : ℚ_[q]) := by
    have := congrArg (fun y : ℤ_[q] => (y : ℚ_[q])) hz₀
    simpa using this
  apply RH.CdData.not_aniso_of_sq (a : ℚ_[q]) (b : ℚ_[q]) z (α.imI : ℚ_[q]) (α.imJ : ℚ_[q]) (α.imK : ℚ_[q]) ?_ hz0 hAn
  have hπ' : ((a * α.imI ^ 2 + b * α.imJ ^ 2 - a * b * α.imK ^ 2 : ℚ) : ℚ_[q]) = ((-(f * f * e : ℚ) / 4 : ℚ) : ℚ_[q]) := by
    congr 1
    linarith
  push_cast at hπ'
  rw [hπ']
  simp only [z, div_pow, mul_pow, hzsq]
  push_cast
  ring

/-- **V2.** When `p` splits in `ℚ(√−e)` nothing embeds in `B`. -/
theorem false_of_split' (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    {s m : ℤ} (hs : s ^ 2 < 4 * m) {α : ℍ[ℚ, a, b]} (hαd : IsQuadraticDatum s m α)
    (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e) (hsplit : eulerSym p (-(e : ℤ)) = 1) : False := by
  obtain ⟨v, hpv⟩ : ∃ v : HeightOneSpectrum (𝓞 ℚ), (p : 𝓞 ℚ) ∈ v.asIdeal :=
    ⟨_, P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele.q_mem_asIdeal
      p hp.out⟩
  have hdiv := (hdef.2.2 v).mpr hpv
  have hAn := (RH.CdData.aniso_adicCompletion_iff v a b).1
    ((RH.CdData.forall_isUnit_tensor_iff (v.adicCompletion ℚ) a b).1 hdiv)
  have hq := (RH.CdData.mem_asIdeal_iff v p hp.out).1 hpv
  subst hq
  unfold eulerSym at hsplit
  have h0 : ((-(e : ℤ) : ℤ) : ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ≠ 0 := by
    intro h; rw [if_pos h] at hsplit; norm_num at hsplit
  have h1 : ((-(e : ℤ) : ℤ) : ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ^
      (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) - 1) / 2) = 1 := by
    by_contra h; rw [if_neg h0, if_neg h] at hsplit; norm_num at hsplit
  obtain ⟨c, hc⟩ := (ZMod.euler_criterion (Rat.HeightOneSpectrum.primesEquiv v : ℕ) h0).2 (by
    have hodd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) % 2 = 1 :=
      Nat.odd_iff.1 ((Fact.out : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime).odd_of_ne_two (by omega))
    have : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) / 2 = ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) - 1) / 2 := by
      omega
    rw [this]; exact h1)
  exact false_of_split_core (by omega) hAn hs hαd f e hf hN c (by rw [hc]; ring) h0

end RH.EichlerTrace.D3
