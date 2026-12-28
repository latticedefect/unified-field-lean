import Vendor.Whole.Dec28.OneFrobenius.HoleCohomology
import Vendor.Whole.Dec18.TurokCmHartnollMp.RankinPower

/-!
# The stalks of `Sym^k`: on the Tate module, from point counts, and on the Kuga–Sato class of `E^k`

Tom, 2026-12-28: "go ham claude its candy land here".

`RH.TauSheaf` (December 28) reduces Ramanujan for `τ` to two inputs; the first, `Sym10Sheaf p`, is Weil II for the lisse
sheaf `ℱ = Sym¹⁰ R¹π_*ℚ_ℓ` on the `(A, B)` surface, whose trace of Frobenius at the point `E` is
`RH.LefschetzTau.symTrace 10 a_E q`. Here that summand is read off the curve three ways.

* **The virtual decomposition `Sym^{k+2} = ψ^{k+2} + det ⊗ Sym^k`** (`symTrace_add_two`): `h_{k+2}(a, q) =
  s_{k+2}(a, q) + q·h_k(a, q)`, with `s` the power sums (`RH.CurveZeta.powerSum`). An identity of integer sequences.
* **On the Tate module** (`trace_pow_eq_powerSum`, `symStalk_tate`): for `W` over `𝔽_p` and `ℓ ≠ p`, the trace of `σⁿ` on
  `T_ℓ` is `s_n(a_p, p)`, so `h_{k+2}(a_p, p) = tr(σ^{k+2} | T_ℓ) + p·h_k(a_p, p)`. The `Sym^{k+2}` stalk is the `ℓ`-adic
  trace of a power of Frobenius plus the twisted `Sym^k` stalk.
* **From point counts** (`sym10_counts`): `h₁₀(a_p, p) = Σ_{j<5} pʲ (p^{10−2j} + 1 − #W(𝔽_{p^{10−2j}})) + p⁵`. The stalk
  of TauSheaf's sheaf at a curve is a combination of its point counts over `𝔽_{p²}, …, 𝔽_{p¹⁰}`.
* **On the Kuga–Sato class** (`ksClass`, `Fr_ksClass`, `ksClass_ne_zero`, `kugaSato_trace`, `kugaSato_pure`): in the Hodge
  model `Λ (s + t)` of `H*(E^{s+t})`, the class `dz₁ ∧ … ∧ dz_s ∧ dz̄_{s+1} ∧ … ∧ dz̄_{s+t}` is not zero and is an eigenvector
  of Frobenius with eigenvalue `π^s π̄^t`, of absolute value `q^{(s+t)/2}`; summed over `s + t = k` the eigenvalues are
  `h_k(a, q)`. These are the classes of `Sym^k H¹(E) ⊂ H^k(E^k)`, the fibre of Deligne's Kuga–Sato variety.
* **The curve** (`sym10_model`): for `W` over `𝔽_p` the eleven classes of `E^{10}` carry the eigenvalues whose sum is
  TauSheaf's summand `h₁₀(a_p, p)`, each pure of weight `10`.

What was there, used by name: `RH.LefschetzTau.symTrace`; `RH.RankinPower.symSum`, `symTrace_eq_symSum`;
`RH.CurveZeta.powerSum`, `count_eq`, `trace_rep_pow`, `frob₁`; `RH.CMTorus.HodgeRing.e`, `eb`, `α`, `β`, `bas`, `frob`, `Fr`,
`frob_e`, `frob_eb`, `holeShape_normSq`, `ιMulti_bas_ne_zero`; `RH.OneFrobenius.trace_sq_lt`, `curveZeta_trace_eq`.

**Triviality.** `symTrace_add_two` is a recursion identity; `sym10_counts` is it unrolled with `count_eq`. The content of
`symStalk_tate` is the Fermat tree's trace on `T_ℓ` carried to powers (December 25). `ksClass_ne_zero` is what keeps
`Fr_ksClass` from being vacuous: the projection killing every `dxᵢ` sends the class to `dy₁ ∧ … ∧ dy_{s+t}`, a product of
distinct basis vectors. Not here: the sheaf `ℱ` itself, and Weil II on the `j`-line (TauSheaf's input).
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine RH.LefschetzTau

namespace RH.OneFrobenius

open RH.CMTorus.HodgeRing ExteriorAlgebra

/-! ## 1. `Sym^{k+2} = ψ^{k+2} + det ⊗ Sym^k` -/

/-- **`h_{k+2} = s_{k+2} + q h_k`**: the `Sym^{k+2}` trace is the power sum plus the twisted `Sym^k` trace. -/
theorem symTrace_add_two (a q : ℤ) :
    ∀ k : ℕ, symTrace (k + 2) a q = RH.CurveZeta.powerSum a q (k + 2) + q * symTrace k a q
  | 0 => by
    show a * a - q * 1 = (a * a - q * 2) + q * 1
    ring
  | 1 => by
    show a * (a * a - q * 1) - q * a = (a * (a * a - q * 2) - q * a) + q * a
    ring
  | k + 2 => by
    have h1 := symTrace_add_two a q (k + 1)
    have h0 := symTrace_add_two a q k
    have e1 : symTrace (k + 4) a q = a * symTrace (k + 3) a q - q * symTrace (k + 2) a q := rfl
    have e2 : symTrace (k + 2) a q = a * symTrace (k + 1) a q - q * symTrace k a q := rfl
    have e3 : RH.CurveZeta.powerSum a q (k + 4) =
        a * RH.CurveZeta.powerSum a q (k + 3) - q * RH.CurveZeta.powerSum a q (k + 2) := rfl
    show symTrace (k + 4) a q = RH.CurveZeta.powerSum a q (k + 4) + q * symTrace (k + 2) a q
    linear_combination e1 - e3 + a * h1 - q * h0 - q * e2

/-! ## 2. On the Tate module -/

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

open scoped Classical in
/-- **The trace of `σⁿ` on `T_ℓ` is the power sum `s_n(a_p, p)`** (December 25's `trace_rep_pow` and `count_eq`). -/
theorem trace_pow_eq_powerSum (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : ZMod p) ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    LinearMap.trace ℤ_[ℓ] _ ((TateModule.rep ℓ (Affine.baseChange W (AlgebraicClosure (GaloisField p n))).Point
        Gal(AlgebraicClosure (GaloisField p n)/ZMod p) (RH.CurveZeta.frob₁ p n)) ^ n) =
      ((RH.CurveZeta.powerSum (RH.CurveZeta.trace p W) p n : ℤ) : ℤ_[ℓ]) := by
  rw [RH.CurveZeta.trace_rep_pow p hn W ℓ hℓ, RH.CurveZeta.count_eq p W hn]
  congr 1
  ring

open scoped Classical in
/-- **The `Sym^{k+2}` stalk on the Tate module**: `h_{k+2}(a_p, p) = tr(σ^{k+2} | T_ℓ) + p·h_k(a_p, p)`. -/
theorem symStalk_tate (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : ZMod p) ≠ 0) (k : ℕ) :
    ((symTrace (k + 2) (RH.CurveZeta.trace p W) p : ℤ) : ℤ_[ℓ]) =
      LinearMap.trace ℤ_[ℓ] _ ((TateModule.rep ℓ
          (Affine.baseChange W (AlgebraicClosure (GaloisField p (k + 2)))).Point
          Gal(AlgebraicClosure (GaloisField p (k + 2))/ZMod p) (RH.CurveZeta.frob₁ p (k + 2))) ^ (k + 2)) +
        (p : ℤ_[ℓ]) * ((symTrace k (RH.CurveZeta.trace p W) p : ℤ) : ℤ_[ℓ]) := by
  rw [trace_pow_eq_powerSum W ℓ hℓ (by omega : k + 2 ≠ 0), symTrace_add_two]
  push_cast
  ring

/-! ## 3. From point counts -/

/-- **TauSheaf's summand from point counts**: `h₁₀(a_p, p) = Σ_{j<5} pʲ (p^{10−2j} + 1 − #W(𝔽_{p^{10−2j}})) + p⁵`. -/
theorem sym10_counts :
    symTrace 10 (RH.CurveZeta.trace p W) p =
      ∑ j ∈ Finset.range 5, (p : ℤ) ^ j *
          ((p : ℤ) ^ (10 - 2 * j) + 1 - (RH.CurveZeta.count p W (10 - 2 * j) : ℤ)) + (p : ℤ) ^ 5 := by
  set a := RH.CurveZeta.trace p W
  have e8 : symTrace 10 a p = RH.CurveZeta.powerSum a p 10 + p * symTrace 8 a p := symTrace_add_two a p 8
  have e6 : symTrace 8 a p = RH.CurveZeta.powerSum a p 8 + p * symTrace 6 a p := symTrace_add_two a p 6
  have e4 : symTrace 6 a p = RH.CurveZeta.powerSum a p 6 + p * symTrace 4 a p := symTrace_add_two a p 4
  have e2 : symTrace 4 a p = RH.CurveZeta.powerSum a p 4 + p * symTrace 2 a p := symTrace_add_two a p 2
  have e0 : symTrace 2 a p = RH.CurveZeta.powerSum a p 2 + p * symTrace 0 a p := symTrace_add_two a p 0
  have hz : symTrace 0 a p = 1 := rfl
  have c10 := RH.CurveZeta.count_eq p W (by norm_num : (10 : ℕ) ≠ 0)
  have c8 := RH.CurveZeta.count_eq p W (by norm_num : (8 : ℕ) ≠ 0)
  have c6 := RH.CurveZeta.count_eq p W (by norm_num : (6 : ℕ) ≠ 0)
  have c4 := RH.CurveZeta.count_eq p W (by norm_num : (4 : ℕ) ≠ 0)
  have c2 := RH.CurveZeta.count_eq p W (by norm_num : (2 : ℕ) ≠ 0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linear_combination e8 + (p : ℤ) * e6 + (p : ℤ) ^ 2 * e4 + (p : ℤ) ^ 3 * e2 + (p : ℤ) ^ 4 * e0 +
    (p : ℤ) ^ 5 * hz + c10 + (p : ℤ) * c8 + (p : ℤ) ^ 2 * c6 + (p : ℤ) ^ 3 * c4 + (p : ℤ) ^ 4 * c2

/-! ## 4. The Kuga–Sato class of `E^{s+t}` -/

/-- The vectors `dz₁, …, dz_s, dz̄_{s+1}, …, dz̄_{s+t}`. -/
def ksVec (τ : ℂ) (s t : ℕ) : Fin (s + t) → M (s + t) :=
  Fin.append (fun i : Fin s => e (s + t) τ (Fin.castAdd t i)) (fun j : Fin t => eb (s + t) τ (Fin.natAdd s j))

/-- **The Kuga–Sato class** `dz₁ ∧ … ∧ dz_s ∧ dz̄_{s+1} ∧ … ∧ dz̄_{s+t}` in `H^{s+t}(E^{s+t})`. -/
def ksClass (τ : ℂ) (s t : ℕ) : Λ (s + t) := ιMulti ℂ (s + t) (ksVec τ s t)

/-- **Frobenius on the Kuga–Sato class is `π^s π̄^t`.** -/
theorem Fr_ksClass {a q : ℝ} (hb : a ^ 2 < 4 * q) (s t : ℕ) :
    Fr (s + t) a q (ksClass (holeShape q a - a) s t) =
      (holeShape q a ^ s * starRingEnd ℂ (holeShape q a) ^ t) • ksClass (holeShape q a - a) s t := by
  rw [ksClass, Fr, ExteriorAlgebra.map_apply_ιMulti]
  have hfun : (frob (s + t) a q ∘ ksVec (holeShape q a - a) s t) = fun r =>
      (Fin.append (fun _ : Fin s => holeShape q a) (fun _ : Fin t => starRingEnd ℂ (holeShape q a)) r) •
        ksVec (holeShape q a - a) s t r := by
    funext r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [Function.comp_apply, ksVec, Fin.append_left]
      exact frob_e hb _
    · simp only [Function.comp_apply, ksVec, Fin.append_right]
      exact frob_eb hb _
  rw [hfun, AlternatingMap.map_smul_univ, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The projection of `H¹` killing every `dxᵢ`. -/
def projβ (n : ℕ) : M n →ₗ[ℂ] M n :=
  (bas n).constr ℂ (Fin.append (fun _ : Fin n => (0 : M n)) (fun i : Fin n => β n i))

theorem projβ_α {n : ℕ} (i : Fin n) : projβ n (α n i) = 0 := by
  rw [projβ, α, Module.Basis.constr_basis, Fin.append_left]

theorem projβ_β {n : ℕ} (i : Fin n) : projβ n (β n i) = β n i := by
  rw [projβ, β, Module.Basis.constr_basis, Fin.append_right]
  rfl

theorem projβ_e {n : ℕ} (τ : ℂ) (i : Fin n) : projβ n (e n τ i) = β n i := by
  rw [e, map_add, map_smul, projβ_α, projβ_β, smul_zero, zero_add]

theorem projβ_eb {n : ℕ} (τ : ℂ) (i : Fin n) : projβ n (eb n τ i) = β n i := by
  rw [eb, map_add, map_smul, projβ_α, projβ_β, smul_zero, zero_add]

/-- **The Kuga–Sato class is not zero**: projected to the `dyᵢ` it is `dy₁ ∧ … ∧ dy_{s+t}`. -/
theorem ksClass_ne_zero (τ : ℂ) (s t : ℕ) : ksClass τ s t ≠ 0 := by
  intro h
  have h2 := congrArg (ExteriorAlgebra.map (projβ (s + t))) h
  rw [ksClass, ExteriorAlgebra.map_apply_ιMulti, map_zero] at h2
  have hfun : (projβ (s + t) ∘ ksVec τ s t) = bas (s + t) ∘ Fin.natAdd (s + t) := by
    funext r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [Function.comp_apply, ksVec, Fin.append_left, projβ_e]
      rfl
    · simp only [Function.comp_apply, ksVec, Fin.append_right, projβ_eb]
      rfl
  rw [hfun] at h2
  exact ιMulti_bas_ne_zero (n := s + t) (s + t) _ (Fin.natAdd_injective _ _) h2

/-- **The Kuga–Sato eigenvalues sum to `h_k`**: `Σ_{s ≤ k} π^s π̄^{k−s} = h_k(a, q)`. -/
theorem kugaSato_trace {a q : ℤ} (hb : (a : ℝ) ^ 2 < 4 * (q : ℝ)) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), holeShape (q : ℝ) (a : ℝ) ^ s * starRingEnd ℂ (holeShape (q : ℝ) (a : ℝ)) ^ (k - s) =
      ((symTrace k a q : ℤ) : ℂ) := by
  have h1 : holeShape (q : ℝ) (a : ℝ) + starRingEnd ℂ (holeShape (q : ℝ) (a : ℝ)) = ((a : ℤ) : ℂ) := by
    rw [Complex.add_conj, holeShape_re]
    push_cast
    ring
  have h2 : holeShape (q : ℝ) (a : ℝ) * starRingEnd ℂ (holeShape (q : ℝ) (a : ℝ)) = ((q : ℤ) : ℂ) := by
    rw [Complex.mul_conj, holeShape_normSq (show RH.WaveDoors.Band (a : ℝ) (q : ℝ) from hb.le)]
    push_cast
    rfl
  rw [RH.RankinPower.symTrace_eq_symSum a q _ _ h1 h2 k]
  rfl

/-- **Each Kuga–Sato eigenvalue is pure**: `‖π^s π̄^t‖ = √q^{s+t}`. -/
theorem kugaSato_pure {a q : ℝ} (hb : a ^ 2 < 4 * q) (s t : ℕ) :
    ‖holeShape q a ^ s * starRingEnd ℂ (holeShape q a) ^ t‖ = √q ^ (s + t) := by
  have hn : ‖holeShape q a‖ = √q := by
    rw [Complex.norm_def, holeShape_normSq (show RH.WaveDoors.Band a q from hb.le)]
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, hn, pow_add]

/-- **The `Sym¹⁰` stalk of a curve over `𝔽_p` in the Hodge model of `E^{10}`**: each Kuga–Sato class is a nonzero
eigenvector of Frobenius with an eigenvalue of size `p⁵`, and the eleven eigenvalues sum to TauSheaf's summand
`h₁₀(a_p, p)`. -/
theorem sym10_model :
    (∀ s : ℕ, ∀ t : ℕ, s + t = 10 →
      ksClass (holeShape (p : ℝ) (W.traceOfFrobenius : ℝ) - (W.traceOfFrobenius : ℝ)) s t ≠ 0 ∧
      Fr (s + t) (W.traceOfFrobenius : ℝ) (p : ℝ)
          (ksClass (holeShape (p : ℝ) (W.traceOfFrobenius : ℝ) - (W.traceOfFrobenius : ℝ)) s t) =
        (holeShape (p : ℝ) (W.traceOfFrobenius : ℝ) ^ s *
            starRingEnd ℂ (holeShape (p : ℝ) (W.traceOfFrobenius : ℝ)) ^ t) •
          ksClass (holeShape (p : ℝ) (W.traceOfFrobenius : ℝ) - (W.traceOfFrobenius : ℝ)) s t ∧
      ‖holeShape (p : ℝ) (W.traceOfFrobenius : ℝ) ^ s *
          starRingEnd ℂ (holeShape (p : ℝ) (W.traceOfFrobenius : ℝ)) ^ t‖ = (p : ℝ) ^ 5) ∧
    ∑ s ∈ Finset.range 11, holeShape (p : ℝ) (W.traceOfFrobenius : ℝ) ^ s *
        starRingEnd ℂ (holeShape (p : ℝ) (W.traceOfFrobenius : ℝ)) ^ (10 - s) =
      ((symTrace 10 W.traceOfFrobenius p : ℤ) : ℂ) := by
  have hb := trace_sq_lt W
  have hb' : ((W.traceOfFrobenius : ℤ) : ℝ) ^ 2 < 4 * (((p : ℕ) : ℤ) : ℝ) := by exact_mod_cast hb
  refine ⟨fun s t hst => ⟨ksClass_ne_zero _ s t, Fr_ksClass hb s t, ?_⟩, ?_⟩
  · rw [kugaSato_pure hb s t, hst]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hp]
  · have h := kugaSato_trace (a := W.traceOfFrobenius) (q := (p : ℤ)) hb' 10
    push_cast at h
    exact h

end RH.OneFrobenius
