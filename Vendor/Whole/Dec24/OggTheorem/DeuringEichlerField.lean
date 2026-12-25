import Mathlib

/-!
# The field `ℚ(√−p)` with its ring of integers and discriminant

For a prime `p` with `p % 4 = 1` or `3`, `qfield p` is `QuadraticAlgebra ℚ (−n) t`, the field `ℚ[θ]` with
`θ² = tθ − n`, where `(t, n) = (0, p)` when `p ≡ 1 mod 4` and `(1, (p + 1)/4)` when `p ≡ 3 mod 4`; so `θ = √−p` or
`(1 + √−p)/2`, and `t² − 4n = −4p` or `−p`.

* `qfield.numberField`, `finrank_qfield`, `nrComplexPlaces_qfield`: an imaginary quadratic field.
* `isIntegral_iff`: `x` is integral over `ℤ` exactly when `re x` and `im x` are integers, so `𝓞 = ℤ ⊕ ℤθ`
  (`intBasis`).
* `natAbs_discr_qfield`: `|disc| = p` when `p ≡ 3 mod 4` and `4p` otherwise.

On the proof path: the Deuring–Eichler count (`DeuringEichler.lean`) bounds the `𝔽_p`-rational supersingular `j` by the
class number of this field, through the action of the ideals of `𝓞` on the lattices of a definite quaternion algebra.
-/

set_option autoImplicit false

open NumberField Module QuadraticAlgebra

namespace RH.OggTheorem

/-- The trace of `θ`: `1` when `p ≡ 3 mod 4`, `0` otherwise. -/
def qt (p : ℕ) : ℕ := if p % 4 = 3 then 1 else 0

/-- The norm of `θ`: `(p + 1)/4` when `p ≡ 3 mod 4`, `p` otherwise. -/
def qn (p : ℕ) : ℕ := if p % 4 = 3 then (p + 1) / 4 else p

/-- `ℚ(θ)`, `θ² = tθ − n`: the field `ℚ(√−p)`. -/
abbrev qfield (p : ℕ) : Type := QuadraticAlgebra ℚ (-(qn p : ℚ)) (qt p : ℚ)

/-- The discriminant `4n − t²` is `p` or `4p`. -/
theorem four_qn_sub_qt_sq (p : ℕ) (hp : p % 4 = 1 ∨ p % 4 = 3) :
    4 * (qn p : ℤ) - (qt p : ℤ) ^ 2 = if p % 4 = 3 then (p : ℤ) else 4 * p := by
  rcases hp with h | h
  · simp [qn, qt, h]
  · have h4 : 4 * ((p + 1) / 4) = p + 1 := Nat.mul_div_cancel' (by omega)
    simp only [qn, qt, h, if_true]
    have : (4 : ℤ) * (((p + 1) / 4 : ℕ) : ℤ) = (p : ℤ) + 1 := by exact_mod_cast h4
    rw [this]
    ring

theorem four_qn_sub_qt_sq_pos (p : ℕ) (hp0 : 0 < p) (hp : p % 4 = 1 ∨ p % 4 = 3) :
    (0 : ℚ) < 4 * (qn p : ℚ) - (qt p : ℚ) ^ 2 := by
  have h := four_qn_sub_qt_sq p hp
  have h' : (4 * (qn p : ℚ) - (qt p : ℚ) ^ 2) = ((4 * (qn p : ℤ) - (qt p : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; ring
  rw [h', h]
  split_ifs <;> positivity

/-- No rational root of `X² − tX + n`. -/
theorem qfield_fact (p : ℕ) (hp0 : 0 < p) (hp : p % 4 = 1 ∨ p % 4 = 3) :
    ∀ r : ℚ, r ^ 2 ≠ -(qn p : ℚ) + (qt p : ℚ) * r := by
  intro r h
  have h1 := four_qn_sub_qt_sq_pos p hp0 hp
  nlinarith [sq_nonneg (2 * r - qt p)]

section Field

variable (p : ℕ) [hpr : Fact p.Prime] [hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3)]

instance qfield.fact : Fact (∀ r : ℚ, r ^ 2 ≠ -(qn p : ℚ) + (qt p : ℚ) * r) :=
  ⟨qfield_fact p hpr.out.pos hp4.out⟩

instance qfield.charZero : CharZero (qfield p) :=
  ⟨fun a b h => by simpa using congrArg QuadraticAlgebra.re h⟩

instance qfield.numberField : NumberField (qfield p) where
  to_finiteDimensional := by
    change Module.Finite ℚ (QuadraticAlgebra ℚ (-(qn p : ℚ)) (qt p : ℚ))
    infer_instance

omit hpr hp4 in
theorem finrank_qfield : finrank ℚ (qfield p) = 2 := QuadraticAlgebra.finrank_eq_two _ _

/-- The left multiplication matrix of `x` in the basis `1, θ`. -/
theorem leftMulMatrix_qfield (x : qfield p) :
    Algebra.leftMulMatrix (QuadraticAlgebra.basis (-(qn p : ℚ)) (qt p : ℚ)) x =
      !![x.re, -(qn p : ℚ) * x.im; x.im, x.re + (qt p : ℚ) * x.im] := by
  obtain ⟨r, i⟩ := x
  ext a c
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases a <;> fin_cases c <;>
    simp [QuadraticAlgebra.basis, QuadraticAlgebra.linearEquivTuple, Module.Basis.ofEquivFun,
      mk_mul_mk, QuadraticAlgebra.equivProd]

/-- `Tr(x) = 2 re x + t im x`. -/
theorem trace_qfield (x : qfield p) :
    Algebra.trace ℚ (qfield p) x = 2 * x.re + (qt p : ℚ) * x.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (-(qn p : ℚ)) (qt p : ℚ)), leftMulMatrix_qfield]
  simp [Matrix.trace_fin_two]
  ring

/-- `N(x) = re² + t re im + n im²`. -/
theorem norm_qfield (x : qfield p) :
    Algebra.norm ℚ x = x.re ^ 2 + (qt p : ℚ) * x.re * x.im + (qn p : ℚ) * x.im ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis (-(qn p : ℚ)) (qt p : ℚ)), leftMulMatrix_qfield]
  simp [Matrix.det_fin_two]
  ring

omit hpr hp4 in
/-- A rational number `q` with `p q²` an integer is an integer, for `p` prime. -/
theorem int_of_prime_mul_sq {q : ℚ} (hpp : p.Prime) (h : ∃ m : ℤ, (p : ℚ) * q ^ 2 = m) : ∃ c : ℤ, q = c := by
  obtain ⟨m, hm⟩ := h
  refine ⟨q.num, ?_⟩
  have hden : q.den = 1 := by
    have heq : (p : ℤ) * q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by
      have : (p : ℚ) * q.num ^ 2 = m * (q.den : ℚ) ^ 2 := by
        rw [← Rat.mul_den_eq_num, ← hm]; ring
      exact_mod_cast this
    have hdvd : ((q.den : ℤ) ^ 2) ∣ (p : ℤ) * q.num ^ 2 := ⟨m, by rw [heq]; ring⟩
    have hcop : IsCoprime ((q.den : ℤ) ^ 2) (q.num ^ 2) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := q.reduced
      rw [Int.gcd_comm]
      simpa [Int.gcd, Nat.Coprime] using this
    have hdp : ((q.den : ℤ) ^ 2) ∣ (p : ℤ) := hcop.dvd_of_dvd_mul_right hdvd
    have hdp' : q.den ^ 2 ∣ p := by exact_mod_cast hdp
    rcases (Nat.dvd_prime hpp).1 hdp' with h1 | h1
    · simpa using h1
    · exfalso
      have h2 := hpp.two_le
      have hd : q.den ∣ p := ⟨q.den, by rw [← h1]; ring⟩
      rcases (Nat.dvd_prime hpp).1 hd with h3 | h3
      · rw [h3] at h1; omega
      · rw [h3] at h1; nlinarith
  have := Rat.num_div_den q
  rw [hden] at this
  simpa using this.symm

/-- **The ring of integers.** `x` is integral over `ℤ` exactly when `re x` and `im x` are integers. -/
theorem isIntegral_iff (x : qfield p) :
    IsIntegral ℤ x ↔ (∃ c : ℤ, x.re = c) ∧ ∃ d : ℤ, x.im = d := by
  constructor
  · intro hx
    have htr := Algebra.isIntegral_trace (L := ℚ) (F := qfield p) hx
    have hno := Algebra.isIntegral_norm ℚ hx
    obtain ⟨T, hT⟩ := IsIntegrallyClosed.isIntegral_iff.1 htr
    obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 hno
    rw [trace_qfield] at hT
    rw [norm_qfield] at hN
    simp only [algebraMap_int_eq, eq_intCast] at hT hN
    clear htr hno hx
    generalize x.re = r at hT hN ⊢
    generalize x.im = i at hT hN ⊢
    have hpp : p.Prime := hpr.out
    have hD := four_qn_sub_qt_sq p hp4.out
    by_cases h3 : p % 4 = 3
    · have hqt : (qt p : ℚ) = 1 := by simp [qt, h3]
      have hqn : 4 * (qn p : ℚ) = p + 1 := by
        have h4 : 4 * ((p + 1) / 4) = p + 1 := Nat.mul_div_cancel' (by omega)
        simp only [qn, h3, if_true]
        exact_mod_cast h4
      rw [hqt] at hT hN
      have hkey : (p : ℚ) * i ^ 2 = 4 * N - T ^ 2 := by
        rw [hN, hT]; linear_combination (-i ^ 2) * hqn
      obtain ⟨d, hd⟩ := int_of_prime_mul_sq p hpp (q := i) ⟨4 * N - T ^ 2, by rw [hkey]; push_cast; ring⟩
      have hC : 2 * r = ((T - d : ℤ) : ℚ) := by push_cast; rw [hT, hd]; ring
      refine ⟨?_, ⟨d, hd⟩⟩
      have hEq : (4 * N : ℤ) = (T - d) ^ 2 + 2 * (T - d) * d + (p + 1) * d ^ 2 := by
        have : (4 * N : ℚ) = (2 * r) ^ 2 + 2 * (2 * r) * i + (4 * (qn p : ℚ)) * i ^ 2 := by
          rw [hN]; ring
        rw [hC, hd, hqn] at this
        exact_mod_cast this
      have heven : Even (T - d) := by
        by_contra hodd
        rw [Int.not_even_iff_odd] at hodd
        have h1 : Odd ((T - d) * ((T - d) + 2 * d)) :=
          hodd.mul (hodd.add_even (even_two_mul d))
        have hp1 : Even ((p : ℤ) + 1) := by
          have : (p : ℤ) % 4 = 3 := by exact_mod_cast h3
          exact Int.even_iff.2 (by omega)
        obtain ⟨k, hk⟩ := hp1
        have h2 : (T - d) * ((T - d) + 2 * d) = 2 * (2 * N - k * d ^ 2) := by
          linear_combination (-1 : ℤ) * hEq - d ^ 2 * hk
        rw [h2] at h1
        exact (Int.not_even_iff_odd.2 h1) ⟨2 * N - k * d ^ 2, by ring⟩
      obtain ⟨c, hc⟩ := heven
      exact ⟨c, by
        have : 2 * r = ((c + c : ℤ) : ℚ) := by rw [hC, hc]
        push_cast at this
        linarith⟩
    · have h1 : p % 4 = 1 := hp4.out.resolve_right h3
      have hqt : (qt p : ℚ) = 0 := by simp [qt, h3]
      have hqn : (qn p : ℚ) = p := by simp [qn, h3]
      rw [hqt] at hT hN
      rw [hqn] at hN
      obtain ⟨D, hDd⟩ := int_of_prime_mul_sq p hpp (q := 2 * i) ⟨4 * N - T ^ 2, by
        push_cast; rw [hN, hT]; ring⟩
      have hA : 2 * r = T := by rw [hT]; ring
      have hEq : (4 * N : ℤ) = T ^ 2 + (p : ℤ) * D ^ 2 := by
        have : (4 * N : ℚ) = (2 * r) ^ 2 + (p : ℚ) * (2 * i) ^ 2 := by
          rw [hN]; ring
        rw [hA, hDd] at this
        exact_mod_cast this
      have hz : ((T : ZMod 4)) ^ 2 + ((D : ZMod 4)) ^ 2 = 0 := by
        have h4 := congrArg (Int.cast : ℤ → ZMod 4) hEq
        push_cast at h4
        have hp4 : ((p : ℕ) : ZMod 4) = 1 := by
          rw [← ZMod.natCast_mod, h1]; rfl
        rw [hp4, one_mul] at h4
        rw [← h4]
        have : (4 : ZMod 4) = 0 := rfl
        rw [this, zero_mul]
      have hTD : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 = 0 → (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) := by decide
      have heven : ∀ z : ℤ, ((z : ZMod 4) = 0 ∨ (z : ZMod 4) = 2) → Even z := by
        intro z hz
        have h2 : ((z : ZMod 2)) = 0 := by
          have hcast := map_intCast (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)) z
          rcases hz with hz | hz
          · rw [← hcast, hz]; rfl
          · rw [← hcast, hz]; rfl
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
        exact even_iff_two_dvd.2 h2
      obtain ⟨hTe, hDe⟩ := hTD _ _ hz
      obtain ⟨c, hc⟩ := heven T hTe
      obtain ⟨d, hd⟩ := heven D hDe
      refine ⟨⟨c, ?_⟩, ⟨d, ?_⟩⟩
      · have : 2 * r = ((c + c : ℤ) : ℚ) := by rw [hA, hc]
        push_cast at this; linarith
      · have : 2 * i = ((d + d : ℤ) : ℚ) := by rw [hDd, hd]
        push_cast at this; linarith
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    have hθ : IsIntegral ℤ (ω : qfield p) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (qt p : ℤ) * Polynomial.X + Polynomial.C (qn p : ℤ), ?_, ?_⟩
      · monicity!
      · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X,
          Polynomial.eval₂_pow, Polynomial.eval₂_C]
        ext <;> simp [pow_two, omega, mk_mul_mk]
    have hx : x = (c : qfield p) + (d : qfield p) * ω := by
      ext <;> simp [hc, hd, omega]
    rw [hx]
    exact (isIntegral_algebraMap.add ((isIntegral_algebraMap).mul hθ) :)

/-- `θ` in the ring of integers. -/
def qθ : 𝓞 (qfield p) := ⟨ω, (isIntegral_iff p ω).2 ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩⟩

@[simp] theorem coe_qθ : ((qθ p : 𝓞 (qfield p)) : qfield p) = ω := rfl

@[simp] theorem algebraMap_qθ : algebraMap (𝓞 (qfield p)) (qfield p) (qθ p) = ω := rfl

/-- `θ² = tθ − n` in `𝓞`. -/
theorem qθ_sq : qθ p * qθ p = (qt p : 𝓞 (qfield p)) * qθ p - (qn p : 𝓞 (qfield p)) := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
  simp only [map_mul, map_sub, map_natCast, algebraMap_qθ]
  ext <;> simp [omega, mk_mul_mk]

/-- **Every integer of `ℚ(√−p)` is `c + dθ`.** -/
theorem exists_eq_add_mul_qθ (x : 𝓞 (qfield p)) : ∃ c d : ℤ, x = c + d * qθ p := by
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := (isIntegral_iff p (x : qfield p)).1 x.2
  refine ⟨c, d, RingOfIntegers.ext ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
  simp only [map_add, map_mul, map_intCast, algebraMap_qθ]
  ext <;> simp [← RingOfIntegers.coe_eq_algebraMap, hc, hd, omega]

theorem coe_add_mul_qθ_re (c d : ℤ) : ((c + d * qθ p : 𝓞 (qfield p)) : qfield p).re = c := by
  rw [RingOfIntegers.coe_eq_algebraMap]
  simp [omega]

theorem coe_add_mul_qθ_im (c d : ℤ) : ((c + d * qθ p : 𝓞 (qfield p)) : qfield p).im = d := by
  rw [RingOfIntegers.coe_eq_algebraMap]
  simp [omega]

/-- The integral basis `1, θ`. -/
noncomputable def intBasis : Module.Basis (Fin 2) ℤ (𝓞 (qfield p)) :=
  Module.Basis.mk (v := ![1, qθ p])
    (by
      rw [LinearIndependent.pair_iff]
      intro c d h
      have h' : ((c : 𝓞 (qfield p)) + d * qθ p) = 0 := by simpa [zsmul_eq_mul] using h
      have h1 := congrArg (fun z : 𝓞 (qfield p) => ((z : qfield p)).re) h'
      have h2 := congrArg (fun z : 𝓞 (qfield p) => ((z : qfield p)).im) h'
      simp only [coe_add_mul_qθ_re, coe_add_mul_qθ_im] at h1 h2
      simp at h1 h2
      exact ⟨h1, h2⟩)
    (by
      intro x _
      obtain ⟨c, d, rfl⟩ := exists_eq_add_mul_qθ p x
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨![c, d], by simp [Fin.sum_univ_two, zsmul_eq_mul]⟩)

@[simp] theorem intBasis_zero : intBasis p 0 = 1 := by simp [intBasis]

@[simp] theorem intBasis_one : intBasis p 1 = qθ p := by simp [intBasis]

/-- **The discriminant** is `t² − 4n`. -/
theorem discr_qfield : discr (qfield p) = (qt p : ℤ) ^ 2 - 4 * qn p := by
  apply Int.cast_injective (α := ℚ)
  rw [← NumberField.discr_eq_discr _ (intBasis p), ← eq_intCast (algebraMap ℤ ℚ) (Algebra.discr ℤ _),
    ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) (qfield p)]
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Module.Basis.localizationLocalization_apply,
    intBasis_zero, intBasis_one, map_one, one_mul, mul_one]
  have h1 : Algebra.trace ℚ (qfield p) 1 = 2 := by rw [trace_qfield]; simp
  have hθ : Algebra.trace ℚ (qfield p) (algebraMap (𝓞 (qfield p)) (qfield p) (qθ p)) = qt p := by
    rw [trace_qfield]; simp [omega]
  have hθ2 : Algebra.trace ℚ (qfield p) (algebraMap (𝓞 (qfield p)) (qfield p) (qθ p) *
      algebraMap (𝓞 (qfield p)) (qfield p) (qθ p)) = (qt p : ℚ) ^ 2 - 2 * qn p := by
    rw [trace_qfield]; simp [omega, mk_mul_mk]; ring
  rw [h1, hθ, hθ2]
  push_cast
  ring

theorem natAbs_discr_qfield : (discr (qfield p)).natAbs = if p % 4 = 3 then p else 4 * p := by
  rw [discr_qfield]
  have h := four_qn_sub_qt_sq p hp4.out
  have : (qt p : ℤ) ^ 2 - 4 * qn p = -(if p % 4 = 3 then (p : ℤ) else 4 * p) := by rw [← h]; ring
  rw [this, Int.natAbs_neg]
  split_ifs <;> omega

/-- **`ℚ(√−p)` is imaginary**: it has no real place, since `θ² − tθ + n` has no real root. -/
theorem nrRealPlaces_qfield : InfinitePlace.nrRealPlaces (qfield p) = 0 := by
  refine (@Fintype.card_eq_zero_iff _ (_)).2 ⟨fun ⟨w, hw⟩ => ?_⟩
  have hθ : (ω : qfield p) * ω = -(qn p : qfield p) + (qt p : qfield p) * ω := by
    ext <;> simp [omega, mk_mul_mk]
  have h := congrArg (InfinitePlace.embedding_of_isReal hw) hθ
  rw [map_mul, map_add, map_neg, map_mul, map_natCast, map_natCast] at h
  set f := InfinitePlace.embedding_of_isReal hw
  have hpos := four_qn_sub_qt_sq_pos p hpr.out.pos hp4.out
  have hpos' : (0 : ℝ) < 4 * (qn p : ℝ) - (qt p : ℝ) ^ 2 := by exact_mod_cast hpos
  nlinarith [sq_nonneg (2 * f ω - qt p)]

theorem nrComplexPlaces_qfield : InfinitePlace.nrComplexPlaces (qfield p) = 1 := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank (qfield p)
  rw [finrank_qfield, nrRealPlaces_qfield] at h
  omega

end Field

end RH.OggTheorem
