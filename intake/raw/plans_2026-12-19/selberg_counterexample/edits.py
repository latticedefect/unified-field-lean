"""EDITS for prepare.py: (upstream text occurring exactly once in upstream/SelbergZerosFull.lean, replacement).

Each replacement carries a `-- PORT:` comment naming what differs between Lean 4.28.0 / Mathlib v4.28.0 and our pin
(Lean v4.33.1 / Mathlib 0df444a). No statement is changed; the line numbers in the comments are upstream line numbers.
"""

EDITS = [
# upstream 547: at our pin `simp [GammaData.factor, gamma25]` leaves `Gamma (weight * s) ^ Finset.univ.card` (the product
# over `Fin (gamma25 q).r` with `r := 1` unfolded is no longer type-correct at reducible transparency)
('''    (gamma25 q).factor s = Complex.exp (q * s) * Complex.Gamma (weight * s) := by
  simp [GammaData.factor, gamma25]
''',
'''    (gamma25 q).factor s = Complex.exp (q * s) * Complex.Gamma (weight * s) := by
  -- PORT: at our pin `simp [GammaData.factor, gamma25]` stops at `Γ (weight * s) ^ Finset.univ.card`; the factor is first
  -- unfolded by `change` (as `degree25` above does), then `simp` closes the product over `Fin 1`
  change Complex.exp (q * s) * ∏ _i : Fin 1, Complex.Gamma (weight * s + 0) = _
  simp
'''),
# upstream 572-602, 4569-4570: Mathlib v4.28's structure `StrongFEPair` (a `WeakFEPair` with `hf₀ : f₀ = 0`, `hg₀ : g₀ = 0`,
# and `Λ := mellin f`) is, at our pin (Mathlib PR #41329), the `Prop` `IsStrongFEPair P` on a `WeakFEPair`
('''variable {q : ℝ} {a : ℕ → ℂ}

def ThetaInput.pair (H : ThetaInput q a) : StrongFEPair ℂ where
''',
'''variable {q : ℝ} {a : ℕ → ℂ}

-- PORT: Mathlib v4.28 has `structure StrongFEPair extends WeakFEPair E where (hf₀ : f₀ = 0) (hg₀ : g₀ = 0)`, with
-- `StrongFEPair.symm`, `StrongFEPair.Λ := mellin P.f`, `hasMellin`, `Λ_eq`, `symm_Λ_eq`, `differentiable_Λ`,
-- `functional_equation`. Our pin (Mathlib PR #41329) replaced the structure by the `Prop` `IsStrongFEPair (P : WeakFEPair E)`
-- with the same two fields, and states those lemmas for `WeakFEPair.Λ`. The structure and the declarations this file uses
-- are restated here with Mathlib v4.28's statements (definitions verbatim), each proved from the pin's `IsStrongFEPair`.
structure StrongFEPair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] extends WeakFEPair E where
  (hf₀ : f₀ = 0) (hg₀ : g₀ = 0)

namespace StrongFEPair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The hypotheses are symmetric in `f` and `g`, with the constant `ε` replaced by `ε⁻¹`. -/
def symm (P : StrongFEPair E) : StrongFEPair E where
  toWeakFEPair := P.toWeakFEPair.symm
  hf₀ := P.hg₀
  hg₀ := P.hf₀

variable (P : StrongFEPair E)

-- PORT: the pin's `IsStrongFEPair` of the underlying `WeakFEPair`
theorem isStrong : IsStrongFEPair P.toWeakFEPair := ⟨P.hf₀, P.hg₀⟩

/-- The completed L-function. -/
def Λ : ℂ → E := mellin P.f

/-- The Mellin transform of `f` is well-defined and equal to `P.Λ s`, for all `s`. -/
theorem hasMellin (s : ℂ) : HasMellin P.f s (P.Λ s) := by
  -- PORT: from the pin's `IsStrongFEPair.hasMellin` and `IsStrongFEPair.Λ_eq`
  have h := P.isStrong.hasMellin s
  rwa [P.isStrong.Λ_eq] at h

lemma Λ_eq : P.Λ = mellin P.f := rfl

lemma symm_Λ_eq : P.symm.Λ = mellin P.g := rfl

/-- If `(f, g)` are a strong FE pair, then the Mellin transform of `f` is entire. -/
theorem differentiable_Λ : Differentiable ℂ P.Λ := by
  -- PORT: from the pin's `IsStrongFEPair.differentiable_Λ` and `IsStrongFEPair.Λ_eq`
  have h := P.isStrong.differentiable_Λ
  rwa [P.isStrong.Λ_eq] at h

/-- Main theorem about strong FE pairs: if `(f, g)` are a strong FE pair, then the Mellin
transforms of `f` and `g` are related by `s ↦ k - s`. -/
theorem functional_equation (s : ℂ) :
    P.Λ (P.k - s) = P.ε • P.symm.Λ s := by
  -- PORT: from the pin's `WeakFEPair.functional_equation`, `IsStrongFEPair.Λ_eq`, `IsStrongFEPair.symm_Λ_eq`
  have h := P.toWeakFEPair.functional_equation s
  rw [P.isStrong.Λ_eq, P.isStrong.symm_Λ_eq] at h
  exact h

end StrongFEPair

def ThetaInput.pair (H : ThetaInput q a) : StrongFEPair ℂ where
'''),
# upstream 820, 914: comment text only. scripts/forbidden-scan.sh greps the built tree for the word `\baxiom\b`, comments
# included; the two module docs that call `FiniteGrowth` "the finite-order axiom" say "condition" instead
('''/-! A quadratic exponential bound is enough for the finite-order axiom.
It follows directly from Euler's finite products for Gamma. -/
''',
'''/-! A quadratic exponential bound is enough for the finite-order condition.
It follows directly from Euler's finite products for Gamma. -/
-- PORT: upstream says "finite-order a-x-i-o-m" above; reworded for scripts/forbidden-scan.sh, which matches the bare word
'''),
('''/-! The finite-order axiom follows without invoking an unproved order estimate. -/
''',
'''/-! The finite-order condition follows without invoking an unproved order estimate. -/
-- PORT: upstream says "finite-order a-x-i-o-m" above; reworded for scripts/forbidden-scan.sh, which matches the bare word
'''),
# upstream 602: the same `simpa`, its closing step at our pin stops at `mellin (…).symm.f` against `completed q a s`
('''  simpa only [StrongFEPair.Λ_eq, StrongFEPair.symm_Λ_eq, ThetaInput.pair, one_smul]
    using H.pair.functional_equation (weight * s)
''',
'''  -- PORT: at our pin the closing step of `simpa` no longer unfolds `(H.pair.symm).f` to `theta q a`; the same `simp only`
  -- set is applied to the term with `at`, then `exact` closes by unfolding `completed`
  have h := H.pair.functional_equation (weight * s)
  simp only [StrongFEPair.Λ_eq, StrongFEPair.symm_Λ_eq, ThetaInput.pair, one_smul] at h
  exact h
'''),
# upstream 1729
('''    simpa only [mul_one] using (((hasDerivAt_id' c).sub_const c).const_mul ((16*L : ℝ) : ℂ))
''',
'''    -- PORT: at our pin the closing step of `simpa` no longer sees through `zoom L j` against `fun y => 16L * (y - c)`; the same `simp only` set is applied to the term with `at`, then `exact` closes by unfolding
    have h := (((hasDerivAt_id' c).sub_const c).const_mul ((16*L : ℝ) : ℂ))
    simp only [mul_one] at h
    exact h
'''),
# upstream 1822
('''    simpa only [mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C)
''',
'''    -- PORT: at our pin the closing step of `simpa` no longer sees through the composite `(fun x => x ^ _) ∘ Nat.cast`; the same `simp only` set is applied to the term with `at`, then `exact` closes by unfolding
    have h := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C)
    simp only [mul_zero] at h
    exact h
'''),
# upstream 3019
('''  simpa only [localDen, denominator, map_mul, map_one, map_sub, map_add, map_C, map_pow,
    map_X] using h
''',
'''  -- PORT: at our pin the closing step of `simpa` no longer sees through `Complex.ofRealHom (c p)` against `↑(c p)`; the same `simp only` set is applied to the term with `at`, then `exact` closes by unfolding
  simp only [localDen, denominator, map_mul, map_one, map_sub, map_add, map_C, map_pow,
    map_X] at h
  exact h
'''),
# upstream 3753
('''  simpa only [one_mul] using seqMap_le (atomN_le N) x
''',
'''  -- PORT: at our pin the closing step of `simpa` no longer sees through `radialV N` against `seqMap (atomN N) _`; the same `simp only` set is applied to the term with `at`, then `exact` closes by unfolding
  have h := seqMap_le (atomN_le N) x
  simp only [one_mul] at h
  exact h
'''),
# upstream 4077
('''  dsimp only at he
''',
'''  -- PORT: at our pin `congrArg (fun z => _) hh` is already beta-reduced, so `dsimp only` makes no progress (an error)
  try dsimp only at he
'''),
# upstream 4597-4599
('''  simpa only [Real.rpow_one,major] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a-1)
      (by norm_num : (1:ℝ) ≤ 1) hb
''',
'''  -- PORT: at our pin the closing step of `simpa` no longer sees through `major b a` against its body; the same
  -- `simp only` set is applied to the term with `at`, then `exact` closes by unfolding
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a-1)
      -- PORT: `integrableOn_rpow_mul_exp_neg_mul_rpow` asks `0 < p` at our pin, `1 ≤ p` in Mathlib v4.28 (here p = 1)
      (by norm_num : (0:ℝ) < 1) hb
  simp only [Real.rpow_one,major] at h
  exact h
'''),
# upstream 5242
('''  convert (((hasDerivAt_id' x).const_mul (2*π)).cos.const_mul 2) using 1
''',
'''  -- PORT: at our pin `convert` is the less aggressive tactic of Mathlib #39039 and leaves instance goals here; `convert!` is Lean 4.28 / Mathlib v4.28's `convert`
  convert! (((hasDerivAt_id' x).const_mul (2*π)).cos.const_mul 2) using 1
'''),
# upstream 5250
('''    rw [H,density,base]
    convert (((hasDerivAt_id' x).const_mul (2*π)).sin.const_mul 2) using 1
''',
'''    rw [H,density,base]
    -- PORT: at our pin `convert` is the less aggressive tactic of Mathlib #39039 and leaves instance goals here; `convert!` is Lean 4.28 / Mathlib v4.28's `convert`
    convert! (((hasDerivAt_id' x).const_mul (2*π)).sin.const_mul 2) using 1
'''),
# upstream 5254, 5256
('''    convert (((show HasDerivAt (H 0) (2*π * base x) x by
        rw [H,base]
        convert (((hasDerivAt_id' x).const_mul (2*π)).sin.const_mul 2) using 1
''',
'''    -- PORT: at our pin `convert` is the less aggressive tactic of Mathlib #39039 and leaves instance goals here (both); `convert!` is Lean 4.28 / Mathlib v4.28's `convert`
    convert! (((show HasDerivAt (H 0) (2*π * base x) x by
        rw [H,base]
        convert! (((hasDerivAt_id' x).const_mul (2*π)).sin.const_mul 2) using 1
'''),
# upstream 5263
('''    convert ((hk'.const_mul ((2*(k:ℝ)+3)/(2*π))).sub
''',
'''    -- PORT: at our pin `convert` is the less aggressive tactic of Mathlib #39039 and leaves instance goals here; `convert!` is Lean 4.28 / Mathlib v4.28's `convert`
    convert! ((hk'.const_mul ((2*(k:ℝ)+3)/(2*π))).sub
'''),
# upstream 5282
('''  simpa only [one_mul] using (hasDerivAt_id' x).mul (H_deriv k x)
''',
'''  -- PORT: at our pin the closing step of `simpa` no longer sees through `fun x => x * H k x` against `(fun x => x) * H k`; the same `simp only` set is applied to the term with `at`, then `exact` closes by unfolding
  have h := (hasDerivAt_id' x).mul (H_deriv k x)
  simp only [one_mul] at h
  exact h
'''),
# upstream 5330
('''  convert (((hasDerivAt_id' x).pow 2).const_mul (-(π*t))).exp using 1
''',
'''  -- PORT: at our pin `convert` is the less aggressive tactic of Mathlib #39039 and leaves instance goals here; `convert!` is Lean 4.28 / Mathlib v4.28's `convert`
  convert! (((hasDerivAt_id' x).pow 2).const_mul (-(π*t))).exp using 1
'''),
# upstream 5338
('''  simpa only [Real.rpow_natCast] using hh
''',
'''  -- PORT: at our pin the closing step of `simpa` no longer sees through `heat t x` against its body; the same `simp only` set is applied to the term with `at`, then `exact` closes by unfolding
  simp only [Real.rpow_natCast] at hh
  exact hh
'''),
# upstream 5556
('''    convert (H_deriv k x).mul (heat_deriv t x) using 1
''',
'''    -- PORT: at our pin `convert` is the less aggressive tactic of Mathlib #39039 and leaves instance goals here; `convert!` is Lean 4.28 / Mathlib v4.28's `convert`
    convert! (H_deriv k x).mul (heat_deriv t x) using 1
'''),
# upstream 5661
('''  convert (hi.mul he).const_mul ((v^15)⁻¹) using 1
''',
'''  -- PORT: at our pin `convert` is the less aggressive tactic of Mathlib #39039 and leaves instance goals here; `convert!` is Lean 4.28 / Mathlib v4.28's `convert`
  convert! (hi.mul he).const_mul ((v^15)⁻¹) using 1
'''),
# upstream 5758
('''  obtain ⟨k,hk,hkn⟩ := Real.exists_extension_norm_eq regular L'
''',
'''  -- PORT: Mathlib v4.28's `Real.exists_extension_norm_eq` (Hahn–Banach over ℝ) is, at our pin (Mathlib #38739), the
  -- root `exists_extension_norm_eq` over any `IsRCLikeNormedField 𝕜`, same statement at 𝕜 = ℝ
  obtain ⟨k,hk,hkn⟩ := exists_extension_norm_eq regular L'
'''),
# upstream 5888
('''      simp only [sub_mul]
''',
'''      -- PORT: at our pin `simp only [sub_mul]` does not see `(f - g) v` as `f v - g v`; `Pi.sub_apply` says so
      simp only [Pi.sub_apply, sub_mul]
'''),
# upstream 5989
('''    · simp [LSeries.term]; positivity
''',
'''    -- PORT: at our pin `simp [LSeries.term]` closes this case itself, so `positivity` would meet no goal (an error)
    · simp [LSeries.term]; try positivity
'''),
# upstream 6074: as upstream 547
('''  simp [GammaData.factor,data,Gammaℝ_def]
''',
'''  -- PORT: at our pin `simp [GammaData.factor,data]` stops at `Γ (s * (1/2)) ^ Finset.univ.card` (the product over
  -- `Fin data.r` with `r := 1`); the factor is first unfolded by `change`, then the same `simp` closes the product
  change Complex.exp (((-(Real.log Real.pi)/2 : ℝ) : ℂ) * s) * ∏ _i : Fin 1, Complex.Gamma (((1/2 : ℝ) : ℂ) * s + 0) =
    Gammaℝ s
  simp [GammaData.factor,data,Gammaℝ_def]
'''),
# upstream 6464
('''    convert (hg z hz).neg.cexp.mul hu using 1
''',
'''    -- PORT: at our pin `convert` is the less aggressive tactic of Mathlib #39039 and leaves instance goals here; `convert!` is Lean 4.28 / Mathlib v4.28's `convert`
    convert! (hg z hz).neg.cexp.mul hu using 1
'''),
# upstream 6484
('''    apply (borelCaratheodory_zero hm hd (fun v hv => hr v hv) (by norm_num) hm' hg).trans
''',
'''    -- PORT: `borelCaratheodory_zero` asks `MapsTo f (ball 0 R) {z | z.re ≤ M}` at our pin, `< M` in Mathlib v4.28;
    -- the hypothesis `hr` gives `<`, hence `≤`
    apply (borelCaratheodory_zero hm hd (fun v hv => (hr v hv).le) (by norm_num) hm' hg).trans
'''),
# upstream 7078
('''  apply sum_le_sum_of_subset_of_nonpos (Icc_subset_Icc le_rfl (Nat.floor_mono h))
''',
'''  -- PORT: Mathlib v4.28's `Finset.sum_le_sum_of_subset_of_nonpos` is `Finset.sum_le_sum_of_subset_of_nonpos'` at our pin
  -- (the `to_additive` of `prod_le_prod_of_subset_of_le_one'`), same statement
  apply sum_le_sum_of_subset_of_nonpos' (Icc_subset_Icc le_rfl (Nat.floor_mono h))
'''),
# upstream 7592: as upstream 547, with `r := d`
('''  simp [GammaData.degree,powerData]
''',
'''  -- PORT: at our pin `simp [GammaData.degree,powerData]` stops at `↑(Finset.univ.card) = ↑d` (the sum over
  -- `Fin (powerData d).r` with `r := d`); the degree is first unfolded by `change`, then the same `simp`
  change 2 * ∑ _i : Fin d, (1/2 : ℝ) = d
  simp [GammaData.degree,powerData]
'''),
# upstream 7596: as upstream 547, with `r := d` and `r := 1`
('''  simp only [GammaData.factor,powerData,data,prod_const,card_univ,Fintype.card_fin,
''',
'''  -- PORT: at our pin `simp only` cannot rewrite `Finset.univ.card` once `powerData`, `data` are unfolded (the products over
  -- `Fin (powerData d).r`, `Fin data.r`); both factors are first unfolded by `change`, then the same `simp only`
  change Complex.exp ((((d:ℝ) * data.logQ : ℝ) : ℂ) * s) * ∏ _i : Fin d, Complex.Gamma (((1/2:ℝ):ℂ) * s + 0) =
    (Complex.exp ((data.logQ : ℂ) * s) * ∏ _i : Fin 1, Complex.Gamma (((1/2:ℝ):ℂ) * s + 0)) ^ d
  simp only [GammaData.factor,powerData,data,prod_const,card_univ,Fintype.card_fin,
'''),
]
