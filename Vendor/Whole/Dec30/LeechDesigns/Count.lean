import Mathlib
import Vendor.Whole.Dec30.LeechDesigns.MinShell

/-!
# `Σ (x₀ + i x₁)¹²` over the 196560 minimal vectors: real part `−9909043200` in `√8 Λ`, `−37800` in `Λ`

Tom, 2026-12-30: "Leech designs and Δ²". The fourth of six modules (`IsoTheta`, `Venkov`, `MinShell`, `Count`, `Design`, `Lehmer`); the found-table is in
`Lehmer.lean`.

The real part of `(a + b i)¹²` depends only on `|a|, |b|` (`gre`, the real part in `ℤ[i]`). On the three families of
`RH.LeechLattice`:

* `oddVec (k, v)`, shape `(∓3, ±1²³)`: `(|x₀|, |x₁|) = (3, 1)`, `(1, 3)` or `(1, 1)` as `k = 0`, `k = 1` or neither, so
  `Σ = 4096 (2 · (−752192) + 22 · (−64)) = −6167724032` (`sum_odd`);
* `fourVec`, shape `(±4², 0²²)`: `Σ = −1342177280` (`sum_four`, kernel sum over the 1104 parameters);
* `octVec (v, s)`, shape `(±2⁸, 0¹⁶)` on the octad `w = v G'`: the term is `−262144`, `4096` or `0` as the octad holds both,
  one or none of the coordinates `0, 1`, for each of the `128` sign words (`RH.LeechLattice.card_signs`); the sum of that
  term over the octad words is a kernel sum over the 4096 Golay masks (`sum_octads`, `RH.CodeLadder.golayGen_eq`), equal to
  `77 · (−262144) + 352 · 4096 = −18743296`, so `Σ = 128 · (−18743296) = −2399141888` (`sum_oct`). The counts themselves
  (77 octads through `0` and `1`, `176 = 253 − 77` through exactly one) are the `S(5, 8, 24)` numbers
  `SPPort…BS81.CodingTheory.WittParams.card_blocksContaining_two`, `card_blocksContaining_one`; the sum here does not prove them.

**`re_sum_minF`**: `Re Σ_{x ∈ √8 Λ, x·x = 32} (x₀ + i x₁)¹² = −9909043200`; **`re_sum_shell_two`**: with `v = x/√8`,
`Re Σ_{v ∈ Λ, ‖v‖² = 4} ℓ_{a₀}(v)¹² = −37800`, `a₀ = (1, i, 0, …, 0)`, hence the sum is not `0` (`sum_shell_two_ne_zero`);
`a₀` is isotropic (`isIso_a0`), so this is an isotropic degree-12 sum, the constant of `Venkov.leech_isoForm_twelve`.

What it does not say: the imaginary part (it is `0`, by the involution `v ↦ v + e₀` of the odd family, not proved here; the
nonvanishing needs only the real part).

**Used by name.** `RH.LeechLattice.oddVec`, `fourVec`, `octVec`, `OctSign`, `card_signs`, `vecMul_golayLeech`, `golaySigma`,
`wt_comp_perm`, `leechVec`; `RH.CodeLadder.golayGen_eq`, `golayMask`, `maskGen`, `maskWord`, `spanMask`, `wt_maskWord`,
`maskWord_spanMask`, `finFunctionFinEquiv_symm_eq` (the counting-by-masks of `golay_counts`); `sum_minF`, `sum_shell_two`
(`MinShell.lean`); `RH.EichlerTheta.isoForm`, `IsIso`; Mathlib's `GaussianInt.toComplex`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeechDesigns

open RH.LeechLattice RH.CodeLadder Finset Matrix

theorem gauss_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

/-- The real part of `(a + b i)¹²`. -/
def gre (a b : ℤ) : ℤ := ((⟨a, b⟩ : GaussianInt) ^ 12).re

theorem gre_31 {a b : ℤ} (ha : a = 3 ∨ a = -3) (hb : b = 1 ∨ b = -1) : gre a b = -752192 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem gre_13 {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 3 ∨ b = -3) : gre a b = -752192 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem gre_11 {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : gre a b = -64 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-! ## 1. The odd family -/

theorem oddVec_at (k : Fin 24) (v : Fin 12 → ZMod 2) (i : Fin 24) :
    (i = k → (oddVec (k, v) i = 3 ∨ oddVec (k, v) i = -3)) ∧
      (i ≠ k → (oddVec (k, v) i = 1 ∨ oddVec (k, v) i = -1)) := by
  unfold oddVec
  constructor
  · intro h
    simp only [h, if_true]
    split_ifs <;> simp
  · intro h
    simp only [h, if_false]
    split_ifs <;> simp

/-- The value on the odd family depends only on where the `±3` sits. -/
def hodd (k : Fin 24) : ℤ := if k = 0 ∨ k = 1 then -752192 else -64

theorem gre_oddVec (p : Fin 24 × (Fin 12 → ZMod 2)) : gre (oddVec p 0) (oddVec p 1) = hodd p.1 := by
  obtain ⟨k, v⟩ := p
  have h0 := oddVec_at k v 0
  have h1 := oddVec_at k v 1
  unfold hodd
  by_cases hk0 : (0 : Fin 24) = k
  · subst hk0
    rw [if_pos (Or.inl rfl)]
    exact gre_31 (h0.1 rfl) (h1.2 (by decide))
  · by_cases hk1 : (1 : Fin 24) = k
    · subst hk1
      rw [if_pos (Or.inr rfl)]
      exact gre_13 (h0.2 (by decide)) (h1.1 rfl)
    · rw [if_neg (by rintro (h | h) <;> [exact hk0 h.symm; exact hk1 h.symm])]
      exact gre_11 (h0.2 hk0) (h1.2 hk1)

theorem sum_hodd : ∑ k : Fin 24, hodd k = 2 * (-752192) + 22 * (-64) := by
  unfold hodd
  decide

/-- **The odd family**: `Σ = 4096 (2 · (−752192) + 22 · (−64))`. -/
theorem sum_odd : ∑ p : Fin 24 × (Fin 12 → ZMod 2), gre (oddVec p 0) (oddVec p 1) = -6167724032 := by
  rw [Finset.sum_congr rfl fun p _ => gre_oddVec p, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  rw [← Finset.mul_sum, sum_hodd]
  norm_num

/-! ## 2. The family `(±4², 0²²)` -/

/-- **The family `(±4², 0²²)`**: a kernel sum over its 1104 parameters. -/
theorem sum_four : ∑ p : {q : Fin 24 × Fin 24 × Bool × Bool // q.1 < q.2.1}, gre (fourVec p 0) (fourVec p 1) =
    -1342177280 := by
  decide +kernel

/-! ## 3. The octad family -/

/-- The value on an octad: `−262144`, `4096` or `0` as it holds both, one or none of the coordinates `0, 1`. -/
def h8 (a b : ZMod 2) : ℤ := if a = 0 then (if b = 0 then 0 else 4096) else (if b = 0 then 4096 else -262144)

theorem gre_octVec (p : OctSign) :
    gre (octVec p 0) (octVec p 1) = h8 ((p.1.1 ᵥ* golayLeech) 0) ((p.1.1 ᵥ* golayLeech) 1) := by
  unfold octVec h8
  split_ifs <;> decide

/-- A sum over the octad data is `128` times a sum over the messages of weight-8 words. -/
theorem sum_octSign (G : (Fin 12 → ZMod 2) → ℤ) :
    ∑ p : OctSign, G p.1.1 = ∑ v : Fin 12 → ZMod 2, if wt (v ᵥ* golayLeech) = 8 then 128 * G v else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : (Fin 12 → ZMod 2) × (Fin 24 → ZMod 2) =>
      wt (q.1 ᵥ* golayLeech) = 8 ∧ (∀ i, (q.1 ᵥ* golayLeech) i = 0 → q.2 i = 0) ∧ Even (wt q.2))
      (fun q => by simp) (fun q => G q.1)]
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : wt (v ᵥ* golayLeech) = 8
  · simp only [h, true_and, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, card_signs _ h, nsmul_eq_mul]
    push_cast
    ring
  · simp only [h, false_and, if_false, Finset.sum_const_zero]

/-- Summing a function of the words over the messages is summing it over the masks `c < 2^k` (as `card_filter_maskGen`). -/
theorem sum_maskGen {k : ℕ} {M : Type*} [AddCommMonoid M] (n : ℕ) (g : Fin k → ℕ) (f : (Fin n → ZMod 2) → M) :
    ∑ v : Fin k → ZMod 2, f (v ᵥ* maskGen n g) = ∑ c ∈ range (2 ^ k), f (maskWord n (spanMask k g c)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv (finFunctionFinEquiv.symm : Fin (2 ^ k) ≃ (Fin k → Fin 2)) _ _ fun c => ?_
  rw [maskWord_spanMask]
  show _ = f (((finFunctionFinEquiv.symm c : Fin k → Fin 2) : Fin k → ZMod 2) ᵥ* maskGen n g)
  rw [finFunctionFinEquiv_symm_eq]

theorem golaySigma_zero : golaySigma 0 = 0 := rfl

theorem golaySigma_one : golaySigma 1 = 1 := rfl

set_option maxRecDepth 100000 in
/-- **The octad words at the coordinates `0, 1`**: `Σ_{wt(vG') = 8} h8(w₀, w₁) = 77 · (−262144) + 352 · 4096`
`= −18743296`, a kernel sum over the 4096 masks (it fixes this sum, not the counts 77 and 352 separately). -/
theorem sum_octads :
    ∑ v : Fin 12 → ZMod 2, (if wt (v ᵥ* golayLeech) = 8 then
      h8 ((v ᵥ* golayLeech) 0) ((v ᵥ* golayLeech) 1) else 0) = 77 * (-262144) + 352 * 4096 := by
  have e : ∀ v : Fin 12 → ZMod 2, (if wt (v ᵥ* golayLeech) = 8 then
      h8 ((v ᵥ* golayLeech) 0) ((v ᵥ* golayLeech) 1) else 0) =
      (fun w : Fin 24 → ZMod 2 => if wt w = 8 then h8 (w 0) (w 1) else 0) (v ᵥ* golayGen) := by
    intro v
    simp only [vecMul_golayLeech, wt_comp_perm, Function.comp_apply, golaySigma_zero, golaySigma_one]
  rw [Finset.sum_congr rfl fun v _ => e v, golayGen_eq,
    sum_maskGen 24 golayMask (fun w : Fin 24 → ZMod 2 => if wt w = 8 then h8 (w 0) (w 1) else 0)]
  simp only [wt_maskWord]
  decide +kernel

/-- **The octad family**: `Σ = 128 · (−18743296)`. -/
theorem sum_oct : ∑ p : OctSign, gre (octVec p 0) (octVec p 1) = -2399141888 := by
  rw [Finset.sum_congr rfl fun p _ => gre_octVec p,
    sum_octSign (fun v => h8 ((v ᵥ* golayLeech) 0) ((v ᵥ* golayLeech) 1))]
  have e : ∀ v : Fin 12 → ZMod 2, (if wt (v ᵥ* golayLeech) = 8 then
      128 * h8 ((v ᵥ* golayLeech) 0) ((v ᵥ* golayLeech) 1) else 0) =
      128 * (if wt (v ᵥ* golayLeech) = 8 then h8 ((v ᵥ* golayLeech) 0) ((v ᵥ* golayLeech) 1) else 0) := by
    intro v
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.mul_sum, sum_octads]
  norm_num

/-! ## 4. The sum over the minimal vectors -/

/-- **`Re Σ_{x ∈ √8 Λ, x · x = 32} (x₀ + i x₁)¹² = −9909043200`.** -/
theorem re_sum_minF : (∑ x ∈ minF, (⟨x 0, x 1⟩ : GaussianInt) ^ 12).re = -9909043200 := by
  rw [gauss_re_sum, sum_minF (fun x => ((⟨x 0, x 1⟩ : GaussianInt) ^ 12).re)]
  change (∑ p, gre (oddVec p 0) (oddVec p 1)) + (∑ p, gre (fourVec p 0) (fourVec p 1)) +
    ∑ p, gre (octVec p 0) (octVec p 1) = _
  rw [sum_odd, sum_four, sum_oct]
  norm_num

/-- `a₀ = (1, i, 0, …, 0)`. -/
def a0 : Fin 24 → ℂ := Pi.single 0 1 + Pi.single 1 Complex.I

theorem isIso_a0 : RH.EichlerTheta.IsIso a0 := by
  unfold RH.EichlerTheta.IsIso a0
  simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib]
  simp [Pi.single_apply, Finset.sum_ite_eq', Complex.I_sq]

theorem isoForm_a0 (v : EuclideanSpace ℝ (Fin 24)) : RH.EichlerTheta.isoForm a0 v = (v 0 : ℂ) + Complex.I * v 1 := by
  unfold RH.EichlerTheta.isoForm a0
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp [Pi.single_apply]

theorem leechVec_apply (x : Fin 24 → ℤ) (i : Fin 24) : leechVec x i = (Real.sqrt 8)⁻¹ * (x i : ℝ) := rfl

theorem isoForm_a0_leechVec (x : Fin 24 → ℤ) :
    RH.EichlerTheta.isoForm a0 (leechVec x) ^ 12 = (1 / 262144 : ℂ) * GaussianInt.toComplex (⟨x 0, x 1⟩ ^ 12) := by
  rw [isoForm_a0, leechVec_apply, leechVec_apply, map_pow, GaussianInt.toComplex_def']
  have h8 : ((Real.sqrt 8 : ℝ) : ℂ) ^ 2 = 8 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : ((Real.sqrt 8 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  push_cast
  field_simp
  rw [show ((Real.sqrt 8 : ℝ) : ℂ) ^ 12 = (((Real.sqrt 8 : ℝ) : ℂ) ^ 2) ^ 6 by ring, h8]
  ring

/-- **`Re Σ_{v ∈ Λ, ‖v‖² = 4} (v₀ + i v₁)¹² = −37800`.** -/
theorem re_sum_shell_two :
    (∑ v ∈ RH.ThetaEveryRank.shell Λ 2, RH.EichlerTheta.isoForm a0 v ^ 12).re = -37800 := by
  rw [sum_shell_two, Finset.sum_congr rfl fun x _ => isoForm_a0_leechVec x, ← Finset.mul_sum, ← map_sum]
  rw [show (1 / 262144 : ℂ) = ((1 / 262144 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
    ← GaussianInt.intCast_re, re_sum_minF]
  norm_num

/-- **The degree-12 isotropic sum over the 196560 minimal vectors is not `0`.** -/
theorem sum_shell_two_ne_zero : ∑ v ∈ RH.ThetaEveryRank.shell Λ 2, RH.EichlerTheta.isoForm a0 v ^ 12 ≠ 0 := by
  intro h
  have := re_sum_shell_two
  rw [h, Complex.zero_re] at this
  norm_num at this

end RH.LeechDesigns
