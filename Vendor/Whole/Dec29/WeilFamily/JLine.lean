import Vendor.Whole.Dec29.WeilFamily.UniversalCurve
import Vendor.Whole.Dec25.CongruentNumbers.PointCount
import Vendor.Whole.Dec29.WeilHodge.PowerSums

/-!
# The tower sum over the points of `U`, and the reduction from the surface to the `j`-line

Tom, 2026-12-29: "build the universal curve for tau too". `UniversalCurve.lean` builds `U = {4A³ + 27B² ≠ 0}` and the
universal curve over it. Here the tree's tower sum `RH.TowerCancellation.towerSum p n` is read on it.

**The sum over the points of `U`.** `towerSum_eq_sum_points`: `towerSum p n` is the sum, over the `k`-algebra maps
`φ : k[A, B][1/Δ] → 𝔽_{pⁿ}` (`k = 𝔽_p`), of `h₁₀` of the trace of Frobenius of the fibre `univ.map φ`;
`towerSum_eq_sum_schemePoints`: the same over the `𝔽_{pⁿ}`-points `Spec 𝔽_{pⁿ} ⟶ U` of the scheme. `towerSum_eq_sum_roots`:
in `ℂ`, each summand is `Σ_{s ≤ 10} π^s π̄^{10−s}` for the Frobenius root `π` of the fibre (`‖π‖ = √q`, the tree's
`curveRoots` of the fibre is `{π, π̄}`), the trace of Frobenius on `Sym¹⁰` of the fibre's `H¹`.

**Twists** (over a finite field of odd characteristic, from `RH.CongruentNumber.card_shortCurve`):
* `traceOfFrobenius_scale`: `(a, b) ↦ (u⁴a, u⁶b)` leaves the trace unchanged (the curves are isomorphic);
* `traceOfFrobenius_twist`: `(a, b) ↦ (u²a, u³b)` multiplies it by `χ(u)` (the quadratic twist; the tree's
  `RH.CongruentNumber.trace_twist` is the case `(a, b) = (−1, 0)`), and `symTrace_ten_twist`: `h₁₀` is unchanged
  (`symTrace_neg`: `h_k(−a, q) = (−1)ᵏ h_k(a, q)`).

**The `j`-line.** The weighted action `λ·(a, b) = (λ²a, λ³b)` of `F^×` is free on `{ab ≠ 0}` and its orbits there are the
fibres of `a³/b² = c ∈ F^× ∖ {−27/4}`, with representative `(c, c)` (`orbitEquiv`). So (`sum_points_decomp`,
**`towerSum_decomp`**):

  `towerSum p n = (pⁿ − 1) · Σ_{c ≠ 0, 4c + 27 ≠ 0} h₁₀(a(c, c), pⁿ) + Σ_{b ≠ 0} h₁₀(a(0, b), pⁿ) + Σ_{a ≠ 0} h₁₀(a(a, 0), pⁿ)`,

the generic part of the `j`-line times the `𝔾_m`-orbit `pⁿ − 1`, plus the loci `j = 0` (`a = 0`, stabiliser `μ₃`) and
`j = 1728` (`b = 0`, stabiliser `μ₂`). `jZero_term`, `j1728_term`: when `pⁿ ≡ 2 mod 3` every `y² = x³ + b` has trace `0`
and the `j = 0` term is `(pⁿ − 1)(−p^{5n})`; when `pⁿ ≡ 3 mod 4` every `y² = x³ + ax` has trace `0` and the `j = 1728` term
is `(pⁿ − 1)(−p^{5n})`.
-/

set_option autoImplicit false

noncomputable section

universe u

open Finset ComplexConjugate
open RH.TowerCancellation RH.LefschetzTau

namespace RH.WeilFamily

/-! ## `h_k` is even in the trace -/

/-- `h_k(−a, q) = (−1)ᵏ h_k(a, q)`. -/
theorem symTrace_neg : ∀ (k : ℕ) (a q : ℤ), symTrace k (-a) q = (-1) ^ k * symTrace k a q
  | 0, _, _ => by simp [symTrace]
  | 1, _, _ => by simp [symTrace]
  | k + 2, a, q => by
    simp only [symTrace]
    rw [symTrace_neg (k + 1) a q, symTrace_neg k a q]
    ring

theorem symTrace_ten_neg (a q : ℤ) : symTrace 10 (-a) q = symTrace 10 a q := by
  rw [symTrace_neg]; norm_num

/-- `h₁₀(0, q) = −q⁵`, the supersingular value. -/
theorem symTrace_ten_zero (q : ℤ) : symTrace 10 0 q = -q ^ 5 := by
  simp [symTrace]; ring

/-! ## The trace of `y² = x³ + ax + b` and its twists -/

section Trace

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem shortW_eq_shortCurve (a b : F) : shortW a b = RH.CongruentNumber.shortCurve a b := rfl

/-- **The trace as a character sum**: `a(y² = x³ + ax + b) = −Σ_x χ(x³ + ax + b)` (`RH.CongruentNumber.card_shortCurve`). -/
theorem traceOfFrobenius_shortW (hF : ringChar F ≠ 2) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortW a b).traceOfFrobenius = -∑ x : F, quadraticChar F (x ^ 3 + a * x + b) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  haveI : (RH.CongruentNumber.shortCurve a b).IsElliptic := RH.RankinPower.isElliptic_shortW h2 a b h
  have hc := RH.CongruentNumber.card_shortCurve hF a b
  unfold WeierstrassCurve.traceOfFrobenius WeierstrassCurve.card
  rw [shortW_eq_shortCurve, hc, Nat.card_eq_fintype_card]
  ring

/-- **Scaling is an isomorphism**: `(a, b) ↦ (u⁴a, u⁶b)` leaves the trace unchanged (`x = u²x'` gives
`x³ + u⁴ax + u⁶b = u⁶(x'³ + ax' + b)` and `χ(u⁶) = 1`). -/
theorem traceOfFrobenius_scale (hF : ringChar F ≠ 2) {u : F} (hu : u ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortW (u ^ 4 * a) (u ^ 6 * b)).traceOfFrobenius = (shortW a b).traceOfFrobenius := by
  have h' : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [show 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ hu) h
  rw [traceOfFrobenius_shortW hF _ _ h', traceOfFrobenius_shortW hF _ _ h]
  congr 1
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ (u ^ 2) (pow_ne_zero 2 hu))
    (fun y => quadraticChar F ((u ^ 2 * y) ^ 3 + u ^ 4 * a * (u ^ 2 * y) + u ^ 6 * b))
    (fun x => quadraticChar F (x ^ 3 + u ^ 4 * a * x + u ^ 6 * b)) (fun y => rfl)]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [show (u ^ 2 * y) ^ 3 + u ^ 4 * a * (u ^ 2 * y) + u ^ 6 * b = (u ^ 3) ^ 2 * (y ^ 3 + a * y + b) by ring,
    map_mul, quadraticChar_sq_one' (pow_ne_zero 3 hu), one_mul]

/-- **The quadratic twist**: `(a, b) ↦ (u²a, u³b)` multiplies the trace by `χ(u)` (`x = ux'`,
`x³ + u²ax + u³b = u³(x'³ + ax' + b)`, `χ(u³) = χ(u)`). -/
theorem traceOfFrobenius_twist (hF : ringChar F ≠ 2) {u : F} (hu : u ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortW (u ^ 2 * a) (u ^ 3 * b)).traceOfFrobenius = quadraticChar F u * (shortW a b).traceOfFrobenius := by
  have h' : 4 * (u ^ 2 * a) ^ 3 + 27 * (u ^ 3 * b) ^ 2 ≠ 0 := by
    rw [show 4 * (u ^ 2 * a) ^ 3 + 27 * (u ^ 3 * b) ^ 2 = u ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ hu) h
  rw [traceOfFrobenius_shortW hF _ _ h', traceOfFrobenius_shortW hF _ _ h, mul_neg, Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ u hu)
    (fun y => quadraticChar F ((u * y) ^ 3 + u ^ 2 * a * (u * y) + u ^ 3 * b))
    (fun x => quadraticChar F (x ^ 3 + u ^ 2 * a * x + u ^ 3 * b)) (fun y => rfl)]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [show (u * y) ^ 3 + u ^ 2 * a * (u * y) + u ^ 3 * b = u * u ^ 2 * (y ^ 3 + a * y + b) by ring,
    map_mul, map_mul, quadraticChar_sq_one' hu, mul_one]

/-- **`h₁₀` is unchanged by the quadratic twist**: `h₁₀(χ(u) a, q) = h₁₀(a, q)`. -/
theorem symTrace_ten_twist (hF : ringChar F ≠ 2) {u : F} (hu : u ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (q : ℤ) :
    symTrace 10 (shortW (u ^ 2 * a) (u ^ 3 * b)).traceOfFrobenius q = symTrace 10 (shortW a b).traceOfFrobenius q := by
  rw [traceOfFrobenius_twist hF hu a b h]
  rcases quadraticChar_dichotomy hu with h1 | h1 <;> rw [h1]
  · rw [one_mul]
  · rw [neg_one_mul, symTrace_ten_neg]

end Trace

/-! ## The `j`-line decomposition -/

section Decomp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The tower summand `h₁₀(a(y² = x³ + ax + b), q)`. -/
def hTen (q : ℤ) (a b : F) : ℤ := symTrace 10 (shortW a b).traceOfFrobenius q

/-- **The generic part is `q − 1` times a sum over the `j`-line.** `(λ, c) ↦ (λ²c, λ³c)` is a bijection from
`F^× × {c ≠ 0, 4c + 27 ≠ 0}` onto `{a ≠ 0, b ≠ 0, 4a³ + 27b² ≠ 0}` (inverse `(a, b) ↦ (b/a, a³/b²)`: the action is free
and `a³/b²` is its invariant), and `h₁₀` is constant along it (`symTrace_ten_twist`). -/
theorem sum_generic (hF : ringChar F ≠ 2) (q : ℤ) :
    ∑ ab ∈ (univ : Finset (F × F)).filter (fun ab => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
        hTen q ab.1 ab.2 =
      ((Fintype.card F : ℤ) - 1) * ∑ c ∈ univ.filter (fun c : F => c ≠ 0 ∧ 4 * c + 27 ≠ 0), hTen q c c := by
  have key : ∑ ab ∈ (univ : Finset (F × F)).filter
        (fun ab => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0), hTen q ab.1 ab.2 =
      ∑ x ∈ (univ.filter (fun l : F => l ≠ 0)) ×ˢ (univ.filter (fun c : F => c ≠ 0 ∧ 4 * c + 27 ≠ 0)),
        hTen q (x.1 ^ 2 * x.2) (x.1 ^ 3 * x.2) := by
    refine Finset.sum_nbij' (fun ab => (ab.2 / ab.1, ab.1 ^ 3 / ab.2 ^ 2))
      (fun x => (x.1 ^ 2 * x.2, x.1 ^ 3 * x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_univ, true_and, mem_product] at h ⊢
      obtain ⟨ha, hb, hd⟩ := h
      refine ⟨div_ne_zero hb ha, div_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hb), ?_⟩
      rw [show 4 * (a ^ 3 / b ^ 2) + 27 = (4 * a ^ 3 + 27 * b ^ 2) / b ^ 2 by field_simp]
      exact div_ne_zero hd (pow_ne_zero 2 hb)
    · rintro ⟨l, c⟩ h
      simp only [mem_filter, mem_univ, true_and, mem_product] at h ⊢
      obtain ⟨hl, hc, hc27⟩ := h
      refine ⟨mul_ne_zero (pow_ne_zero 2 hl) hc, mul_ne_zero (pow_ne_zero 3 hl) hc, ?_⟩
      rw [show 4 * (l ^ 2 * c) ^ 3 + 27 * (l ^ 3 * c) ^ 2 = l ^ 6 * c ^ 2 * (4 * c + 27) by ring]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hl) (pow_ne_zero 2 hc)) hc27
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨ha, hb, -⟩ := h
      simp only [Prod.mk.injEq]
      constructor <;> field_simp
    · rintro ⟨l, c⟩ h
      simp only [mem_filter, mem_univ, true_and, mem_product] at h
      obtain ⟨hl, hc, -⟩ := h
      simp only [Prod.mk.injEq]
      constructor <;> field_simp
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨ha, hb, -⟩ := h
      have e1 : (b / a) ^ 2 * (a ^ 3 / b ^ 2) = a := by field_simp
      have e2 : (b / a) ^ 3 * (a ^ 3 / b ^ 2) = b := by field_simp
      simp only [e1, e2]
  rw [key, Finset.sum_product]
  have hinv : ∀ l ∈ univ.filter (fun l : F => l ≠ 0), ∑ c ∈ univ.filter (fun c : F => c ≠ 0 ∧ 4 * c + 27 ≠ 0),
      hTen q (l ^ 2 * c) (l ^ 3 * c) = ∑ c ∈ univ.filter (fun c : F => c ≠ 0 ∧ 4 * c + 27 ≠ 0), hTen q c c := by
    intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [mem_filter, mem_univ, true_and] at hc
    have hd : 4 * c ^ 3 + 27 * c ^ 2 ≠ 0 := by
      rw [show 4 * c ^ 3 + 27 * c ^ 2 = c ^ 2 * (4 * c + 27) by ring]
      exact mul_ne_zero (pow_ne_zero 2 hc.1) hc.2
    exact symTrace_ten_twist hF hl c c hd q
  rw [Finset.sum_congr rfl hinv, Finset.sum_const, Finset.filter_ne' univ (0 : F),
    Finset.card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- **The surface sum, decomposed over the `j`-line**: the sum of `h₁₀` over `{4a³ + 27b² ≠ 0}` is `(q − 1)` times the sum
over the generic `j`-line `{c ≠ 0, 4c + 27 ≠ 0}` (representatives `(c, c)`), plus the locus `a = 0` (`j = 0`) and the locus
`b = 0` (`j = 1728`). -/
theorem sum_points_decomp (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) (q : ℤ) :
    ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else hTen q A B) =
      ((Fintype.card F : ℤ) - 1) * ∑ c ∈ univ.filter (fun c : F => c ≠ 0 ∧ 4 * c + 27 ≠ 0), hTen q c c +
      ∑ b ∈ univ.filter (fun b : F => b ≠ 0), hTen q 0 b +
      ∑ a ∈ univ.filter (fun a : F => a ≠ 0), hTen q a 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hsplit : ∀ A B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else hTen q A B) =
      (if A ≠ 0 ∧ B ≠ 0 ∧ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 then hTen q A B else 0) +
      (if A = 0 then (if B ≠ 0 then hTen q A B else 0) else 0) +
      (if B = 0 then (if A ≠ 0 then hTen q A B else 0) else 0) := by
    intro A B
    by_cases hA : A = 0 <;> by_cases hB : B = 0
    · subst hA; subst hB; simp
    · subst hA
      have : (4 : F) * 0 ^ 3 + 27 * B ^ 2 ≠ 0 := by
        simpa using mul_ne_zero (twentyseven_ne_zero h3) (pow_ne_zero 2 hB)
      simp [hB, twentyseven_ne_zero h3]
    · subst hB
      have : 4 * A ^ 3 + 27 * (0 : F) ^ 2 ≠ 0 := by simpa using mul_ne_zero h4 (pow_ne_zero 3 hA)
      simp [hA, h4]
    · by_cases hd : 4 * A ^ 3 + 27 * B ^ 2 = 0 <;> simp [hA, hB, hd]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have e1 : (∑ A : F, ∑ B : F, if A ≠ 0 ∧ B ≠ 0 ∧ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 then hTen q A B else 0) =
      ∑ ab ∈ (univ : Finset (F × F)).filter (fun ab => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
        hTen q ab.1 ab.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have e2 : (∑ A : F, ∑ B : F, if A = 0 then (if B ≠ 0 then hTen q A B else 0) else 0) =
      ∑ b ∈ univ.filter (fun b : F => b ≠ 0), hTen q 0 b := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq' univ (0 : F) (fun A => if b ≠ 0 then hTen q A b else 0), if_pos (mem_univ _)]
  have e3 : (∑ A : F, ∑ B : F, if B = 0 then (if A ≠ 0 then hTen q A B else 0) else 0) =
      ∑ a ∈ univ.filter (fun a : F => a ≠ 0), hTen q a 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq' univ (0 : F) (fun B => if a ≠ 0 then hTen q a B else 0), if_pos (mem_univ _)]
  rw [e1, e2, e3, sum_generic hF q]

/-- `x ↦ x³` is injective on `F` when `q ≡ 2 mod 3` (`gcd(3, q − 1) = 1`). -/
theorem cube_injective (hq : Fintype.card F % 3 = 2) : Function.Injective (fun x : F => x ^ 3) := by
  intro x y hxy
  simp only at hxy
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (by norm_num)] at hxy
    exact pow_eq_zero_iff (by norm_num) |>.1 hxy
  · have hx : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num)] at hxy
      exact hy (pow_eq_zero_iff (by norm_num) |>.1 hxy.symm)
    have h1 : (x / y) ^ 3 = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero 3 hy)]
    have h2 : (x / y) ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx hy)
    have hg : Nat.gcd 3 (Fintype.card F - 1) = 1 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
    have h : (x / y) ^ Nat.gcd 3 (Fintype.card F - 1) = 1 := pow_gcd_eq_one.2 ⟨h1, h2⟩
    rw [hg, pow_one, div_eq_one_iff_eq hy] at h
    exact h

/-- **`j = 0` is supersingular when `q ≡ 2 mod 3`**: `y² = x³ + b` has trace `0` (cubing permutes `F`). -/
theorem trace_jZero (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) (hq : Fintype.card F % 3 = 2) {b : F} (hb : b ≠ 0) :
    (shortW 0 b).traceOfFrobenius = 0 := by
  have hd : 4 * (0 : F) ^ 3 + 27 * b ^ 2 ≠ 0 := by
    simpa using mul_ne_zero (twentyseven_ne_zero h3) (pow_ne_zero 2 hb)
  rw [traceOfFrobenius_shortW hF 0 b hd, neg_eq_zero]
  have hbij := (Finite.injective_iff_bijective).1 (cube_injective hq)
  rw [Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun x => quadraticChar F (x ^ 3 + 0 * x + b))
    (fun y => quadraticChar F (y + b)) (fun x => by simp),
    Fintype.sum_equiv (Equiv.addRight b) (fun y => quadraticChar F (y + b)) (fun y => quadraticChar F y)
      (fun y => rfl)]
  exact quadraticChar_sum_zero hF

/-- **`j = 1728` is supersingular when `q ≡ 3 mod 4`**: `y² = x³ + ax` has trace `0` (`x ↦ −x` and `χ(−1) = −1`). -/
theorem trace_j1728 (hF : ringChar F ≠ 2) (hq : Fintype.card F % 4 = 3) {a : F} (ha : a ≠ 0) :
    (shortW a 0).traceOfFrobenius = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hd : 4 * a ^ 3 + 27 * (0 : F) ^ 2 ≠ 0 := by simpa using mul_ne_zero h4 (pow_ne_zero 3 ha)
  rw [traceOfFrobenius_shortW hF a 0 hd, neg_eq_zero]
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_three_mod_four hq]
  have hS : ∑ x : F, quadraticChar F (x ^ 3 + a * x + 0) = -∑ x : F, quadraticChar F (x ^ 3 + a * x + 0) := by
    calc ∑ x : F, quadraticChar F (x ^ 3 + a * x + 0)
        = ∑ x : F, quadraticChar F ((-x) ^ 3 + a * (-x) + 0) :=
          (Fintype.sum_equiv (Equiv.neg F) (fun x => quadraticChar F ((-x) ^ 3 + a * (-x) + 0))
            (fun y => quadraticChar F (y ^ 3 + a * y + 0)) (fun x => rfl)).symm
      _ = ∑ x : F, quadraticChar F (-1) * quadraticChar F (x ^ 3 + a * x + 0) := by
          refine Fintype.sum_congr _ _ fun x => ?_
          rw [← map_mul]
          congr 1
          ring
      _ = -∑ x : F, quadraticChar F (x ^ 3 + a * x + 0) := by
          rw [hneg]; simp
  linarith

/-- **The `j = 0` term when `q ≡ 2 mod 3`**: `Σ_{b ≠ 0} h₁₀(a(0, b), q') = (q − 1)(−q'⁵)`. -/
theorem jZero_term (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) (hq : Fintype.card F % 3 = 2) (q : ℤ) :
    ∑ b ∈ univ.filter (fun b : F => b ≠ 0), hTen q 0 b = ((Fintype.card F : ℤ) - 1) * (-q ^ 5) := by
  rw [Finset.sum_congr rfl (fun b hb => by
      simp only [mem_filter, mem_univ, true_and] at hb
      rw [hTen, trace_jZero hF h3 hq hb, symTrace_ten_zero]),
    Finset.sum_const, Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (mem_univ _), card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- **The `j = 1728` term when `q ≡ 3 mod 4`**: `Σ_{a ≠ 0} h₁₀(a(a, 0), q') = (q − 1)(−q'⁵)`. -/
theorem j1728_term (hF : ringChar F ≠ 2) (hq : Fintype.card F % 4 = 3) (q : ℤ) :
    ∑ a ∈ univ.filter (fun a : F => a ≠ 0), hTen q a 0 = ((Fintype.card F : ℤ) - 1) * (-q ^ 5) := by
  rw [Finset.sum_congr rfl (fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha
      rw [hTen, trace_j1728 hF hq ha, symTrace_ten_zero]),
    Finset.sum_const, Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (mem_univ _), card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end Decomp

/-! ## The tower sum on the points of `U` -/

section Tower

/-- The sum over `{4A³ + 27B² ≠ 0}` is the sum over the pairs. -/
theorem sum_ite_eq_finsum_pairs {F : Type u} [Field F] [Fintype F] [DecidableEq F] (f : F → F → ℤ) :
    ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else f A B) = ∑ᶠ ab : Pairs F, f ab.1.1 ab.1.2 := by
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_subtype (univ.filter (fun ab : F × F => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)) (by simp)
      (fun ab => f ab.1 ab.2),
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  by_cases h : 4 * A ^ 3 + 27 * B ^ 2 = 0 <;> simp [h]

variable (p n : ℕ) [Fact p.Prime]

theorem galoisField_ringChar_ne_two (hp : 5 ≤ p) : ringChar (GaloisField p n) ≠ 2 := by
  rw [ringChar.eq (GaloisField p n) p]; omega

theorem galoisField_two_ne_zero (hp : 5 ≤ p) : (2 : GaloisField p n) ≠ 0 :=
  Ring.two_ne_zero (galoisField_ringChar_ne_two p n hp)

theorem galoisField_three_ne_zero (hp : 5 ≤ p) : (3 : GaloisField p n) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (GaloisField p n) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- `towerSum p n` is the sum over the pairs `(a, b) ∈ 𝔽_{pⁿ}²` with `4a³ + 27b² ≠ 0`. -/
theorem towerSum_eq_finsum_pairs :
    towerSum p n = ∑ᶠ ab : Pairs (GaloisField p n),
      symTrace 10 (shortW ab.1.1 ab.1.2).traceOfFrobenius ((p : ℤ) ^ n) := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  unfold towerSum
  exact sum_ite_eq_finsum_pairs _

/-- **`towerSum` is a sum over the points of `U`**: over the `𝔽_p`-algebra maps `φ : 𝔽_p[A, B][1/Δ] → 𝔽_{pⁿ}`, of
`h₁₀` of the trace of Frobenius of the fibre `univCurve.map φ`. -/
theorem towerSum_eq_sum_points :
    towerSum p n = ∑ᶠ φ : Coord (ZMod p) →ₐ[ZMod p] GaloisField p n,
      symTrace 10 (fibre (ZMod p) (GaloisField p n) φ).traceOfFrobenius ((p : ℤ) ^ n) := by
  rw [towerSum_eq_finsum_pairs, ← finsum_comp_equiv (pointEquiv (ZMod p) (GaloisField p n))]
  refine finsum_congr fun φ => ?_
  rw [fibre_eq]
  rfl

/-- **`towerSum` is a sum over the `𝔽_{pⁿ}`-points of the scheme `U`** (morphisms `Spec 𝔽_{pⁿ} ⟶ U` over `Spec 𝔽_p`),
of `h₁₀` of the trace of Frobenius of the fibre of the universal curve there. -/
theorem towerSum_eq_sum_schemePoints :
    towerSum p n = ∑ᶠ u : specPt (ZMod p) (GaloisField p n) ⟶ U (ZMod p),
      symTrace 10 (fibreAt (ZMod p) (GaloisField p n) u).traceOfFrobenius ((p : ℤ) ^ n) := by
  rw [towerSum_eq_sum_points, ← finsum_comp_equiv (overHomEquiv (ZMod p) (GaloisField p n))]
  rfl

/-- **`#U(𝔽_{pⁿ}) = p²ⁿ − pⁿ`**, the number of terms of `towerSum p n`. -/
theorem natCard_U_galoisField (hp : 5 ≤ p) (hn : n ≠ 0) :
    Nat.card (specPt (ZMod p) (GaloisField p n) ⟶ U (ZMod p)) = (p ^ n) ^ 2 - p ^ n := by
  rw [natCard_U _ _ (galoisField_two_ne_zero p n hp) (galoisField_three_ne_zero p n hp), GaloisField.card p n hn]

/-- **Each term of `towerSum` is the `Sym¹⁰` trace on the fibre's Frobenius roots**: there are `π_φ` with `‖π_φ‖ = √(pⁿ)`
and `{π_φ, π̄_φ}` the root multiset of `x² − a_φ x + pⁿ` (the tree's `RH.WeilHodge.frobRoots`, the `curveRoots` of the
fibre), and `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}` in `ℂ` (`RH.FreyStitch.spin_circle`,
`RH.RankinPower.symTrace_eq_symSum`). -/
theorem towerSum_eq_sum_roots (hp : 5 ≤ p) (hn : n ≠ 0) :
    ∃ π : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℂ,
      (∀ φ, ‖π φ‖ = √((p : ℝ) ^ n) ∧
        RH.WeilHodge.frobRoots (fibre (ZMod p) (GaloisField p n) φ).traceOfFrobenius ((p : ℤ) ^ n) =
          {π φ, conj (π φ)}) ∧
      (towerSum p n : ℂ) = ∑ᶠ φ, ∑ s ∈ range 11, π φ ^ s * conj (π φ) ^ (10 - s) := by
  have h2 := galoisField_two_ne_zero p n hp
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n hn
  have hspin : ∀ φ : Coord (ZMod p) →ₐ[ZMod p] GaloisField p n, ∃ α : ℂ,
      ‖α‖ = √(Nat.card (GaloisField p n) : ℝ) ∧
      α + conj α = ((fibre (ZMod p) (GaloisField p n) φ).traceOfFrobenius : ℂ) ∧
      α * conj α = (Nat.card (GaloisField p n) : ℂ) := by
    intro φ
    haveI := fibre_isElliptic (ZMod p) (GaloisField p n) h2 φ
    obtain ⟨α, e1, e2, e3, -⟩ := RH.FreyStitch.spin_circle (p := p) (fibre (ZMod p) (GaloisField p n) φ)
    exact ⟨α, e1, e2, e3⟩
  choose π hπ1 hπ2 hπ3 using hspin
  have hπ3' : ∀ φ, π φ * conj (π φ) = (((p : ℤ) ^ n : ℤ) : ℂ) := fun φ => by
    rw [hπ3, hcard]; push_cast; rfl
  refine ⟨π, fun φ => ⟨?_, RH.WeilHodge.frobRoots_eq (hπ2 φ) (hπ3' φ)⟩, ?_⟩
  · rw [hπ1, hcard]; push_cast; rfl
  · have : Finite (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) :=
      Finite.of_equiv _ (pointEquiv (ZMod p) (GaloisField p n)).symm
    have hm := map_finsum (Int.castRingHom ℂ)
      (f := fun φ : Coord (ZMod p) →ₐ[ZMod p] GaloisField p n =>
        symTrace 10 (fibre (ZMod p) (GaloisField p n) φ).traceOfFrobenius ((p : ℤ) ^ n))
      (Set.toFinite _)
    simp only [eq_intCast] at hm
    rw [towerSum_eq_sum_points, hm]
    refine finsum_congr fun φ => ?_
    rw [RH.RankinPower.symTrace_eq_symSum _ _ (π φ) (conj (π φ)) (hπ2 φ) (hπ3' φ) 10]
    rfl

/-- **The tower sum, decomposed over the `j`-line**:
`towerSum p n = (pⁿ − 1) · Σ_{c ≠ 0, 4c + 27 ≠ 0} h₁₀(a(c, c), pⁿ) + Σ_{b ≠ 0} h₁₀(a(0, b), pⁿ) + Σ_{a ≠ 0} h₁₀(a(a, 0), pⁿ)`,
for any `Fintype`/`DecidableEq` structure on `𝔽_{pⁿ}`. -/
theorem towerSum_decomp (hp : 5 ≤ p) (hn : n ≠ 0) [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)] :
    towerSum p n =
      ((p : ℤ) ^ n - 1) * ∑ c ∈ univ.filter (fun c : GaloisField p n => c ≠ 0 ∧ 4 * c + 27 ≠ 0),
          hTen ((p : ℤ) ^ n) c c +
        ∑ b ∈ univ.filter (fun b : GaloisField p n => b ≠ 0), hTen ((p : ℤ) ^ n) 0 b +
        ∑ a ∈ univ.filter (fun a : GaloisField p n => a ≠ 0), hTen ((p : ℤ) ^ n) a 0 := by
  have hcard : (Fintype.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]; push_cast; rfl
  rw [show (p : ℤ) ^ n - 1 = (Fintype.card (GaloisField p n) : ℤ) - 1 by rw [hcard],
    ← sum_points_decomp (galoisField_ringChar_ne_two p n hp) (galoisField_three_ne_zero p n hp),
    towerSum_eq_finsum_pairs, sum_ite_eq_finsum_pairs]
  rfl

/-- **When `pⁿ ≡ 2 mod 3` the `j = 0` term is `(pⁿ − 1)(−p^{5n})`.** -/
theorem towerSum_jZero (hp : 5 ≤ p) (hn : n ≠ 0) (hq : p ^ n % 3 = 2) [Fintype (GaloisField p n)]
    [DecidableEq (GaloisField p n)] :
    ∑ b ∈ univ.filter (fun b : GaloisField p n => b ≠ 0), hTen ((p : ℤ) ^ n) 0 b =
      ((p : ℤ) ^ n - 1) * (-((p : ℤ) ^ n) ^ 5) := by
  have hc : Fintype.card (GaloisField p n) = p ^ n := by rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]
  rw [jZero_term (galoisField_ringChar_ne_two p n hp) (galoisField_three_ne_zero p n hp) (by rw [hc]; exact hq), hc]
  push_cast; ring

/-- **When `pⁿ ≡ 3 mod 4` the `j = 1728` term is `(pⁿ − 1)(−p^{5n})`.** -/
theorem towerSum_j1728 (hp : 5 ≤ p) (hn : n ≠ 0) (hq : p ^ n % 4 = 3) [Fintype (GaloisField p n)]
    [DecidableEq (GaloisField p n)] :
    ∑ a ∈ univ.filter (fun a : GaloisField p n => a ≠ 0), hTen ((p : ℤ) ^ n) a 0 =
      ((p : ℤ) ^ n - 1) * (-((p : ℤ) ^ n) ^ 5) := by
  have hc : Fintype.card (GaloisField p n) = p ^ n := by rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]
  rw [j1728_term (galoisField_ringChar_ne_two p n hp) (by rw [hc]; exact hq), hc]
  push_cast; ring

/-- **When `pⁿ ≡ 11 mod 12` the whole tower sum is `pⁿ − 1` times a `j`-line sum**:
`towerSum p n = (pⁿ − 1)(Σ_{c ≠ 0, 4c + 27 ≠ 0} h₁₀(a(c, c), pⁿ) − 2p^{5n})`. -/
theorem towerSum_eq_of_mod_twelve (hp : 5 ≤ p) (hn : n ≠ 0) (h3 : p ^ n % 3 = 2) (h4 : p ^ n % 4 = 3)
    [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)] :
    towerSum p n = ((p : ℤ) ^ n - 1) *
      (∑ c ∈ univ.filter (fun c : GaloisField p n => c ≠ 0 ∧ 4 * c + 27 ≠ 0), hTen ((p : ℤ) ^ n) c c -
        2 * ((p : ℤ) ^ n) ^ 5) := by
  rw [towerSum_decomp p n hp hn, towerSum_jZero p n hp hn h3, towerSum_j1728 p n hp hn h4]
  ring

/-- **The `j`-line form of the tower identity.** Given `TowerLefschetz p`, for `n ≥ 1`:
`(pⁿ − 1) · (Σ_{c ≠ 0, 4c + 27 ≠ 0} h₁₀(a(c, c), pⁿ) + 1 + (αⁿ + βⁿ)) = −(Σ_{b ≠ 0} h₁₀(a(0, b), pⁿ) + Σ_{a ≠ 0} h₁₀(a(a, 0), pⁿ))`,
`α + β = τ(p)`, `αβ = p¹¹`: the generic `j`-line carries `−1 − (αⁿ + βⁿ)` up to the two special fibres. -/
theorem jLine_of_towerLefschetz (hp : 5 ≤ p) (hT : TowerLefschetz p) (hn : 1 ≤ n)
    [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)] :
    ((p : ℤ) ^ n - 1) * (∑ c ∈ univ.filter (fun c : GaloisField p n => c ≠ 0 ∧ 4 * c + 27 ≠ 0),
        hTen ((p : ℤ) ^ n) c c + 1 + powSum (RH.Rank16Holonomy.tau p) ((p : ℤ) ^ 11) n) =
      -(∑ b ∈ univ.filter (fun b : GaloisField p n => b ≠ 0), hTen ((p : ℤ) ^ n) 0 b +
        ∑ a ∈ univ.filter (fun a : GaloisField p n => a ≠ 0), hTen ((p : ℤ) ^ n) a 0) := by
  have h := towerSum_decomp p n hp (by omega)
  rw [hT n hn] at h
  linarith

end Tower

/-! ## A kernel check in the tree's list model over `𝔽_p` -/

section Check

open RH.LefschetzTau

/-- The generic `j`-line sum `Σ_{c ≠ 0, 4c + 27 ≠ 0} h₁₀(a(c, c), p)` in the list model of `RH.LefschetzTau`. -/
def jLineSum (p : ℕ) : ℤ :=
  (((List.range p).filter fun c => c ≠ 0 ∧ (4 * c + 27) % p ≠ 0).map fun c => symTrace 10 (frobTrace p c c) p).sum

/-- The `j = 0` sum `Σ_{b ≠ 0} h₁₀(a(0, b), p)` in the list model. -/
def jZeroSum (p : ℕ) : ℤ :=
  (((List.range p).filter fun b => b ≠ 0).map fun b => symTrace 10 (frobTrace p 0 b) p).sum

/-- The `j = 1728` sum `Σ_{a ≠ 0} h₁₀(a(a, 0), p)` in the list model. -/
def j1728Sum (p : ℕ) : ℤ :=
  (((List.range p).filter fun a => a ≠ 0).map fun a => symTrace 10 (frobTrace p a 0) p).sum

/-- **The decomposition at `p = 5, 7, 11`, in the kernel**, on the tree's `lefschetzSum` (`RH.LefschetzTau`): the surface
sum is `(p − 1) · jLineSum + jZeroSum + j1728Sum`; at `p = 5, 11` (`≡ 2 mod 3`) the `j = 0` sum is `(p − 1)(−p⁵)`, at
`p = 7, 11` (`≡ 3 mod 4`) the `j = 1728` sum is `(p − 1)(−p⁵)`. -/
theorem decomp_check :
    lefschetzSum 10 5 = (5 - 1) * jLineSum 5 + jZeroSum 5 + j1728Sum 5 ∧
    lefschetzSum 10 7 = (7 - 1) * jLineSum 7 + jZeroSum 7 + j1728Sum 7 ∧
    lefschetzSum 10 11 = (11 - 1) * jLineSum 11 + jZeroSum 11 + j1728Sum 11 ∧
    jZeroSum 5 = (5 - 1) * (-5 ^ 5) ∧ jZeroSum 11 = (11 - 1) * (-11 ^ 5) ∧
    j1728Sum 7 = (7 - 1) * (-7 ^ 5) ∧ j1728Sum 11 = (11 - 1) * (-11 ^ 5) := by
  decide +kernel

end Check

end RH.WeilFamily
