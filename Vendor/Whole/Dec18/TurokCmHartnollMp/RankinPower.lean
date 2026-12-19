import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.TowerCancellation
import Vendor.Whole.Dec14.FreyStitch.SpinCircle

/-!
# Deligne's mechanism for the cancellation: pointwise purity, the Rankin square, the tensor-power trick

`RH.TowerCancellation` states Ramanujan for `τ` as square-root cancellation of the Lefschetz sums along the tower
`𝔽_{pⁿ}`. This file builds the pieces of Deligne's argument (Weil I) around it.

* **The `Sym^k` trace as a sum** (`symTrace_eq_symSum`): `h_k(α + β, αβ) = ∑_{i ≤ k} αⁱβ^{k−i}`.
* **Pointwise purity** (`abs_symTrace_le`): if `a² ≤ 4q`, then `|h_k(a, q)| ≤ (k + 1) q^{k/2}`. With Hasse's bound for
  every elliptic curve over `𝔽_q` (`RH.FreyStitch.hasse_bound`, in the tree), every term of the Lefschetz sum is at
  most `11 q⁵`.
* **The trivial window** (`tau_window`): given the tower node, `|τ(p)| ≤ 2p⁶`. The sums are `O(p^{6n})`, a half
  above Ramanujan's `p^{11n/2}`.
* **The Rankin square** (`rankin_square`): `h₁₀² = ∑_{j ≤ 10} q^{10−j} h_{2j}`, the Clebsch–Gordan decomposition of
  `Sym¹⁰ ⊗ Sym¹⁰`. Its `j = 0` term, `q¹⁰`, is the photon of the square: the pole that Deligne's positivity uses.
* **Exact balance below weight 12** (`exact_balance`, kernel, `p ≤ 19`): the `Sym^k` Lefschetz sums are exactly the
  photon, `−(p − 1)`, for `k = 2, 4, 6, 8, 12`, and exactly `0` for odd `k ≤ 11`. These are the weights with no cusp
  forms. Only `k = 10` carries `τ`.
* **The tensor-power trick** (`tensor_power_trick`, `ramanujan_iff_uniformError`): if the `Sym^k` towers of `τ`'s pair
  are `O((p^{11k/2} E)ⁿ)` with one error `E` for every `k`, then `τ(p)² ≤ 4p¹¹`, and conversely. Any fixed error
  collapses. The content of Deligne's theorem is that the error does not grow with `k`.
-/

namespace RH.RankinPower

open RH.Rank16Holonomy RH.LefschetzTau RH.TowerCancellation Finset

/-! ## 1. The `Sym^k` trace -/

/-- `∑_{i ≤ k} αⁱ β^{k−i}`, the trace of `Sym^k` of a matrix with eigenvalues `α, β`. -/
def symSum {R : Type*} [CommRing R] (α β : R) (k : ℕ) : R := ∑ i ∈ range (k + 1), α ^ i * β ^ (k - i)

theorem symSum_succ {R : Type*} [CommRing R] (α β : R) (k : ℕ) :
    symSum α β (k + 1) = α ^ (k + 1) + β * symSum α β k := by
  unfold symSum
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
  ring

/-- **`h_k` is the `Sym^k` trace**: for `α + β = t`, `αβ = q`, `h_k(t, q) = ∑_{i ≤ k} αⁱβ^{k−i}`. -/
theorem symTrace_eq_symSum {R : Type*} [CommRing R] (t q : ℤ) (α β : R) (h1 : α + β = t) (h2 : α * β = q) :
    ∀ k, (symTrace k t q : R) = symSum α β k
  | 0 => by simp [symTrace, symSum]
  | 1 => by simp only [symTrace, symSum, sum_range_succ, sum_range_zero]; simp; rw [← h1]; ring
  | k + 2 => by
    have e1 : symSum α β (k + 2) = α ^ (k + 2) + β * symSum α β (k + 1) := symSum_succ α β (k + 1)
    have e0 : symSum α β (k + 1) = α ^ (k + 1) + β * symSum α β k := symSum_succ α β k
    simp only [symTrace]
    push_cast
    rw [symTrace_eq_symSum t q α β h1 h2 (k + 1), symTrace_eq_symSum t q α β h1 h2 k, ← h1, ← h2, e1, e0]
    ring

/-- **Pointwise purity bounds `Sym^k`**: if `a² ≤ 4q`, then `|h_k(a, q)| ≤ (k + 1) √q^k`. -/
theorem abs_symTrace_le (k : ℕ) (a q : ℤ) (h : a ^ 2 ≤ 4 * q) :
    |(symTrace k a q : ℝ)| ≤ (k + 1) * Real.sqrt q ^ k := by
  have hq : (0 : ℤ) ≤ q := by nlinarith [sq_nonneg a]
  have hR : ((a : ℝ)) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast h
  set d : ℝ := 4 * q - (a : ℝ) ^ 2 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  set α : ℂ := ⟨(a : ℝ) / 2, Real.sqrt d / 2⟩ with hα
  set β : ℂ := ⟨(a : ℝ) / 2, -(Real.sqrt d / 2)⟩ with hβ
  have h1 : α + β = ((a : ℤ) : ℂ) := by apply Complex.ext <;> simp [hα, hβ]
  have h2 : α * β = ((q : ℤ) : ℂ) := by
    rw [show ((q : ℤ) : ℂ) = (((q : ℤ) : ℝ) : ℂ) by push_cast; rfl]
    apply Complex.ext
    · simp only [hα, hβ, Complex.mul_re, Complex.ofReal_re]; nlinarith [hs, hd]
    · simp only [hα, hβ, Complex.mul_im, Complex.ofReal_im]; ring
  have hnα : ‖α‖ = Real.sqrt q := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp only [hα]; nlinarith [hs, hd]
  have hnβ : ‖β‖ = Real.sqrt q := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp only [hβ]; nlinarith [hs, hd]
  have e := symTrace_eq_symSum a q α β h1 h2 k
  rw [show |(symTrace k a q : ℝ)| = ‖((symTrace k a q : ℤ) : ℂ)‖ by rw [← Complex.norm_intCast], e]
  unfold symSum
  calc ‖∑ i ∈ range (k + 1), α ^ i * β ^ (k - i)‖ ≤ ∑ i ∈ range (k + 1), ‖α ^ i * β ^ (k - i)‖ :=
        norm_sum_le _ _
    _ = ∑ i ∈ range (k + 1), Real.sqrt q ^ k := by
        apply sum_congr rfl
        intro i hi
        have hi : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [norm_mul, norm_pow, norm_pow, hnα, hnβ, ← pow_add,
          Nat.add_sub_cancel' hi]
    _ = (k + 1) * Real.sqrt q ^ k := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **The Rankin square**: `h₁₀² = ∑_{j ≤ 10} q^{10−j} h_{2j}`, the decomposition
`Sym¹⁰ ⊗ Sym¹⁰ = ⊕_{j ≤ 10} Sym^{2j}(−(10 − j))`. The `j = 0` term `q¹⁰` is the photon of the square, the pole Deligne's
positivity uses. -/
theorem rankin_square (a q : ℤ) :
    symTrace 10 a q ^ 2 = ∑ j ∈ range 11, q ^ (10 - j) * symTrace (2 * j) a q := by
  simp only [sum_range_succ, sum_range_zero, symTrace]
  ring

/-! ## 2. The tensor-power trick -/

/-- **The tensor-power trick**: if `xᵏ ≤ c Rᵏ` for every `k ≥ 1`, with one constant `c`, then `x ≤ R`. -/
theorem tensor_power_trick {x R c : ℝ} (hR : 0 < R) (h : ∀ k : ℕ, 1 ≤ k → x ^ k ≤ c * R ^ k) : x ≤ R := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < x / R := (one_lt_div hR).2 hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max c 1) h1
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  have hRk : 0 < R ^ k := pow_pos hR k
  have := h k hk1
  rw [div_pow, lt_div_iff₀ hRk] at hk
  nlinarith [le_max_left c 1]

/-- Real roots: if `t² > 4P`, some real `α, β` have `α + β = t`, `αβ = P`. -/
theorem exists_real_roots (t P : ℝ) (h : 4 * P < t ^ 2) : ∃ α β : ℝ, α + β = t ∧ α * β = P := by
  refine ⟨(t + Real.sqrt (t ^ 2 - 4 * P)) / 2, (t - Real.sqrt (t ^ 2 - 4 * P)) / 2, by ring, ?_⟩
  have := Real.sq_sqrt (show (0 : ℝ) ≤ t ^ 2 - 4 * P by linarith)
  nlinarith

/-- **Even-floor extraction**: if `α + β = t`, `αβ = P` are real and `α^{2m} + β^{2m} ≤ C (R²)^m` for every `m ≥ 1`, then
`α² ≤ R²` and `β² ≤ R²`. -/
theorem sq_le_of_even_bound {α β R C : ℝ} (hR : 0 < R)
    (h : ∀ m : ℕ, 1 ≤ m → (α ^ 2) ^ m + (β ^ 2) ^ m ≤ C * (R ^ 2) ^ m) : α ^ 2 ≤ R ^ 2 ∧ β ^ 2 ≤ R ^ 2 := by
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  constructor
  · exact tensor_power_trick hR2 fun m hm => by
      have := h m hm; have : 0 ≤ (β ^ 2) ^ m := by positivity
      linarith
  · exact tensor_power_trick hR2 fun m hm => by
      have := h m hm; have : 0 ≤ (α ^ 2) ^ m := by positivity
      linarith

/-- **The power sums bound `t`**: for `P > 0` and `P ≤ R²`, if `s_{2m} = O((R²)^m)`, then `t² ≤ 4R²`. -/
theorem sq_le_of_powSum_even_bounded (t : ℤ) (P : ℕ) (R C : ℝ) (hR : 0 < R) (hPR : (P : ℝ) ≤ R ^ 2)
    (h : ∀ m : ℕ, 1 ≤ m → |(powSum t P (2 * m) : ℝ)| ≤ C * (R ^ 2) ^ m) : (t : ℝ) ^ 2 ≤ 4 * R ^ 2 := by
  by_cases h4 : (t : ℝ) ^ 2 ≤ 4 * P
  · linarith
  push Not at h4
  obtain ⟨α, β, h1, h2⟩ := exists_real_roots (t : ℝ) P h4
  have hab := sq_le_of_even_bound (α := α) (β := β) (C := C) hR fun m hm => by
    have e := powSum_eq t P α β (by exact_mod_cast h1) (by push_cast; exact h2) (2 * m)
    have := h m hm
    rw [e, pow_mul, pow_mul] at this
    exact le_trans (le_abs_self _) this
  rw [← h1]
  nlinarith [hab.1, hab.2, sq_nonneg (α - β)]

/-- The `Sym^k` tower of `τ`'s pair at `p`: `σ_k(n) = h_k(αⁿ + βⁿ, p^{11n}) = ∑_{i ≤ k} α^{in} β^{(k−i)n}`. -/
def symTower (p k n : ℕ) : ℤ := symTrace k (powSum (tau p) ((p : ℤ) ^ 11) n) (((p : ℤ) ^ 11) ^ n)

/-- **Uniform error `E`** (node): for every `k ≥ 1` the `Sym^k` tower is `O((p^{11k/2} E)ⁿ)`, with the same `E` for
every `k`. Deligne's Weil I bound, applied to the Kuga–Sato powers, gives it with `E = √p`. -/
def UniformError (p : ℕ) (E : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(symTower p k n : ℝ)| ≤ C * (Real.sqrt ((p : ℝ) ^ 11) ^ k * E) ^ n

/-- **Ramanujan from a uniform error**: if the `Sym^k` towers of `τ`'s pair carry one fixed error `E > 0` for every
`k`, then `τ(p)² ≤ 4p¹¹`. On the proof path it is the tensor-power trick: the half of the trivial bound is removed by
raising to the `k`-th symmetric power and letting `k → ∞`. -/
theorem ramanujan_of_uniformError (p : ℕ) [hp : Fact p.Prime] (E : ℝ) (hE : 0 < E) (hU : UniformError p E) :
    (tau p : ℝ) ^ 2 ≤ 4 * ((p ^ 11 : ℕ) : ℝ) := by
  set P : ℝ := ((p ^ 11 : ℕ) : ℝ) with hPdef
  have hP : 0 < P := by rw [hPdef]; exact_mod_cast pow_pos hp.out.pos 11
  by_contra hlt
  push Not at hlt
  obtain ⟨α, β, h1, h2⟩ := exists_real_roots (tau p : ℝ) P hlt
  -- the larger square exceeds P
  have hsq : (α ^ 2) * (β ^ 2) = P ^ 2 := by rw [← mul_pow, h2]
  have hne : α ^ 2 ≠ β ^ 2 := by
    intro e
    have : (α - β) ^ 2 * (α + β) ^ 2 = 0 := by nlinarith [e]
    have hdisc : (α - β) ^ 2 = (tau p : ℝ) ^ 2 - 4 * P := by rw [← h1, ← h2]; ring
    rcases mul_eq_zero.1 this with h | h
    · nlinarith [hdisc]
    · rw [h1] at h; nlinarith [sq_nonneg ((tau p : ℝ))]
  set γ : ℝ := max (α ^ 2) (β ^ 2)
  have hγ : P < γ := by
    by_contra hc
    push Not at hc
    have ha : α ^ 2 ≤ P := le_trans (le_max_left _ _) hc
    have hb : β ^ 2 ≤ P := le_trans (le_max_right _ _) hc
    rcases lt_or_gt_of_ne hne with hl | hl
    · nlinarith [sq_nonneg α, sq_nonneg β]
    · nlinarith [sq_nonneg α, sq_nonneg β]
  -- the Sym^k towers at even floors dominate γ^{mk}
  have hsP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
  have hk : ∀ k : ℕ, 1 ≤ k → γ ^ k ≤ (E ^ 2) * P ^ k := by
    intro k hk1
    obtain ⟨C, hC⟩ := hU k hk1
    have hRk : 0 < P ^ k * E ^ 2 := by positivity
    have := tensor_power_trick (x := γ ^ k) (R := P ^ k * E ^ 2) (c := C) hRk fun m hm => by
      have hb := hC (2 * m) (by omega)
      have e := symTrace_eq_symSum (powSum (tau p) ((p : ℤ) ^ 11) (2 * m)) (((p : ℤ) ^ 11) ^ (2 * m))
        (α ^ (2 * m)) (β ^ (2 * m))
        (by rw [powSum_eq (tau p) ((p : ℤ) ^ 11) α β (by exact_mod_cast h1)
              (by rw [h2, hPdef]; push_cast; ring) (2 * m)])
        (by rw [← mul_pow, h2, hPdef]; push_cast; ring) k
      have hlow : (γ ^ k) ^ m ≤ (symTower p k (2 * m) : ℝ) := by
        unfold symTower
        rw [e]
        unfold symSum
        have hnn : ∀ i ∈ range (k + 1), 0 ≤ (α ^ (2 * m)) ^ i * (β ^ (2 * m)) ^ (k - i) := by
          intro i _
          rw [pow_mul, pow_mul]
          positivity
        rcases le_total (β ^ 2) (α ^ 2) with hab | hab
        · have hγa : γ = α ^ 2 := max_eq_left hab
          have := single_le_sum hnn (mem_range.2 (Nat.lt_succ_self k))
          rw [Nat.sub_self, pow_zero, mul_one] at this
          rw [hγa]
          calc ((α ^ 2) ^ k) ^ m = (α ^ (2 * m)) ^ k := by
                rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            _ ≤ _ := this
        · have hγb : γ = β ^ 2 := max_eq_right hab
          have := single_le_sum hnn (mem_range.2 (Nat.succ_pos k))
          rw [pow_zero, one_mul, Nat.sub_zero] at this
          rw [hγb]
          calc ((β ^ 2) ^ k) ^ m = (β ^ (2 * m)) ^ k := by
                rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            _ ≤ _ := this
      calc (γ ^ k) ^ m ≤ (symTower p k (2 * m) : ℝ) := hlow
        _ ≤ |(symTower p k (2 * m) : ℝ)| := le_abs_self _
        _ ≤ C * (Real.sqrt ((p : ℝ) ^ 11) ^ k * E) ^ (2 * m) := hb
        _ = C * (P ^ k * E ^ 2) ^ m := by
          rw [pow_mul, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
          congr 2
          rw [hPdef]; push_cast; rw [Real.sq_sqrt (by positivity)]
    linarith [mul_comm (P ^ k) (E ^ 2)]
  have := tensor_power_trick (x := γ) (R := P) (c := E ^ 2) hP hk
  linarith

/-- **Ramanujan gives the uniform error `E = 1`**: if `τ(p)² ≤ 4p¹¹`, every `Sym^k` tower is at most
`(k + 1) (p^{11k/2})ⁿ`. -/
theorem uniformError_of_ramanujan (p : ℕ) [Fact p.Prime] (h : (tau p : ℝ) ^ 2 ≤ 4 * ((p ^ 11 : ℕ) : ℝ)) :
    UniformError p 1 := by
  intro k _
  refine ⟨k + 1, fun n _ => ?_⟩
  have hsn := powSum_bound_of_sq_le (tau p) (p ^ 11) h n
  have hP0 : (0 : ℝ) ≤ ((p ^ 11 : ℕ) : ℝ) := by positivity
  have hsq : ((powSum (tau p) ((p : ℤ) ^ 11) n : ℤ) : ℤ) ^ 2 ≤ 4 * ((p : ℤ) ^ 11) ^ n := by
    have hb : |(powSum (tau p) ((p ^ 11 : ℕ) : ℤ) n : ℝ)| ≤ 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) ^ n := hsn
    have : ((powSum (tau p) ((p ^ 11 : ℕ) : ℤ) n : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) ^ n) ^ 2 :=
      by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hP0] at this
    have e : ((p ^ 11 : ℕ) : ℤ) = (p : ℤ) ^ 11 := by push_cast; ring
    rw [e] at this
    have hR : ((powSum (tau p) ((p : ℤ) ^ 11) n : ℤ) : ℝ) ^ 2 ≤ ((4 * ((p : ℤ) ^ 11) ^ n : ℤ) : ℝ) := by
      push_cast; norm_num at this ⊢; linarith
    exact_mod_cast hR
  have hb := abs_symTrace_le k (powSum (tau p) ((p : ℤ) ^ 11) n) (((p : ℤ) ^ 11) ^ n) hsq
  unfold symTower
  refine le_trans hb (le_of_eq ?_)
  rw [mul_one]
  push_cast
  have hPn : (0 : ℝ) ≤ (p : ℝ) ^ 11 := by positivity
  have hsq : Real.sqrt (((p : ℝ) ^ 11) ^ n) = Real.sqrt ((p : ℝ) ^ 11) ^ n := by
    have h' : (Real.sqrt ((p : ℝ) ^ 11) ^ n) ^ 2 = ((p : ℝ) ^ 11) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hPn]
    rw [← h']
    exact Real.sqrt_sq (by positivity)
  rw [hsq, ← pow_mul, ← pow_mul, mul_comm n k]

/-- **Any fixed error collapses**: for every `E ≥ 1`, `τ(p)² ≤ 4p¹¹` holds exactly when the `Sym^k` towers of `τ`'s
pair carry the error `E` uniformly in `k`. On the proof path it is the tensor-power trick as a door to the rank-16
node `DeligneBound`. -/
theorem ramanujan_iff_uniformError (p : ℕ) [Fact p.Prime] (E : ℝ) (hE : 1 ≤ E) :
    (tau p : ℝ) ^ 2 ≤ 4 * ((p ^ 11 : ℕ) : ℝ) ↔ UniformError p E := by
  constructor
  · intro h k hk
    obtain ⟨C, hC⟩ := uniformError_of_ramanujan p h k hk
    refine ⟨C ⊔ 0, fun n hn => le_trans (hC n hn) ?_⟩
    have h0 : 0 ≤ Real.sqrt ((p : ℝ) ^ 11) ^ k := by positivity
    calc C * (Real.sqrt ((p : ℝ) ^ 11) ^ k * 1) ^ n ≤ (C ⊔ 0) * (Real.sqrt ((p : ℝ) ^ 11) ^ k * 1) ^ n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ (C ⊔ 0) * (Real.sqrt ((p : ℝ) ^ 11) ^ k * E) ^ n := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hE h0) n
  · exact ramanujan_of_uniformError p E (by linarith)

/-! ## 3. The trivial window, from Hasse -/

/-- The short Weierstrass curve with `4A³ + 27B² ≠ 0` is elliptic over a field where `2 ≠ 0`. -/
theorem isElliptic_shortW {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (A B : F) (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (shortW A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortW A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  exact mul_ne_zero (neg_ne_zero.2 h16) h

/-- **Hasse bounds `Sym¹⁰`**: if `a² ≤ 4q`, then `|h₁₀(a, q)| ≤ 11 q⁵`. -/
theorem abs_symTrace_ten_le (a q : ℤ) (h : a ^ 2 ≤ 4 * q) : |symTrace 10 a q| ≤ 11 * q ^ 5 := by
  have hq : 0 ≤ q := by nlinarith [sq_nonneg a]
  have hR := abs_symTrace_le 10 a q h
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs : Real.sqrt (q : ℝ) ^ 10 = (q : ℝ) ^ 5 := by
    rw [show Real.sqrt (q : ℝ) ^ 10 = (Real.sqrt (q : ℝ) ^ 2) ^ 5 by ring, Real.sq_sqrt hqR]
  rw [hs] at hR
  have : ((|symTrace 10 a q| : ℤ) : ℝ) ≤ ((11 * q ^ 5 : ℤ) : ℝ) := by
    push_cast
    norm_num at hR
    linarith
  exact_mod_cast this

/-- **The tower sum is at most `11 q⁷`**, for `p ≠ 2`: each of the `q²` terms is at most `11 q⁵` by Hasse's bound for
every elliptic curve over `𝔽_q` (`RH.FreyStitch.hasse_bound`, in the tree). On the proof path it is the trivial
estimate: pointwise purity alone. -/
theorem abs_towerSum_le (p n : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hn : n ≠ 0) :
    |towerSum p n| ≤ 11 * ((p : ℤ) ^ n) ^ 7 := by
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField p n) := Classical.decEq _
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n hn
  have hcardF : Fintype.card (GaloisField p n) = p ^ n := by rw [← Nat.card_eq_fintype_card, hcard]
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (GaloisField p n) p] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  have hterm : ∀ A B : GaloisField p n,
      |(if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else
        symTrace 10 (shortW A B).traceOfFrobenius ((p : ℤ) ^ n))| ≤ 11 * ((p : ℤ) ^ n) ^ 5 := by
    intro A B
    split_ifs with h
    · simp only [abs_zero]; positivity
    · have := isElliptic_shortW h2 A B h
      have hH := RH.FreyStitch.hasse_bound (shortW A B)
      rw [hcard] at hH
      push_cast at hH
      exact abs_symTrace_ten_le _ _ hH
  unfold towerSum
  calc |∑ A : GaloisField p n, ∑ B : GaloisField p n, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else
          symTrace 10 (shortW A B).traceOfFrobenius ((p : ℤ) ^ n))|
      ≤ ∑ A : GaloisField p n, |∑ B : GaloisField p n, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else
          symTrace 10 (shortW A B).traceOfFrobenius ((p : ℤ) ^ n))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ A : GaloisField p n, ∑ B : GaloisField p n, |(if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else
          symTrace 10 (shortW A B).traceOfFrobenius ((p : ℤ) ^ n))| :=
        sum_le_sum fun A _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A : GaloisField p n, ∑ _B : GaloisField p n, 11 * ((p : ℤ) ^ n) ^ 5 :=
        sum_le_sum fun A _ => sum_le_sum fun B _ => hterm A B
    _ = 11 * ((p : ℤ) ^ n) ^ 7 := by
        simp only [sum_const, card_univ, hcardF]
        ring

/-- **The trivial window**: given the tower node at `p ≠ 2`, `τ(p)² ≤ 4p¹²`, i.e. `|τ(p)| ≤ 2p⁶`. On the proof path it is
Deligne's trivial estimate from pointwise purity (Hasse): the tower sums are `O(p^{6n})`, a half above the `p^{11n/2}`
that Ramanujan needs. -/
theorem tau_window (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hT : TowerLefschetz p) :
    (tau p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) ^ 6) ^ 2 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine sq_le_of_powSum_even_bounded (tau p) (p ^ 11) ((p : ℝ) ^ 6) 23 (by positivity) ?_ ?_
  · push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp1.le (by norm_num)
  · intro m hm
    have hn : 2 * m ≠ 0 := by omega
    have hTn := hT (2 * m) (by omega)
    have hb := abs_towerSum_le p (2 * m) hp2 hn
    set q : ℝ := (p : ℝ) ^ (2 * m) with hqdef
    have hq2 : (2 : ℝ) ≤ q := by
      have : (p : ℝ) ≤ q := by
        rw [hqdef]; exact le_self_pow₀ hp1.le (by omega)
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
      linarith
    set s : ℝ := (powSum (tau p) ((p ^ 11 : ℕ) : ℤ) (2 * m) : ℝ)
    have e : (towerSum p (2 * m) : ℝ) = (q - 1) * (-1 - s) := by
      rw [hTn]; push_cast; simp only [s, hqdef]; push_cast; ring
    have hbR : |(towerSum p (2 * m) : ℝ)| ≤ 11 * q ^ 7 := by
      have : ((|towerSum p (2 * m)| : ℤ) : ℝ) ≤ ((11 * ((p : ℤ) ^ (2 * m)) ^ 7 : ℤ) : ℝ) := by exact_mod_cast hb
      push_cast at this
      simpa [hqdef] using this
    rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q - 1)] at hbR
    have hq6 : 0 ≤ q ^ 6 := by positivity
    have h1s : |(-1 - s)| ≤ 22 * q ^ 6 := by
      by_contra hc
      push Not at hc
      have : (q - 1) * (22 * q ^ 6) < (q - 1) * |(-1 - s)| :=
        mul_lt_mul_of_pos_left hc (by linarith)
      have h7 : 11 * q ^ 7 ≤ (q - 1) * (22 * q ^ 6) := by
        have : q ^ 7 = q * q ^ 6 := by ring
        rw [this]; nlinarith
      linarith
    have hs : |s| ≤ 23 * q ^ 6 := by
      have h3 : |s| ≤ |(-1 - s)| + 1 := by
        calc |s| = |(-1 - s) + 1| := by rw [show (-1 - s) + 1 = -s by ring, abs_neg]
          _ ≤ |(-1 - s)| + |(1 : ℝ)| := abs_add_le _ _
          _ = |(-1 - s)| + 1 := by rw [abs_one]
      have h4 : (1 : ℝ) ≤ q ^ 6 := one_le_pow₀ (by linarith)
      linarith
    calc |s| ≤ 23 * q ^ 6 := hs
      _ = 23 * (((p : ℝ) ^ 6) ^ 2) ^ m := by rw [hqdef, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf

/-! ## 4. Exact balance below weight 12, in the kernel -/

/-- **Exact balance**: at every prime `5 ≤ p ≤ 19`, the `Sym^k` Lefschetz sums are exactly the photon `−(p − 1)` for
`k = 2, 4, 6, 8, 12` (weights `4, …, 10, 14`, no cusp forms), and exactly `0` for odd `k ≤ 11`. On the proof path it
shows the cancellation in the gas of elliptic curves is perfect below `Δ`: `k = 10` is the first `Sym` power that leaves
a residue, `τ(p)`. -/
theorem exact_balance : ∀ p ∈ [5, 7, 11, 13, 17, 19],
    (∀ k ∈ [2, 4, 6, 8, 12], lefschetzSum k p = -((p : ℤ) - 1)) ∧
      (∀ k ∈ [1, 3, 5, 7, 9, 11], lefschetzSum k p = 0) := by
  decide +kernel

end RH.RankinPower
