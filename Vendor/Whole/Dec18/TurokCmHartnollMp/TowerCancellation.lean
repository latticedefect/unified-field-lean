import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.LefschetzTau
import Vendor.Whole.Dec13.Rank16Holonomy.Rank16MassGap
import Vendor.FLT.Definitions.Def_FLTPrelim_Modularity

/-!
# The cancellation: Ramanujan for `τ` is square-root cancellation along the tower `𝔽_{pⁿ}`

Over every field `𝔽_q`, `q = pⁿ`, the Lefschetz sum of `Sym¹⁰` traces over the elliptic curves is `−1 − (αⁿ + βⁿ)`,
where `α, β` are the roots of `X² − τ(p) X + p¹¹`: the photon plus `τ`'s two Frobenius roots. This is the tower node
`TowerLefschetz p`, checked at `n = 1` for `p ≤ 19` (`RH.LefschetzTau.lefschetz_tau`) and tested at `𝔽₂₅`, `𝔽₄₉`, `𝔽₁₂₅`.

Given the tower, Ramanujan at `p` is equivalent to the cancellation: the sums `S_n/(q − 1) + 1` are
`O(p^{11n/2})` (`ramanujan_iff_cancellation`). For the integer power sums `sₙ = αⁿ + βⁿ`, `t² ≤ 4P` holds exactly when
`sₙ = O(√Pⁿ)` (`sq_le_iff_powSum_bounded`). If `t² ≤ 4P`, the roots are complex conjugates of modulus `√P`. If
`t² > 4P`, they are real, one of them larger than `√P` in modulus, and `sₙ` outgrows every `C √Pⁿ`. Over all primes,
`DeligneBound` is the cancellation at every `p ≥ 5`, given the tower (`deligneBound_iff_cancellation`); `p = 2, 3` are
checked directly.
-/

namespace RH.TowerCancellation

open RH.Rank16Holonomy

/-! ## 1. Power sums of the roots of `X² − tX + P` -/

/-- The power sums `sₙ = αⁿ + βⁿ` of the roots of `X² − tX + P`, by `s₀ = 2`, `s₁ = t`, `s_{n+2} = t s_{n+1} − P sₙ`. -/
def powSum (t P : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | n + 2 => t * powSum t P (n + 1) - P * powSum t P n

/-- In any commutative ring, for `α + β = t` and `αβ = P`, `sₙ = αⁿ + βⁿ`. -/
theorem powSum_eq {R : Type*} [CommRing R] (t P : ℤ) (α β : R) (h1 : α + β = t) (h2 : α * β = P) :
    ∀ n, (powSum t P n : R) = α ^ n + β ^ n
  | 0 => by simp only [powSum, pow_zero]; push_cast; ring
  | 1 => by simp only [powSum, pow_one, h1]
  | n + 2 => by
    simp only [powSum]
    push_cast
    rw [powSum_eq t P α β h1 h2 (n + 1), powSum_eq t P α β h1 h2 n, ← h1, ← h2]
    ring

/-- `s_n(−t) = (−1)ⁿ sₙ(t)`. -/
theorem powSum_neg (t P : ℤ) : ∀ n, powSum (-t) P n = (-1) ^ n * powSum t P n
  | 0 => by simp [powSum]
  | 1 => by simp [powSum]
  | n + 2 => by
    simp only [powSum]
    rw [powSum_neg t P (n + 1), powSum_neg t P n]
    ring

/-- If `t² ≤ 4P`, the roots are complex conjugates of modulus `√P`, and `|sₙ| ≤ 2 √Pⁿ`. -/
theorem powSum_bound_of_sq_le (t : ℤ) (P : ℕ) (h : (t : ℝ) ^ 2 ≤ 4 * P) (n : ℕ) :
    |(powSum t P n : ℝ)| ≤ 2 * Real.sqrt P ^ n := by
  set d : ℝ := 4 * P - (t : ℝ) ^ 2 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  set α : ℂ := ⟨(t : ℝ) / 2, Real.sqrt d / 2⟩ with hα
  set β : ℂ := ⟨(t : ℝ) / 2, -(Real.sqrt d / 2)⟩ with hβ
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  have h1 : α + β = ((t : ℤ) : ℂ) := by
    apply Complex.ext <;> simp [hα, hβ]
  have h2 : α * β = ((P : ℤ) : ℂ) := by
    rw [show ((P : ℤ) : ℂ) = ((P : ℝ) : ℂ) by push_cast; rfl]
    apply Complex.ext
    · simp only [hα, hβ, Complex.mul_re, Complex.ofReal_re]
      nlinarith [hs, hd]
    · simp only [hα, hβ, Complex.mul_im, Complex.ofReal_im]; ring
  have hnα : ‖α‖ = Real.sqrt P := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [hα]
    nlinarith [hs]
  have hnβ : ‖β‖ = Real.sqrt P := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [hβ]
    nlinarith [hs]
  have e := powSum_eq t P α β h1 h2 n
  have : |(powSum t P n : ℝ)| = ‖((powSum t P n : ℤ) : ℂ)‖ := by
    rw [← Complex.norm_intCast]
  rw [this, e]
  calc ‖α ^ n + β ^ n‖ ≤ ‖α ^ n‖ + ‖β ^ n‖ := norm_add_le _ _
    _ = 2 * Real.sqrt P ^ n := by rw [norm_pow, norm_pow, hnα, hnβ]; ring

/-- If `t > 0` and `t² > 4P > 0`, then `sₙ` is not `O(√Pⁿ)`. -/
theorem not_bounded_of_lt_sq_pos (t : ℤ) (P : ℕ) (hP : 0 < P) (ht : 0 < t) (h : 4 * (P : ℝ) < (t : ℝ) ^ 2)
    (C : ℝ) : ∃ n, C * Real.sqrt P ^ n < |(powSum t P n : ℝ)| := by
  set r : ℝ := Real.sqrt ((t : ℝ) ^ 2 - 4 * P) with hr
  have hr2 : r ^ 2 = (t : ℝ) ^ 2 - 4 * P := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  set α : ℝ := ((t : ℝ) + r) / 2
  set β : ℝ := ((t : ℝ) - r) / 2
  have h1 : α + β = ((t : ℤ) : ℝ) := by simp only [α, β]; ring
  have h2 : α * β = ((P : ℤ) : ℝ) := by simp only [α, β]; push_cast; nlinarith [hr2]
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  set s : ℝ := Real.sqrt P
  have hs0 : 0 < s := Real.sqrt_pos.2 hP0
  have hs2 : s ^ 2 = P := Real.sq_sqrt hP0.le
  have hα : s < α := by
    have hαpos : 0 < α := by simp only [α]; linarith
    have : s ^ 2 < α ^ 2 := by simp only [α]; nlinarith [hr2]
    nlinarith
  have hβ : |β| ≤ s := by
    have hαβ : |α| * |β| = s ^ 2 := by rw [← abs_mul, h2, hs2]; push_cast; exact abs_of_pos hP0
    have hαa : |α| = α := abs_of_pos (by linarith)
    rw [hαa] at hαβ
    by_contra hc
    push Not at hc
    nlinarith [abs_nonneg β]
  have hx : 1 < α / s := (one_lt_div hs0).2 hα
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| + 1) hx
  refine ⟨n, ?_⟩
  have e := powSum_eq t P α β h1 h2 n
  rw [e]
  have hsn : 0 < s ^ n := pow_pos hs0 n
  have hn' : (|C| + 1) * s ^ n < α ^ n := by
    rw [div_pow] at hn
    rwa [lt_div_iff₀ hsn] at hn
  have hβn : |β ^ n| ≤ s ^ n := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hβ n
  have hαn : 0 < α ^ n := pow_pos (by linarith) n
  calc C * s ^ n ≤ |C| * s ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) hsn.le
    _ < α ^ n - s ^ n := by linarith
    _ ≤ α ^ n - |β ^ n| := by linarith
    _ ≤ |α ^ n + β ^ n| := by
      have := abs_sub_abs_le_abs_sub (α ^ n) (-(β ^ n))
      rw [abs_neg, abs_of_pos hαn, sub_neg_eq_add] at this
      linarith

/-- **`t² ≤ 4P` is the cancellation**: for `P > 0`, `t² ≤ 4P` exactly when `sₙ = O(√Pⁿ)`. -/
theorem sq_le_iff_powSum_bounded (t : ℤ) (P : ℕ) (hP : 0 < P) :
    (t : ℝ) ^ 2 ≤ 4 * P ↔ ∃ C : ℝ, ∀ n, |(powSum t P n : ℝ)| ≤ C * Real.sqrt P ^ n := by
  constructor
  · exact fun h => ⟨2, powSum_bound_of_sq_le t P h⟩
  · rintro ⟨C, hC⟩
    by_contra hlt
    push Not at hlt
    rcases lt_trichotomy t 0 with ht | ht | ht
    · obtain ⟨n, hn⟩ := not_bounded_of_lt_sq_pos (-t) P hP (by omega) (by push_cast; nlinarith) C
      have := hC n
      rw [powSum_neg] at hn
      push_cast at hn
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hn
      linarith
    · subst ht
      have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
      push_cast at hlt
      linarith
    · obtain ⟨n, hn⟩ := not_bounded_of_lt_sq_pos t P hP ht hlt C
      linarith [hC n]

/-! ## 2. The tower node and the door to `DeligneBound` -/

/-- The short Weierstrass curve `y² = x³ + Ax + B`. -/
def shortW {F : Type*} [CommRing F] (A B : F) : WeierstrassCurve F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }

/-- The Lefschetz sum over `𝔽_q`, `q = pⁿ`: `∑ h₁₀(a_E, q)` over the nonsingular `y² = x³ + Ax + B` over
`GaloisField p n`, with `a_E = q + 1 − #E(𝔽_q)` the record's `traceOfFrobenius`. -/
noncomputable def towerSum (p n : ℕ) [Fact p.Prime] : ℤ :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  ∑ A : GaloisField p n, ∑ B : GaloisField p n,
    if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else
      RH.LefschetzTau.symTrace 10 (shortW A B).traceOfFrobenius ((p : ℤ) ^ n)

/-- **The tower node at `p`**: over every `𝔽_{pⁿ}`, `n ≥ 1`, the Lefschetz sum is `(pⁿ − 1)(−1 − (αⁿ + βⁿ))`, with
`α + β = τ(p)`, `αβ = p¹¹`. By Grothendieck–Lefschetz it is the statement that `H¹_c` of the `j`-line with `Sym¹⁰`
coefficients is the photon plus `τ`'s pair. On the proof path it is the input that turns `DeligneBound` into the
cancellation of point sums. -/
def TowerLefschetz (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ n, 1 ≤ n → towerSum p n = ((p : ℤ) ^ n - 1) * (-1 - powSum (tau p) ((p : ℤ) ^ 11) n)

/-- **The cancellation at `p`**: the normalised tower sums `S_n/(pⁿ − 1) + 1` are `O(p^{11n/2})`. -/
def Cancellation (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℝ, ∀ n, 1 ≤ n → |(towerSum p n : ℝ) / ((p : ℝ) ^ n - 1) + 1| ≤ C * Real.sqrt ((p : ℝ) ^ 11) ^ n

/-- `|τ(p)| ≤ 2p^{11/2}` exactly when `τ(p)² ≤ 4p¹¹`. -/
theorem deligne_at_iff (p : ℕ) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔ (tau p : ℝ) ^ 2 ≤ 4 * ((p ^ 11 : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have e : ((p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = (p : ℝ) ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; norm_num
  have hpos : (0 : ℝ) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by positivity
  push_cast
  rw [← sq_le_sq₀ (abs_nonneg _) hpos, sq_abs, mul_pow, e]
  norm_num

/-- **Ramanujan at `p` is the cancellation**, given the tower: `|τ(p)| ≤ 2p^{11/2}` exactly when the normalised Lefschetz
sums over `𝔽_{pⁿ}` are `O(p^{11n/2})`. On the proof path it states the rank-16 node `DeligneBound` at `p` as square-root
cancellation over the points of the `j`-line. -/
theorem ramanujan_iff_cancellation (p : ℕ) [hp : Fact p.Prime] (hT : TowerLefschetz p) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔ Cancellation p := by
  have hP : 0 < p ^ 11 := pow_pos hp.out.pos 11
  have key : ∀ n, 1 ≤ n → (towerSum p n : ℝ) / ((p : ℝ) ^ n - 1) + 1 =
      -(powSum (tau p) ((p ^ 11 : ℕ) : ℤ) n : ℝ) := by
    intro n hn
    have hq : (1 : ℝ) < (p : ℝ) ^ n := one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
    have hq' : (p : ℝ) ^ n - 1 ≠ 0 := by linarith
    rw [hT n hn]
    push_cast
    rw [mul_div_cancel_left₀ _ hq']
    ring
  rw [deligne_at_iff, sq_le_iff_powSum_bounded (tau p) (p ^ 11) hP]
  push_cast
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n hn => ?_⟩
    rw [key n hn, abs_neg]
    exact_mod_cast hC n
  · rintro ⟨C, hC⟩
    refine ⟨max C 2, fun n => ?_⟩
    have hs : 0 ≤ Real.sqrt ((p : ℝ) ^ 11) ^ n := by positivity
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [powSum, pow_zero, mul_one]
      norm_num
    · have := hC n h0
      rw [key n h0, abs_neg] at this
      push_cast at this ⊢
      calc _ ≤ C * Real.sqrt ((p : ℝ) ^ 11) ^ n := this
        _ ≤ max C 2 * Real.sqrt ((p : ℝ) ^ 11) ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) hs

/-- `τ(2) = −24` and `τ(3) = 252` satisfy Ramanujan: `τ(p)² ≤ 4p¹¹` at `p = 2, 3`. -/
theorem deligne_two_three : (tau 2 : ℝ) ^ 2 ≤ 4 * ((2 ^ 11 : ℕ) : ℝ) ∧ (tau 3 : ℝ) ^ 2 ≤ 4 * ((3 ^ 11 : ℕ) : ℝ) := by
  have h2 : tau 2 = -24 := by decide +kernel
  have h3 : tau 3 = 252 := by decide +kernel
  rw [h2, h3]
  norm_num

/-- **`DeligneBound` is the cancellation at every prime `p ≥ 5`**, given the tower node there. On the proof path it
replaces the rank-16 node `DeligneBound` by square-root cancellation of point sums over the `j`-line along every
`𝔽_{pⁿ}`. -/
theorem deligneBound_iff_cancellation (hT : ∀ p, ∀ hp : p.Prime, 5 ≤ p → @TowerLefschetz p ⟨hp⟩) :
    DeligneBound ↔ ∀ p, ∀ hp : p.Prime, 5 ≤ p → @Cancellation p ⟨hp⟩ := by
  constructor
  · intro hD p hp h5
    exact (@ramanujan_iff_cancellation p ⟨hp⟩ (hT p hp h5)).1 (hD p hp)
  · intro hC p hp
    by_cases h5 : 5 ≤ p
    · exact (@ramanujan_iff_cancellation p ⟨hp⟩ (hT p hp h5)).2 (hC p hp h5)
    · have : p = 2 ∨ p = 3 := by
        interval_cases p <;> simp_all <;> norm_num at hp
      rw [deligne_at_iff]
      rcases this with rfl | rfl
      · exact deligne_two_three.1
      · exact deligne_two_three.2

/-! ## 3. The tower one step up, in the kernel: `𝔽_{p²} = 𝔽_p(√d)` -/

/-- Multiplication in `𝔽_p(√d)`, elements as pairs `(a, b) = a + b√d` of residues. -/
def mul2 (p d : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + d * (x.2 * y.2)) % p, (x.1 * y.2 + x.2 * y.1) % p)

/-- Addition in `𝔽_p(√d)`. -/
def add2 (p : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ := ((x.1 + y.1) % p, (x.2 + y.2) % p)

/-- The quadratic character of `𝔽_{p²}`: `χ(z) = (N z | p)` with `N(a + b√d) = a² − d b²`. -/
def chi2 (p d : ℕ) (z : ℕ × ℕ) : ℤ := RH.LefschetzTau.legendre p (z.1 * z.1 + (p - d) * (z.2 * z.2))

/-- The elements of `𝔽_p(√d)`. -/
def elems2 (p : ℕ) : List (ℕ × ℕ) := (List.range p).flatMap fun a => (List.range p).map fun b => (a, b)

/-- The Frobenius trace over `𝔽_{p²}` of `y² = x³ + Ax + B`: `−∑ₓ χ(x³ + Ax + B)`. -/
def frobTrace2 (p d : ℕ) (A B : ℕ × ℕ) : ℤ :=
  -((elems2 p).map fun x => chi2 p d (add2 p (add2 p (mul2 p d x (mul2 p d x x)) (mul2 p d A x)) B)).sum

/-- The Lefschetz sum over `𝔽_{p²}`: `∑ h₁₀(a_E, p²)` over the nonsingular models. -/
def lefschetzSum2 (p d : ℕ) : ℤ :=
  ((elems2 p).map fun A => ((elems2 p).map fun B =>
    if add2 p (mul2 p d (4 % p, 0) (mul2 p d A (mul2 p d A A))) (mul2 p d (27 % p, 0) (mul2 p d B B)) = (0, 0) then 0
    else RH.LefschetzTau.symTrace 10 (frobTrace2 p d A B) ((p : ℤ) ^ 2)).sum).sum

/-- **The tower at `𝔽₂₅` and `𝔽₄₉`, in the kernel**: the Lefschetz sum over `𝔽_{p²}` is `(p² − 1)(−1 − (α² + β²))`
with `α + β = τ(p)`, `αβ = p¹¹`, at `p = 5` (`𝔽₅(√2)`) and `p = 7` (`𝔽₇(√3)`). On the proof path it is the node
`TowerLefschetz` at `n = 2` in a concrete model of `𝔽_{p²}`: the second floor of the tower is governed by the same two
roots as the first. -/
theorem tower_two : lefschetzSum2 5 2 = (5 ^ 2 - 1) * (-1 - powSum (tau 5) (5 ^ 11) 2) ∧
    lefschetzSum2 7 3 = (7 ^ 2 - 1) * (-1 - powSum (tau 7) (7 ^ 11) 2) := by
  rw [RH.PhaseIndependence.tau_five, RH.PhaseIndependence.tau_seven]
  decide +kernel

end RH.TowerCancellation
