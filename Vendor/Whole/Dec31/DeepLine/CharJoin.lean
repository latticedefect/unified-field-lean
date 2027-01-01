import Vendor.Whole.Dec31.DeepLine.Moments
import Vendor.Whole.Dec31.PrimonGas.Charged
import Vendor.Whole.Nov21.DrhChallenge.ClockSum
import Vendor.Whole.Dec31.DeepLine.ZeroAtLine

/-!
# DeepLine.CharJoin: Conrad's condition is the comparator's deep RH

The comparator's deep RH (`RH.DRHDoors.DeepRHChar`, `DRH_for_comparator` word for word) asks the partial products
`∏_{p ≤ x} (1 − χ(p) p^{−(½+it)})⁻¹` to converge, for every non-principal `χ` of every modulus and every `t`, to a nonzero limit
where `L(½ + it, χ) ≠ 0`. DeepLine's `SharpEuler` truncates the Euler log at the prime powers `n ≤ x` instead. The two differ
by the prime squares past the cutoff, `Σ_{√x < p ≤ x} χ(p)² p^{−1−2it}/2`, which converges (`tail_tendsto`: to `½ log 2` when `χ²`
is principal and `t = 0`, Conrad's `√2`; to `0` otherwise, by the prime series at `Re = 1`), and by the cubes on, which
converge absolutely (`summable_gE`). An imprimitive `χ` differs from its primitive character at finitely many primes
(`eulerProd_primitive_eq`, `LFunction_ne_zero_iff_primitive`).

The comparator's statements are about the non-principal characters only. `DeepRHPrimitive` also asks `ψ(x) − x = o(√x log x)`
for the trivial character of modulus `1`, deep RH for `ζ`, which the characters' statements do not give; the iffs are stated
with `DeepRHPrimitiveChar`, Conrad's condition for every primitive `χ ≠ 1` (`deepRHPrimitive_iff`: `DeepRHPrimitive` is it
together with the `ζ` case).

* **`offZeros_iff`**: the comparator's statement at the points where `L ≠ 0` is Conrad's condition for every primitive `χ ≠ 1`.
* **`deepRHChar_iff`**: the comparator's statement itself, zeros included, is Conrad's condition for every primitive `χ ≠ 1`.
  At a zero of `L` on the line the products tend to `0` (`eulerProd_converges_at_zero`, from
  `RH.DeepLine.ZeroAtLine.re_eulerLog_tendsto_atBot`).
* **`deepRHCharOffZeros_of_subGaussian`**, **`deepRHChar_of_subGaussian`**: from `SubGaussianMoments` for every primitive `χ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepLine.CharJoin

open Filter Topology

/-- The comparator's partial Euler product at `½ + it`. -/
def eulerProd {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (x : ℕ) : ℂ :=
  ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
    (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹

/-- The comparator's deep RH at the points of the line where `L ≠ 0`. -/
def DeepRHCharOffZeros : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ t : ℝ,
    DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
      ∃ L : ℂ, L ≠ 0 ∧ Tendsto (eulerProd χ t) atTop (𝓝 L)

/-- **Conrad's condition for every primitive non-principal character**: `ψ₀(x, χ) = o(√x log x)`. -/
def DeepRHPrimitiveChar : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 → RH.DeepLine.PsiLittleO χ

/-! ### Finite sums -/

/-- The primes in `(n, x]` are those up to `x` less those up to `n`. -/
lemma sum_tail (f : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] {n x : ℕ} (h : n ≤ x) :
    ∑ p ∈ Finset.filter (fun p => P p ∧ n < p) (Finset.range (x + 1)), f p =
      ∑ p ∈ Finset.filter P (Finset.range (x + 1)), f p - ∑ p ∈ Finset.filter P (Finset.range (n + 1)), f p := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ x + 1),
    ← Finset.sum_range_add_sum_Ico (fun p => if P p then f p else 0) (by omega : n + 1 ≤ x + 1)]
  have h1 : ∑ k ∈ Finset.range (n + 1), (if P k ∧ n < k then f k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have := Finset.mem_range.1 hk
      rw [if_neg fun h => by have := h.2; omega]
  have h2 : ∑ k ∈ Finset.Ico (n + 1) (x + 1), (if P k ∧ n < k then f k else 0) =
      ∑ k ∈ Finset.Ico (n + 1) (x + 1), (if P k then f k else 0) :=
    Finset.sum_congr rfl fun k hk => by
      have := (Finset.mem_Ico.1 hk).1
      by_cases hP : P k
      · rw [if_pos ⟨hP, by omega⟩, if_pos hP]
      · rw [if_neg fun h => hP h.1, if_neg hP]
  rw [h1, h2]; ring

/-- A sum over `Icc 1 x` of terms vanishing at `0` is the sum over `range (x + 1)`. -/
lemma sum_Icc_one_eq_range (h : ℕ → ℂ) (h0 : h 0 = 0) (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, h n = ∑ n ∈ Finset.range (x + 1), h n := by
  rw [← RH.DeepLine.EulerLog.sum_Icc_zero_eq_Icc_one h h0]
  congr 1
  ext n
  simp

lemma tendsto_sqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b * b, fun _ hx => Nat.le_sqrt.2 hx⟩

/-! ### The square tail -/

/-- The prime squares past the cutoff, `Σ_{√x < p ≤ x} z_p²/2`. -/
def tailSq {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (x : ℕ) : ℂ :=
  ∑ p ∈ Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt x < p) (Finset.range (x + 1)), RH.ClockSum.zc χ t p ^ 2 / 2

/-- The point `1 + 2it` of the line `Re s = 1`. -/
def sTwo (t : ℝ) : ℂ := 1 + 2 * (t : ℂ) * Complex.I

lemma sTwo_re (t : ℝ) : (sTwo t).re = 1 := by simp [sTwo]

/-- `z_p² = χ²(p) p^{−(1+2it)}`. -/
lemma zc_sq {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) {p : ℕ} (hp : p ≠ 0) :
    RH.ClockSum.zc χ t p ^ 2 = (χ ^ 2) (p : ZMod N) * (p : ℂ) ^ (-(sTwo t)) := by
  unfold RH.ClockSum.zc sTwo
  rw [MulChar.pow_apply' χ two_ne_zero, mul_pow, sq ((p : ℂ) ^ _),
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hp)]
  congr 2
  ring

/-- `χ² ≠ 1`: the tail tends to `0`, by the prime series of `χ²` at `1 + 2it`. -/
lemma tail_tendsto_of_sq_ne_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) (hχ2 : χ ^ 2 ≠ 1) :
    Tendsto (tailSq χ t) atTop (𝓝 0) := by
  obtain ⟨F, hF⟩ := RH.PrimonGas.primeSeriesRight N (χ ^ 2) hχ2
  have hs : sTwo t ∈ {s : ℂ | 1 / 2 < s.re} := by
    show 1 / 2 < (sTwo t).re
    rw [sTwo_re]; norm_num
  have h1 := hF.tendsto_at hs
  set S : ℕ → ℂ := fun x => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), RH.ClockSum.zc χ t p ^ 2 / 2
    with hSdef
  have hS : ∀ x, S x = (∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (χ ^ 2) (p : ZMod N) * (p : ℂ) ^ (-(sTwo t))) / 2 := by
    intro x
    simp only [hSdef]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p hp => by rw [zc_sq χ t (Finset.mem_filter.1 hp).2.ne_zero]
  have hS' : Tendsto S atTop (𝓝 (F (sTwo t) / 2)) := by
    exact (h1.div_const 2).congr fun x => (hS x).symm
  have h2 := hS'.sub (hS'.comp tendsto_sqrt)
  rw [sub_self] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp, tailSq, hSdef]
  rw [sum_tail _ _ (Nat.sqrt_le_self x)]

/-- `log log` across `(√x, x]`: `∫ du/(u log u) = log log Q − log log P`. -/
lemma integral_wt_one {P Q : ℝ} (hP : 1 < P) (hPQ : P ≤ Q) :
    ∫ u in P..Q, RH.BlowupReader.Line.wt 1 u = ((Real.log (Real.log Q) - Real.log (Real.log P) : ℝ) : ℂ) := by
  have hsub : ∀ x ∈ Set.uIcc P Q, 1 < x := fun x hx => by
    rw [Set.uIcc_of_le hPQ] at hx; linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc P Q,
      HasDerivAt (fun y : ℝ => ((Real.log (Real.log y) : ℝ) : ℂ)) (RH.BlowupReader.Line.wt 1 x) x := by
    intro x hx
    have hx1 := hsub x hx
    have h := ((Real.hasDerivAt_log (by linarith : x ≠ 0)).log (Real.log_pos hx1).ne').ofReal_comp
    convert h using 1
    simp only [RH.BlowupReader.Line.wt, Complex.cpow_neg_one]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (RH.PrimonGas.wt_intervalIntegrable 1 hP hPQ)]
  push_cast; ring

/-- `log(log(x + 1)/log(√x + 1)) → log 2`. -/
lemma loglog_tendsto :
    Tendsto (fun x : ℕ => Real.log (Real.log ((x : ℝ) + 1)) - Real.log (Real.log ((Nat.sqrt x : ℝ) + 1))) atTop
      (𝓝 (Real.log 2)) := by
  set n : ℕ → ℕ := Nat.sqrt
  have hK : Tendsto (fun x : ℕ => Real.log ((n x : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp tendsto_sqrt))
  have hr : Tendsto (fun x : ℕ => Real.log ((x : ℝ) + 1) / Real.log ((n x : ℝ) + 1)) atTop (𝓝 2) := by
    have hlow : Tendsto (fun x : ℕ => 2 - 2 * Real.log 2 * (Real.log ((n x : ℝ) + 1))⁻¹) atTop (𝓝 2) := by
      have := (hK.inv_tendsto_atTop.const_mul (2 * Real.log 2)).const_sub 2
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hn1 : 1 ≤ n x := Nat.le_sqrt.2 (by simpa using hx)
      have hn1' : (1 : ℝ) ≤ n x := by exact_mod_cast hn1
      have hLK : 0 < Real.log ((n x : ℝ) + 1) := Real.log_pos (by linarith)
      have hsq : ((n x : ℝ)) * n x ≤ (x : ℝ) + 1 := by
        have := Nat.sqrt_le x; have : ((n x * n x : ℕ) : ℝ) ≤ x := by exact_mod_cast this
        push_cast at this; linarith
      have h1 : 2 * Real.log (n x) ≤ Real.log ((x : ℝ) + 1) := by
        calc 2 * Real.log (n x) = Real.log ((n x : ℝ) * n x) := by
              rw [Real.log_mul (by positivity) (by positivity)]; ring
          _ ≤ _ := Real.log_le_log (by positivity) hsq
      have h2 : Real.log ((n x : ℝ) + 1) ≤ Real.log (n x) + Real.log 2 := by
        rw [← Real.log_mul (by positivity) (by norm_num)]
        exact Real.log_le_log (by positivity) (by linarith)
      rw [le_div_iff₀ hLK]
      have : 2 * Real.log 2 * (Real.log ((n x : ℝ) + 1))⁻¹ * Real.log ((n x : ℝ) + 1) = 2 * Real.log 2 := by
        field_simp
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hn1 : 1 ≤ n x := Nat.le_sqrt.2 (by simpa using hx)
      have hn1' : (1 : ℝ) ≤ n x := by exact_mod_cast hn1
      have hLK : 0 < Real.log ((n x : ℝ) + 1) := Real.log_pos (by linarith)
      have hsq : (x : ℝ) + 1 ≤ ((n x : ℝ) + 1) * ((n x : ℝ) + 1) := by
        have := Nat.lt_succ_sqrt x
        have : ((x : ℕ) : ℝ) + 1 ≤ ((Nat.succ (n x) * Nat.succ (n x) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      rw [div_le_iff₀ hLK]
      calc Real.log ((x : ℝ) + 1) ≤ Real.log (((n x : ℝ) + 1) * ((n x : ℝ) + 1)) :=
            Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log ((n x : ℝ) + 1) := by rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hlog := ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto).comp hr
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hn1' : (1 : ℝ) ≤ n x := by exact_mod_cast (Nat.le_sqrt.2 (by simpa using hx) : 1 ≤ n x)
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp only [Function.comp]
  rw [Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos (by linarith)).ne']

/-- The primes in `(√x, x]` at `1 + 2it` against their density: their sum converges. -/
lemma primeSum_diff_tendsto (t : ℝ) : ∃ ℓ : ℂ,
    Tendsto (fun x : ℕ => RH.DeepRH.primeSum (x + 1) (sTwo t) - RH.DeepRH.primeSum (Nat.sqrt x + 1) (sTwo t)) atTop
      (𝓝 ℓ) := by
  obtain ⟨D, hD⟩ := RH.PrimonGas.primeSum_sub_EN_tendsto
  have hs : sTwo t ∈ {s : ℂ | 1 / 2 < s.re} := by
    show 1 / 2 < (sTwo t).re
    rw [sTwo_re]; norm_num
  have h1 := hD.tendsto_at hs
  have hA : Tendsto (fun x : ℕ => x + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hB : Tendsto (fun x : ℕ => Nat.sqrt x + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp tendsto_sqrt
  have hDD := (h1.comp hA).sub (h1.comp hB)
  rw [sub_self] at hDD
  -- the density part
  have hre : 0 ≤ (sTwo t).re := by rw [sTwo_re]; norm_num
  have hKr : Tendsto (fun x : ℕ => ((Nat.sqrt x : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp tendsto_sqrt)
  have hev : ∀ᶠ x : ℕ in atTop, 3 ≤ ((Nat.sqrt x : ℝ) + 1) := hKr.eventually_ge_atTop 3
  -- the second piece of the density tends to 0
  have hI2 : Tendsto (fun x : ℕ => ∫ u in ((Nat.sqrt x : ℝ) + 1)..((x : ℝ) + 1),
      RH.BlowupReader.Line.wt (sTwo t) u * (u : ℂ)⁻¹) atTop (𝓝 0) := by
    have hb : Tendsto (fun x : ℕ => (1 : ℝ) * (((Nat.sqrt x : ℝ) + 1) ^ (-(1 : ℝ)) / 1)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp hKr
      exact this.congr fun x => by simp
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hev] with x hx
    have hle : (Nat.sqrt x : ℝ) + 1 ≤ (x : ℝ) + 1 := by
      have : (Nat.sqrt x : ℝ) ≤ x := by exact_mod_cast Nat.sqrt_le_self x
      linarith
    refine RH.PrimonGas.norm_integral_le_rpow zero_le_one one_pos (by linarith) hle fun u hu => ?_
    have hu3 : 3 ≤ u := hx.trans hu.1.le
    have hu0 : 0 < u := by linarith
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    have hw := RH.PrimonGas.norm_wt_le (sTwo t) hu3
    rw [sTwo_re] at hw
    have e : u ^ (-1 - 1 : ℝ) = u ^ (-1 : ℝ) * u⁻¹ := by
      rw [show (-1 - 1 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hu0, Real.rpow_neg_one]
    rw [one_mul, e]
    exact mul_le_mul_of_nonneg_right hw (inv_nonneg.2 hu0.le)
  -- the first piece
  have hI1 : ∃ m : ℂ, Tendsto (fun x : ℕ => ∫ u in ((Nat.sqrt x : ℝ) + 1)..((x : ℝ) + 1),
      RH.BlowupReader.Line.wt (sTwo t) u) atTop (𝓝 m) := by
    by_cases ht : t = 0
    · refine ⟨(Real.log 2 : ℂ), ?_⟩
      have hs1 : sTwo t = 1 := by simp [sTwo, ht]
      rw [hs1]
      refine ((Complex.continuous_ofReal.tendsto _).comp loglog_tendsto).congr' ?_
      filter_upwards [hev] with x hx
      have hle : (Nat.sqrt x : ℝ) + 1 ≤ (x : ℝ) + 1 := by
        have : (Nat.sqrt x : ℝ) ≤ x := by exact_mod_cast Nat.sqrt_le_self x
        linarith
      rw [integral_wt_one (by linarith) hle]
      rfl
    · refine ⟨0, ?_⟩
      have hs0 : 0 < ‖1 - sTwo t‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro h
        have := congrArg Complex.im h
        simp [sTwo] at this
        exact ht this
      have hb : Tendsto (fun x : ℕ => 3 * (Real.log ((Nat.sqrt x : ℝ) + 1))⁻¹ / ‖1 - sTwo t‖) atTop (𝓝 0) := by
        have := ((Real.tendsto_log_atTop.comp hKr).inv_tendsto_atTop.const_mul 3).div_const ‖1 - sTwo t‖
        simpa using this
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hev] with x hx
      have hle : (Nat.sqrt x : ℝ) + 1 ≤ (x : ℝ) + 1 := by
        have : (Nat.sqrt x : ℝ) ≤ x := by exact_mod_cast Nat.sqrt_le_self x
        linarith
      have hm := RH.BlowupReader.Line.main_bound (sTwo t) (by rw [sTwo_re]) hx hle
      rw [← RH.PrimonGas.integral_wt (sTwo t) (by linarith) hle] at hm
      rw [le_div_iff₀ hs0, mul_comm]
      exact hm
  obtain ⟨m, hm⟩ := hI1
  refine ⟨0 + (m - 0), (hDD.add (hm.sub hI2)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  have h2 : 2 ≤ Nat.sqrt x + 1 := by have := Nat.le_sqrt.2 (by simpa using hx : 1 * 1 ≤ x); omega
  have hE := RH.PrimonGas.EN_sub hre h2 (by have := Nat.sqrt_le_self x; omega : Nat.sqrt x + 1 ≤ x + 1)
  push_cast at hE
  simp only [Function.comp]
  rw [← hE]
  ring

/-- **The prime squares past the cutoff converge**: `Σ_{√x < p ≤ x} z_p²/2`, `z_p = χ(p) p^{−(½+it)}`. -/
theorem tail_tendsto {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    ∃ c : ℂ, Tendsto (fun x : ℕ => ∑ p ∈ Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt x < p) (Finset.range (x + 1)),
      RH.ClockSum.zc χ t p ^ 2 / 2) atTop (𝓝 c) := by
  by_cases hχ2 : χ ^ 2 = 1
  · obtain ⟨ℓ, hℓ⟩ := primeSum_diff_tendsto t
    refine ⟨ℓ / 2, (hℓ.div_const 2).congr' ?_⟩
    filter_upwards [tendsto_sqrt.eventually_ge_atTop N] with x hx
    have hterm : ∀ p ∈ Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt x < p) (Finset.range (x + 1)),
        RH.ClockSum.zc χ t p ^ 2 / 2 = (p : ℂ) ^ (-(sTwo t)) / 2 := by
      intro p hp
      obtain ⟨hpP, hpx⟩ := (Finset.mem_filter.1 hp).2
      rw [zc_sq χ t hpP.ne_zero, hχ2]
      have hnd : ¬ p ∣ N := fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h; omega
      rw [MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hpP).2 hnd), one_mul]
    rw [Finset.sum_congr rfl hterm, sum_tail _ _ (Nat.sqrt_le_self x)]
    simp only [RH.DeepRH.primeSum, Nat.primesBelow]
    rw [sub_div, Finset.sum_div, Finset.sum_div]
  · exact ⟨0, tail_tendsto_of_sq_ne_one χ t hχ2⟩

/-! ### The Euler log at the primes: the clock sum, less the tail, plus the cubes on -/

section EulerNat

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)

/-- The summand of the Euler log, `Λ(n) χ(n) n^{−s}/log n`. -/
def aE (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(RH.DeepLine.ZeroDist.sPt t)) /
    (Real.log n : ℂ)

/-- The Euler log at the integers. -/
def eulerNat (x : ℕ) : ℂ := ∑ n ∈ Finset.Icc 1 x, aE χ t n

lemma eulerLog_eq_nat (hχ : χ ≠ 1) (y : ℝ) : RH.DeepLine.EulerLog.eulerLog χ t y = eulerNat χ t ⌊y⌋₊ := by
  unfold RH.DeepLine.EulerLog.eulerLog eulerNat aE
  rw [if_neg hχ, sub_zero]

/-- For `χ ≠ 1`, the sharp Euler product converges iff the Euler log at the integers does. -/
lemma sharpEuler_iff_nat (hχ : χ ≠ 1) :
    RH.DeepLine.DeepEquiv.SharpEuler χ t ↔ ∃ ℓ, Tendsto (eulerNat χ t) atTop (𝓝 ℓ) := by
  unfold RH.DeepLine.DeepEquiv.SharpEuler
  constructor
  · rintro ⟨ℓ, h⟩
    refine ⟨ℓ, (h.comp tendsto_natCast_atTop_atTop).congr fun n => ?_⟩
    simp only [Function.comp]
    rw [eulerLog_eq_nat χ t hχ, Nat.floor_natCast]
  · rintro ⟨ℓ, h⟩
    refine ⟨ℓ, (h.comp tendsto_nat_floor_atTop).congr fun y => ?_⟩
    simp only [Function.comp]
    rw [eulerLog_eq_nat χ t hχ]

lemma aE_zero : aE χ t 0 = 0 := by simp [aE]

lemma aE_prime {p : ℕ} (hp : p.Prime) : aE χ t p = RH.ClockSum.zc χ t p := by
  unfold aE RH.ClockSum.zc
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hl : (Real.log p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  simp only [RH.DeepLine.ZeroDist.sPt]
  field_simp

lemma aE_sq {p : ℕ} (hp : p.Prime) : aE χ t (p * p) = RH.ClockSum.zc χ t p ^ 2 / 2 := by
  unfold aE RH.ClockSum.zc
  have hΛ : ArithmeticFunction.vonMangoldt (p * p) = Real.log p := by
    rw [← sq, ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : (Real.log p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [hΛ, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul hp0.ne' hp0.ne', map_mul,
    Complex.natCast_mul_natCast_cpow]
  simp only [RH.DeepLine.ZeroDist.sPt]
  push_cast
  have hl' : Complex.log (p : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hp0.le]; exact hl
  field_simp
  ring

/-- `‖Λ(n) χ(n) n^{−s}/log n‖ ≤ n^{−1/2}`. -/
lemma norm_aE_le (n : ℕ) : ‖aE χ t n‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [aE]
  · have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos hn1
    unfold aE
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hl, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (-(RH.DeepLine.ZeroDist.sPt t)).re = -(1 / 2) := by simp [RH.DeepLine.ZeroDist.sPt]
    rw [hre]
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hχ := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have hr : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    rw [div_le_iff₀ hl]
    calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖ * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ Real.log n * 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = _ := by ring

/-- `n` is the square of a prime. -/
def IsPSq (n : ℕ) : Prop := (Nat.sqrt n).Prime ∧ Nat.sqrt n * Nat.sqrt n = n

instance : DecidablePred IsPSq := fun n => by unfold IsPSq; infer_instance

lemma isPSq_mul {p : ℕ} (hp : p.Prime) : IsPSq (p * p) := by
  unfold IsPSq; rw [Nat.sqrt_eq]; exact ⟨hp, rfl⟩

lemma not_prime_of_isPSq {n : ℕ} (h : IsPSq n) : ¬ n.Prime := by
  rw [← h.2]; exact Nat.not_prime_mul h.1.ne_one h.1.ne_one

/-- The prime powers `p^k`, `k ≥ 3`: the summand off the primes and their squares. -/
def gE (n : ℕ) : ℂ := if n.Prime ∨ IsPSq n then 0 else aE χ t n

/-- **The cubes on converge absolutely.** -/
lemma summable_gE : Summable (gE χ t) := by
  let φ : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 3)
  have hφ : Function.Injective φ := by
    rintro ⟨p, j⟩ ⟨r, k⟩ h
    simp only [φ] at h
    have hpr : (p : ℕ) = r := by
      have : (p : ℕ) ∣ (r : ℕ) ^ (k + 3) := h ▸ dvd_pow_self _ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq p.2 r.2).1 (p.2.dvd_of_dvd_pow this)
    have hpr' : p = r := Subtype.ext hpr
    subst hpr'
    have := Nat.pow_right_injective p.2.two_le h
    simp only [Prod.mk.injEq, true_and]
    omega
  have hz : ∀ n ∉ Set.range φ, gE χ t n = 0 := by
    intro n hn
    unfold gE
    split_ifs with h
    · rfl
    · by_contra hne
      have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
        intro h0; apply hne; unfold aE; rw [h0]; simp
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      push Not at h
      apply hn
      have hk1 : k ≠ 1 := by rintro rfl; exact h.1 (by simpa using hp)
      have hk2 : k ≠ 2 := by rintro rfl; apply h.2; rw [sq]; exact isPSq_mul hp
      exact ⟨(⟨p, hp⟩, k - 3), by simp only [φ]; congr 1; omega⟩
  rw [← hφ.summable_iff hz]
  have hf : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(3 / 2 : ℝ))) := Nat.Primes.summable_rpow.2 (by norm_num)
  have hg : Summable (fun j : ℕ => ((3 : ℝ) / 4) ^ j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded (hf.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)) ?_
  rintro ⟨p, j⟩
  simp only [Function.comp, φ]
  have h1 : ‖gE χ t ((p : ℕ) ^ (j + 3))‖ ≤ ‖aE χ t ((p : ℕ) ^ (j + 3))‖ := by
    unfold gE; split_ifs <;> simp
  refine h1.trans ((norm_aE_le χ t _).trans ?_)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  have hw : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := RH.DRHDoors.rpow_neg_le_three_quarters p.2.two_le le_rfl
  have e : (((p : ℕ) ^ (j + 3) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
      (p : ℝ) ^ (-(3 / 2 : ℝ)) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      ← Real.rpow_add hp0]
    congr 1
    push_cast
    ring
  rw [e]
  gcongr

/-- The cubes on, summed up to `x`. -/
lemma tendsto_sum_gE : Tendsto (fun x : ℕ => ∑ n ∈ Finset.Icc 1 x, gE χ t n) atTop (𝓝 (∑' n, gE χ t n)) := by
  have hg0 : gE χ t 0 = 0 := by simp [gE, aE_zero]
  have := (summable_gE χ t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine this.congr fun x => ?_
  simp only [Function.comp]
  rw [sum_Icc_one_eq_range _ hg0]

/-- **The Euler log at the integers is the clock sum, less the square tail, plus the cubes on.** -/
theorem eulerNat_eq (x : ℕ) :
    eulerNat χ t x = RH.ClockSum.clockSum χ t x - tailSq χ t x + ∑ n ∈ Finset.Icc 1 x, gE χ t n := by
  have hpt : ∀ n, aE χ t n = (if n.Prime then aE χ t n else 0) + (if IsPSq n then aE χ t n else 0) + gE χ t n := by
    intro n
    unfold gE
    by_cases h1 : n.Prime
    · have h2 : ¬ IsPSq n := fun h => not_prime_of_isPSq h h1
      simp [h1, h2]
    · by_cases h2 : IsPSq n <;> simp [h1, h2]
  have hsplit : eulerNat χ t x = ∑ n ∈ Finset.Icc 1 x, (if n.Prime then aE χ t n else 0) +
      ∑ n ∈ Finset.Icc 1 x, (if IsPSq n then aE χ t n else 0) + ∑ n ∈ Finset.Icc 1 x, gE χ t n := by
    unfold eulerNat
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => hpt n
  have hprime : ∑ n ∈ Finset.Icc 1 x, (if n.Prime then aE χ t n else 0) =
      ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), RH.ClockSum.zc χ t p := by
    rw [sum_Icc_one_eq_range _ (by simp [Nat.not_prime_zero]), Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by
      by_cases h : n.Prime
      · rw [if_pos h, if_pos h, aE_prime χ t h]
      · rw [if_neg h, if_neg h]
  have himg : Finset.filter IsPSq (Finset.Icc 1 x) =
      Finset.image (fun p => p * p) (Finset.filter Nat.Prime (Finset.range (Nat.sqrt x + 1))) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, hx⟩, hp, hsq⟩
      refine ⟨Nat.sqrt n, ⟨?_, hp⟩, hsq⟩
      have : Nat.sqrt n * Nat.sqrt n ≤ x := by rw [hsq]; exact hx
      have := Nat.le_sqrt.2 this
      omega
    · rintro ⟨p, ⟨hpx, hp⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.ne_zero hp.ne_zero), ?_⟩, isPSq_mul hp⟩
      exact Nat.le_sqrt.1 (by omega)
  have hsq : ∑ n ∈ Finset.Icc 1 x, (if IsPSq n then aE χ t n else 0) =
      ∑ p ∈ Finset.filter Nat.Prime (Finset.range (Nat.sqrt x + 1)), RH.ClockSum.zc χ t p ^ 2 / 2 := by
    rw [← Finset.sum_filter, himg, Finset.sum_image]
    · exact Finset.sum_congr rfl fun p hp => aE_sq χ t (Finset.mem_filter.1 hp).2
    · intro a _ b _ h
      exact Nat.mul_self_inj.1 h
  have hclock : RH.ClockSum.clockSum χ t x = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), RH.ClockSum.zc χ t p +
      ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), RH.ClockSum.zc χ t p ^ 2 / 2 := by
    unfold RH.ClockSum.clockSum; rw [Finset.sum_add_distrib]
  have htail : tailSq χ t x = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), RH.ClockSum.zc χ t p ^ 2 / 2 -
      ∑ p ∈ Finset.filter Nat.Prime (Finset.range (Nat.sqrt x + 1)), RH.ClockSum.zc χ t p ^ 2 / 2 := by
    unfold tailSq; exact sum_tail _ _ (Nat.sqrt_le_self x)
  rw [hsplit, hprime, hsq, hclock, htail]
  ring

/-- **For `χ ≠ 1`, the clock sum converges iff the sharp Euler product does.** -/
theorem clockSum_iff_sharpEuler [NeZero q] (hχ : χ ≠ 1) :
    (∃ C, Tendsto (RH.ClockSum.clockSum χ t) atTop (𝓝 C)) ↔ RH.DeepLine.DeepEquiv.SharpEuler χ t := by
  rw [sharpEuler_iff_nat χ t hχ]
  obtain ⟨c, hc⟩ := tail_tendsto χ t
  have hT : Tendsto (tailSq χ t) atTop (𝓝 c) := hc
  have hG := tendsto_sum_gE χ t
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C - c + ∑' n, gE χ t n, ((hC.sub hT).add hG).congr fun x => ?_⟩
    rw [eulerNat_eq]
  · rintro ⟨ℓ, hℓ⟩
    refine ⟨ℓ + c - ∑' n, gE χ t n, ((hℓ.add hT).sub hG).congr fun x => ?_⟩
    rw [eulerNat_eq]; ring

end EulerNat

/-! ### Products and clock sums -/

/-- The products at `½ + it` converging to `L ≠ 0` make the clock sum converge (the log lift of
`RH.ClockSum.clockSum_of_deepRHChar`, at a given height). -/
theorem clockSum_of_prod {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) {L : ℂ} (hL : L ≠ 0)
    (hT : Tendsto (eulerProd χ t) atTop (𝓝 L)) : ∃ C, Tendsto (RH.ClockSum.clockSum χ t) atTop (𝓝 C) := by
  open RH.ClockSum in
  set a : ℕ → ℂ := fun n => if n.Prime then -Complex.log (1 - zc χ t n) else 0 with ha
  set A : ℕ → ℂ := fun x => ∑ n ∈ Finset.range (x + 1), a n with hA
  have hAexp : ∀ x, Complex.exp (A x) = eulerProd χ t x := by
    intro x
    simp only [hA, ha, eulerProd]
    rw [← Finset.sum_filter, Complex.exp_sum]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Complex.exp_neg, Complex.exp_log (one_sub_zc_ne_zero χ t (Finset.mem_filter.mp hp).2.two_le)]
    rfl
  have hA1 : Tendsto (fun x => Complex.exp (A x)) atTop (𝓝 L) := by
    simp_rw [hAexp]; exact hT
  have hale : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    simp only [ha]
    split_ifs with hp
    · have h34 := norm_zc_le_three_quarters χ t hp.two_le
      have h1 := RH.DRHDoors.norm_neg_log_one_sub_sub_le h34
      have h2 := norm_zc_le χ t hn
      have h4 : ‖-Complex.log (1 - zc χ t n)‖ ≤ ‖-Complex.log (1 - zc χ t n) - zc χ t n‖ + ‖zc χ t n‖ := by
        have := norm_add_le (-Complex.log (1 - zc χ t n) - zc χ t n) (zc χ t n)
        rwa [sub_add_cancel] at this
      nlinarith [norm_nonneg (zc χ t n)]
    · rw [norm_zero]; positivity
  have hstep : Tendsto (fun x => A (x + 1) - A x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℕ => 3 * (((x + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul 3
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm (fun x => ?_) hlim
    have : A (x + 1) - A x = a (x + 1) := by
      simp only [hA]; rw [Finset.sum_range_succ _ (x + 1)]; ring
    rw [this]
    exact hale (x + 1) (by omega)
  obtain ⟨ℓ, hℓ⟩ := RH.DRHDoors.exists_tendsto_of_tendsto_exp hL hA1 hstep
  have hR : Tendsto (fun x : ℕ => ∑ n ∈ Finset.range (x + 1), rem χ t n) atTop (𝓝 (∑' n, rem χ t n)) :=
    (summable_rem χ t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨ℓ - ∑' n, rem χ t n, (hℓ.sub hR).congr fun x => ?_⟩
  have : A x = clockSum χ t x + ∑ n ∈ Finset.range (x + 1), rem χ t n := by
    simp only [hA, ha]
    unfold clockSum rem
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [this]; ring

/-- **At a nonzero point of the line, for a primitive `χ ≠ 1`, the products converge to a nonzero limit iff
Conrad's condition holds.** -/
theorem prod_iff_psiLittleO {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) (t : ℝ)
    (hz : DirichletCharacter.LFunction χ (RH.DeepLine.ZeroDist.sPt t) ≠ 0) :
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto (eulerProd χ t) atTop (𝓝 L)) ↔ RH.DeepLine.PsiLittleO χ := by
  rw [← RH.DeepLine.DeepEquiv.sharpEuler_iff_psiLittleO_primitive χ hχ t hz, ← clockSum_iff_sharpEuler χ t hχ1]
  constructor
  · rintro ⟨L, hL, hT⟩; exact clockSum_of_prod χ t hL hT
  · rintro ⟨C, hC⟩; exact RH.ClockSum.tendsto_prod_of_clockSum χ t hC

/-! ### An imprimitive character and its primitive character -/

section Primitive

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

instance : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

lemma primitiveCharacter_ne_one (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter, h, map_one]

lemma primitiveCharacter_apply_prime {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    χ.primitiveCharacter (p : ZMod χ.conductor) = χ (p : ZMod N) := by
  have hc : IsCoprime (p : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  have := χ.primitiveCharacter_apply_of_isCoprime hc
  simpa using this

/-- The Euler factors of `χ'` at the primes dividing `N`, up to `x`. -/
def badProd (t : ℝ) (x : ℕ) : ℂ :=
  ∏ p ∈ Finset.filter (fun p => p.Prime ∧ p ∣ N) (Finset.range (x + 1)),
    (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹

/-- The products of `χ'` are those of `χ` times the factors at the primes dividing the modulus. -/
lemma eulerProd_primitive_eq (t : ℝ) (x : ℕ) :
    eulerProd χ.primitiveCharacter t x = eulerProd χ t x * badProd χ t x := by
  unfold eulerProd badProd
  set S := Finset.filter Nat.Prime (Finset.range (x + 1))
  have hS : Finset.filter (fun p => p.Prime ∧ p ∣ N) (Finset.range (x + 1)) = Finset.filter (· ∣ N) S := by
    simp only [S, Finset.filter_filter]
  rw [hS, ← Finset.prod_filter_mul_prod_filter_not S (· ∣ N),
    ← Finset.prod_filter_mul_prod_filter_not S (· ∣ N) (f := fun p =>
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹)]
  have h1 : ∏ p ∈ Finset.filter (· ∣ N) S,
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨hpS, hpN⟩ := Finset.mem_filter.1 hp
    have hpP := (Finset.mem_filter.1 hpS).2
    have hnu : ¬ IsUnit (p : ZMod N) := fun h => ((ZMod.isUnit_prime_iff_not_dvd hpP).1 h) hpN
    rw [MulChar.map_nonunit χ hnu]; simp
  have h2 : ∏ p ∈ Finset.filter (fun p => ¬ p ∣ N) S,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ =
      ∏ p ∈ Finset.filter (fun p => ¬ p ∣ N) S,
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpS, hpN⟩ := Finset.mem_filter.1 hp
    rw [primitiveCharacter_apply_prime χ (Finset.mem_filter.1 hpS).2 hpN]
  rw [h1, h2]
  ring

lemma badProd_eventually (t : ℝ) : ∀ᶠ x in atTop, badProd χ t x = badProd χ t N := by
  filter_upwards [eventually_ge_atTop N] with x hx
  unfold badProd
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, hd⟩
    exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hd; omega, hp, hd⟩
  · rintro ⟨_, hp, hd⟩
    exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hd; omega, hp, hd⟩

lemma badProd_ne_zero (t : ℝ) (x : ℕ) : badProd χ t x ≠ 0 := by
  unfold badProd
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact inv_ne_zero (RH.ClockSum.one_sub_zc_ne_zero χ.primitiveCharacter t (Finset.mem_filter.1 hp).2.1.two_le)

/-- Products of `χ` converge (to a nonzero limit) iff those of `χ'` do. -/
lemma tendsto_eulerProd_primitive_iff (t : ℝ) :
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto (eulerProd χ t) atTop (𝓝 L)) ↔
      ∃ L : ℂ, L ≠ 0 ∧ Tendsto (eulerProd χ.primitiveCharacter t) atTop (𝓝 L) := by
  have hc := badProd_ne_zero χ t N
  constructor
  · rintro ⟨L, hL, hT⟩
    refine ⟨L * badProd χ t N, mul_ne_zero hL hc, (hT.mul_const _).congr' ?_⟩
    filter_upwards [badProd_eventually χ t] with x hx
    rw [eulerProd_primitive_eq, hx]
  · rintro ⟨L, hL, hT⟩
    refine ⟨L / badProd χ t N, div_ne_zero hL hc, (hT.div_const _).congr' ?_⟩
    filter_upwards [badProd_eventually χ t] with x hx
    rw [eulerProd_primitive_eq, hx, mul_div_cancel_right₀ _ hc]

lemma tendsto_eulerProd_of_primitive (t : ℝ) {L : ℂ} (hT : Tendsto (eulerProd χ.primitiveCharacter t) atTop (𝓝 L)) :
    ∃ L' : ℂ, Tendsto (eulerProd χ t) atTop (𝓝 L') := by
  have hc := badProd_ne_zero χ t N
  refine ⟨L / badProd χ t N, (hT.div_const _).congr' ?_⟩
  filter_upwards [badProd_eventually χ t] with x hx
  rw [eulerProd_primitive_eq, hx, mul_div_cancel_right₀ _ hc]

/-- `L(χ, ½ + it) ≠ 0` iff `L(χ', ½ + it) ≠ 0`: the Euler factors at the primes dividing the modulus do not vanish on
the line. -/
lemma LFunction_ne_zero_iff_primitive (hχ : χ ≠ 1) (t : ℝ) :
    DirichletCharacter.LFunction χ (RH.DeepLine.ZeroDist.sPt t) ≠ 0 ↔
      DirichletCharacter.LFunction χ.primitiveCharacter (RH.DeepLine.ZeroDist.sPt t) ≠ 0 := by
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := RH.DeepLine.ZeroDist.sPt t) (Or.inl (primitiveCharacter_ne_one χ hχ))
  rw [χ.changeLevel_primitiveCharacter] at h
  have hP : ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter (p : ZMod χ.conductor) *
      (p : ℂ) ^ (-(RH.DeepLine.ZeroDist.sPt t))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact RH.ClockSum.one_sub_zc_ne_zero χ.primitiveCharacter t (Nat.prime_of_mem_primeFactors hp).two_le
  rw [h]
  exact ⟨fun h' => left_ne_zero_of_mul h', fun h' => mul_ne_zero h' hP⟩

end Primitive

/-! ### The joins -/

/-- **The comparator's deep RH off the zeros is Conrad's condition** for every primitive `χ ≠ 1`. (The statement with
`DeepRHPrimitive`, which adds the trivial character of modulus `1`, deep RH for `ζ`, is not a consequence of the
comparator's statement, which is about `χ ≠ 1` only; `deepRHPrimitive_iff` adds the `ζ` case.) -/
theorem offZeros_iff : DeepRHCharOffZeros ↔ DeepRHPrimitiveChar := by
  constructor
  · intro h q _ χ hχ hχ1
    obtain ⟨t, ht⟩ := RH.DeepLine.DeepEquiv.exists_ne_zero_on_line χ
    exact (prod_iff_psiLittleO χ hχ hχ1 t ht).1 (h q χ hχ1 t ht)
  · intro h N _ χ hχ t hz
    have hz' : DirichletCharacter.LFunction χ.primitiveCharacter (RH.DeepLine.ZeroDist.sPt t) ≠ 0 :=
      (LFunction_ne_zero_iff_primitive χ hχ t).1 hz
    have hχ1 := primitiveCharacter_ne_one χ hχ
    exact (tendsto_eulerProd_primitive_iff χ t).2
      ((prod_iff_psiLittleO χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hχ1 t hz').2
        (h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hχ1))

/-- **At a zero of `L` on the line, Conrad's condition makes the products converge** (to `0`): the zero at height `t`
contributes `−m log log x` to the Euler log through the explicit formula. -/
theorem eulerProd_converges_at_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (hψ : RH.DeepLine.PsiLittleO χ) (t : ℝ)
    (hz : DirichletCharacter.LFunction χ (RH.DeepLine.ZeroDist.sPt t) = 0) :
    ∃ L : ℂ, Tendsto (eulerProd χ t) atTop (𝓝 L) := by
  refine ⟨0, ?_⟩
  have hR := RH.DeepLine.ZeroAtLine.re_eulerLog_tendsto_atBot χ hχ hχ1 hψ t hz
  have hN : Tendsto (fun x : ℕ => (eulerNat χ t x).re) atTop atBot := by
    refine (hR.comp tendsto_natCast_atTop_atTop).congr fun x => ?_
    simp only [Function.comp]
    rw [eulerLog_eq_nat χ t hχ1, Nat.floor_natCast]
  obtain ⟨c, hc⟩ := tail_tendsto χ t
  have hT : Tendsto (tailSq χ t) atTop (𝓝 c) := hc
  have hG := tendsto_sum_gE χ t
  have hR2 : Tendsto (fun x : ℕ => ∑ n ∈ Finset.range (x + 1), RH.ClockSum.rem χ t n) atTop
      (𝓝 (∑' n, RH.ClockSum.rem χ t n)) :=
    (RH.ClockSum.summable_rem χ t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hW := (Complex.continuous_re.tendsto _).comp ((hT.sub hG).add hR2)
  have hE : Tendsto (fun x : ℕ => (RH.ClockSum.clockSum χ t x +
      ∑ n ∈ Finset.range (x + 1), RH.ClockSum.rem χ t n).re) atTop atBot := by
    refine (hW.add_atBot hN).congr fun x => ?_
    simp only [Function.comp]
    rw [← Complex.add_re, eulerNat_eq]
    congr 1
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp hE).congr fun x => ?_
  simp only [Function.comp]
  show _ = ‖∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), (1 - RH.ClockSum.zc χ t p)⁻¹‖
  rw [RH.ClockSum.prod_eq_exp, Complex.norm_exp]

/-- **The comparator's deep RH, zeros included, is Conrad's condition** for every primitive `χ ≠ 1`. -/
theorem deepRHChar_iff : RH.DRHDoors.DeepRHChar ↔ DeepRHPrimitiveChar := by
  constructor
  · intro h
    refine offZeros_iff.1 fun N _ χ hχ t hz => ?_
    obtain ⟨L, hT, hL⟩ := h N χ hχ t
    exact ⟨L, hL hz, hT⟩
  · intro h N _ χ hχ t
    by_cases hz : DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0
    · obtain ⟨L, hL, hT⟩ := offZeros_iff.2 h N χ hχ t hz
      exact ⟨L, hT, fun _ => hL⟩
    · have hχ1 := primitiveCharacter_ne_one χ hχ
      have hz' : DirichletCharacter.LFunction χ.primitiveCharacter (RH.DeepLine.ZeroDist.sPt t) = 0 := by
        by_contra h'
        exact hz ((LFunction_ne_zero_iff_primitive χ hχ t).2 h')
      obtain ⟨L, hT⟩ := eulerProd_converges_at_zero χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hχ1
        (h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hχ1) t hz'
      obtain ⟨L', hT'⟩ := tendsto_eulerProd_of_primitive χ t hT
      exact ⟨L', hT', fun h' => absurd h' hz⟩

/-- **`DeepRHPrimitive` is Conrad's condition for the characters `χ ≠ 1` together with deep RH for `ζ`.** -/
theorem deepRHPrimitive_iff :
    RH.DeepLine.DeepEquiv.DeepRHPrimitive ↔
      DeepRHPrimitiveChar ∧ RH.DeepLine.PsiLittleO (1 : DirichletCharacter ℂ 1) := by
  constructor
  · intro h
    exact ⟨fun q _ χ hχ _ => h q χ hχ, h 1 1 DirichletCharacter.isPrimitive_one_level_one⟩
  · rintro ⟨h, h1⟩ q _ χ hχ
    by_cases hχ1 : χ = 1
    · have hq : q = 1 := by
        have := (DirichletCharacter.isPrimitive_def χ).1 hχ
        rw [← this, ← DirichletCharacter.eq_one_iff_conductor_eq_one]; exact hχ1
      subst hq
      subst hχ1
      exact h1
    · exact h q χ hχ hχ1

/-- **The comparator's deep RH off the zeros, from the moments.** -/
theorem deepRHCharOffZeros_of_subGaussian
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → RH.DeepLine.Moments.SubGaussianMoments χ) :
    DeepRHCharOffZeros :=
  offZeros_iff.2 fun q _ χ hχ _ => RH.DeepLine.Moments.deepRH_of_subGaussian h q χ hχ

/-- **The comparator's deep RH from the moments.** -/
theorem deepRHChar_of_subGaussian
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → RH.DeepLine.Moments.SubGaussianMoments χ) :
    RH.DRHDoors.DeepRHChar :=
  deepRHChar_iff.2 fun q _ χ hχ _ => RH.DeepLine.Moments.deepRH_of_subGaussian h q χ hχ

end RH.DeepLine.CharJoin

