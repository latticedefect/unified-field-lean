import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.TraceOrbits
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Mayer's identity: the determinants of the transfer operator are the zeta function of the closed orbits

`Orb` is the set of primitive closed orbits in `(0, 1)` of the square of the Gauss map, the orientation-preserving return map
of the billiard's eras; `len` is the length `∑ −2 log(x · Tx)` over the points `x` of the orbit.

* `selbergZeta s = ∏ over the primitive closed orbits and k ≥ 0 of (1 − e^{−(s+k) len})`.
* `mayer_selberg`: `det (1 − L_s) · det (1 + L_s) = selbergZeta s` for `Re s > 1`, the product converging.
* `selbergZeta_ne_zero`: both determinants are nonzero there.

On the proof path: the left side is an operator determinant and the right side a product over the classical closed orbits; this
is a theorem that joins the two sides of the billiard.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real
open Filter Set RH.BilliardBound

/-- The square of the Gauss map. -/
def gaussSq : ℝ → ℝ := gaussMap^[2]

theorem iterate_gaussSq (n : ℕ) (x : ℝ) : gaussSq^[n] x = gaussMap^[2 * n] x := by
  rw [gaussSq, ← Function.iterate_mul]

/-- The periodic points of `gaussSq` in `(0, 1)`. -/
def Per : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ x ∈ Function.periodicPts gaussSq}

/-- The period. -/
def per (x : ℝ) : ℕ := Function.minimalPeriod gaussSq x

/-- **The primitive closed orbits** of `gaussSq` in `(0, 1)`. -/
def Orb : Type := {O : Cycle ℝ // ∃ x ∈ Per, O = Function.periodicOrbit gaussSq x}

/-- The orbit of a periodic point. -/
def orbOf (x : Per) : Orb := ⟨Function.periodicOrbit gaussSq x, x, x.2, rfl⟩

/-- **The length of a closed orbit**: the sum of `−2 log (x · Tx)` over its points. -/
def len (O : Orb) : ℝ := (O.1.toMultiset.map fun x => -2 * Real.log (x * gaussMap x)).sum

theorem per_pos {x : ℝ} (hx : x ∈ Per) : 0 < per x := Function.minimalPeriod_pos_of_mem_periodicPts hx.2

theorem fix_iff {x : ℝ} {n : ℕ} : gaussSq^[n] x = x ↔ per x ∣ n := Function.isPeriodicPt_iff_minimalPeriod_dvd

theorem per_fix {x : ℝ} (hx : x ∈ Per) (r : ℕ) : x ∈ Fix (2 * ((r + 1) * per x)) := by
  refine ⟨hx.1, ?_⟩
  rw [← iterate_gaussSq]
  exact fix_iff.2 (Dvd.intro_left _ rfl)

theorem orbit_mem_per {x : ℝ} (hx : x ∈ Per) (i : ℕ) : gaussMap^[i] x ∈ Ioo (0 : ℝ) 1 :=
  orbit_mem (by have := per_pos hx; positivity) (per_fix hx 0).1 (per_fix hx 0).2 i

theorem mult_iterate {x : ℝ} {a : ℕ} (h : gaussMap^[a] x = x) (m : ℕ) : mult (m * a) x = mult a x ^ m := by
  induction m with
  | zero => simp [mult]
  | succ m ih =>
    rw [add_mul, one_mul, mult_add, ih, pow_succ]
    congr 2
    exact (show Function.IsPeriodicPt gaussMap a x from h).const_mul m

/-- **The length is `2 log` of the multiplier of one turn.** -/
theorem len_orbOf (x : Per) : len (orbOf x) = 2 * Real.log (mult (2 * per x) x) := by
  have h := orbit_mem_per x.2
  have h1 : len (orbOf x) = ((List.range (per x)).map fun n => -2 * Real.log (gaussSq^[n] (x : ℝ) * gaussMap (gaussSq^[n] (x : ℝ)))).sum := by
    show ((Function.periodicOrbit gaussSq (x : ℝ)).toMultiset.map _).sum = _
    rw [Function.periodicOrbit_eq_cycle_map, Cycle.map_coe, Cycle.coe_toMultiset, Multiset.map_coe, Multiset.sum_coe,
      List.map_map]
    rfl
  rw [h1]
  generalize per x = d
  induction d with
  | zero => simp [mult]
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, show 2 * (d + 1) = 2 * d + 2 by ring, mult_add,
      Real.log_mul (mult_pos h).ne' (mult_pos (orbit_shift h _)).ne']
    have e : mult 2 (gaussMap^[2 * d] (x : ℝ)) = (gaussMap^[2 * d] (x : ℝ) * gaussMap (gaussMap^[2 * d] (x : ℝ)))⁻¹ := by
      rw [mult, Finset.prod_range_succ, Finset.prod_range_one, Function.iterate_zero, id, Function.iterate_one, mul_inv]
    rw [e, Real.log_inv, List.map_singleton, List.sum_singleton, iterate_gaussSq]
    ring

theorem len_pos (O : Orb) : 0 < len O := by
  obtain ⟨O, x, hx, rfl⟩ := O
  have h := len_orbOf ⟨x, hx⟩
  rw [show (⟨Function.periodicOrbit gaussSq x, x, hx, rfl⟩ : Orb) = orbOf ⟨x, hx⟩ from rfl, h]
  have h1 := three_halves_le_mult (by have := per_pos hx; positivity) (per_fix hx 0)
  rw [zero_add, one_mul] at h1
  exact mul_pos two_pos (Real.log_pos (by linarith))

/-! ## The even weights as geometric series -/

theorem hasSum_wt {s : ℂ} (n : ℕ) {μ : ℝ} (hμ : 1 < μ) :
    HasSum (fun k : ℕ => Complex.exp (-((s + k) * (2 * Real.log μ : ℝ)))) (wt s (2 * n) μ) := by
  have h0 : 0 < μ := by linarith
  have h0' : (μ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1 : ‖((μ : ℂ) ^ 2)⁻¹‖ < 1 := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hμ two_ne_zero)
  have h2 := (hasSum_geometric_of_norm_lt_one h1).mul_left ((μ : ℂ) ^ (-(2 * s)))
  rw [wt, pow_mul, neg_one_sq, one_pow, one_div, div_eq_mul_inv]
  refine h2.congr_fun fun k => ?_
  have e : ((μ : ℂ) ^ 2)⁻¹ ^ k = Complex.exp (-(k * (2 * Real.log μ : ℝ))) := by
    have : ((μ : ℂ) ^ 2)⁻¹ = Complex.exp (-(2 * Real.log μ : ℝ)) := by
      rw [Complex.exp_neg]; push_cast
      rw [two_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h0, sq]
    rw [this, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [e, Complex.cpow_def_of_ne_zero h0', ← Complex.exp_add, ← Complex.ofReal_log h0.le]
  congr 1
  push_cast; ring

/-- The term of the orbit `O` run `r + 1` times, at the level `k`. -/
def term (s : ℂ) (p : (Orb × ℕ) × ℕ) : ℂ :=
  Complex.exp (-((p.1.2 + 1) * ((s + p.2) * (len p.1.1 : ℝ)))) / (p.1.2 + 1)

/-- The weight of a periodic point run over its closed orbit `r + 1` times is a sum over the levels. -/
theorem hasSum_term_level {s : ℂ} (x : Per) (r : ℕ) :
    HasSum (fun k => term s ((orbOf x, r), k))
      (wt s (2 * ((r + 1) * per x)) (mult (2 * ((r + 1) * per x)) x) / (r + 1)) := by
  have h1 : 1 < mult (2 * ((r + 1) * per x)) x := by
    have := three_halves_le_mult (by have := per_pos x.2; positivity) (per_fix x.2 r)
    linarith
  refine ((hasSum_wt ((r + 1) * per x) h1).div_const _).congr_fun fun k => ?_
  have e : mult (2 * ((r + 1) * per x)) (x : ℝ) = mult (2 * per x) (x : ℝ) ^ (r + 1) := by
    rw [show 2 * ((r + 1) * per x) = (r + 1) * (2 * per x) by ring]
    refine mult_iterate ?_ _
    have := (per_fix x.2 0).2
    simpa using this
  rw [term, len_orbOf, e, Real.log_pow]
  congr 2
  push_cast; ring

/-! ## The regrouping -/

/-- A periodic point with a number of turns is an even period with a point of that period. -/
def turnsMap (p : Per × ℕ) : Σ j : ℕ, Fix (2 * (j + 1)) :=
  ⟨(p.2 + 1) * per p.1 - 1, p.1, by
    have h := per_pos p.1.2
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))]
    exact per_fix p.1.2 p.2⟩

theorem turnsMap_fst (p : Per × ℕ) : (turnsMap p).1 + 1 = (p.2 + 1) * per p.1 :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by have h := per_pos p.1.2; positivity))

theorem sigma_ext' {a b : Σ j : ℕ, Fix (2 * (j + 1))} (h1 : a.1 = b.1) (h2 : (a.2 : ℝ) = b.2) : a = b := by
  obtain ⟨j, x⟩ := a
  obtain ⟨j', x'⟩ := b
  obtain rfl : j = j' := h1
  congr 1
  exact Subtype.ext h2

theorem turnsMap_bijective : Function.Bijective turnsMap := by
  refine ⟨fun p q h => ?_, fun a => ?_⟩
  · have h1 : (p.1 : ℝ) = q.1 := congrArg (fun a : Σ j : ℕ, Fix (2 * (j + 1)) => (a.2 : ℝ)) h
    have h2 := congrArg (fun a : Σ j : ℕ, Fix (2 * (j + 1)) => a.1 + 1) h
    simp only [turnsMap_fst] at h2
    have h3 : p.1 = q.1 := Subtype.ext h1
    rw [h3] at h2
    have h4 := Nat.eq_of_mul_eq_mul_right (per_pos q.1.2) h2
    exact Prod.ext h3 (by omega)
  · obtain ⟨j, x, hx1, hx2⟩ := a
    rw [← iterate_gaussSq] at hx2
    have hp : x ∈ Per := ⟨hx1, Function.mk_mem_periodicPts j.succ_pos hx2⟩
    obtain ⟨c, hc⟩ := fix_iff.1 hx2
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    refine ⟨(⟨x, hp⟩, c - 1), sigma_ext' ?_ rfl⟩
    have h1 := turnsMap_fst (⟨x, hp⟩, c - 1)
    simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0)] at h1
    rw [mul_comm, ← hc] at h1
    exact Nat.succ_injective h1

theorem mem_cycle_toFinset [DecidableEq ℝ] (O : Cycle ℝ) (y : ℝ) : y ∈ O.toFinset ↔ y ∈ O := by
  induction O using Quotient.inductionOn' with
  | h l => exact List.mem_toFinset

theorem card_cycle_toFinset [DecidableEq ℝ] (O : Cycle ℝ) (h : O.Nodup) : O.toFinset.card = O.length := by
  induction O using Quotient.inductionOn' with
  | h l => exact List.toFinset_card_of_nodup h

/-- The points of a closed orbit. -/
theorem card_fiber (O : Orb) : ∃ x : Per, orbOf x = O ∧ Nat.card {y : Per // orbOf y = O} = per x ∧
    Finite {y : Per // orbOf y = O} := by
  classical
  obtain ⟨O, x, hx, rfl⟩ := O
  have hmem : ∀ y : ℝ, y ∈ Function.periodicOrbit gaussSq x → ∃ h : y ∈ Per, orbOf ⟨y, h⟩ = orbOf ⟨x, hx⟩ := by
    intro y hy
    obtain ⟨n, rfl⟩ := (Function.mem_periodicOrbit_iff hx.2).1 hy
    have h1 := Function.periodicOrbit_apply_iterate_eq hx.2 n
    refine ⟨⟨by rw [iterate_gaussSq]; exact orbit_mem_per hx _, ?_⟩, Subtype.ext h1⟩
    refine Function.mk_mem_periodicPts (per_pos hx) (Function.IsPeriodicPt.apply_iterate ?_ n)
    exact fix_iff.2 dvd_rfl
  let E : {y : Per // orbOf y = orbOf ⟨x, hx⟩} ≃ {y : ℝ // y ∈ (Function.periodicOrbit gaussSq x).toFinset} :=
    { toFun := fun y => ⟨y.1, by
        rw [mem_cycle_toFinset]
        have h1 : Function.periodicOrbit gaussSq (y.1 : ℝ) = Function.periodicOrbit gaussSq x := congrArg Subtype.val y.2
        rw [← h1]
        exact Function.self_mem_periodicOrbit y.1.2.2⟩
      invFun := fun y => ⟨⟨y.1, (hmem y.1 ((mem_cycle_toFinset _ _).1 y.2)).choose⟩, (hmem y.1 ((mem_cycle_toFinset _ _).1 y.2)).choose_spec⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl }
  refine ⟨⟨x, hx⟩, rfl, ?_, Finite.of_equiv _ E.symm⟩
  show Nat.card {y : Per // orbOf y = orbOf ⟨x, hx⟩} = per x
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_cycle_toFinset _ Function.nodup_periodicOrbit, Function.periodicOrbit_length]
  rfl

/-- **Sums over periodic points, each weighted by the reciprocal of its period, are sums over closed orbits.** -/
theorem hasSum_orbits {𝕜 : Type*} [RCLike 𝕜] {F : Orb × ℕ → 𝕜} {S : 𝕜}
    (h : HasSum (fun p : Per × ℕ => F (orbOf p.1, p.2) / per p.1) S) : HasSum F S := by
  let E : (Σ q : Orb × ℕ, {y : Per // orbOf y = q.1}) ≃ Per × ℕ :=
    { toFun := fun a => (a.2.1, a.1.2)
      invFun := fun p => ⟨(orbOf p.1, p.2), p.1, rfl⟩
      left_inv := by
        rintro ⟨⟨O, r⟩, y, hy⟩
        change orbOf y = O at hy
        subst hy
        rfl
      right_inv := fun p => rfl }
  rw [← E.hasSum_iff] at h
  refine HasSum.sigma h fun q => ?_
  obtain ⟨x, hx, hc, hf⟩ := card_fiber q.1
  have hper : ∀ y : {y : Per // orbOf y = q.1}, (per y.1 : 𝕜) = per x := by
    rintro ⟨y, hy⟩
    have h1 : Function.periodicOrbit gaussSq (y : ℝ) = Function.periodicOrbit gaussSq (x : ℝ) :=
      congrArg Subtype.val (hy.trans hx.symm)
    have h2 := congrArg Cycle.length h1
    rw [Function.periodicOrbit_length, Function.periodicOrbit_length] at h2
    exact_mod_cast h2
  have e : (fun c : {y : Per // orbOf y = q.1} => ((fun p : Per × ℕ => F (orbOf p.1, p.2) / (per p.1 : 𝕜)) ∘ E) ⟨q, c⟩) =
      fun _ => F q / per x := by
    funext y
    show F (orbOf y.1, q.2) / (per y.1 : 𝕜) = _
    rw [hper y, y.2]
  rw [e]
  have := Fintype.ofFinite {y : Per // orbOf y = q.1}
  have h3 := hasSum_fintype fun _ : {y : Per // orbOf y = q.1} => F q / (per x : 𝕜)
  have h4 : (per x : 𝕜) ≠ 0 := by exact_mod_cast (per_pos x.2).ne'
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hc, nsmul_eq_mul, mul_div_cancel₀ _ h4] at h3
  exact h3

/-- The orbit sum of the weights, over the closed orbits and the number of turns. -/
def turnSum (s : ℂ) (q : Orb × ℕ) : ℂ := ∑' k, term s (q, k)

theorem turnSum_orbOf (s : ℂ) (x : Per) (r : ℕ) :
    turnSum s (orbOf x, r) = wt s (2 * ((r + 1) * per x)) (mult (2 * ((r + 1) * per x)) x) / (r + 1) :=
  (hasSum_term_level x r).tsum_eq

/-- The sum over all even periods, over the points of each. -/
theorem summable_sigma {s : ℂ} (hs : 1 < s.re) :
    Summable fun a : Σ j : ℕ, Fix (2 * (j + 1)) => ‖wt s (2 * (a.1 + 1)) (mult (2 * (a.1 + 1)) a.2) / (a.1 + 1)‖ := by
  have hn : ∀ n : ℕ, ‖(n : ℂ) + 1‖ = n + 1 := fun n => by exact_mod_cast Complex.norm_natCast (n + 1)
  have hb : ∀ (j : ℕ) (x : Fix (2 * (j + 1))), ‖wt s (2 * (j + 1)) (mult (2 * (j + 1)) x) / (j + 1)‖ ≤
      9 / 5 * mult (2 * (j + 1)) x ^ (-(2 * s.re)) := fun j x => by
    rw [norm_div, hn]
    refine (div_le_self (norm_nonneg _) (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])).trans ?_
    exact norm_wt_le _ (three_halves_le_mult (by omega) x.2)
  have hj : ∀ j : ℕ, Summable fun x : Fix (2 * (j + 1)) => ‖wt s (2 * (j + 1)) (mult (2 * (j + 1)) x) / (j + 1)‖ := fun j =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb j) ((summable_rpow_mult hs (j + 1) 0 (by omega)).1.mul_left _)
  refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨hj, ?_⟩
  have hq := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (two_rpow_lt_one hs))
  refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun _ => norm_nonneg _) (fun j => ?_) (hq.mul_left (18 / 5))
  obtain ⟨h1, h2⟩ := summable_rpow_mult hs (j + 1) 0 (by omega)
  refine ((hj j).tsum_le_tsum (hb j) (h1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have h3 : ∑' x : Fix (2 * (j + 1)), mult (2 * (j + 1)) x ^ (-(2 * s.re)) ≤
      2 * ((2 : ℝ) ^ (-(2 * (s.re - 1)))) ^ (j + 1) := h2
  linarith

theorem hasSum_turns {s : ℂ} (hs : 1 < s.re) :
    HasSum (turnSum s) (∑' j : ℕ, Tr (mayerOp s ^ (2 * (j + 1))) / (j + 1)) := by
  have h1 := (summable_sigma hs).of_norm.hasSum
  have h2 := h1.sigma fun j => (hasSum_Tr_Fix (s := s) (by linarith) (by omega : 2 * (j + 1) ≠ 0)).div_const ((j : ℂ) + 1)
  rw [h2.tsum_eq]
  rw [← (Equiv.ofBijective turnsMap turnsMap_bijective).hasSum_iff] at h1
  refine hasSum_orbits (𝕜 := ℂ) (h1.congr_fun fun p => ?_)
  rw [turnSum_orbOf]
  show _ = wt s (2 * ((turnsMap p).1 + 1)) (mult (2 * ((turnsMap p).1 + 1)) (p.1 : ℝ)) / (((turnsMap p).1 : ℂ) + 1)
  have h3 := turnsMap_fst p
  have h4 : ((turnsMap p).1 : ℂ) + 1 = (p.2 + 1) * per p.1 := by exact_mod_cast h3
  rw [h3, h4, div_div]

theorem norm_term (s : ℂ) (p : (Orb × ℕ) × ℕ) : ‖term s p‖ = Real.exp (-((p.1.2 + 1) * ((s.re + p.2) * len p.1.1))) / (p.1.2 + 1) := by
  have hn : ∀ n : ℕ, ‖(n : ℂ) + 1‖ = n + 1 := fun n => by exact_mod_cast Complex.norm_natCast (n + 1)
  rw [term, norm_div, hn, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

theorem term_ofReal (σ : ℝ) (p : (Orb × ℕ) × ℕ) : term (σ : ℂ) p = (‖term (σ : ℂ) p‖ : ℂ) := by
  rw [norm_term, term]; push_cast; simp

/-- The terms over orbits, turns and levels converge absolutely for `Re s > 1`. -/
theorem summable_term {s : ℂ} (hs : 1 < s.re) : Summable fun p => ‖term s p‖ := by
  have e : (fun p => ‖term s p‖) = fun p => ‖term (s.re : ℂ) p‖ := by
    funext p; rw [norm_term, norm_term]; simp
  rw [e]
  have hs' : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hx : ∀ q : Orb × ℕ, Summable fun k => ‖term (s.re : ℂ) (q, k)‖ := by
    rintro ⟨⟨O, x, hx, rfl⟩, r⟩
    exact (hasSum_term_level (s := (s.re : ℂ)) ⟨x, hx⟩ r).summable.norm
  refine (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨hx, ?_⟩
  have h1 := (hasSum_turns hs').summable
  rw [← Complex.summable_ofReal]
  refine h1.congr fun q => ?_
  rw [turnSum, Complex.ofReal_tsum]
  exact tsum_congr fun k => term_ofReal _ _

/-- One factor of the zeta function. -/
def factor (s : ℂ) (p : Orb × ℕ) : ℂ := 1 - Complex.exp (-((s + p.2) * (len p.1 : ℝ)))

/-- **The Selberg zeta function of the closed orbits**: `∏_O ∏_{k ≥ 0} (1 − e^{−(s+k) len O})`. -/
def selbergZeta (s : ℂ) : ℂ := ∏' p : Orb × ℕ, factor s p

theorem hasSum_log_factor {s : ℂ} (hs : 1 < s.re) (O : Orb) (k : ℕ) :
    HasSum (fun r : ℕ => term s ((O, r), k)) (-Complex.log (factor s (O, k))) := by
  have h1 : ‖Complex.exp (-((s + k) * (len O : ℝ)))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : 0 < (s.re + k) * len O := mul_pos (by positivity) (len_pos O)
    simpa [Complex.mul_re] using this
  have h2 := Complex.hasSum_taylorSeries_neg_log h1
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h3
  refine h3.congr_fun fun r => ?_
  rw [term, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem factor_ne_zero {s : ℂ} (hs : 1 < s.re) (p : Orb × ℕ) : factor s p ≠ 0 := by
  intro h
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, Complex.norm_exp] at h1
  have : 0 < (s.re + p.2) * len p.1 := mul_pos (by positivity) (len_pos p.1)
  have h2 : Real.exp (-((s + p.2) * (len p.1 : ℝ))).re < 1 := by
    rw [Real.exp_lt_one_iff]; simpa [Complex.mul_re] using this
  linarith

/-- **Mayer's identity**: the product over the closed orbits converges to the product of the two determinants of the transfer
operator, for `Re s > 1`. -/
theorem hasProd_mayer_selberg {s : ℂ} (hs : 1 < s.re) :
    HasProd (factor s) (Det (mayerOp s) * Det (-mayerOp s)) := by
  -- the triple sum over orbits, turns and levels
  have h1 : HasSum (term s) (∑' j : ℕ, Tr (mayerOp s ^ (2 * (j + 1))) / (j + 1)) := by
    have h2 := (summable_term hs).of_norm.hasSum
    have h3 := h2.prod_fiberwise fun q => ((summable_term hs).of_norm.prod_factor q).hasSum
    rw [← h3.unique (hasSum_turns hs)]
    exact h2
  -- regrouped by orbit and level
  let E : (Orb × ℕ) × ℕ ≃ (Orb × ℕ) × ℕ :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← E.hasSum_iff] at h1
  have h4 := h1.prod_fiberwise fun p => hasSum_log_factor hs p.1 p.2
  have h5 := h4.neg.cexp
  rw [det_mul_det hs]
  refine h5.congr_fun fun p => ?_
  simp only [Function.comp, neg_neg]
  exact (Complex.exp_log (factor_ne_zero hs p)).symm

/-- **Mayer's identity**: `det (1 − L_s) · det (1 + L_s) = Z(s)` for `Re s > 1`. -/
theorem mayer_selberg {s : ℂ} (hs : 1 < s.re) : Det (mayerOp s) * Det (-mayerOp s) = selbergZeta s :=
  (hasProd_mayer_selberg hs).tprod_eq.symm

/-- The zeta function has no zero in `Re s > 1`. -/
theorem selbergZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : selbergZeta s ≠ 0 := by
  rw [← mayer_selberg hs, det_mul_det hs]
  exact Complex.exp_ne_zero _

end RH.GravityLaw.ClassicalLimit
