import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.FibreSum

/-!
# Prop. 2 (c6), part 4: the `W`-sums, and Prop. 2

Lichtman, p. 6: "Summing over the fibers on which all `Dᵢ` are nonzero gives `Σ_{r′} q^{−deg A(r′)} ≤ q^{d/2+o(n)}`. Undoing the
normalization costs `q^t` per fiber. Summing the error term in (6) over the `q^{d−t}` fibers, we bound the `W`-sum by
`q^{d/2+t+o(n)} + O_q(q^{d−ϵt})`. Since `d/p ≤ t ≤ d/3 + 1` and `d > n/200`, choosing `c₁ = c₁(q)` with
`0 < c₁ ≤ min(1/3200, ϵ/(200p))` gives `O_q(q^{d−c₁n})`."

* **`sum_over_fibres`**: from a bound `q^t (Φ(ρ) + E)` on each fibre, `|Σ_W G(W)| ≤ q^t Σ_ρ Φ(ρ) + q^d E`.
* **`sum_phi_le`**: `Σ_ρ q^{−deg A(D₁(ρ))} ≤ 1 + L q 2^{|Z|} 2^{ω(Q)} q^{d/2 + 1}` (`sum_degOdd_le`; `ρ ↦ D₁(ρ)` is injective, and
  at most one `ρ` has `D₁(ρ) = 0`).
* **`numerics`**: the two terms are at most `K q^{d − c₁n}`, with `c₁ = min(1/10000, θ/(200p))`, `q^{−θ} = 600ep/√q`, and
  `ω = o(n)` from `card_primeDivisors_le_pow` at `K = 10799`.
* **`wSumFromShortComplete : WSumFromShortComplete F`**: half (c) of Prop. 2.
* **`longDivisors_of_shortComplete : ShortComplete F → LongDivisors F`**: Prop. 2 from Lemma 3.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **Summing the fibres.** -/
theorem sum_over_fibres {d : ℕ} (hd : 1 ≤ d) (G : F[X] → ℝ) (Φ : (NPIdx F d → F) → ℝ) (E : ℝ)
    (hfib : ∀ ρ, |∑ σ : Fin (fibT F d) → F, G (repPoly d ρ + lowPoly (fibT F d) σ ^ ringChar F)| ≤
      (Fintype.card F : ℝ) ^ fibT F d * (Φ ρ + E)) :
    |∑ w : Fin d → F, G (monicOf d w)| ≤
      (Fintype.card F : ℝ) ^ fibT F d * ∑ ρ, Φ ρ + (Fintype.card F : ℝ) ^ d * E := by
  rw [sum_fibres hd G]
  calc _ ≤ ∑ ρ : NPIdx F d → F,
        |∑ σ : Fin (fibT F d) → F, G (repPoly d ρ + lowPoly (fibT F d) σ ^ ringChar F)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ : NPIdx F d → F, (Fintype.card F : ℝ) ^ fibT F d * (Φ ρ + E) := sum_le_sum fun ρ _ => hfib ρ
    _ = _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, card_NPIdx hd, nsmul_eq_mul,
          mul_add]
        congr 1
        push_cast
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (fibT_le hd)]

theorem natDegree_dOne_le {k d : ℕ} {Q u : F[X]} (hQ : Q.Monic) (hQk : Q.natDegree = k) (hu : u.degree < k)
    (ρ : NPIdx F d → F) : (dOne Q u (repPoly d ρ)).natDegree ≤ 2 * k + d := by
  have hrm : (repPoly d ρ).Monic := (monicOf_monic_natDegree d (extNP ρ)).1
  have hrd0 : (repPoly d ρ).natDegree = d := (monicOf_monic_natDegree d (extNP ρ)).2
  obtain ⟨-, hgd⟩ := monic_u_add (by omega : k ≤ k + d) hQ hQk hrm (by rw [hrd0]; omega) hu
  unfold dOne
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have := natDegree_derivative_le (u + Q * repPoly d ρ)
    omega
  · refine natDegree_mul_le.trans ?_
    have := natDegree_derivative_le Q
    omega

/-- **The count over the fibres** (c5 applied to `D₁(ρ) = Q² r_ρ′ + Qu′ − Q′u`). -/
theorem sum_phi_le {k d : ℕ} {Q u : F[X]} (hQ : Q.Monic) (hQk : Q.natDegree = k) (hu : u.degree < k)
    (Z : Finset F[X]) :
    ∑ ρ : NPIdx F d → F, ((Fintype.card F : ℝ)⁻¹) ^ degOdd Z (dOne Q u (repPoly d ρ)) ≤
      1 + ((2 * k + d + 1 : ℕ) : ℝ) * ((Fintype.card F : ℝ) * 2 ^ Z.card *
        (2 ^ (primeDivisors Q).card * (Fintype.card F : ℝ) ^ ((2 * k + d + 1 - 1) / 2 - Q.natDegree + 1))) := by
  classical
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hdiff : ∀ ρ : NPIdx F d → F, dOne Q u (repPoly d ρ) - (Q * derivative u - u * derivative Q) =
      Q ^ 2 * derivative (repPoly d ρ) := fun ρ => by
    unfold dOne; rw [derivative_add, derivative_mul]; ring
  have hinj : Function.Injective (fun ρ : NPIdx F d → F => dOne Q u (repPoly d ρ)) := by
    intro ρ ρ' h
    have h1 : Q ^ 2 * derivative (repPoly d ρ) = Q ^ 2 * derivative (repPoly d ρ') := by
      rw [← hdiff, ← hdiff]; exact congrArg (· - (Q * derivative u - u * derivative Q)) h
    exact derivative_repPoly_injective (mul_left_cancel₀ (pow_ne_zero 2 hQ.ne_zero) h1)
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun ρ => dOne Q u (repPoly d ρ) = 0)]
  have h0 : ∑ ρ ∈ univ.filter (fun ρ => dOne Q u (repPoly d ρ) = 0),
      ((Fintype.card F : ℝ)⁻¹) ^ degOdd Z (dOne Q u (repPoly d ρ)) ≤ 1 := by
    have hcard : (univ.filter (fun ρ : NPIdx F d → F => dOne Q u (repPoly d ρ) = 0)).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb =>
        hinj ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    calc _ ≤ ∑ _ρ ∈ univ.filter (fun ρ : NPIdx F d → F => dOne Q u (repPoly d ρ) = 0), (1 : ℝ) :=
          sum_le_sum fun ρ _ => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1)
      _ = ((univ.filter (fun ρ : NPIdx F d → F => dOne Q u (repPoly d ρ) = 0)).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 1 := by exact_mod_cast hcard
  have h1 : ∑ ρ ∈ univ.filter (fun ρ => ¬ dOne Q u (repPoly d ρ) = 0),
      ((Fintype.card F : ℝ)⁻¹) ^ degOdd Z (dOne Q u (repPoly d ρ)) =
      ∑ D ∈ (univ.filter (fun ρ => ¬ dOne Q u (repPoly d ρ) = 0)).image
        (fun ρ : NPIdx F d → F => dOne Q u (repPoly d ρ)), ((Fintype.card F : ℝ)⁻¹) ^ degOdd Z D :=
    (Finset.sum_image (f := fun D => ((Fintype.card F : ℝ)⁻¹) ^ degOdd Z D) (fun a _ b _ h => hinj h)).symm
  have h2 := sum_degOdd_le (E := Q * derivative u - u * derivative Q) hQ Z (2 * k + d + 1)
    ((univ.filter (fun ρ => ¬ dOne Q u (repPoly d ρ) = 0)).image
      (fun ρ : NPIdx F d → F => dOne Q u (repPoly d ρ))) (fun D hD => by
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hD
      refine ⟨(Finset.mem_filter.1 hρ).2, ?_, ?_⟩
      · have := natDegree_dOne_le hQ hQk hu ρ; omega
      · rw [hdiff]; exact dvd_mul_right _ _)
  rw [h1]
  push_cast at h2 ⊢
  linarith

/-- **The numerics.** -/
theorem numerics {q p δ c : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 10000)
    (hcθ : c * (200 * p) ≤ Real.log δ⁻¹ / Real.log q)
    {n d t e' L ωZ ωQ : ℕ} (hnd : n < 200 * d) (ht3 : 3 * t ≤ d + 3) (hpt : (d : ℝ) ≤ p * t)
    (he' : 2 * e' ≤ d + 2) (hL1 : 1 ≤ L) (hL : L ≤ 2 * n + 1)
    (hω : ((ωZ + ωQ : ℕ) : ℝ) ≤ 2 * q ^ 10800 + 3 * n / 10800) :
    q ^ t * (1 + (L : ℝ) * (q * 2 ^ ωZ * (2 ^ ωQ * q ^ e'))) + q ^ d * (2 * Real.sqrt q * δ ^ t) ≤
      (14400 * q ^ 3 * (2 : ℝ) ^ (2 * q ^ 10800) + 2 * Real.sqrt q) * q ^ ((d : ℝ) - c * n) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hlogq : 1 ≤ Real.log q := by
    have : Real.exp 1 ≤ q := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnd' : (n : ℝ) < 200 * d := by exact_mod_cast hnd
  have hY0 : 0 ≤ q ^ ((d : ℝ) - c * n) := Real.rpow_nonneg hq0.le _
  -- the error term
  have hB : q ^ d * (2 * Real.sqrt q * δ ^ t) ≤ 2 * Real.sqrt q * q ^ ((d : ℝ) - c * n) := by
    have hδ : δ = q ^ (-(Real.log δ⁻¹ / Real.log q)) := by
      rw [Real.rpow_def_of_pos hq0]
      have hl : Real.log q ≠ 0 := by linarith
      have : Real.log q * -(Real.log δ⁻¹ / Real.log q) = Real.log δ := by
        rw [Real.log_inv]; field_simp
      rw [this, Real.exp_log hδ0]
    have hδt : δ ^ t = q ^ (-(Real.log δ⁻¹ / Real.log q) * t) := by
      conv_lhs => rw [hδ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    have hct : c * n ≤ (Real.log δ⁻¹ / Real.log q) * t := by
      have h1 : c * n ≤ c * (200 * d) := mul_le_mul_of_nonneg_left hnd'.le hc0
      have h2 : c * (200 * d) ≤ c * (200 * (p * t)) := mul_le_mul_of_nonneg_left (by linarith) hc0
      have h4 : (c * (200 * p)) * t ≤ (Real.log δ⁻¹ / Real.log q) * t :=
        mul_le_mul_of_nonneg_right hcθ (Nat.cast_nonneg t)
      nlinarith
    have hqd : q ^ d * δ ^ t ≤ q ^ ((d : ℝ) - c * n) := by
      rw [hδt, ← Real.rpow_natCast q d, ← Real.rpow_add hq0]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have hs : 0 ≤ 2 * Real.sqrt q := by positivity
    calc q ^ d * (2 * Real.sqrt q * δ ^ t) = 2 * Real.sqrt q * (q ^ d * δ ^ t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hqd hs
  -- the main term
  have hX1 : 1 ≤ (L : ℝ) * (q * 2 ^ ωZ * (2 ^ ωQ * q ^ e')) := by
    have a0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have a1 : (1 : ℝ) ≤ 2 ^ ωZ := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ 2 ^ ωQ := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ q ^ e' := one_le_pow₀ hq1
    exact one_le_mul_of_one_le_of_one_le a0 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hq1 a1) (one_le_mul_of_one_le_of_one_le a2 a3))
  have hexp : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ q ^ x := by
    intro x hx
    rw [Real.rpow_def_of_pos hq0]
    have h1 := Real.add_one_le_exp (Real.log q * x)
    have h2 : 1 * x ≤ Real.log q * x := mul_le_mul_of_nonneg_right hlogq hx
    linarith
  have hL' : (L : ℝ) ≤ 7200 * q ^ ((n : ℝ) / 3600) := by
    have h1 := hexp ((n : ℝ) / 3600) (by positivity)
    have h2 : (L : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hL
    linarith
  have h2' : (2 : ℝ) ^ ωZ * 2 ^ ωQ ≤ (2 : ℝ) ^ (2 * q ^ 10800) * q ^ ((n : ℝ) / 3600) := by
    rw [← pow_add, ← Real.rpow_natCast]
    calc (2 : ℝ) ^ (((ωZ + ωQ : ℕ)) : ℝ) ≤ (2 : ℝ) ^ (2 * q ^ 10800 + 3 * n / 10800) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hω
      _ = (2 : ℝ) ^ (2 * q ^ 10800) * (2 : ℝ) ^ ((n : ℝ) / 3600) := by
          rw [Real.rpow_add (by norm_num)]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)) (by positivity)
  have hqe : q ^ (e' + t) ≤ q ^ (5 * (d : ℝ) / 6 + 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have a : ((3 * t : ℕ) : ℝ) ≤ ((d + 3 : ℕ) : ℝ) := by exact_mod_cast ht3
    have b : ((2 * e' : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast he'
    push_cast at a b ⊢
    linarith
  have hfin : q ^ ((n : ℝ) / 3600) * q ^ ((n : ℝ) / 3600) * q ^ (5 * (d : ℝ) / 6 + 2) ≤
      q ^ 2 * q ^ ((d : ℝ) - c * n) := by
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_natCast q 2, ← Real.rpow_add hq0]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have : c * n ≤ 1 / 10000 * n := mul_le_mul_of_nonneg_right hc1 hn0
    push_cast
    linarith
  have hr1 : 0 ≤ q ^ ((n : ℝ) / 3600) := Real.rpow_nonneg hq0.le _
  have hr2 : 0 ≤ (2 : ℝ) ^ (2 * q ^ 10800) := Real.rpow_nonneg (by norm_num) _
  have hr3 : 0 ≤ q ^ (5 * (d : ℝ) / 6 + 2) := Real.rpow_nonneg hq0.le _
  have hA : q ^ t * (1 + (L : ℝ) * (q * 2 ^ ωZ * (2 ^ ωQ * q ^ e'))) ≤
      14400 * q ^ 3 * (2 : ℝ) ^ (2 * q ^ 10800) * q ^ ((d : ℝ) - c * n) := by
    have s1 : 2 * (L : ℝ) ≤ 2 * (7200 * q ^ ((n : ℝ) / 3600)) := mul_le_mul_of_nonneg_left hL' (by norm_num)
    have s2 : 2 * (L : ℝ) * q ≤ 2 * (7200 * q ^ ((n : ℝ) / 3600)) * q := mul_le_mul_of_nonneg_right s1 hq0.le
    have s3 : 2 * (L : ℝ) * q * ((2 : ℝ) ^ ωZ * 2 ^ ωQ) ≤
        2 * (7200 * q ^ ((n : ℝ) / 3600)) * q * ((2 : ℝ) ^ (2 * q ^ 10800) * q ^ ((n : ℝ) / 3600)) :=
      mul_le_mul s2 h2' (by positivity) (by positivity)
    have s4 : 2 * (L : ℝ) * q * ((2 : ℝ) ^ ωZ * 2 ^ ωQ) * q ^ (e' + t) ≤
        2 * (7200 * q ^ ((n : ℝ) / 3600)) * q * ((2 : ℝ) ^ (2 * q ^ 10800) * q ^ ((n : ℝ) / 3600)) *
          q ^ (5 * (d : ℝ) / 6 + 2) :=
      mul_le_mul s3 hqe (by positivity) (by positivity)
    calc _ ≤ q ^ t * (2 * ((L : ℝ) * (q * 2 ^ ωZ * (2 ^ ωQ * q ^ e')))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (L : ℝ) * q * ((2 : ℝ) ^ ωZ * 2 ^ ωQ) * q ^ (e' + t) := by rw [pow_add]; ring
      _ ≤ _ := s4
      _ = 14400 * q * (2 : ℝ) ^ (2 * q ^ 10800) *
            (q ^ ((n : ℝ) / 3600) * q ^ ((n : ℝ) / 3600) * q ^ (5 * (d : ℝ) / 6 + 2)) := by ring
      _ ≤ 14400 * q * (2 : ℝ) ^ (2 * q ^ 10800) * (q ^ 2 * q ^ ((d : ℝ) - c * n)) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = _ := by ring
  rw [add_mul]
  linarith

open Classical in
/-- **Half (c) of Prop. 2**: the `W`-sums from Lemma 3. -/
theorem wSumFromShortComplete : WSumFromShortComplete F := by
  intro hSC hF hq
  have hp3 : 3 ≤ ringChar F := by
    have := (ringChar_prime (F := F)).two_le; omega
  have hp0 : (0 : ℝ) < ringChar F := by exact_mod_cast (ringChar_prime (F := F)).pos
  have hq3 : (3 : ℝ) ≤ Fintype.card F := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (3 : ℝ) ≤ ringChar F := by exact_mod_cast hp3
    have h4 : (1800 : ℝ) ≤ 600 * Real.exp 1 * ringChar F := by
      have := mul_le_mul h1 h2 (by norm_num) (by positivity)
      linarith
    have h3 : (3 : ℝ) ≤ (600 * Real.exp 1 * ringChar F) ^ 2 := by nlinarith [h4]
    linarith
  have hs : 0 < Real.sqrt (Fintype.card F) := Real.sqrt_pos.2 (by linarith)
  have hδ0 : 0 < 600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F) := div_pos (by positivity) hs
  have hδ1 : 600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F) < 1 := by
    rw [div_lt_one hs]
    have h0 : 0 ≤ 600 * Real.exp 1 * (ringChar F : ℝ) := by positivity
    calc 600 * Real.exp 1 * (ringChar F : ℝ) = Real.sqrt ((600 * Real.exp 1 * ringChar F) ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ < Real.sqrt (Fintype.card F) := Real.sqrt_lt_sqrt (sq_nonneg _) hq
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = Real.log (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F))⁻¹ /
      Real.log (Fintype.card F) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθdef]
    exact div_pos (Real.log_pos ((one_lt_inv₀ hδ0).2 hδ1)) (Real.log_pos (by linarith))
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 / 10000) (θ / (200 * ringChar F)) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hcdef]; exact lt_min (by norm_num) (div_pos hθ0 (by positivity))
  have hc0 : 0 ≤ c := hcpos.le
  have hc1 : c ≤ 1 / 10000 := by rw [hcdef]; exact min_le_left _ _
  have hcθ : c * (200 * ringChar F) ≤
      Real.log (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F))⁻¹ / Real.log (Fintype.card F) := by
    rw [← hθdef]
    have := min_le_right (1 / 10000 : ℝ) (θ / (200 * ringChar F))
    rw [← hcdef] at this
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨c, 14400 * (Fintype.card F : ℝ) ^ 3 * (2 : ℝ) ^ (2 * (Fintype.card F : ℝ) ^ 10800) +
      2 * Real.sqrt (Fintype.card F), hcpos, ?_⟩
  intro n h hh hdeg j k hj1 hj2 hk B Q u hB hBd hQ hQk _hBQ hQh hBh hu hdiv
  have hd1 : 1 ≤ j - k := by omega
  have hnd : n < 200 * (j - k) := by omega
  have ht3 : 3 * fibT F (j - k) ≤ (j - k) + 3 := by
    rw [fibT_eq hd1]
    have a := Nat.div_le_div_left (a := j - k - 1) hp3 (by norm_num : 0 < 3)
    have b := Nat.mul_div_le (j - k - 1) 3
    omega
  have hpt : ((j - k : ℕ) : ℝ) ≤ (ringChar F : ℝ) * fibT F (j - k) := by
    exact_mod_cast le_ringChar_mul_fibT hd1
  have he' : 2 * ((2 * k + (j - k) + 1 - 1) / 2 - Q.natDegree + 1) ≤ (j - k) + 2 := by rw [hQk]; omega
  have hL : 2 * k + (j - k) + 1 ≤ 2 * n + 1 := by omega
  have hQh0 : Q * h ≠ 0 := mul_ne_zero hQ.ne_zero hh
  have hω : (((primeDivisors (Q * h)).card + (primeDivisors Q).card : ℕ) : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ 10800 + 3 * n / 10800 := by
    have h1 := card_primeDivisors_le_pow hQh0 10799
    have h2 := card_primeDivisors_le_pow hQ.ne_zero 10799
    norm_num at h1 h2
    have hdQh : (Q * h).natDegree + Q.natDegree ≤ 3 * n := by
      rw [natDegree_mul hQ.ne_zero hh, hQk]; omega
    have c1 : (((Q * h).natDegree / 10800 : ℕ) : ℝ) ≤ ((Q * h).natDegree : ℝ) / 10800 := by
      have := Nat.cast_div_le (α := ℝ) (m := (Q * h).natDegree) (n := 10800); exact_mod_cast this
    have c2 : ((Q.natDegree / 10800 : ℕ) : ℝ) ≤ (Q.natDegree : ℝ) / 10800 := by
      have := Nat.cast_div_le (α := ℝ) (m := Q.natDegree) (n := 10800); exact_mod_cast this
    have e1 : ((primeDivisors (Q * h)).card : ℝ) ≤ (Fintype.card F : ℝ) ^ 10800 +
        (((Q * h).natDegree / 10800 : ℕ) : ℝ) := by exact_mod_cast h1
    have e2 : ((primeDivisors Q).card : ℝ) ≤ (Fintype.card F : ℝ) ^ 10800 +
        ((Q.natDegree / 10800 : ℕ) : ℝ) := by exact_mod_cast h2
    have e3 : ((Q * h).natDegree : ℝ) + Q.natDegree ≤ 3 * n := by exact_mod_cast hdQh
    push_cast
    linarith
  have hΦ := sum_phi_le (d := j - k) hQ hQk hu (primeDivisors (Q * h))
  have hqt : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ fibT F (j - k) := by positivity
  have hnum := numerics hq3 hδ0 hc0 hc1 hcθ hnd ht3 hpt he' (by omega) hL hω
  constructor
  · have hraw := sum_over_fibres hd1
      (fun W => if IsCoprime (u + Q * W) h then (polyMoebius (u + Q * W) : ℝ) else 0)
      (fun ρ => ((Fintype.card F : ℝ)⁻¹) ^ degOdd (primeDivisors (Q * h)) (dOne Q u (repPoly (j - k) ρ)))
      (2 * Real.sqrt (Fintype.card F) * (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F)) ^
        fibT F (j - k))
      (fun ρ => fibre_one hSC hF hq hh hdeg hj1 hj2 hk hB hBd hQ hQk hQh hBh hu hdiv ρ)
    refine hraw.trans (le_trans ?_ hnum)
    exact add_le_add (mul_le_mul_of_nonneg_left hΦ hqt) le_rfl
  · have hraw := sum_over_fibres hd1
      (fun W => if IsCoprime (u + Q * W) h then
        (polyMoebius (u + Q * W) : ℝ) * polyMoebius ((B * u + h) /ₘ Q + B * W) else 0)
      (fun ρ => ((Fintype.card F : ℝ)⁻¹) ^ degOdd (primeDivisors (Q * h)) (dOne Q u (repPoly (j - k) ρ)))
      (2 * Real.sqrt (Fintype.card F) * (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F)) ^
        fibT F (j - k))
      (fun ρ => fibre_two hSC hF hq hh hdeg hj1 hj2 hk hB hBd hQ hQk hQh hBh hu hdiv ρ)
    refine hraw.trans (le_trans ?_ hnum)
    exact add_le_add (mul_le_mul_of_nonneg_left hΦ hqt) le_rfl

/-- **Prop. 2 from Lemma 3**: the long divisors, from `ShortComplete` alone. -/
theorem longDivisors_of_shortComplete (hII : ShortComplete F) : LongDivisors F :=
  longDivisors_of wSumFromShortComplete hII

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.numerics
#print axioms RH.TwinEveryDegree.sum_phi_le
#print axioms RH.TwinEveryDegree.wSumFromShortComplete
#print axioms RH.TwinEveryDegree.longDivisors_of_shortComplete
