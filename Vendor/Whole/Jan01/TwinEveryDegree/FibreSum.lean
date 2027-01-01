import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.FibreBound

/-!
# Prop. 2 (c6), part 3: the two `W`-sums on one fibre

On the fibre `W = r_ρ + s^p` the two polynomials of (5) are `f₁ = g₁ + Qs^p`, `g₁ = u + Q r_ρ`, and `f₂ = g₂ + Bs^p`,
`g₂ = v₀ + B r_ρ`, `v₀ = (h + Bu)/Q`. Lichtman, p. 5–6: "Reducing `Qv₀ − Bu = h` modulo `Q` and `B` gives `(u, Q) = (v₀, B) = 1` …
When both character factors occur at `P`, `P ∤ BQ` and `c₂^p − c₁^p = h/(BQ) mod P`. Their zeros are distinct for `P ∤ h` … The
character factors contribute at most `2(d + deg Q + deg B) = 2n` punctures, the shift at most `deg rad h < n`, so `M < 3n`. Thus
`M/t < 600p`."

* **`param_facts`**: `Qv₀ = Bu + h`, `(u, Q) = 1`, `(v₀, B) = 1`.
* **`fib_setup`**: `g₁`, `g₂` monic of degrees `j`, `n − k`, prime to `Q`, `B`; `deg Qs^p < deg g₁`, `deg Bs^p < deg g₂`;
  `Qg₂ − Bg₁ = h`; and `deg h + deg D₁ + deg D₂ ≤ 600p·t`, `t ≥ 1`.
* **`resid_ne`**: at `P ∤ BQh`, `a_P ≠ b_P`.
* **`fibre_one`**, **`fibre_two`**: on each fibre, `|Σ_s [(f₁, h) = 1] μ(f₁)|` and `|Σ_s [(f₁, h) = 1] μ(f₁)μ(f₂)|` are at most
  `q^t (q^{−deg A(D₁)} + 2√q (600ep/√q)^t)`, `A(D₁)` the odd part of `D₁ = Qg₁′ − g₁Q′` away from the primes of `Qh`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `D₁ = Q g₁′ − g₁ Q′` for `g₁ = u + Q r`. -/
def dOne (Q u r : F[X]) : F[X] := Q * derivative (u + Q * r) - (u + Q * r) * derivative Q

theorem param_facts {h B Q u : F[X]} (hQ : Q.Monic) (hQh : IsCoprime Q h) (hBh : IsCoprime B h)
    (hdiv : Q ∣ B * u + h) :
    Q * ((B * u + h) /ₘ Q) = B * u + h ∧ IsCoprime u Q ∧ IsCoprime ((B * u + h) /ₘ Q) B := by
  have hv : Q * ((B * u + h) /ₘ Q) = B * u + h := by
    have := modByMonic_add_div (B * u + h) Q
    rw [(modByMonic_eq_zero_iff_dvd hQ).2 hdiv, zero_add] at this
    exact this
  refine ⟨hv, ?_, ?_⟩
  · obtain ⟨s, t, hst⟩ := hQh
    exact ⟨-t * B, s + t * ((B * u + h) /ₘ Q), by linear_combination hst + t * hv⟩
  · obtain ⟨s, t, hst⟩ := hBh
    exact ⟨t * Q, s - t * u, by linear_combination hst + t * hv⟩

theorem natDegree_pow_lowPoly_lt {d : ℕ} (hd : 1 ≤ d) (σ : Fin (fibT F d) → F) :
    (lowPoly (fibT F d) σ ^ ringChar F).natDegree < d := by
  by_cases h0 : lowPoly (fibT F d) σ ^ ringChar F = 0
  · rw [h0, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h0).2 (degree_pow_lowPoly_lt hd σ)

theorem fibT_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ fibT F d := by rw [fibT_eq hd]; exact Nat.le_add_left 1 _

theorem le_ringChar_mul_fibT {d : ℕ} (hd : 1 ≤ d) : d ≤ ringChar F * fibT F d := by
  have hp0 := (ringChar_prime (F := F)).pos
  have h1 := Nat.div_add_mod (d - 1) (ringChar F)
  have h2 := Nat.mod_lt (d - 1) hp0
  rw [fibT_eq hd, mul_add, mul_one]
  omega

/-- **The data of (5) on a fibre.** -/
theorem fib_setup {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hdeg : h.natDegree < n) {j k : ℕ} (hj1 : 101 * n / 200 < j)
    (hj2 : j ≤ n) (hk : 2 * k ≤ n) {B Q u : F[X]} (hB : B.Monic) (hBd : B.natDegree = n - j) (hQ : Q.Monic)
    (hQk : Q.natDegree = k) (hQh : IsCoprime Q h) (hBh : IsCoprime B h) (hu : u.degree < k)
    (hdiv : Q ∣ B * u + h) (ρ : NPIdx F (j - k) → F) :
    1 ≤ j - k ∧ (u + Q * repPoly (j - k) ρ).Monic ∧ (u + Q * repPoly (j - k) ρ).natDegree = j ∧
      ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ).Monic ∧
      ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ).natDegree = n - k ∧
      IsCoprime (u + Q * repPoly (j - k) ρ) Q ∧ IsCoprime ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ) B ∧
      (∀ σ : Fin (fibT F (j - k)) → F,
        (Q * lowPoly (fibT F (j - k)) σ ^ ringChar F).degree < (u + Q * repPoly (j - k) ρ).degree ∧
        (B * lowPoly (fibT F (j - k)) σ ^ ringChar F).degree <
          ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ).degree) ∧
      Q * ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ) - B * (u + Q * repPoly (j - k) ρ) = h ∧
      h.natDegree + (dOne Q u (repPoly (j - k) ρ)).natDegree +
        (B * derivative ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ) -
          ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ) * derivative B).natDegree ≤
        600 * ringChar F * fibT F (j - k) := by
  have hn1 : 1 ≤ n := by omega
  have hdiv200 : 101 * n < 200 * j := by omega
  have hd1 : 1 ≤ j - k := by omega
  have h200 : n < 200 * (j - k) := by omega
  obtain ⟨hv, huQ, hvB⟩ := param_facts hQ hQh hBh hdiv
  have hrm : (repPoly (j - k) ρ).Monic := (monicOf_monic_natDegree (j - k) (extNP ρ)).1
  have hrd : (repPoly (j - k) ρ).natDegree = j - k := (monicOf_monic_natDegree (j - k) (extNP ρ)).2
  obtain ⟨hg₁m, hg₁d⟩ := monic_u_add (by omega : k ≤ j) hQ hQk hrm hrd hu
  -- `v₀` is small
  have hBu : (B * u + h).natDegree < n := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ hdeg)
    by_cases hu0 : u = 0
    · rw [hu0, mul_zero, natDegree_zero]; omega
    · have hul : u.natDegree < k := (natDegree_lt_iff_degree_lt hu0).2 hu
      calc (B * u).natDegree ≤ B.natDegree + u.natDegree := natDegree_mul_le
        _ < n := by omega
  have hv0 : ((B * u + h) /ₘ Q).natDegree < n - k := by
    by_cases hv00 : (B * u + h) /ₘ Q = 0
    · rw [hv00, natDegree_zero]; omega
    · have := congrArg natDegree hv
      rw [natDegree_mul hQ.ne_zero hv00, hQk] at this
      omega
  have hBr : (B * repPoly (j - k) ρ).Monic := hB.mul hrm
  have hBrd : (B * repPoly (j - k) ρ).natDegree = n - k := by
    rw [hB.natDegree_mul hrm, hBd, hrd]; omega
  have hlt2 : ((B * u + h) /ₘ Q).degree < (B * repPoly (j - k) ρ).degree :=
    degree_lt_degree (by rw [hBrd]; exact hv0)
  have hg₂m : ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ).Monic := hBr.add_of_right hlt2
  have hg₂d : ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ).natDegree = n - k := by
    rw [natDegree_add_eq_right_of_degree_lt hlt2, hBrd]
  refine ⟨hd1, hg₁m, hg₁d, hg₂m, hg₂d, ?_, ?_, ?_, ?_, ?_⟩
  · have := IsCoprime.add_mul_right_left huQ (repPoly (j - k) ρ)
    rwa [mul_comm (repPoly (j - k) ρ)] at this
  · have := IsCoprime.add_mul_right_left hvB (repPoly (j - k) ρ)
    rwa [mul_comm (repPoly (j - k) ρ)] at this
  · intro σ
    have hs := natDegree_pow_lowPoly_lt (F := F) hd1 σ
    constructor
    · refine degree_lt_degree ?_
      rw [hg₁d]
      calc (Q * lowPoly (fibT F (j - k)) σ ^ ringChar F).natDegree
          ≤ Q.natDegree + (lowPoly (fibT F (j - k)) σ ^ ringChar F).natDegree := natDegree_mul_le
        _ < j := by omega
    · refine degree_lt_degree ?_
      rw [hg₂d]
      calc (B * lowPoly (fibT F (j - k)) σ ^ ringChar F).natDegree
          ≤ B.natDegree + (lowPoly (fibT F (j - k)) σ ^ ringChar F).natDegree := natDegree_mul_le
        _ < n - k := by omega
  · linear_combination hv
  · have hD1 : (dOne Q u (repPoly (j - k) ρ)).natDegree ≤ k + j := by
      unfold dOne
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le (u + Q * repPoly (j - k) ρ)
        omega
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le Q
        omega
    have hD2 : (B * derivative ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ) -
        ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ) * derivative B).natDegree ≤ (n - j) + (n - k) := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le ((B * u + h) /ₘ Q + B * repPoly (j - k) ρ)
        omega
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le B
        omega
    have hpt := le_ringChar_mul_fibT (F := F) hd1
    have : 600 * (j - k) ≤ 600 * ringChar F * fibT F (j - k) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpt
    omega

/-- **Distinct zeros away from `h`**: at `P ∤ BQh`, `a_P ≠ b_P`. -/
theorem resid_ne {h B Q g₁ g₂ P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPQ : ¬ P ∣ Q)
    (hPB : ¬ P ∣ B) (hPh : ¬ P ∣ h) (hgh : Q * g₂ - B * g₁ = h) :
    resid Q g₁ P ≠ resid B g₂ P := by
  intro he
  haveI : Fact (ringChar F).Prime := ⟨ringChar_prime⟩
  have h1 := rootMod_spec (g := g₁) hPm hPi hPQ
  have h2 := rootMod_spec (g := g₂) hPm hPi hPB
  have h3 : P ∣ rootMod Q g₁ P - rootMod B g₂ P := by
    have e1 := modByMonic_add_div (-rootMod Q g₁ P) P
    have e2 := modByMonic_add_div (-rootMod B g₂ P) P
    unfold resid at he
    refine ⟨(-rootMod B g₂ P) /ₘ P - (-rootMod Q g₁ P) /ₘ P, ?_⟩
    linear_combination e1 - e2 - he
  have h4 : P ∣ (rootMod Q g₁ P - rootMod B g₂ P) ^ ringChar F :=
    dvd_pow h3 (ringChar_prime (F := F)).ne_zero
  rw [sub_pow_char] at h4
  apply hPh
  have : h = B * (Q * rootMod Q g₁ P ^ ringChar F - g₁) - Q * (B * rootMod B g₂ P ^ ringChar F - g₂) -
      B * Q * (rootMod Q g₁ P ^ ringChar F - rootMod B g₂ P ^ ringChar F) := by
    linear_combination -hgh
  rw [this]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)) (dvd_mul_of_dvd_right h4 _)

open Classical in
theorem mem_T_of_oddOut {Q h D P : F[X]} (hQh0 : Q * h ≠ 0)
    (hP : P ∈ (oddPr D).filter (· ∉ primeDivisors (Q * h))) :
    P ∈ (primeDivisors D).filter (fun P => ¬ P ∣ Q) ∧ Odd ((normalizedFactors D).count P) ∧ ¬ P ∣ h := by
  classical
  obtain ⟨hPo, hPZ⟩ := Finset.mem_filter.1 hP
  unfold oddPr at hPo
  obtain ⟨hPD, hodd⟩ := Finset.mem_filter.1 hPo
  obtain ⟨hPm, hPi⟩ := monic_irreducible_of_mem_primeDivisors hPD
  have hnot : ¬ P ∣ Q * h := fun hd => hPZ (mem_primeDivisors_of_dvd hQh0 hPm hPi hd)
  refine ⟨Finset.mem_filter.2 ⟨hPD, fun hd => hnot (dvd_mul_of_dvd_left hd _)⟩, hodd,
    fun hd => hnot (dvd_mul_of_dvd_right hd _)⟩

theorem one_le_count_of_mem {D P : F[X]} (hP : P ∈ primeDivisors D) : 1 ≤ (normalizedFactors D).count P :=
  Multiset.one_le_count_iff_mem.2 (mem_primeDivisors.1 hP)

open Classical in
/-- **The second `W`-sum on one fibre.** -/
theorem fibre_two (hSC : ShortComplete F) (hF : ringChar F ≠ 2)
    (hq : (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ))
    {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hdeg : h.natDegree < n) {j k : ℕ} (hj1 : 101 * n / 200 < j)
    (hj2 : j ≤ n) (hk : 2 * k ≤ n) {B Q u : F[X]} (hB : B.Monic) (hBd : B.natDegree = n - j) (hQ : Q.Monic)
    (hQk : Q.natDegree = k) (hQh : IsCoprime Q h) (hBh : IsCoprime B h) (hu : u.degree < k)
    (hdiv : Q ∣ B * u + h) (ρ : NPIdx F (j - k) → F) :
    |∑ σ : Fin (fibT F (j - k)) → F,
        (if IsCoprime (u + Q * (repPoly (j - k) ρ + lowPoly (fibT F (j - k)) σ ^ ringChar F)) h then
          (polyMoebius (u + Q * (repPoly (j - k) ρ + lowPoly (fibT F (j - k)) σ ^ ringChar F)) : ℝ) *
            polyMoebius ((B * u + h) /ₘ Q + B * (repPoly (j - k) ρ + lowPoly (fibT F (j - k)) σ ^ ringChar F))
          else 0)| ≤
      (Fintype.card F : ℝ) ^ fibT F (j - k) * (((Fintype.card F : ℝ)⁻¹) ^
          degOdd (primeDivisors (Q * h)) (dOne Q u (repPoly (j - k) ρ)) +
        2 * Real.sqrt (Fintype.card F) * (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F)) ^
          fibT F (j - k)) := by
  obtain ⟨hd1, hg₁m, hg₁d, hg₂m, hg₂d, hg₁Q, hg₂B, hdeg', hgh, hM⟩ :=
    fib_setup hh hdeg hj1 hj2 hk hB hBd hQ hQk hQh hBh hu hdiv ρ
  set r := repPoly (j - k) ρ
  set g₁ := u + Q * r with hg₁
  set g₂ := (B * u + h) /ₘ Q + B * r with hg₂
  set D₂ := B * derivative g₂ - g₂ * derivative B with hD₂
  have hQh0 : Q * h ≠ 0 := mul_ne_zero hQ.ne_zero hh
  obtain ⟨ε₁, hε₁, hμ₁⟩ := mu_fib_local hF hg₁m (by rw [hg₁d]; omega) hQ hg₁Q
  obtain ⟨ε₂, hε₂, hμ₂⟩ := mu_fib_local hF hg₂m (by rw [hg₂d]; omega) hB hg₂B
  have hsub : ∀ {D A P : F[X]}, P ∈ (primeDivisors D).filter (fun P => ¬ P ∣ A) → P ∈ primeDivisors D :=
    fun hP => (Finset.mem_filter.1 hP).1
  have hprime : ∀ P ∈ primeDivisors h ∪ (primeDivisors (dOne Q u r)).filter (fun P => ¬ P ∣ Q) ∪
      (primeDivisors D₂).filter (fun P => ¬ P ∣ B), P.Monic ∧ Irreducible P := by
    intro P hP
    rcases Finset.mem_union.1 hP with hP | hP
    · rcases Finset.mem_union.1 hP with hP | hP
      · exact monic_irreducible_of_mem_primeDivisors hP
      · exact monic_irreducible_of_mem_primeDivisors (hsub hP)
    · exact monic_irreducible_of_mem_primeDivisors (hsub hP)
  have hbound := fibre_local_bound hSC hF hq (fibT_pos hd1) (primeDivisors h)
    ((primeDivisors (dOne Q u r)).filter (fun P => ¬ P ∣ Q)) ((primeDivisors D₂).filter (fun P => ¬ P ∣ B))
    hprime (resid Q g₁) (resid B g₂)
    (fun P hP => natDegree_resid_lt (hprime P hP).1 (hprime P hP).2)
    (fun P hP => natDegree_resid_lt (hprime P hP).1 (hprime P hP).2)
    (fun P => (normalizedFactors (dOne Q u r)).count P) (fun P => (normalizedFactors D₂).count P)
    (fun P hP => one_le_count_of_mem (hsub hP)) (fun P hP => one_le_count_of_mem (hsub hP))
    ((oddPr (dOne Q u r)).filter (· ∉ primeDivisors (Q * h)))
    (fun P hP => by
      obtain ⟨hT, hodd, hPh⟩ := mem_T_of_oddOut hQh0 hP
      obtain ⟨hPm, hPi⟩ := monic_irreducible_of_mem_primeDivisors (hsub hT)
      refine ⟨hT, hodd, fun hT2 => ?_⟩
      exact resid_ne hPm hPi (Finset.mem_filter.1 hT).2 (Finset.mem_filter.1 hT2).2 hPh hgh)
    (by
      refine le_trans ?_ hM
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
      · exact sum_natDeg_primes_le h
      · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (sum_natDeg_primes_le _)
      · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (sum_natDeg_primes_le _))
    (ε₁ * ε₂) (by rw [abs_mul]; exact mul_le_one₀ hε₁ (abs_nonneg _) hε₂)
    (fun σ => if IsCoprime (u + Q * (r + lowPoly (fibT F (j - k)) σ ^ ringChar F)) h then
          (polyMoebius (u + Q * (r + lowPoly (fibT F (j - k)) σ ^ ringChar F)) : ℝ) *
            polyMoebius ((B * u + h) /ₘ Q + B * (r + lowPoly (fibT F (j - k)) σ ^ ringChar F))
          else 0)
    (fun σ => by
      obtain ⟨hs1, hs2⟩ := hdeg' σ
      have e1 : u + Q * (r + lowPoly (fibT F (j - k)) σ ^ ringChar F) =
          g₁ + Q * lowPoly (fibT F (j - k)) σ ^ ringChar F := by rw [hg₁]; ring
      have e2 : (B * u + h) /ₘ Q + B * (r + lowPoly (fibT F (j - k)) σ ^ ringChar F) =
          g₂ + B * lowPoly (fibT F (j - k)) σ ^ ringChar F := by rw [hg₂]; ring
      rw [e1, e2, coprime_indicator (resid Q g₁) (primeDivisors h) (isCoprime_fib_iff hh hQh _),
        hμ₁ _ hs1, hμ₂ _ hs2]
      unfold dOne
      ring)
  exact hbound

open Classical in
/-- **The first `W`-sum on one fibre.** -/
theorem fibre_one (hSC : ShortComplete F) (hF : ringChar F ≠ 2)
    (hq : (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ))
    {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hdeg : h.natDegree < n) {j k : ℕ} (hj1 : 101 * n / 200 < j)
    (hj2 : j ≤ n) (hk : 2 * k ≤ n) {B Q u : F[X]} (hB : B.Monic) (hBd : B.natDegree = n - j) (hQ : Q.Monic)
    (hQk : Q.natDegree = k) (hQh : IsCoprime Q h) (hBh : IsCoprime B h) (hu : u.degree < k)
    (hdiv : Q ∣ B * u + h) (ρ : NPIdx F (j - k) → F) :
    |∑ σ : Fin (fibT F (j - k)) → F,
        (if IsCoprime (u + Q * (repPoly (j - k) ρ + lowPoly (fibT F (j - k)) σ ^ ringChar F)) h then
          (polyMoebius (u + Q * (repPoly (j - k) ρ + lowPoly (fibT F (j - k)) σ ^ ringChar F)) : ℝ)
          else 0)| ≤
      (Fintype.card F : ℝ) ^ fibT F (j - k) * (((Fintype.card F : ℝ)⁻¹) ^
          degOdd (primeDivisors (Q * h)) (dOne Q u (repPoly (j - k) ρ)) +
        2 * Real.sqrt (Fintype.card F) * (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F)) ^
          fibT F (j - k)) := by
  obtain ⟨hd1, hg₁m, hg₁d, -, -, hg₁Q, -, hdeg', -, hM⟩ :=
    fib_setup hh hdeg hj1 hj2 hk hB hBd hQ hQk hQh hBh hu hdiv ρ
  set r := repPoly (j - k) ρ
  set g₁ := u + Q * r with hg₁
  have hQh0 : Q * h ≠ 0 := mul_ne_zero hQ.ne_zero hh
  obtain ⟨ε₁, hε₁, hμ₁⟩ := mu_fib_local hF hg₁m (by rw [hg₁d]; omega) hQ hg₁Q
  have hsub : ∀ {D A P : F[X]}, P ∈ (primeDivisors D).filter (fun P => ¬ P ∣ A) → P ∈ primeDivisors D :=
    fun hP => (Finset.mem_filter.1 hP).1
  have hprime : ∀ P ∈ primeDivisors h ∪ (primeDivisors (dOne Q u r)).filter (fun P => ¬ P ∣ Q) ∪ ∅,
      P.Monic ∧ Irreducible P := by
    intro P hP
    rw [Finset.union_empty] at hP
    rcases Finset.mem_union.1 hP with hP | hP
    · exact monic_irreducible_of_mem_primeDivisors hP
    · exact monic_irreducible_of_mem_primeDivisors (hsub hP)
  have hbound := fibre_local_bound hSC hF hq (fibT_pos hd1) (primeDivisors h)
    ((primeDivisors (dOne Q u r)).filter (fun P => ¬ P ∣ Q)) ∅
    hprime (resid Q g₁) (resid Q g₁)
    (fun P hP => natDegree_resid_lt (hprime P hP).1 (hprime P hP).2)
    (fun P hP => natDegree_resid_lt (hprime P hP).1 (hprime P hP).2)
    (fun P => (normalizedFactors (dOne Q u r)).count P) (fun _ => 1)
    (fun P hP => one_le_count_of_mem (hsub hP)) (fun _ _ => le_rfl)
    ((oddPr (dOne Q u r)).filter (· ∉ primeDivisors (Q * h)))
    (fun P hP => by
      obtain ⟨hT, hodd, -⟩ := mem_T_of_oddOut hQh0 hP
      exact ⟨hT, hodd, fun h2 => absurd h2 (Finset.notMem_empty _)⟩)
    (by
      refine le_trans ?_ (le_trans (Nat.le_add_right _ _) hM)
      rw [Finset.sum_empty, add_zero]
      refine Nat.add_le_add ?_ ?_
      · exact sum_natDeg_primes_le h
      · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (sum_natDeg_primes_le _))
    ε₁ hε₁
    (fun σ => if IsCoprime (u + Q * (r + lowPoly (fibT F (j - k)) σ ^ ringChar F)) h then
          (polyMoebius (u + Q * (r + lowPoly (fibT F (j - k)) σ ^ ringChar F)) : ℝ) else 0)
    (fun σ => by
      obtain ⟨hs1, -⟩ := hdeg' σ
      have e1 : u + Q * (r + lowPoly (fibT F (j - k)) σ ^ ringChar F) =
          g₁ + Q * lowPoly (fibT F (j - k)) σ ^ ringChar F := by rw [hg₁]; ring
      rw [e1, coprime_indicator (resid Q g₁) (primeDivisors h) (isCoprime_fib_iff hh hQh _), hμ₁ _ hs1,
        Finset.prod_empty]
      unfold dOne
      ring)
  exact hbound

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.fib_setup
#print axioms RH.TwinEveryDegree.resid_ne
#print axioms RH.TwinEveryDegree.fibre_one
#print axioms RH.TwinEveryDegree.fibre_two
