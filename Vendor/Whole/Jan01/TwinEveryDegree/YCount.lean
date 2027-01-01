import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.PelletDeriv

/-!
# Prop. 2 (c5): the count of the `D ≡ E (mod Q²)` by their odd part

Lichtman, p. 6: "Next fix a monic `A`. Write `D₁ = λAGY²` with `G ∣ rad(Qh)` squarefree, `Y` monic and `λ ∈ F_q^×`. There are at
most `(q − 1) 2^{ω(Qh)}` choices for `λ, G`. For each choice, `λAGY² ≡ Qu′ − Q′u (mod Q²)`, `deg Y ≤ deg Q + d/2`. Fix one solution
`Y₀`. For `P^b ∥ Q`, squarefreeness of `AG` gives `P^{2b−1} ∣ (Y − Y₀)(Y + Y₀)`. One factor has valuation at least `b`, so
`Y ≡ ±Y₀ (mod P^b)`. There are at most `2^{ω(Q)}` classes modulo `Q` and hence `q^{d/2 + o(n)}` possibilities for `Y`."

For `D ≠ 0` and a finite set `Z` of primes (in the use, the primes of `Qh`): `oddPr D` are the primes of odd exponent in `D`,
`oddOut Z D = A` their product outside `Z`, `oddIn Z D` those in `Z` (their product is `G`), `sqPart D = Y`.

* **`decomp`**: `D = lc(D) · (A · G) · Y²`, with `lc(D)·A·G` squarefree (`squarefree_oddPart`).
* **`pow_dvd_mul_split`**: `P^{n+m+1} ∣ ab ⇒ P^{n+1} ∣ a ∨ P^{m+1} ∣ b`; **`pow_dvd_of_squarefree`**.
* **`card_le_of_congr`**: polynomials of degree `≤ e` in one class modulo `Q` number at most `q^{e − deg Q + 1}`.
* **`card_Y_le`**: for `R` squarefree, the `Y` of degree `≤ e` with `Q² ∣ RY² − E` number at most `2^{ω(Q)} q^{e − deg Q + 1}`.
* **`sum_inv_pow_deg_le`**: `Σ q^{−deg A} ≤ L` over distinct monic `A` of degree `< L`.
* **`sum_degOdd_le`**: for `D` nonzero of degree `< L` with `Q² ∣ D − E`,
  `Σ_D q^{−deg A(D)} ≤ L · q · 2^{|Z|} · 2^{ω(Q)} · q^{(L−1)/2 − deg Q + 1}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Divisibility -/

theorem pow_dvd_mul_split {P : F[X]} (hP : Prime P) :
    ∀ (n m : ℕ) {a b : F[X]}, P ^ (n + m + 1) ∣ a * b → P ^ (n + 1) ∣ a ∨ P ^ (m + 1) ∣ b := by
  intro n
  induction n with
  | zero =>
    intro m a b h
    by_cases ha : P ∣ a
    · left; simpa using ha
    · right
      have hcop : IsCoprime (P ^ (0 + m + 1)) a :=
        ((Irreducible.coprime_iff_not_dvd hP.irreducible).2 ha).pow_left
      simpa using hcop.dvd_of_dvd_mul_left h
  | succ n ih =>
    intro m a b h
    by_cases ha : P ∣ a
    · obtain ⟨a₁, rfl⟩ := ha
      have h' : P ^ (n + m + 1) ∣ a₁ * b := by
        rw [show n + 1 + m + 1 = (n + m + 1) + 1 by omega, pow_succ', mul_assoc] at h
        exact (mul_dvd_mul_iff_left hP.ne_zero).1 h
      rcases ih m h' with h1 | h1
      · left; rw [pow_succ']; exact mul_dvd_mul_left P h1
      · right; exact h1
    · right
      have hcop : IsCoprime (P ^ (n + 1 + m + 1)) a :=
        ((Irreducible.coprime_iff_not_dvd hP.irreducible).2 ha).pow_left
      exact (pow_dvd_pow P (by omega)).trans (hcop.dvd_of_dvd_mul_left h)

theorem pow_dvd_of_squarefree {P R X : F[X]} (hP : Prime P) (hR : Squarefree R) {b : ℕ} (hb : 1 ≤ b)
    (h : P ^ (2 * b) ∣ R * X) : P ^ (2 * b - 1) ∣ X := by
  rw [show 2 * b = 1 + (2 * b - 2) + 1 by omega] at h
  rcases pow_dvd_mul_split hP 1 (2 * b - 2) h with h1 | h1
  · exfalso
    have : P * P ∣ R := by rw [← sq]; simpa using h1
    exact hP.not_isUnit (hR P this)
  · rwa [show 2 * b - 2 + 1 = 2 * b - 1 by omega] at h1

theorem monic_prod_count {Q : F[X]} (hQ : Q.Monic) :
    Q = ∏ P ∈ primeDivisors Q, P ^ (normalizedFactors Q).count P := by
  conv_lhs => rw [← prod_normalizedFactors_of_monic hQ]
  rw [Finset.prod_multiset_count]; rfl

theorem dvd_of_forall_pow_dvd {Q X : F[X]} (hQ : Q.Monic)
    (h : ∀ P ∈ primeDivisors Q, P ^ (normalizedFactors Q).count P ∣ X) : Q ∣ X := by
  rw [monic_prod_count hQ]
  refine Finset.prod_dvd_of_coprime ?_ h
  intro P hP P' hP' hne
  exact (isCoprime_of_monic_irreducible (monic_irreducible_of_mem_primeDivisors hP)
    (monic_irreducible_of_mem_primeDivisors hP') hne).pow

/-! ## The count of the `Y` -/

/-- **One class modulo `Q`**: at most `q^{e − deg Q + 1}` polynomials of degree `≤ e`. -/
theorem card_le_of_congr {Q : F[X]} (hQ : Q.Monic) (U : Finset F[X]) (e : ℕ)
    (hdeg : ∀ Y ∈ U, Y.natDegree ≤ e) (hcong : ∀ Y ∈ U, ∀ Y' ∈ U, Q ∣ Y - Y') :
    U.card ≤ Fintype.card F ^ (e - Q.natDegree + 1) := by
  classical
  have hinj : Set.InjOn (fun Y : F[X] => fun i : Fin (e - Q.natDegree + 1) => (Y /ₘ Q).coeff i) U := by
    intro Y hY Y' hY' h
    have hdiv : Y /ₘ Q = Y' /ₘ Q := by
      ext i
      by_cases hi : i < e - Q.natDegree + 1
      · exact congrFun h ⟨i, hi⟩
      · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
        · rw [natDegree_divByMonic _ hQ]; have := hdeg Y' hY'; omega
        · rw [natDegree_divByMonic _ hQ]; have := hdeg Y hY; omega
    have hmod : Y %ₘ Q = Y' %ₘ Q := modByMonic_eq_of_dvd_sub hQ (hcong Y hY Y' hY')
    calc Y = Y %ₘ Q + Q * (Y /ₘ Q) := (modByMonic_add_div Y Q).symm
      _ = Y' %ₘ Q + Q * (Y' /ₘ Q) := by rw [hdiv, hmod]
      _ = Y' := modByMonic_add_div Y' Q
  calc U.card = (U.image _).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (e - Q.natDegree + 1) → F)).card := Finset.card_le_univ _
    _ = _ := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **The `Y` with `Q² ∣ RY² − E`**, `R` squarefree: at most `2^{ω(Q)} q^{e − deg Q + 1}` of degree `≤ e`. -/
theorem card_Y_le {Q R E : F[X]} (hQ : Q.Monic) (hR : Squarefree R) (U : Finset F[X]) (e : ℕ)
    (hU : ∀ Y ∈ U, Y.natDegree ≤ e ∧ Q ^ 2 ∣ R * Y ^ 2 - E) :
    U.card ≤ 2 ^ (primeDivisors Q).card * Fintype.card F ^ (e - Q.natDegree + 1) := by
  classical
  rcases U.eq_empty_or_nonempty with h0 | ⟨Y₀, hY₀⟩
  · rw [h0]; simp
  have key : ∀ Y ∈ U, ∀ P ∈ primeDivisors Q,
      P ^ (normalizedFactors Q).count P ∣ Y - Y₀ ∨ P ^ (normalizedFactors Q).count P ∣ Y + Y₀ := by
    intro Y hY P hP
    obtain ⟨-, hPi⟩ := monic_irreducible_of_mem_primeDivisors hP
    have hb : 1 ≤ (normalizedFactors Q).count P :=
      Multiset.one_le_count_iff_mem.2 (mem_primeDivisors.1 hP)
    have h1 : Q ^ 2 ∣ R * ((Y - Y₀) * (Y + Y₀)) := by
      have := dvd_sub (hU Y hY).2 (hU Y₀ hY₀).2
      rwa [show R * Y ^ 2 - E - (R * Y₀ ^ 2 - E) = R * ((Y - Y₀) * (Y + Y₀)) by ring] at this
    have hPQ : P ^ (normalizedFactors Q).count P ∣ Q := by
      conv_rhs => rw [monic_prod_count hQ]
      exact Finset.dvd_prod_of_mem _ hP
    have h2 : P ^ (2 * (normalizedFactors Q).count P) ∣ R * ((Y - Y₀) * (Y + Y₀)) := by
      refine dvd_trans ?_ h1
      rw [mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd hPQ 2
    have h3 := pow_dvd_of_squarefree hPi.prime hR hb h2
    rw [show 2 * (normalizedFactors Q).count P - 1 =
      ((normalizedFactors Q).count P - 1) + ((normalizedFactors Q).count P - 1) + 1 by omega] at h3
    rcases pow_dvd_mul_split hPi.prime _ _ h3 with h4 | h4
    · left; rwa [Nat.sub_add_cancel hb] at h4
    · right; rwa [Nat.sub_add_cancel hb] at h4
  let σ : F[X] → (primeDivisors Q → Bool) :=
    fun Y P => decide (P.1 ^ (normalizedFactors Q).count P.1 ∣ Y - Y₀)
  have hσ : ∀ Y (P : primeDivisors Q), σ Y P = decide (P.1 ^ (normalizedFactors Q).count P.1 ∣ Y - Y₀) :=
    fun _ _ => rfl
  have hmaps : ∀ Y ∈ U, σ Y ∈ (Finset.univ : Finset (primeDivisors Q → Bool)) := fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc _ ≤ ∑ _ε ∈ (Finset.univ : Finset (primeDivisors Q → Bool)), Fintype.card F ^ (e - Q.natDegree + 1) :=
        Finset.sum_le_sum fun ε _ => by
          refine card_le_of_congr hQ _ e (fun Y hY => (hU Y (Finset.mem_filter.1 hY).1).1) ?_
          intro Y hY Y' hY'
          obtain ⟨hYU, hYε⟩ := Finset.mem_filter.1 hY
          obtain ⟨hY'U, hY'ε⟩ := Finset.mem_filter.1 hY'
          apply dvd_of_forall_pow_dvd hQ
          intro P hP
          have hPP : σ Y ⟨P, hP⟩ = σ Y' ⟨P, hP⟩ := by rw [hYε, hY'ε]
          rw [hσ, hσ, decide_eq_decide] at hPP
          by_cases h1 : P ^ (normalizedFactors Q).count P ∣ Y - Y₀
          · have := dvd_sub h1 (hPP.1 h1)
            rwa [show Y - Y₀ - (Y' - Y₀) = Y - Y' by ring] at this
          · have h2 : ¬ P ^ (normalizedFactors Q).count P ∣ Y' - Y₀ := fun h => h1 (hPP.2 h)
            have := dvd_sub ((key Y hYU P hP).resolve_left h1) ((key Y' hY'U P hP).resolve_left h2)
            rwa [show Y + Y₀ - (Y' + Y₀) = Y - Y' by ring] at this
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, smul_eq_mul]

/-! ## The decomposition `D = λ A G Y²` -/

open Classical in
/-- The primes of odd exponent in `D`. -/
def oddPr (D : F[X]) : Finset F[X] :=
  (primeDivisors D).filter fun P => Odd ((normalizedFactors D).count P)

open Classical in
/-- `A(D)`: the product of the primes outside `Z` of odd exponent in `D`. -/
def oddOut (Z : Finset F[X]) (D : F[X]) : F[X] := ∏ P ∈ (oddPr D).filter (· ∉ Z), P

open Classical in
/-- The primes in `Z` of odd exponent in `D` (their product is `G`). -/
def oddIn (Z : Finset F[X]) (D : F[X]) : Finset F[X] := (oddPr D).filter (· ∈ Z)

open Classical in
/-- `deg A(D)`. -/
def degOdd (Z : Finset F[X]) (D : F[X]) : ℕ := ∑ P ∈ (oddPr D).filter (· ∉ Z), P.natDegree

/-- `Y(D) = Π P^{⌊e_P/2⌋}`. -/
def sqPart (D : F[X]) : F[X] := ∏ P ∈ primeDivisors D, P ^ ((normalizedFactors D).count P / 2)

theorem mem_oddPr {D P : F[X]} (h : P ∈ oddPr D) : P ∈ primeDivisors D := by
  classical
  unfold oddPr at h; exact (Finset.mem_filter.1 h).1

theorem oddOut_mul_oddIn (Z : Finset F[X]) (D : F[X]) :
    oddOut Z D * ∏ P ∈ oddIn Z D, P = ∏ P ∈ oddPr D, P := by
  classical
  unfold oddOut oddIn
  exact (mul_comm _ _).trans (Finset.prod_filter_mul_prod_filter_not (oddPr D) (· ∈ Z) (fun P => P))

theorem oddOut_monic (Z : Finset F[X]) (D : F[X]) : (oddOut Z D).Monic := by
  classical
  unfold oddOut
  exact monic_prod_of_monic _ _ fun P hP =>
    (monic_irreducible_of_mem_primeDivisors (mem_oddPr (Finset.mem_filter.1 hP).1)).1

theorem natDegree_oddOut (Z : Finset F[X]) (D : F[X]) : (oddOut Z D).natDegree = degOdd Z D := by
  classical
  unfold oddOut degOdd
  exact natDegree_prod_of_monic _ _ fun P hP =>
    (monic_irreducible_of_mem_primeDivisors (mem_oddPr (Finset.mem_filter.1 hP).1)).1

theorem prod_nf_eq (D : F[X]) : (normalizedFactors D).prod = (∏ P ∈ oddPr D, P) * sqPart D ^ 2 := by
  classical
  rw [Finset.prod_multiset_count]
  unfold oddPr sqPart primeDivisors
  rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [← pow_mul]
  split_ifs with hodd
  · obtain ⟨m, hm⟩ := hodd
    rw [hm, ← pow_succ']
    congr 1; omega
  · rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, hm⟩ := hodd
    rw [one_mul, hm]
    congr 1; omega

/-- **`D = λ · (A · G) · Y²`**. -/
theorem decomp {D : F[X]} (hD : D ≠ 0) (Z : Finset F[X]) :
    D = C D.leadingCoeff * (oddOut Z D * ∏ P ∈ oddIn Z D, P) * sqPart D ^ 2 := by
  conv_lhs => rw [eq_C_mul_prod_nf hD]
  rw [prod_nf_eq, oddOut_mul_oddIn]
  ring

theorem squarefree_prod_primes (S : Finset F[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    Squarefree (∏ P ∈ S, P) := by
  have h0 : (∏ P ∈ S, P) ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => (hS P hP).2.ne_zero
  rw [squarefree_iff_nodup_normalizedFactors h0]
  have e : (∏ P ∈ S, P) = S.val.prod := (Finset.prod_val S).symm
  rw [e, normalizedFactors_prod_eq _ fun P hP => (hS P hP).2,
    Multiset.map_congr rfl fun P hP => (hS P hP).1.normalize_eq_self, Multiset.map_id']
  exact S.nodup

theorem squarefree_C_mul {c : F} (hc : c ≠ 0) {X : F[X]} (hX : Squarefree X) : Squarefree (C c * X) := by
  intro y hy
  apply hX y
  have e : C c⁻¹ * (C c * X) = X := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [← e]; exact dvd_mul_of_dvd_right hy _

/-- `λ A G` is squarefree. -/
theorem squarefree_oddPart {D : F[X]} (hD : D ≠ 0) (Z : Finset F[X]) :
    Squarefree (C D.leadingCoeff * (oddOut Z D * ∏ P ∈ oddIn Z D, P)) := by
  rw [oddOut_mul_oddIn]
  exact squarefree_C_mul (leadingCoeff_ne_zero.2 hD)
    (squarefree_prod_primes _ fun P hP => monic_irreducible_of_mem_primeDivisors (mem_oddPr hP))

theorem oddOut_dvd {D : F[X]} (hD : D ≠ 0) (Z : Finset F[X]) : oddOut Z D ∣ D := by
  conv_rhs => rw [decomp hD Z]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_mul_right _ _) _) _

/-! ## The sum -/

/-- `Σ q^{−deg A} ≤ L` over distinct monic `A` of degree `< L`. -/
theorem sum_inv_pow_deg_le (𝒜 : Finset F[X]) (L : ℕ) (h : ∀ A ∈ 𝒜, A.Monic ∧ A.natDegree < L) :
    ∑ A ∈ 𝒜, ((Fintype.card F : ℝ)⁻¹) ^ A.natDegree ≤ L := by
  classical
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_comp (fun ν : ℕ => ((Fintype.card F : ℝ)⁻¹) ^ ν) Polynomial.natDegree]
  calc _ ≤ ∑ _ν ∈ 𝒜.image natDegree, (1 : ℝ) := Finset.sum_le_sum fun ν _ => by
          rw [nsmul_eq_mul]
          have hinj : Set.InjOn (fun A : F[X] => fun i : Fin ν => A.coeff i)
              (𝒜.filter (fun A => A.natDegree = ν)) := by
            intro A hA A' hA' hAA
            obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hA
            obtain ⟨hA1', hA2'⟩ := Finset.mem_filter.1 hA'
            rw [← monicOf_of_coeff (h A hA1).1 hA2, ← monicOf_of_coeff (h A' hA1').1 hA2']
            exact congrArg (monicOf ν) hAA
          have hc := Finset.card_le_card_of_injOn _ (fun A _ => Finset.mem_univ _) hinj
          have hc' : ((𝒜.filter (fun A => A.natDegree = ν)).card : ℝ) ≤ (Fintype.card F : ℝ) ^ ν := by
            calc ((𝒜.filter (fun A => A.natDegree = ν)).card : ℝ)
                ≤ ((Finset.univ : Finset (Fin ν → F)).card : ℝ) := by exact_mod_cast hc
              _ = (Fintype.card F : ℝ) ^ ν := by
                  rw [card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
          calc ((𝒜.filter (fun A => A.natDegree = ν)).card : ℝ) * ((Fintype.card F : ℝ)⁻¹) ^ ν
              ≤ (Fintype.card F : ℝ) ^ ν * ((Fintype.card F : ℝ)⁻¹) ^ ν :=
                mul_le_mul_of_nonneg_right hc' (by positivity)
            _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
    _ = ((𝒜.image natDegree).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ L := by
        have hsub : 𝒜.image natDegree ⊆ range L := fun ν hν => by
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hν
          exact mem_range.2 (h A hA).2
        exact_mod_cast (card_le_card hsub).trans (card_range L).le

/-- **The count** (c5): for `D` nonzero of degree `< L` with `Q² ∣ D − E`,
`Σ_D q^{−deg A(D)} ≤ L · q · 2^{|Z|} · 2^{ω(Q)} · q^{(L−1)/2 − deg Q + 1}`. -/
theorem sum_degOdd_le {Q E : F[X]} (hQ : Q.Monic) (Z : Finset F[X]) (L : ℕ) (T : Finset F[X])
    (hT : ∀ D ∈ T, D ≠ 0 ∧ D.natDegree < L ∧ Q ^ 2 ∣ D - E) :
    ∑ D ∈ T, ((Fintype.card F : ℝ)⁻¹) ^ degOdd Z D ≤
      L * ((Fintype.card F : ℝ) * 2 ^ Z.card * (2 ^ (primeDivisors Q).card *
        (Fintype.card F : ℝ) ^ ((L - 1) / 2 - Q.natDegree + 1))) := by
  classical
  have hfib : ∀ A : F[X], (T.filter (fun D => oddOut Z D = A)).card ≤
      Fintype.card F * 2 ^ Z.card *
        (2 ^ (primeDivisors Q).card * Fintype.card F ^ ((L - 1) / 2 - Q.natDegree + 1)) := by
    intro A
    have hmaps : ∀ D ∈ T.filter (fun D => oddOut Z D = A),
        (D.leadingCoeff, oddIn Z D) ∈ (Finset.univ : Finset F) ×ˢ Z.powerset := by
      intro D _
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powerset]
      unfold oddIn
      exact fun P hP => (Finset.mem_filter.1 hP).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc _ ≤ ∑ _x ∈ (Finset.univ : Finset F) ×ˢ Z.powerset,
          2 ^ (primeDivisors Q).card * Fintype.card F ^ ((L - 1) / 2 - Q.natDegree + 1) :=
          Finset.sum_le_sum fun x _ => ?_
      _ = _ := by rw [sum_const, card_product, card_univ, card_powerset, smul_eq_mul]
    have hmem : ∀ D ∈ (T.filter (fun D => oddOut Z D = A)).filter
        (fun D => (D.leadingCoeff, oddIn Z D) = x),
        D ∈ T ∧ oddOut Z D = A ∧ D.leadingCoeff = x.1 ∧ oddIn Z D = x.2 := by
      intro D hD
      simp only [Finset.mem_filter, Prod.ext_iff] at hD
      exact ⟨hD.1.1, hD.1.2, hD.2.1, hD.2.2⟩
    rcases ((T.filter (fun D => oddOut Z D = A)).filter
        (fun D => (D.leadingCoeff, oddIn Z D) = x)).eq_empty_or_nonempty with h0 | ⟨D₀, hD₀⟩
    · rw [h0]; simp
    have hDR : ∀ D ∈ (T.filter (fun D => oddOut Z D = A)).filter
        (fun D => (D.leadingCoeff, oddIn Z D) = x),
        D = C x.1 * (A * ∏ P ∈ x.2, P) * sqPart D ^ 2 := by
      intro D hD
      obtain ⟨hDT, hA, hl, hS⟩ := hmem D hD
      conv_lhs => rw [decomp (hT D hDT).1 Z]
      rw [hA, hl, hS]
    have hRsq : Squarefree (C x.1 * (A * ∏ P ∈ x.2, P)) := by
      obtain ⟨hDT, hA, hl, hS⟩ := hmem D₀ hD₀
      have := squarefree_oddPart (hT D₀ hDT).1 Z
      rwa [hA, hl, hS] at this
    have hinj : Set.InjOn (sqPart : F[X] → F[X]) ((T.filter (fun D => oddOut Z D = A)).filter
        (fun D => (D.leadingCoeff, oddIn Z D) = x)) := by
      intro D hD D' hD' h
      rw [hDR D hD, hDR D' hD', h]
    rw [← Finset.card_image_of_injOn hinj]
    refine card_Y_le (E := E) hQ hRsq _ ((L - 1) / 2) ?_
    intro Y hY
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨hDT, -, -, -⟩ := hmem D hD
    obtain ⟨hD0, hDL, hDE⟩ := hT D hDT
    refine ⟨?_, ?_⟩
    · have hY0 : sqPart D ≠ 0 := by
        intro h; apply hD0; rw [hDR D hD, h]; ring
      have := congrArg natDegree (hDR D hD)
      rw [natDegree_mul hRsq.ne_zero (pow_ne_zero 2 hY0), natDegree_pow] at this
      omega
    · rw [← hDR D hD]; exact hDE
  -- the sum over `A`
  set YB : ℕ := Fintype.card F * 2 ^ Z.card *
    (2 ^ (primeDivisors Q).card * Fintype.card F ^ ((L - 1) / 2 - Q.natDegree + 1)) with hYB
  have e1 : ∑ D ∈ T, ((Fintype.card F : ℝ)⁻¹) ^ degOdd Z D =
      ∑ D ∈ T, ((Fintype.card F : ℝ)⁻¹) ^ (oddOut Z D).natDegree :=
    Finset.sum_congr rfl fun D _ => by rw [natDegree_oddOut]
  rw [e1, Finset.sum_comp (fun B : F[X] => ((Fintype.card F : ℝ)⁻¹) ^ B.natDegree) (oddOut Z)]
  calc _ ≤ ∑ B ∈ T.image (oddOut Z), (YB : ℝ) * ((Fintype.card F : ℝ)⁻¹) ^ B.natDegree :=
        Finset.sum_le_sum fun B _ => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib B) (by positivity)
    _ = (YB : ℝ) * ∑ B ∈ T.image (oddOut Z), ((Fintype.card F : ℝ)⁻¹) ^ B.natDegree := by rw [mul_sum]
    _ ≤ (YB : ℝ) * L := by
        refine mul_le_mul_of_nonneg_left (sum_inv_pow_deg_le _ L fun B hB => ?_) (Nat.cast_nonneg _)
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hB
        obtain ⟨hD0, hDL, -⟩ := hT D hD
        exact ⟨oddOut_monic Z D, (natDegree_le_of_dvd (oddOut_dvd hD0 Z) hD0).trans_lt hDL⟩
    _ = _ := by rw [hYB]; push_cast; ring

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.card_Y_le
#print axioms RH.TwinEveryDegree.decomp
#print axioms RH.TwinEveryDegree.sum_degOdd_le
