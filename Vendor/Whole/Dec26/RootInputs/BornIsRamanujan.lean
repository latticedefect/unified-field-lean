import Vendor.Whole.Dec25.ColeyProblems.RamanujanBianchi

/-!
# Born positivity at every rung is Ramanujan–Petersson, not the Langlands lift

Tom, 2026-12-26: "do we need langlands as an open".

The tree's door to `RamanujanPetersson` through the symmetric powers is `RH.ColeyProblems.rp_of_symPowBorn`
(`Vendor/Whole/Dec25/ColeyProblems/RamanujanBianchi.lean`): `(∀ k, SymPowBorn k) → RamanujanPetersson`, Langlands' argument.
`SymPowBorn k` asks of every odd Hecke wave a sequence `A` with `A(p^e) = h_e(α^k, α^{k−1}β, …, β^k)` at every prime and
`∑ |A(n)|² n^{−σ}` convergent for `σ > 1`. Its docstring reads its content for `k ≥ 2` as the existence of the `GL(k + 1)` state,
the symmetric-power lift. As written it asks less: `A` is pinned only at prime powers, and nothing asks it to be multiplicative or
to come from a form on `GL(k + 1)`.

* **`symPowBorn_of_rp`**: `RamanujanPetersson → SymPowBorn k` for every `k`. Take `A` equal to `h_e` of the unit-circle Satake pair at
  `p^e` and `0` off the prime powers (`bornSeq`). On the unit circle `|h_e| ≤ (e + 1)^{k+1}` (`norm_symPowCoef_le`: each of its
  monomials has modulus `1`, and there are at most `(e + 1)^{k+1}` of them), and `(e + 1)^m ≤ C 2^{δe} ≤ C (p^e)^δ`, so the series
  is dominated by `∑ n^{−(σ+1)/2}`.
* **`rp_iff_symPowBorn`**: `RamanujanPetersson ↔ ∀ k, SymPowBorn k`. The door is the input restated. It is not Langlands, and it
  is not a statement the root needs beside `RamanujanPetersson`.

Also: `symPowCoef_zero` (`h_0 = 1`), `symPowCoef_swap` (`h_e` is symmetric in the pair), `satake_pair_eq` (two pairs with the same
sum and product `1` agree up to order).

Used by name: `SymPowBorn`, `symPowCoef`, `rp_of_symPowBorn` (`RamanujanBianchi.lean`); `RamanujanPetersson`
(`WaveRamanujan/Door.lean`); `norm_satake_of_sq_le` (`Dec22/HartnollAdelic/SymPowerDoor.lean`).

**Triviality check.** `symPowBorn_of_rp` is not the definition unfolded: it builds the sequence and bounds its series with the
Ramanujan bound at every prime at once. It shows that `SymPowBorn k`, as stated, has no content beyond the Satake parameters at
each prime: a true symmetric-power lift would also make `A` multiplicative with a functional equation, and nothing in
`SymPowBorn` asks that.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open RH.BilliardBound Filter Topology

/-! ## 1. The symmetric-power coefficients -/

/-- `h_0 = 1`. -/
theorem symPowCoef_zero {R : Type*} [CommSemiring R] (α β : R) (k : ℕ) : symPowCoef α β k 0 = 1 := by
  unfold symPowCoef
  rw [Finset.Nat.antidiagonalTuple_zero_right]
  simp

/-- `h_e` is symmetric in the Satake pair. -/
theorem symPowCoef_swap {R : Type*} [CommSemiring R] (α β : R) (k e : ℕ) :
    symPowCoef β α k e = symPowCoef α β k e := by
  unfold symPowCoef
  refine Finset.sum_nbij' (fun t => t ∘ Fin.rev) (fun t => t ∘ Fin.rev) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.Nat.mem_antidiagonalTuple] at ht ⊢
    rw [← ht]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  · intro t ht
    simp only [Finset.Nat.mem_antidiagonalTuple] at ht ⊢
    rw [← ht]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  · intro t _
    funext i
    simp
  · intro t _
    funext i
    simp
  · intro t _
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.1 i.2
    have hr : ((Fin.revPerm i : Fin (k + 1)) : ℕ) = k - i := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] at hr ⊢
    rw [hr, Nat.sub_sub_self hi, mul_comm]

/-- On the unit circle `|h_e| ≤ (e + 1)^{k+1}`. -/
theorem norm_symPowCoef_le {α β : ℂ} (ha : ‖α‖ = 1) (hb : ‖β‖ = 1) (k e : ℕ) :
    ‖symPowCoef α β k e‖ ≤ ((e + 1 : ℕ) : ℝ) ^ (k + 1) := by
  unfold symPowCoef
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ t ∈ Finset.Nat.antidiagonalTuple (k + 1) e,
      ‖∏ i : Fin (k + 1), (α ^ (k - (i : ℕ)) * β ^ (i : ℕ)) ^ t i‖ = 1 := by
    intro t _
    simp [norm_prod, norm_pow, ha, hb]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : Finset.Nat.antidiagonalTuple (k + 1) e ⊆ Fintype.piFinset fun _ : Fin (k + 1) => Finset.range (e + 1) := by
    intro t ht
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    rw [Finset.Nat.mem_antidiagonalTuple] at ht
    rw [← ht]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have := Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-! ## 2. The Satake pair -/

/-- Two pairs with the same sum and product `1` agree up to order. -/
theorem satake_pair_eq {μ α β α' β' : ℂ} (hs : α + β = μ) (hm : α * β = 1) (hs' : α' + β' = μ) (hm' : α' * β' = 1) :
    (α' = α ∧ β' = β) ∨ (α' = β ∧ β' = α) := by
  have key : (α' - α) * (α' - β) = 0 := by
    have hb' : β' = μ - α' := by rw [← hs']; ring
    rw [hb'] at hm'
    have e : (α' - α) * (α' - β) = α' ^ 2 - α' * (α + β) + α * β := by ring
    rw [e, hs, hm]
    linear_combination -hm'
  rcases mul_eq_zero.1 key with h | h
  · have ha : α' = α := sub_eq_zero.1 h
    exact Or.inl ⟨ha, by linear_combination hs' - hs - ha⟩
  · have ha : α' = β := sub_eq_zero.1 h
    exact Or.inr ⟨ha, by linear_combination hs' - hs - ha⟩

/-- The Satake parameter `μ/2 + i√(1 − μ²/4)`. -/
def satakeA (μ : ℝ) : ℂ := ⟨μ / 2, √(1 - μ ^ 2 / 4)⟩

/-- The Satake parameter `μ/2 − i√(1 − μ²/4)`. -/
def satakeB (μ : ℝ) : ℂ := ⟨μ / 2, -√(1 - μ ^ 2 / 4)⟩

theorem satake_add (μ : ℝ) : satakeA μ + satakeB μ = (μ : ℂ) := by
  apply Complex.ext <;> simp [satakeA, satakeB]

theorem satake_mul {μ : ℝ} (h : μ ^ 2 ≤ 4) : satakeA μ * satakeB μ = 1 := by
  have hs := Real.mul_self_sqrt (show 0 ≤ 1 - μ ^ 2 / 4 by linarith)
  apply Complex.ext
  · simp only [satakeA, satakeB, Complex.mul_re, Complex.one_re]
    nlinarith
  · simp only [satakeA, satakeB, Complex.mul_im, Complex.one_im]
    ring

/-! ## 3. The sequence and its Rankin–Selberg series -/

/-- The normalised parameter `λ_p/√p` of the wave at `p`. -/
def waveMu (lam : ℕ → ℂ) (p : ℕ) : ℝ := (lam p).re / √(p : ℝ)

open Classical in
/-- **The sequence of `SymPowBorn k`**: `1` at `1`, `h_e` of the unit-circle Satake pair at `p^e`, `0` elsewhere. -/
def bornSeq (lam : ℕ → ℂ) (k n : ℕ) : ℂ :=
  if n = 1 then 1 else if IsPrimePow n then
    symPowCoef (satakeA (waveMu lam n.minFac)) (satakeB (waveMu lam n.minFac)) k (n.factorization n.minFac)
  else 0

theorem bornSeq_prime_pow (lam : ℕ → ℂ) (k : ℕ) {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    bornSeq lam k (p ^ e) = symPowCoef (satakeA (waveMu lam p)) (satakeB (waveMu lam p)) k e := by
  have h1 : p ^ e ≠ 1 := (Nat.one_lt_pow he hp.one_lt).ne'
  have h2 : IsPrimePow (p ^ e) := ⟨p, e, hp.prime, Nat.pos_of_ne_zero he, rfl⟩
  rw [bornSeq, if_neg h1, if_pos h2, Nat.Prime.pow_minFac hp he, hp.factorization_pow, Finsupp.single_eq_same]

/-- The Ramanujan bound makes `μ_p² ≤ 4`. -/
theorem waveMu_sq_le {lam : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hR : (lam p).re ^ 2 ≤ 4 * p) : waveMu lam p ^ 2 ≤ 4 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [waveMu, div_pow, Real.sq_sqrt hp0.le, div_le_iff₀ hp0]
  linarith

/-- A power of `e + 1` is at most a multiple of `2^{δe}`. -/
theorem exists_pow_le_two_rpow (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) ^ m ≤ C * (2 : ℝ) ^ (δ * e) := by
  set r : ℝ := (2 : ℝ) ^ δ with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hδ
  have hr0 : 0 < r := by linarith
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt m hr1).comp (tendsto_add_atTop_nat 1)
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max B 1 * r, by positivity, fun e => ?_⟩
  have hBe : ((e + 1 : ℕ) : ℝ) ^ m / r ^ (e + 1) ≤ max B 1 := (hB ⟨e, rfl⟩).trans (le_max_left _ _)
  have hpow : r ^ (e + 1) = r * (2 : ℝ) ^ (δ * e) := by
    rw [pow_succ, mul_comm, hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [div_le_iff₀ (by positivity), hpow] at hBe
  linarith

/-- **The Rankin–Selberg series of `bornSeq` converges for `σ > 1`**, under the Ramanujan bound. -/
theorem bornSeq_summable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hRP : RH.GravityLaw.WaveRamanujan.RamanujanPetersson)
    (h : HeckeWave ψ s lam) (k : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ => ‖bornSeq lam k n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
  obtain ⟨C, hC, hCe⟩ := exists_pow_le_two_rpow (2 * (k + 1)) (show 0 < (σ - 1) / 2 by linarith)
  have hmain : ∀ n : ℕ, ‖bornSeq lam k n‖ ^ 2 * (n : ℝ) ^ (-σ) ≤ (C + 1) * (n : ℝ) ^ (-((σ + 1) / 2)) := by
    intro n
    have hR0 : 0 ≤ (C + 1) * (n : ℝ) ^ (-((σ + 1) / 2)) := by positivity
    by_cases h1 : n = 1
    · subst h1
      simp [bornSeq]
      linarith
    by_cases h2 : IsPrimePow n
    · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).1 h2
      have he0 : e ≠ 0 := he.ne'
      rw [bornSeq_prime_pow lam k hp he0]
      have hμ := waveMu_sq_le hp (hRP ψ s lam h p hp)
      obtain ⟨ha, hb⟩ := norm_satake_of_sq_le (satake_add _) (satake_mul hμ) hμ
      have hnorm := norm_symPowCoef_le ha hb k e
      have hn0 : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos e
      have hsq : ‖symPowCoef (satakeA (waveMu lam p)) (satakeB (waveMu lam p)) k e‖ ^ 2 ≤ C * (2 : ℝ) ^ ((σ - 1) / 2 * e) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
        rw [← pow_mul, mul_comm (k + 1) 2]
        exact hCe e
      have h2e : (2 : ℝ) ^ ((σ - 1) / 2 * e) ≤ ((p ^ e : ℕ) : ℝ) ^ ((σ - 1) / 2) := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, Nat.cast_pow]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by exact_mod_cast hp.pos.le),
          mul_comm]
        exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) (by positivity)
      calc ‖symPowCoef (satakeA (waveMu lam p)) (satakeB (waveMu lam p)) k e‖ ^ 2 * ((p ^ e : ℕ) : ℝ) ^ (-σ)
          ≤ C * ((p ^ e : ℕ) : ℝ) ^ ((σ - 1) / 2) * ((p ^ e : ℕ) : ℝ) ^ (-σ) := by
            gcongr
            exact hsq.trans (mul_le_mul_of_nonneg_left h2e hC.le)
        _ = C * ((p ^ e : ℕ) : ℝ) ^ (-((σ + 1) / 2)) := by
            rw [mul_assoc, ← Real.rpow_add hn0]
            congr 2
            ring
        _ ≤ (C + 1) * ((p ^ e : ℕ) : ℝ) ^ (-((σ + 1) / 2)) := by
            gcongr
            linarith
    · have h0 : bornSeq lam k n = 0 := by rw [bornSeq, if_neg h1, if_neg h2]
      rw [h0, norm_zero]
      simpa using hR0
  refine Summable.of_nonneg_of_le (fun n => by positivity) hmain ?_
  exact (Real.summable_nat_rpow.2 (by linarith)).mul_left _

/-! ## 4. The door is the input -/

/-- **The Ramanujan bound gives Born positivity at every rung**, with no lift. -/
theorem symPowBorn_of_rp (hRP : RH.GravityLaw.WaveRamanujan.RamanujanPetersson) (k : ℕ) : SymPowBorn k := by
  intro ψ s lam h
  refine ⟨bornSeq lam k, fun p hp α β hs hm e => ?_, fun σ hσ => bornSeq_summable hRP h k hσ⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [bornSeq, symPowCoef_zero]
  rw [bornSeq_prime_pow lam k hp he.ne']
  have hμ := waveMu_sq_le hp (hRP ψ s lam h p hp)
  rcases satake_pair_eq (satake_add (waveMu lam p)) (satake_mul hμ) hs hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb, symPowCoef_swap]

/-- **Born positivity at every rung is exactly Ramanujan–Petersson.** -/
theorem rp_iff_symPowBorn : RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔ ∀ k, SymPowBorn k :=
  ⟨symPowBorn_of_rp, rp_of_symPowBorn⟩

end RH.ColeyProblems

#print axioms RH.ColeyProblems.symPowCoef_swap
#print axioms RH.ColeyProblems.norm_symPowCoef_le
#print axioms RH.ColeyProblems.bornSeq_summable
#print axioms RH.ColeyProblems.symPowBorn_of_rp
#print axioms RH.ColeyProblems.rp_iff_symPowBorn
