import Vendor.Whole.Dec31.ThermalFlow.Thermal
import Vendor.Whole.Dec12.VonKoch.NFZeta
import Vendor.Whole.Jan02.NightQuantum.CyclotomicResidue

/-!
# The warm gas of the ideals of a number field

Give each ideal `I ≠ 0` of a number field `K` the energy `log N(I)`. For `K = ℚ` the ideals are the numbers `1, 2, 3, …`, and this is the gas of the primes, `RH.FrontPage.primes_warm`.

* **`warm_iff`**: the gas can be warm exactly for `β > 1`, for every field.
* **`part_eq_zeta`**: its partition function is `ζ_K(β)`.
* **`freezes`**: as `β` comes down to 1, `(β − 1)` times the partition function goes to the class number formula, `2^{r₁}(2π)^{r₂} R h/(w √|D|)`.
* **`over_numbers`**: so against the gas of the numbers the field has only a finite factor more, the same number; and **`over_numbers_prime`**: for `ℚ(ζ_p)` it is `∏_{χ ≠ 1} L(1, χ)` (`RH.NightQuantum.CyclotomicResidue.residue_prime`).

Item 6 of `dag/plans/2027-01-01_gas_charge_number_field_latches_todo.md`. The energies, their weights and the partition function are those of `RH.ThermalFlow` (`wt`, `part`).

**What it teaches.** All number fields break down at one temperature, and there is one number that tells them apart there. In it are the class number and the regulator.

**Triviality check.** The partition function is `ζ_K` by the definition of `ζ_K`, and the limit is Mathlib's class number formula. What is proved here is that the gas is not warm at `β = 1`: if it were, the residue would be 0.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.WarmIdeals

open NumberField Filter Topology RH.ThermalFlow

variable (K : Type) [Field K] [NumberField K]

/-- The ideals that are not zero. -/
abbrev Ideals := {I : Ideal (𝓞 K) // I ≠ ⊥}

/-- **The energy of an ideal** is the logarithm of its norm. -/
def energy (I : Ideals K) : ℝ := Real.log (Ideal.absNorm I.1)

/-- The number of ideals of norm `n`. -/
def count (n : ℕ) : ℂ := (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)

variable {K}

theorem norm_pos (I : Ideals K) : 0 < Ideal.absNorm I.1 := Nat.pos_of_ne_zero fun h => I.2 (Ideal.absNorm_eq_zero_iff.1 h)

theorem energy_nonneg (I : Ideals K) : 0 ≤ energy K I := Real.log_natCast_nonneg _

theorem wt_energy (β : ℝ) (I : Ideals K) : wt (energy K) β I = (Ideal.absNorm I.1 : ℝ) ^ (-β) := by
  rw [wt, energy, Real.rpow_def_of_pos (by exact_mod_cast norm_pos I)]; congr 1; ring

instance fibre_finite (n : ℕ) : Finite {I : Ideals K // Ideal.absNorm I.1 = n} := by
  have h := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
  exact Finite.of_injective (fun I : {I : Ideals K // Ideal.absNorm I.1 = n} => (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) | Ideal.absNorm I = n})) fun I J h => by
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext this)

/-- The ideals of one norm together give one term of `ζ_K`. -/
theorem fibre_sum (β : ℝ) (n : ℕ) : ((∑' I : {I : Ideals K // Ideal.absNorm I.1 = n}, wt (energy K) β I.1 : ℝ) : ℂ) = LSeries.term (count K) β n := by
  have e : ∀ I : {I : Ideals K // Ideal.absNorm I.1 = n}, wt (energy K) β I.1 = (n : ℝ) ^ (-β) := fun I => by rw [wt_energy, I.2]
  simp only [e, tsum_const, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty {I : Ideals K // Ideal.absNorm I.1 = 0} := ⟨fun I => (norm_pos I.1).ne' I.2⟩
    rw [Nat.card_of_isEmpty, LSeries.term_zero]; simp
  · have c : Nat.card {I : Ideals K // Ideal.absNorm I.1 = n} = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      Nat.card_congr ⟨fun I => ⟨I.1.1, I.2⟩, fun I => ⟨⟨I.1, fun h => hn (by rw [← I.2, h, Ideal.absNorm_bot])⟩, I.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [c, LSeries.term_of_ne_zero hn, count, Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rw [div_eq_mul_inv]

theorem summable_iff (β : ℝ) : Summable (wt (energy K) β) ↔ LSeriesSummable (count K) β := by
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideals K => Ideal.absNorm I.1).summable_iff,
    summable_sigma_of_nonneg (f := wt (energy K) β ∘ Equiv.sigmaFiberEquiv fun I : Ideals K => Ideal.absNorm I.1) fun x => (wt_pos (energy K) β _).le]
  have f : ∀ n, Summable fun I : {I : Ideals K // Ideal.absNorm I.1 = n} => (wt (energy K) β ∘ Equiv.sigmaFiberEquiv fun I : Ideals K => Ideal.absNorm I.1) ⟨n, I⟩ := fun n => Summable.of_finite
  rw [LSeriesSummable, ← funext (fibre_sum (K := K) β), Complex.summable_ofReal]
  exact ⟨fun h => h.2, fun h => ⟨f, h⟩⟩

/-- **The partition function of the ideals is `ζ_K`.** -/
theorem part_eq_zeta {β : ℝ} (hβ : 1 < β) : ((part (energy K) β : ℝ) : ℂ) = dedekindZeta K β := by
  have hs : Summable (wt (energy K) β) := (summable_iff β).2 (RH.NFZeta.LSeriesSummable_idealCount K (by simpa using hβ))
  have h1 : part (energy K) β = ∑' n : ℕ, ∑' I : {I : Ideals K // Ideal.absNorm I.1 = n}, wt (energy K) β I.1 := by
    rw [part, ← (Equiv.sigmaFiberEquiv fun I : Ideals K => Ideal.absNorm I.1).tsum_eq]
    exact ((Equiv.sigmaFiberEquiv fun I : Ideals K => Ideal.absNorm I.1).summable_iff.2 hs).tsum_sigma
  rw [h1, Complex.ofReal_tsum]
  simp only [fibre_sum]
  rfl

/-- **At the last temperature** the partition function grows at the rate of the class number formula. -/
theorem freezes : Tendsto (fun β : ℝ => (β - 1) * part (energy K) β) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  rw [Complex.ofReal_re] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [Function.comp_apply, ← part_eq_zeta hβ, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The gas of the ideals can be warm exactly for `β > 1`**, for every number field. -/
theorem warm_iff (β : ℝ) : Summable (wt (energy K) β) ↔ 1 < β := by
  refine ⟨fun h => ?_, fun h => (summable_iff β).2 (RH.NFZeta.LSeriesSummable_idealCount K (by simpa using h))⟩
  by_contra hβ
  have le : ∀ {a b : ℝ}, a ≤ b → ∀ I : Ideals K, wt (energy K) b I ≤ wt (energy K) a I := fun hab I =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hab (energy_nonneg I)))
  have h1 : Summable (wt (energy K) 1) := h.of_nonneg_of_le (fun I => (wt_pos _ _ _).le) (le (not_lt.1 hβ))
  have z : Tendsto (fun t : ℝ => (t - 1) * part (energy K) 1) (𝓝[>] 1) (𝓝 0) := by
    have c : Continuous fun t : ℝ => (t - 1) * part (energy K) 1 := by fun_prop
    have := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    rwa [sub_self, zero_mul] at this
  have up : dedekindZeta_residue K ≤ 0 := by
    refine le_of_tendsto_of_tendsto freezes z ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 1 < t := ht
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact (h1.of_nonneg_of_le (fun I => (wt_pos _ _ _).le) (le ht'.le)).tsum_le_tsum (le ht'.le) h1
  exact absurd (dedekindZeta_residue_pos K) (not_lt.2 up)

/-- **Against the gas of the numbers a field has one finite factor more**, and it is the class number formula. -/
theorem over_numbers : Tendsto (fun β : ℝ => ((part (energy K) β : ℝ) : ℂ) / riemannZeta β) (𝓝[>] 1) (𝓝 ((dedekindZeta_residue K : ℝ) : ℂ)) := by
  have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).div (riemannZeta_residue_one.comp CyclotomicResidue.to_one) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have n : (β : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (Complex.ofReal_ne_one.2 (ne_of_gt hβ))
  rw [part_eq_zeta hβ]
  exact mul_div_mul_left _ _ n

/-- **For `ℚ(ζ_p)` the factor is `∏_{χ ≠ 1} L(1, χ)`**, one number for each charge. -/
theorem over_numbers_prime (p : ℕ) [Fact p.Prime] [NeZero p] :
    Tendsto (fun β : ℝ => ((part (energy (CyclotomicField p ℚ)) β : ℝ) : ℂ) / riemannZeta β) (𝓝[>] 1)
      (𝓝 (∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.LFunction 1)) := by
  rw [← CyclotomicResidue.residue_prime p]; exact over_numbers

end RH.NightQuantum.WarmIdeals

#print axioms RH.NightQuantum.WarmIdeals.warm_iff
#print axioms RH.NightQuantum.WarmIdeals.part_eq_zeta
#print axioms RH.NightQuantum.WarmIdeals.freezes
#print axioms RH.NightQuantum.WarmIdeals.over_numbers
#print axioms RH.NightQuantum.WarmIdeals.over_numbers_prime
