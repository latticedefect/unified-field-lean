import Vendor.Whole.Dec31.RootTriangle.EightTwentyFour
import Vendor.Whole.Dec27.PastExtremal.SupersingularSerre
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.FLT.Theorems.Thm_CuspForm_finrank_gamma0_weight_two_eq_genusFormula

/-!
# The primes at 24 are the levels with one node and no wave

Tom, 2026-12-31: "anything intesting join onto this", then "Prove it".

The network at a prime `p` has the supersingular curves in characteristic `p` as its nodes (`ModularCurve.ssPlaces p 1 K`). Its waves, apart from
the constant one, are the cusp forms of weight `2` and level `p`.

* **`waves_add_one`**: at every prime `p`, `dim S₂(Γ₀(p)) + 1 = #nodes`: one constant mode, and every other mode a wave.
* **`one_node_tfae`**: for a prime `p` these are the same: the network has one node; there is no wave; `p − 1 ∣ 12`; `p − 1 ∣ 24`; `p` is one of
  `2, 3, 5, 7, 13`, the primes of the Eisenstein series at rank 24 (`twentyfour`).
* **`first_wave`**: every other prime is at least `11`, and at `11` there are two nodes and one wave.

**Used by name.** The Fermat tree's `ModularCurve.card_eq_ssCountFormula_of_ssPlaces` (the node count, Eichler and Deuring) and
`CuspForm.finrank_gamma0_weight_two_eq_genusFormula` (the dimension), both at `2` and `3` too.

**What it teaches.** The mass of the network is `(p − 1)/12` with each node weighing one over a whole number, so one node forces `p − 1 ∣ 12`. That is von
Staudt's condition at weight `12`, rank 24. So the primes that rank 24 adds to `2, 3, 5` are the last two levels that carry the constant mode only.

**Not here.** That the operators of the network on the functions of sum zero are the Hecke operators on the cusp forms (the count is what is
joined). The symmetry groups of the one node, `24, 12, 6, 4, 2`. Any reading of `7` and `13` in physics.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace RH.RootTriangle

open ModularCurve AlgebraicCurve

theorem psi_prime {p : ℕ} (hp : p.Prime) : dedekindPsi p = p + 1 := by
  rw [dedekindPsi, hp.divisors, Finset.filter_eq_self.mpr, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos]
  intro d hd
  rcases Finset.mem_insert.1 hd with rfl | hd
  · exact squarefree_one
  · rw [Finset.mem_singleton.1 hd]; exact hp.prime.squarefree

theorem cusps_prime {p : ℕ} (hp : p.Prime) : cuspCount p = 2 := by
  rw [cuspCount, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_self hp.pos]
  simp

/-- The nodes are `(p − 1)/12 + (2 − ν₂)/4 + (2 − ν₃)/3`. -/
theorem nodes_formula (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p] [IsAlgClosed K] [DecidableEq K] :
    (Nat.card ↥(ssPlaces p 1 K) : ℚ) = ((p : ℚ) - 1) / 12 + (2 - (nuTwo p : ℚ)) / 4 + (2 - (nuThree p : ℚ)) / 3 := by
  have h := card_eq_ssCountFormula_of_ssPlaces p 1 (Nat.Prime.not_dvd_one Fact.out) K (ssPlaces_finite p 1 K).toFinset
    (fun w => Set.Finite.mem_toFinset _)
  rw [← Nat.card_eq_card_finite_toFinset] at h
  rw [h, ssCountFormula, eichlerMass, ModularCurve.dedekindPsi_one, RH.PastExtremal.TraceBound.nuTwo_one,
    RH.PastExtremal.TraceBound.nuThree_one]
  push_cast; ring

/-- **Waves and the constant mode fill the network**: `dim S₂(Γ₀(p)) + 1 = #nodes`, at every prime. -/
theorem waves_add_one (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharP K p] [IsAlgClosed K] [DecidableEq K] :
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) + 1 = Nat.card ↥(ssPlaces p 1 K) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 := CuspForm.finrank_gamma0_weight_two_eq_genusFormula p
  have h2 := nodes_formula p K
  rw [genusFormula, psi_prime hp.out, cusps_prime hp.out] at h1
  have : ((Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) : ℚ)) + 1 = Nat.card ↥(ssPlaces p 1 K) := by
    rw [h1, h2]; push_cast; ring
  exact_mod_cast this

theorem nuTwo_filter (N : ℕ) [NeZero N] :
    nuTwo N = ((@Finset.univ (ZMod N) (ZMod.fintype N)).filter fun x => x ^ 2 + 1 = 0).card :=
  Nat.subtype_card _ fun x => by simp

theorem nuThree_filter (N : ℕ) [NeZero N] :
    nuThree N = ((@Finset.univ (ZMod N) (ZMod.fintype N)).filter fun x => x ^ 2 + x + 1 = 0).card :=
  Nat.subtype_card _ fun x => by simp

theorem nuTwo_values : nuTwo 2 = 1 ∧ nuTwo 3 = 0 ∧ nuTwo 5 = 2 ∧ nuTwo 7 = 0 ∧ nuTwo 11 = 0 ∧ nuTwo 13 = 2 := by
  simp only [nuTwo_filter]
  decide +kernel

theorem nuThree_values : nuThree 2 = 0 ∧ nuThree 3 = 1 ∧ nuThree 5 = 0 ∧ nuThree 7 = 2 ∧ nuThree 11 = 0 ∧ nuThree 13 = 2 := by
  simp only [nuThree_filter]
  decide +kernel

/-- At `11` there are two nodes. -/
theorem nodes_eleven (K : Type*) [Field K] [CharP K 11] [IsAlgClosed K] [DecidableEq K] :
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    Nat.card ↥(ssPlaces 11 1 K) = 2 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h := nodes_formula 11 K
  rw [nuTwo_values.2.2.2.2.1, nuThree_values.2.2.2.2.1] at h
  have h' : (Nat.card ↥(ssPlaces 11 1 K) : ℚ) = 2 := by rw [h]; norm_num
  exact_mod_cast h'

/-- **One node, no wave, and the primes at 24 are the same condition.** -/
theorem one_node_tfae (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharP K p] [IsAlgClosed K] [DecidableEq K] :
    List.TFAE [Nat.card ↥(ssPlaces p 1 K) = 1,
      Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) = 0,
      p - 1 ∣ 12, p - 1 ∣ 24, p ∈ ({2, 3, 5, 7, 13} : Finset ℕ)] := by
  have hw := waves_add_one p K
  have hf := nodes_formula p K
  tfae_have 1 ↔ 2 := by omega
  tfae_have 3 → 4 := fun h => h.trans (by norm_num)
  tfae_have 4 → 5 := by
    intro h
    have hle := Nat.le_of_dvd (by norm_num) h
    have key : ∀ n < 26, n.Prime → n - 1 ∣ 24 → n ∈ ({2, 3, 5, 7, 13} : Finset ℕ) := by decide +kernel
    exact key p (by omega) hp.out h
  tfae_have 5 → 3 := (twentyfour.1 p hp.out).2
  tfae_have 5 → 1 := by
    intro h
    have e : (Nat.card ↥(ssPlaces p 1 K) : ℚ) = 1 := by
      rw [hf]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      obtain ⟨a2, a3, a5, a7, -, a13⟩ := nuTwo_values
      obtain ⟨b2, b3, b5, b7, -, b13⟩ := nuThree_values
      rcases h with h | h | h | h | h
      · rw [h, a2, b2]; norm_num
      · rw [h, a3, b3]; norm_num
      · rw [h, a5, b5]; norm_num
      · rw [h, a7, b7]; norm_num
      · rw [h, a13, b13]; norm_num
    exact_mod_cast e
  tfae_have 1 → 5 := by
    intro h
    rw [h] at hf
    have h2 : (nuTwo p : ℚ) ≤ 2 := by exact_mod_cast RH.PastExtremal.SupersingularSerre.nuTwo_le_two p
    have h3 : (nuThree p : ℚ) ≤ 2 := by exact_mod_cast RH.PastExtremal.SupersingularSerre.nuThree_le_two p
    have hle : (p : ℚ) ≤ 13 := by push_cast at hf; linarith
    have hle' : p ≤ 13 := by exact_mod_cast hle
    have key : ∀ n < 14, n.Prime → n ∈ ({2, 3, 5, 7, 13} : Finset ℕ) ∨ n = 11 := by decide +kernel
    rcases key p (by omega) hp.out with h5 | h11
    · exact h5
    · rw [h11, nuTwo_values.2.2.2.2.1, nuThree_values.2.2.2.2.1] at hf
      norm_num at hf
  tfae_finish

/-- **The first wave is at `11`**: a prime level with a cusp form of weight `2` is at least `11`, and at `11` there is exactly one. -/
theorem first_wave :
    (∀ p : ℕ, p.Prime → Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) ≠ 0 → 11 ≤ p) ∧
      Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 11) 2) = 1 := by
  classical
  constructor
  · intro p hp h
    haveI : Fact p.Prime := ⟨hp⟩
    have hn : p ∉ ({2, 3, 5, 7, 13} : Finset ℕ) := fun hm =>
      h (((one_node_tfae p (AlgebraicClosure (ZMod p))).out 1 4).2 hm)
    by_contra hlt
    have key : ∀ n < 11, n.Prime → n ∈ ({2, 3, 5, 7, 13} : Finset ℕ) := by decide +kernel
    exact hn (key p (by omega) hp)
  · haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h1 := waves_add_one 11 (AlgebraicClosure (ZMod 11))
    have h2 := nodes_eleven (AlgebraicClosure (ZMod 11))
    omega

end RH.RootTriangle
