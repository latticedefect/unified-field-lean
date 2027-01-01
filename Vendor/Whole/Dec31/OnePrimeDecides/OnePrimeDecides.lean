import Vendor.Whole.Dec27.PastExtremal.Root

/-!
# In the band, or exactly the vacuum: one prime decides

Mined from OpenAI's release of 31 December 2026, *Ramanujan for reductive groups* (tensor curve XXI), Theorem 1.1: a unitary representation weakly contained in automorphic `L²` is tempered at every spherical place, or `q_v` is an eigenvalue of its adjoint parameter at every one. Nothing is in between, and one place decides.

In rank two the adjoint eigenvalues are `1` and the two ratios of the roots, and the two roots are the two horizons of the state's hole (`RH.PastExtremal`).

* **`adjoint_test`**: `q` is a ratio of the horizons exactly when the hole is `±(q + 1)`: the vacuum's, up to sign.
* **`band_or_vacuum`**: on a network with the Ramanujan bound every state has its hole in the band or equal to `q + 1`, the vacuum's.
* **`one_prime_decides`**: a state of two networks on the same points with the same masses (two primes at one level) that is in the band at one is in the band at the other.
* **`every_level`**: both for the supersingular curves of every prime level, at every two primes, no hypothesis beyond the finiteness of the places.

What decides is the weighted sum of the state, which no prime enters: `0`, and the state is in the band everywhere; not `0`, and it is the vacuum everywhere.

**Checked against the trivial.** The test alone is weaker than the band: a hole strictly between `2√q` and `q + 1` passes it (`between`). That no state is there is the theorem, and for the network it is Ramanujan's bound. Nothing of the kind is known for the gauge lattice at weak coupling, where "no state in between" is what the gap says.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OnePrimeDecides

open RH.HeckeHoles RH.WaveDoors RH.PastExtremal YangMills

/-- **The adjoint test is the vacuum's hole**: for horizons `α`, `β` with product `q` and sum `h`, one is `q` times the other exactly when `h² = (q + 1)²`. -/
theorem adjoint_test {q h α β : ℂ} (hq : q ≠ 0) (hs : α + β = h) (hp : α * β = q) : (α / β = q ∨ β / α = q) ↔ h = q + 1 ∨ h = -(q + 1) := by
  have ha : α ≠ 0 := left_ne_zero_of_mul (hp ▸ hq)
  have hb : β ≠ 0 := right_ne_zero_of_mul (hp ▸ hq)
  have key : (α - q * β) * (β - q * α) = q * ((q + 1 - h) * (q + 1 + h)) := by
    rw [← hs]; linear_combination (1 + q ^ 2 + 2 * q) * hp
  rw [div_eq_iff hb, div_eq_iff ha, ← sub_eq_zero (a := α), ← sub_eq_zero (a := β), ← mul_eq_zero, key, mul_eq_zero, or_iff_right hq, mul_eq_zero]
  refine or_congr ⟨fun e => (sub_eq_zero.1 e).symm, fun e => by rw [e, sub_self]⟩ ⟨fun e => by linear_combination e, fun e => by rw [e]; ring⟩

/-- A hole strictly between the band and the vacuum passes the test and is not in the band. -/
theorem between {q h : ℝ} (hq : 0 < q) (h1 : 2 * √q < h) (h2 : h < q + 1) : ¬Band h q ∧ h ≠ q + 1 ∧ h ≠ -(q + 1) := by
  have h3 := Real.sqrt_nonneg q
  have h4 := Real.sq_sqrt hq.le
  refine ⟨fun h5 => ?_, h2.ne, by linarith⟩
  have h6 : h ^ 2 ≤ 4 * q := h5
  nlinarith [mul_pos (sub_pos.2 h1) (by linarith : 0 < h + 2 * √q)]

section network
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) {u : ι → ℝ} {l : ℝ}

/-- `u` is a state of value `l`. -/
def IsState (u : ι → ℝ) (l : ℝ) : Prop := u ≠ 0 ∧ ∀ i, ∑ j, (F.count i j : ℝ) * u j = l * u i

/-- **Only the vacuum's value has a weighted sum that is not zero.** -/
theorem value_of_sum (h : IsState F u l) (hs : ∑ i, F.mass i * u i ≠ 0) : l = F.q + 1 := by
  have e : ∑ i, F.mass i * (l * u i) = (F.q + 1) * ∑ i, F.mass i * u i := by
    calc ∑ i, F.mass i * (l * u i) = ∑ i, ∑ j, F.mass i * ((F.count i j : ℝ) * u j) := Finset.sum_congr rfl fun i _ => by rw [← h.2 i, Finset.mul_sum]
      _ = ∑ j, ∑ i, F.mass i * ((F.count i j : ℝ) * u j) := Finset.sum_comm
      _ = ∑ j, (F.q + 1) * (F.mass j * u j) := Finset.sum_congr rfl fun j _ => by
        have hw : ∑ i, (F.count j i : ℝ) = F.q + 1 := by exact_mod_cast F.ward j
        calc ∑ i, F.mass i * ((F.count i j : ℝ) * u j) = ∑ i, (F.count j i : ℝ) * (F.mass j * u j) := Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, F.balance i j]; ring
          _ = _ := by rw [← Finset.sum_mul, hw]
      _ = _ := by rw [Finset.mul_sum]
  have e' : ∑ i, F.mass i * (l * u i) = l * ∑ i, F.mass i * u i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  exact mul_right_cancel₀ hs (e'.symm.trans e)

theorem band_of_sum (hR : F.Ramanujan) (h : IsState F u l) (hs : ∑ i, F.mass i * u i = 0) : Band l F.q := by
  have h1 := brandt_root F hR l ⟨u, h.1, hs, h.2⟩
  have hq1 : (F.q : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (brandtStep F).hole l = l := by simp only [Step.hole, brandtStep]; field_simp
  rw [h2] at h1; exact h1

/-- **In the band, or exactly the vacuum.** -/
theorem band_or_vacuum (hR : F.Ramanujan) (h : IsState F u l) : Band l F.q ∨ l = F.q + 1 := by
  by_cases hs : ∑ i, F.mass i * u i = 0
  · exact .inl (band_of_sum F hR h hs)
  · exact .inr (value_of_sum F h hs)

/-- The vacuum is not in the band. -/
theorem vacuum_not_band {q : ℝ} (hq : q ≠ 1) : ¬Band (q + 1) q := fun h => by
  have h1 : (q + 1) ^ 2 ≤ 4 * q := h
  have h2 : 0 < (q - 1) ^ 2 := by have := sub_ne_zero.2 hq; positivity
  nlinarith

/-- **One prime decides**: in the band at one, in the band at the other. -/
theorem one_prime_decides {F G : HalfStepFamily ι} (hm : F.mass = G.mass) (hF : F.q ≠ 1) (hG : G.Ramanujan) {l' : ℝ} (h : IsState F u l) (h' : IsState G u l') (hb : Band l F.q) : Band l' G.q := by
  refine band_of_sum G hG h' ?_
  by_contra hs
  rw [← hm] at hs
  rw [value_of_sum F h hs] at hb
  exact vacuum_not_band (by exact_mod_cast hF) hb

/-- And the vacuum at one is the vacuum at the other. -/
theorem vacuum_at_both {F G : HalfStepFamily ι} (hm : F.mass = G.mass) (hF : F.q ≠ 1) (hR : F.Ramanujan) {l' : ℝ} (h : IsState F u l) (h' : IsState G u l') (hv : l = F.q + 1) : l' = G.q + 1 := by
  refine value_of_sum G h' fun hs => ?_
  rw [← hm] at hs
  have := band_of_sum F hR h hs
  rw [hv] at this
  exact vacuum_not_band (by exact_mod_cast hF) this
end network

open ModularCurve in
/-- **At every prime level, every two primes**: a common state of the two Hecke steps on the supersingular curves is in the band at both or the vacuum at both. -/
theorem every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ ℓ' : Nat.Primes) (h1 : (ℓ : ℕ) ≠ p) (h2 : (ℓ' : ℕ) ≠ p) [NeZero (ℓ : ℕ)] [NeZero (ℓ' : ℕ)] :
    ∃ F G : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), F.q = ℓ ∧ G.q = ℓ' ∧
      (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ) (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      (∀ i j, (G.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ' (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ') (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ') j i) ∧
      ∀ u l l', IsState F u l → IsState G u l' → (Band l ℓ ∧ Band l' ℓ') ∨ (l = ℓ + 1 ∧ l' = ℓ' + 1) := by
  obtain ⟨F, f1, f2, f3, f4⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ h1 (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ) (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  obtain ⟨G, g1, g2, g3, g4⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ' h2 (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ') (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ')
  have hm : F.mass = G.mass := funext fun i => (f3 i).trans (g3 i).symm
  refine ⟨F, G, f1, g1, f2, g2, fun u l l' h h' => ?_⟩
  have hq : F.q ≠ 1 := by rw [f1]; exact ℓ.2.one_lt.ne'
  rw [← f1, ← g1]
  rcases band_or_vacuum F f4 h with hb | hv
  · exact .inl ⟨hb, one_prime_decides hm hq g4 h h' hb⟩
  · exact .inr ⟨hv, vacuum_at_both hm hq f4 h h' hv⟩

end RH.OnePrimeDecides

#print axioms RH.OnePrimeDecides.adjoint_test
#print axioms RH.OnePrimeDecides.between
#print axioms RH.OnePrimeDecides.band_or_vacuum
#print axioms RH.OnePrimeDecides.one_prime_decides
#print axioms RH.OnePrimeDecides.every_level
