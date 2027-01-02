import Vendor.Whole.Dec31.ThesisCh5.DiracTriple

/-!
# The steepness of a function on the network is the size of its commutator with Dirac's operator

Tom's chapter 5, §5.5.10: on the network of supersingular curves the distance of two places is Connes's, the greatest difference of a function whose commutator with the Dirac operator has size at most one, and "`‖[𝒟, a]‖² = max_j ½ ∑ B_ji |a_j − a_i|²`".

**What the tree had**, used by name. The operator `𝒟`, the functions acting at the source of a way and the weights of the two inner products (`RH.ThesisCh5.Triple.dirac`, `repSource`, `conductance`). The right side of Tom's formula, taken as the definition (`RH.ThesisCh5.DiracTriple.energy`, `lip`), and with it the distance `√(2/3)` (`connes_two_eleven`).

* `slip m B a`: the commutator `[𝒟, a]`. `size m B x`: the weighted sum of squares of a vector on places and ways. `steep B a i = ½ ∑_j B_ij (a_i − a_j)²`.
* **`slip_bound_iff`**: for a reversible network, `size ([𝒟, a] x) ≤ L · size x` for all `x` exactly if `steep B a i ≤ L` at every place.
* **`lip_is_norm`**: at 167 `lip a` is the least such number: `lip a = ‖[𝒟, a]‖²`, the norm of the operator. So `lip` and the distances made with it are Connes's.

**What it teaches.** The network has a distance for the same reason that space has one: a function is steep as far as it does not commute with Dirac's operator. The steepness at a place is a mean over its ways, and the norm is the steepest place.

**Triviality check.** `[𝒟, a]` takes a place to its ways and its ways back to it, and mixes no two places; so its norm is the greatest over the places, each by Cauchy and Schwarz.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.DiracNorm

open Matrix Finset RH.ThesisCh5.Triple RH.ThesisCh5.DiracTriple

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (m : V → ℝ) (B : Matrix V V ℝ) (a : V → ℝ)

/-- **The commutator of Dirac's operator with a function.** -/
def slip : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) ℝ := dirac m B * repSource a - repSource a * dirac m B

/-- The weighted sum of squares on places and ways. -/
def size (x : V ⊕ (V × V) → ℝ) : ℝ := ∑ i, m i * x (Sum.inl i) ^ 2 + ∑ e, conductance m B e / 2 * x (Sum.inr e) ^ 2

/-- The steepness of a function at a place. -/
def steep (i : V) : ℝ := 1 / 2 * ∑ j, B i j * (a i - a j) ^ 2

theorem source_vec (x : V ⊕ (V × V) → ℝ) : repSource a *ᵥ x = Sum.elim (fun i => a i * x (Sum.inl i)) fun e => a e.1 * x (Sum.inr e) := by
  rw [repSource, fromBlocks_mulVec]
  ext (i | e) <;> simp [mulVec_diagonal]

theorem dirac_vec (x : V ⊕ (V × V) → ℝ) : dirac m B *ᵥ x = Sum.elim (fun i => ∑ e, dstar m B i e * x (Sum.inr e)) fun e => x (Sum.inl e.2) - x (Sum.inl e.1) := by
  rw [dirac, fromBlocks_mulVec]
  ext (i | e)
  · simp [mulVec, dotProduct]
  · simp [mulVec, dotProduct, incid, sub_mul]

/-- On a way: the difference of the function, times the wave at its end. -/
theorem slip_way (x : V ⊕ (V × V) → ℝ) (e : V × V) : (slip m B a *ᵥ x) (Sum.inr e) = (a e.2 - a e.1) * x (Sum.inl e.2) := by
  rw [slip, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, source_vec, dirac_vec, dirac_vec, source_vec]
  simp; ring

/-- At a place: the differences over the ways that come in. -/
theorem slip_place (x : V ⊕ (V × V) → ℝ) (i : V) :
    (slip m B a *ᵥ x) (Sum.inl i) = (m i)⁻¹ * ∑ j, conductance m B (j, i) / 2 * (a j - a i) * x (Sum.inr (j, i)) := by
  have h : (slip m B a *ᵥ x) (Sum.inl i) = ∑ e, dstar m B i e * ((a e.1 - a i) * x (Sum.inr e)) := by
    rw [slip, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, source_vec, dirac_vec, dirac_vec, source_vec]
    simp only [Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have d : ∀ e : V × V, dstar m B i e = (m i)⁻¹ * (((if e.2 = i then 1 else 0) - (if e.1 = i then 1 else 0)) * (conductance m B e / 2)) := fun e => by
    simp [dstar, Matrix.diagonal_mul, Matrix.mul_diagonal, incid]
  rw [h, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [d]
  by_cases hj : j = i
  · subst hj; simp
  · simp only [hj, if_false, sub_zero]
    rw [sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    simp; ring

variable {m B}

theorem steep_way (hbal : ∀ i j, m i * B i j = m j * B j i) (i : V) : ∑ j, conductance m B (j, i) / 2 * (a j - a i) ^ 2 = m i * steep B a i := by
  rw [steep, mul_left_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show m j * B j i / 2 * (a j - a i) ^ 2 = _
  rw [← hbal i j]; ring

/-- **The size of the commutator is the steepness of the steepest place.** -/
theorem slip_bound_iff (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j) (hbal : ∀ i j, m i * B i j = m j * B j i) (L : ℝ) :
    (∀ x, size m B (slip m B a *ᵥ x) ≤ L * size m B x) ↔ ∀ i, steep B a i ≤ L := by
  have hc : ∀ e : V × V, 0 ≤ conductance m B e / 2 := fun e => div_nonneg (mul_nonneg (hm _).le (hB _ _)) zero_le_two
  have ways : ∀ x : V ⊕ (V × V) → ℝ, ∑ e, conductance m B e / 2 * (slip m B a *ᵥ x) (Sum.inr e) ^ 2 = ∑ i, m i * steep B a i * x (Sum.inl i) ^ 2 := fun x => by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← steep_way a hbal i, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [slip_way]; ring
  constructor
  · intro h i
    have k := h (Pi.single (Sum.inl i) 1)
    have z : ∀ j, (slip m B a *ᵥ Pi.single (Sum.inl i) 1) (Sum.inl j) = 0 := fun j => by rw [slip_place]; simp
    rw [size, ways, size] at k
    simp only [z] at k
    simp [Pi.single_apply] at k
    exact le_of_mul_le_mul_left (by linarith) (hm i)
  · intro h x
    have place : ∀ i, m i * (slip m B a *ᵥ x) (Sum.inl i) ^ 2 ≤ L * ∑ j, conductance m B (j, i) / 2 * x (Sum.inr (j, i)) ^ 2 := fun i => by
      have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun j => conductance m B (j, i) / 2 * (a j - a i) * x (Sum.inr (j, i)))
        (f := fun j => conductance m B (j, i) / 2 * (a j - a i) ^ 2) (g := fun j => conductance m B (j, i) / 2 * x (Sum.inr (j, i)) ^ 2)
        (fun j _ => mul_nonneg (hc _) (sq_nonneg _)) (fun j _ => mul_nonneg (hc _) (sq_nonneg _)) fun j _ => by ring
      rw [steep_way a hbal i] at cs
      have g0 : 0 ≤ ∑ j, conductance m B (j, i) / 2 * x (Sum.inr (j, i)) ^ 2 := sum_nonneg fun j _ => mul_nonneg (hc _) (sq_nonneg _)
      have hi := (hm i).ne'
      rw [slip_place]
      calc _ = (m i)⁻¹ * (∑ j, conductance m B (j, i) / 2 * (a j - a i) * x (Sum.inr (j, i))) ^ 2 := by field_simp
        _ ≤ (m i)⁻¹ * (m i * steep B a i * ∑ j, conductance m B (j, i) / 2 * x (Sum.inr (j, i)) ^ 2) := mul_le_mul_of_nonneg_left cs (inv_nonneg.2 (hm i).le)
        _ = steep B a i * ∑ j, conductance m B (j, i) / 2 * x (Sum.inr (j, i)) ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h i) g0
    have p1 := sum_le_sum fun i (_ : i ∈ univ) => place i
    have p2 : ∑ i, m i * steep B a i * x (Sum.inl i) ^ 2 ≤ ∑ i, L * (m i * x (Sum.inl i) ^ 2) := sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (h i) (mul_nonneg (hm i).le (sq_nonneg (x (Sum.inl i))))
      linarith
    rw [size, ways, size, mul_add, mul_sum, Fintype.sum_prod_type, sum_comm, mul_sum]
    linarith

end General

/-! ## The network at 167 -/

open RH.Thesis.Framework.Brandt (B167)
open RH.Thesis.Ramanujan167 (mass167)

/-- The network at 167 and its weights, over the real numbers. -/
def netR : Matrix (Fin 15) (Fin 15) ℝ := fun i j => (B167 i j : ℝ)
def massR : Fin 15 → ℝ := fun i => (mass167 i : ℝ)

theorem massR_pos : ∀ i, 0 < massR i := by
  have h : ∀ i, 0 < mass167 i := by decide
  exact fun i => by show (0 : ℝ) < (mass167 i : ℝ); exact_mod_cast h i

theorem steep_eq_energy (a : Fin 15 → ℝ) (j : Fin 15) : steep netR a j = energy a j := by
  rw [steep, energy]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]; rfl

/-- **The chapter's formula**: `lip a` is the square of the norm of `[𝒟, a]`, the least `L` with `‖[𝒟, a] x‖² ≤ L ‖x‖²` for all `x`. -/
theorem lip_is_norm (a : Fin 15 → ℝ) : IsLeast {L : ℝ | ∀ x, size massR netR (slip massR netR a *ᵥ x) ≤ L * size massR netR x} (lip a) := by
  have hbal : ∀ i j, massR i * netR i j = massR j * netR j i := fun i j => by
    show (mass167 i : ℝ) * (B167 i j : ℝ) = (mass167 j : ℝ) * (B167 j i : ℝ)
    exact_mod_cast RH.Exchange167.photon_balance_two i j
  have key := slip_bound_iff a massR_pos (fun i j => by show (0 : ℝ) ≤ (B167 i j : ℝ); exact_mod_cast B167_nonneg i j) hbal
  constructor
  · exact (key _).2 fun i => by rw [steep_eq_energy]; exact energy_le_lip a i
  · intro L hL
    have h := (key L).1 hL
    exact sup'_le _ _ fun i _ => by rw [← steep_eq_energy]; exact h i

end RH.NightLight.DiracNorm

#print axioms RH.NightLight.DiracNorm.slip_bound_iff
#print axioms RH.NightLight.DiracNorm.lip_is_norm
