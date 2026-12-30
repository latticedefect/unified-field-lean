import Vendor.Whole.Dec29.SpinSlip.SeaEnergy
import Vendor.Whole.Dec29.SpinSlip.SeaSum

/-!
# Dirac's sea in a field: its energy is the sum over the pairs

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics.

Tom, 2026-12-29: "prove the perturbation theory step so it's not put in".

Take any finite set `K` of momenta `k`. The electron can have the momenta `k ∓ q/2` for `k` in `K` (`Mo`), each with Dirac's four components; without a field its energy is Dirac's `ham` at each momentum. The field `t (w e^{iqx} + w̄ e^{−iqx})` moves `k − q/2` to
`k + q/2` and back, for `k` in `K`, and leaves the four components as they are (`hop`, `field`). All the states of negative energy are full.
* `seaH`: the energy matrix in the field, one block of Dirac's `ham` for each momentum, and `t` times the field. Momenta may be shared: `k + q/2` can be `k' − q/2`, so the field can run along whole chains.
* `cross_count`: between two momenta the squares of the overlaps of the full states of one with the empty ones of the other add to `2 (1 − (m² + p·p')/(EE'))`, twice the trace of `SeaMixing.lean`.
* **`box_sea`**: as the field goes to nothing, the energy of the whole sea goes down by `t²` times `Σ_{k ∈ K} 2 share(k)`, `share` the mixing over the pair's energy. There is no term of the first order.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Matrix Finset Filter Topology
open scoped ComplexOrder ComplexConjugate

/-- Half the field's wave vector, along the third axis. -/
def half (q : ℝ) : Fin 3 → ℝ := ![0, 0, q / 2]

/-- The momenta of the electron: `k − q/2` and `k + q/2`. -/
def Mo (K : Finset (Fin 3 → ℝ)) (q : ℝ) : Finset (Fin 3 → ℝ) := K.image (· - half q) ∪ K.image (· + half q)

variable {m q : ℝ} {K : Finset (Fin 3 → ℝ)} {w : ℂ}

theorem half_ne (hq : q ≠ 0) (p : Fin 3 → ℝ) : p ≠ p + half q + half q := fun h => by
  have := congrFun h 2
  simp only [Pi.add_apply, show half q 2 = q / 2 from rfl] at this; exact hq (by linarith)

theorem half_ne2 (hq : q ≠ 0) (p : Fin 3 → ℝ) : p ≠ p + half q + half q + half q + half q := fun h => by
  have := congrFun h 2
  simp only [Pi.add_apply, show half q 2 = q / 2 from rfl] at this; exact hq (by linarith)

theorem ham_herm (m : ℝ) (p : Fin 3 → ℝ) : (ham m p).IsHermitian := by
  rw [ham_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply] <;> ring

/-- How the field moves the momenta. -/
def hop (K : Finset (Fin 3 → ℝ)) (q : ℝ) (w : ℂ) (p' p : Fin 3 → ℝ) : ℂ :=
  (if p' = p + half q + half q ∧ p + half q ∈ K then w else 0) + (if p = p' + half q + half q ∧ p' + half q ∈ K then conj w else 0)

theorem hop_herm (p' p : Fin 3 → ℝ) : conj (hop K q w p' p) = hop K q w p p' := by
  unfold hop; rw [map_add]; split_ifs <;> simp [add_comm]

theorem hop_self (hq : q ≠ 0) (p : Fin 3 → ℝ) : hop K q w p p = 0 := by
  have h0 : ¬(p = p + half q + half q ∧ p + half q ∈ K) := fun h => half_ne hq p h.1
  unfold hop; rw [if_neg h0, if_neg h0, add_zero]

theorem hop_sq (hq : q ≠ 0) (hw : ‖w‖ = 1) (p' p : Fin 3 → ℝ) :
    ‖hop K q w p' p‖ ^ 2 = (if p' = p + half q + half q ∧ p + half q ∈ K then 1 else 0) + (if p = p' + half q + half q ∧ p' + half q ∈ K then 1 else 0) := by
  unfold hop
  by_cases h1 : p' = p + half q + half q ∧ p + half q ∈ K
  · have h2 : ¬(p = p' + half q + half q ∧ p' + half q ∈ K) := fun h => half_ne2 hq p (by rw [← h1.1]; exact h.1)
    rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; simp [hw]
  · rw [if_neg h1, if_neg h1]
    split_ifs <;> simp [hw]

/-- The states of one electron: Dirac's four components at each momentum. -/
abbrev Ix (K : Finset (Fin 3 → ℝ)) (q : ℝ) := Fin 4 × Mo K q

/-- The field: it moves the momentum and leaves the components. -/
def field (K : Finset (Fin 3 → ℝ)) (q : ℝ) (w : ℂ) : Matrix (Ix K q) (Ix K q) ℂ := fun x y => if x.1 = y.1 then hop K q w x.2 y.2 else 0

theorem field_herm : (field K q w).IsHermitian := by
  ext x y
  rw [conjTranspose_apply, field, field, Complex.star_def]
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, hop_herm]
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

/-- **One electron's energy in the field.** -/
def seaH (m : ℝ) (K : Finset (Fin 3 → ℝ)) (q : ℝ) (w : ℂ) (t : ℝ) : Matrix (Ix K q) (Ix K q) ℂ := blockDiagonal (fun p : Mo K q => ham m p) + (t : ℂ) • field K q w

theorem seaH_herm (m : ℝ) (K : Finset (Fin 3 → ℝ)) (q : ℝ) (w : ℂ) (t : ℝ) : (seaH m K q w t).IsHermitian := by
  refine IsHermitian.add ?_ ?_
  · rw [IsHermitian, blockDiagonal_conjTranspose]; congr 1; funext p; exact ham_herm m p
  · rw [IsHermitian, conjTranspose_smul, field_herm, Complex.star_def, Complex.conj_ofReal]

/-! ## Dirac's states at each momentum -/

/-- The states at the momentum `p`. -/
def wave (m : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ := ((ham_herm m p).eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)

/-- Their energies. -/
def lev (m : ℝ) (p : Fin 3 → ℝ) (s : Fin 4) : ℝ := (ham_herm m p).eigenvalues s

theorem wave_left (m : ℝ) (p : Fin 3 → ℝ) : star (wave m p) * wave m p = 1 := Unitary.coe_star_mul_self _
theorem wave_right (m : ℝ) (p : Fin 3 → ℝ) : wave m p * star (wave m p) = 1 := mem_unitaryGroup_iff.1 (ham_herm m p).eigenvectorUnitary.2
theorem ham_wave (m : ℝ) (p : Fin 3 → ℝ) : ham m p = wave m p * diagonal (fun s => (lev m p s : ℂ)) * star (wave m p) := as_diag (ham_herm m p)

theorem lev_sq (m : ℝ) (p : Fin 3 → ℝ) (s : Fin 4) : lev m p s ^ 2 = energy m p ^ 2 := by
  have h := conj_mul (ham_herm m p).eigenvectorUnitary (diagonal fun s => (lev m p s : ℂ)) (diagonal fun s => (lev m p s : ℂ))
  change (wave m p * _ * star (wave m p)) * (wave m p * _ * star (wave m p)) = wave m p * _ * star (wave m p) at h
  rw [← ham_wave, ham_sq] at h
  have h2 := congrArg (fun X => star (wave m p) * X * wave m p) h
  rw [show star (wave m p) * (wave m p * (diagonal (fun s => (lev m p s : ℂ)) * diagonal fun s => (lev m p s : ℂ)) * star (wave m p)) * wave m p =
      (star (wave m p) * wave m p) * (diagonal (fun s => (lev m p s : ℂ)) * diagonal fun s => (lev m p s : ℂ)) * (star (wave m p) * wave m p) by simp only [Matrix.mul_assoc],
    wave_left, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, wave_left, diagonal_mul_diagonal] at h2
  have h3 := congrFun (congrFun h2 s) s
  rw [Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq, smul_eq_mul, mul_one, ← Complex.ofReal_mul] at h3
  have h4 := Complex.ofReal_injective h3
  rw [pow_two, ← h4]

theorem lev_abs (hm : 0 < m) (p : Fin 3 → ℝ) (s : Fin 4) : |lev m p s| = energy m p := by
  rw [← abs_of_pos (energy_pos hm p)]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (lev_sq m p s)

theorem lev_ne (hm : 0 < m) (p : Fin 3 → ℝ) (s : Fin 4) : lev m p s ≠ 0 := by
  rw [← abs_pos, lev_abs hm]; exact energy_pos hm p

/-- **Full states against empty ones, between two momenta.** -/
theorem cross_count (hm : 0 < m) (p' p : Fin 3 → ℝ) :
    ∑ s', ∑ s, (if lev m p' s' * lev m p s < 0 then ‖(star (wave m p') * wave m p) s' s‖ ^ 2 else 0) = 2 * (1 - (m ^ 2 + dot p' p) / (energy m p' * energy m p)) := by
  set V := star (wave m p') * wave m p with hV
  have hE := energy_pos hm p
  have hE' := energy_pos hm p'
  have h1 : ∀ s' s, (if lev m p' s' * lev m p s < 0 then ‖V s' s‖ ^ 2 else 0) = 1 / 2 * ‖V s' s‖ ^ 2 - 1 / (2 * (energy m p' * energy m p)) * (lev m p' s' * lev m p s * ‖V s' s‖ ^ 2) := fun s' s => by
    have h2 : |lev m p' s' * lev m p s| = energy m p' * energy m p := by rw [abs_mul, lev_abs hm, lev_abs hm]
    have h3 : lev m p' s' * lev m p s ≠ 0 := mul_ne_zero (lev_ne hm _ _) (lev_ne hm _ _)
    split_ifs with h
    · rw [abs_of_neg h] at h2
      rw [show lev m p' s' * lev m p s = -(energy m p' * energy m p) by linarith]; field_simp; ring
    · rw [abs_of_nonneg (not_lt.1 h)] at h2
      rw [h2]; field_simp; ring
  have hVV : V * star V = 1 := by
    rw [hV, star_mul, star_star]
    calc _ = star (wave m p') * (wave m p * star (wave m p)) * wave m p' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [wave_right, Matrix.mul_one, wave_left]
  have hn : ∀ s' s, V s' s * (star V) s s' = ((‖V s' s‖ ^ 2 : ℝ) : ℂ) := fun s' s => by
    rw [star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ∑ s', ∑ s, ‖V s' s‖ ^ 2 = 4 := by
    have h := congrArg Matrix.trace hVV
    rw [trace_one, Fintype.card_fin, trace] at h
    simp only [diag_apply, Matrix.mul_apply, hn] at h
    exact_mod_cast h
  have h5 : ∑ s', ∑ s, lev m p' s' * lev m p s * ‖V s' s‖ ^ 2 = 4 * (m ^ 2 + dot p' p) := by
    have h := ham_ham_trace m p p'
    have h6 : (ham m p' * ham m p).trace = (diagonal (fun s => (lev m p' s : ℂ)) * (V * diagonal (fun s => (lev m p s : ℂ)) * star V)).trace := by
      conv_lhs => rw [ham_wave m p', ham_wave m p]
      rw [show wave m p' * diagonal (fun s => (lev m p' s : ℂ)) * star (wave m p') * (wave m p * diagonal (fun s => (lev m p s : ℂ)) * star (wave m p)) =
          wave m p' * (diagonal (fun s => (lev m p' s : ℂ)) * (star (wave m p') * wave m p * diagonal (fun s => (lev m p s : ℂ)) * star (wave m p))) by simp only [Matrix.mul_assoc],
        trace_mul_comm, hV, star_mul, star_star]
      simp only [Matrix.mul_assoc]
    rw [h6, trace] at h
    have h7 : ∀ s', (diagonal (fun s => (lev m p' s : ℂ)) * (V * diagonal (fun s => (lev m p s : ℂ)) * star V)) s' s' = ((∑ s, lev m p' s' * lev m p s * ‖V s' s‖ ^ 2 : ℝ) : ℂ) := fun s' => by
      rw [diagonal_mul, Matrix.mul_apply, mul_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_diagonal, show (lev m p' s' : ℂ) * (V s' s * (lev m p s : ℂ) * star V s s') = lev m p' s' * lev m p s * (V s' s * star V s s') by ring, hn]; push_cast; ring
    simp only [diag_apply, h7] at h
    rw [show dot p' p = dot p p' by unfold dot; ring]
    exact_mod_cast h
  simp only [h1, sum_sub_distrib, ← mul_sum, h4, h5]
  field_simp; ring

/-! ## The whole sea -/

/-- The states of all the momenta. -/
def waves (m : ℝ) (K : Finset (Fin 3 → ℝ)) (q : ℝ) : unitaryGroup (Ix K q) ℂ :=
  ⟨blockDiagonal fun p : Mo K q => wave m p, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    rw [show (fun k : Mo K q => wave m k * (wave m k)ᴴ) = 1 from funext fun p => wave_right m p, blockDiagonal_one]⟩

theorem seaH_eq (m : ℝ) (K : Finset (Fin 3 → ℝ)) (q : ℝ) (w : ℂ) (t : ℝ) :
    seaH m K q w t = (waves m K q : Matrix (Ix K q) (Ix K q) ℂ) * diagonal (fun x : Ix K q => (lev m x.2 x.1 : ℂ)) * star (waves m K q : Matrix (Ix K q) (Ix K q) ℂ) + (t : ℂ) • field K q w := by
  rw [seaH]; congr 1
  rw [show (waves m K q : Matrix (Ix K q) (Ix K q) ℂ) = blockDiagonal fun p : Mo K q => wave m p from rfl, star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_diagonal (fun (p : Mo K q) (s : Fin 4) => (lev m p s : ℂ)), ← blockDiagonal_mul, ← blockDiagonal_mul]
  congr 1; funext p; exact ham_wave m p

theorem field_in_waves (m : ℝ) (K : Finset (Fin 3 → ℝ)) (q : ℝ) (w : ℂ) (x y : Ix K q) :
    (star (waves m K q : Matrix (Ix K q) (Ix K q) ℂ) * field K q w * (waves m K q : Matrix (Ix K q) (Ix K q) ℂ)) x y = hop K q w x.2 y.2 * (star (wave m x.2) * wave m y.2) x.1 y.1 := by
  obtain ⟨s', p'⟩ := x
  obtain ⟨s, p⟩ := y
  rw [show (waves m K q : Matrix (Ix K q) (Ix K q) ℂ) = blockDiagonal fun p : Mo K q => wave m p from rfl]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockDiagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, star_apply, blockDiagonal_apply, field]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (mem_univ a) h), sum_eq_single p' (fun b _ hb => ?_) (fun h => absurd (mem_univ p') h)]
  · rw [if_pos rfl, if_pos rfl]; ring
  · rw [if_neg hb, star_zero, zero_mul]
  · refine sum_eq_zero fun c _ => ?_
    rw [if_neg hb, mul_zero]

/-- What a pair of momenta adds. -/
def part (m : ℝ) (p' p : Fin 3 → ℝ) : ℝ := (1 - (m ^ 2 + dot p' p) / (energy m p' * energy m p)) / (energy m p' + energy m p)

theorem part_symm (m : ℝ) (p' p : Fin 3 → ℝ) : part m p' p = part m p p' := by
  unfold part; rw [show dot p' p = dot p p' by unfold dot; ring, mul_comm (energy m p'), add_comm (energy m p')]

theorem mem_low {k : Fin 3 → ℝ} (hk : k ∈ K) : k - half q ∈ Mo K q := mem_union_left _ (mem_image_of_mem _ hk)
theorem mem_high {k : Fin 3 → ℝ} (hk : k ∈ K) : k + half q ∈ Mo K q := mem_union_right _ (mem_image_of_mem _ hk)

/-- The pairs that the field joins are the `k` in `K`. -/
theorem over_pairs (f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    ∑ p' : Mo K q, ∑ p : Mo K q, (if (p' : Fin 3 → ℝ) = p + half q + half q ∧ (p : Fin 3 → ℝ) + half q ∈ K then f p' p else 0) = ∑ k ∈ K, f (k + half q) (k - half q) := by
  rw [← Fintype.sum_prod_type' (f := fun p' p : Mo K q => if (p' : Fin 3 → ℝ) = p + half q + half q ∧ (p : Fin 3 → ℝ) + half q ∈ K then f p' p else 0), ← sum_filter, ← sum_attach K]
  symm
  refine sum_bij (fun k _ => ((⟨k + half q, mem_high k.2⟩, ⟨k - half q, mem_low k.2⟩) : Mo K q × Mo K q)) ?_ ?_ ?_ ?_
  · intro k _
    simp only [mem_filter, mem_univ, true_and, sub_add_cancel]; exact k.2
  · intro k _ k' _ h
    have := congrArg (fun x : Mo K q × Mo K q => (x.1 : Fin 3 → ℝ)) h
    exact Subtype.ext (add_right_cancel this)
  · rintro ⟨p', p⟩ h
    obtain ⟨-, h1, h2⟩ := mem_filter.1 h
    refine ⟨⟨p + half q, h2⟩, mem_attach _ _, ?_⟩
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext (add_sub_cancel_right _ _))
  · intro k _; rfl

theorem pairs_total (hm : 0 < m) (hq : q ≠ 0) (hw : ‖w‖ = 1) :
    pairSum (fun x : Ix K q => lev m x.2 x.1) (star (waves m K q : Matrix (Ix K q) (Ix K q) ℂ) * field K q w * (waves m K q : Matrix (Ix K q) (Ix K q) ℂ)) = ∑ k ∈ K, 2 * part m (k + half q) (k - half q) := by
  have h1 : ∀ x : Ix K q, ∑ y ∈ across (fun x : Ix K q => lev m x.2 x.1) x,
      ‖(star (waves m K q : Matrix (Ix K q) (Ix K q) ℂ) * field K q w * (waves m K q : Matrix (Ix K q) (Ix K q) ℂ)) x y‖ ^ 2 / (|lev m x.2 x.1| + |lev m y.2 y.1|) =
      ∑ p : Mo K q, ‖hop K q w x.2 p‖ ^ 2 / (energy m x.2 + energy m p) * ∑ s, (if lev m x.2 x.1 * lev m p s < 0 then ‖(star (wave m x.2) * wave m p) x.1 s‖ ^ 2 else 0) := fun x => by
    rw [across, sum_filter, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [field_in_waves, lev_abs hm, norm_mul, mul_pow]
    split_ifs
    · ring
    · rw [mul_zero]
  rw [pairSum]
  simp only [h1]
  rw [Fintype.sum_prod_type, sum_comm]
  have h2 : ∀ p' : Mo K q, ∑ s' : Fin 4, ∑ p : Mo K q, ‖hop K q w p' p‖ ^ 2 / (energy m p' + energy m p) * ∑ s, (if lev m p' s' * lev m p s < 0 then ‖(star (wave m p') * wave m p) s' s‖ ^ 2 else 0) =
      ∑ p : Mo K q, 2 * (‖hop K q w p' p‖ ^ 2 * part m p' p) := fun p' => by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum, cross_count hm, part]; ring
  simp only [h2, ← mul_sum]
  have h3 : ∑ p' : Mo K q, ∑ p : Mo K q, ‖hop K q w p' p‖ ^ 2 * part m p' p = 2 * ∑ k ∈ K, part m (k + half q) (k - half q) := by
    have h4 : ∀ p' p : Mo K q, ‖hop K q w p' p‖ ^ 2 * part m p' p = (if (p' : Fin 3 → ℝ) = p + half q + half q ∧ (p : Fin 3 → ℝ) + half q ∈ K then part m p' p else 0) +
        (if (p : Fin 3 → ℝ) = p' + half q + half q ∧ (p' : Fin 3 → ℝ) + half q ∈ K then part m p p' else 0) := fun p' p => by
      rw [hop_sq hq hw, add_mul, part_symm m p p']; split_ifs <;> ring
    simp only [h4, sum_add_distrib]
    rw [over_pairs (part m)]
    rw [sum_comm (f := fun p' p : Mo K q => if (p : Fin 3 → ℝ) = p' + half q + half q ∧ (p' : Fin 3 → ℝ) + half q ∈ K then part m p p' else 0), over_pairs (part m)]; ring
  rw [h3]; ring

/-- The momentum as a point of `Mom`. -/
def mom (k : Fin 3 → ℝ) : Mom := ((k 0, k 1), k 2)

/-- It is the mixing over the pair's energy, `SeaSum.lean`'s integrand. -/
theorem part_share (m q : ℝ) (k : Fin 3 → ℝ) : part m (k + half q) (k - half q) = share m q (mom k) := by
  have e1 : energy m (k - half q) = left (across2 m (mom k).1) q (mom k).2 := by
    rw [energy, left]; congr 1; simp [dot, half, across2, mom]; ring
  have e2 : energy m (k + half q) = right (across2 m (mom k).1) q (mom k).2 := by
    rw [energy, right]; congr 1; simp [dot, half, across2, mom]; ring
  have e3 : m ^ 2 + dot (k + half q) (k - half q) = across2 m (mom k).1 + ((mom k).2 - q / 2) * ((mom k).2 + q / 2) := by
    simp [dot, half, across2, mom]; ring
  rw [part, share, mix, e1, e2, e3, mul_comm (right _ _ _), add_comm (right _ _ _)]

/-- **The whole of Dirac's sea in a weak field**: its energy, the sum of all the negative energies, goes down by `t²` times the sum over the pairs. -/
theorem box_sea (hm : 0 < m) (hq : q ≠ 0) (hw : ‖w‖ = 1) (K : Finset (Fin 3 → ℝ)) :
    Tendsto (fun t : ℝ => (seaEnergy (seaH_herm m K q w t) - seaEnergy (seaH_herm m K q w 0)) / t ^ 2) (𝓝[≠] 0) (𝓝 (-∑ k ∈ K, 2 * share m q (mom k))) := by
  have hH : ∀ t : ℝ, ((waves m K q : Matrix (Ix K q) (Ix K q) ℂ) * diagonal (fun x : Ix K q => ((lev m x.2 x.1 : ℝ) : ℂ)) * star (waves m K q : Matrix (Ix K q) (Ix K q) ℂ) + (t : ℂ) • field K q w).IsHermitian := fun t => by
    rw [← seaH_eq]; exact seaH_herm m K q w t
  have h := second_order (e := fun x : Ix K q => lev m x.2 x.1) (waves m K q) (field_herm (K := K) (q := q) (w := w)) (fun x => lev_ne hm x.2 x.1) hH
  have hE : ∀ t, seaEnergy (hH t) = seaEnergy (seaH_herm m K q w t) := fun t => by congr 1; exact (seaH_eq m K q w t).symm
  simp only [hE, field_in_waves, hop_self hq, zero_mul, Complex.zero_re, ite_self, sum_const_zero, mul_zero, sub_zero, pairs_total hm hq hw, part_share] at h
  exact h

end RH.SpinSlip

end
