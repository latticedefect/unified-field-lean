import Vendor.Whole.Dec29.HurwitzP2.Relation
import Vendor.Whole.Dec29.WeilES.TraceClassSum

/-!
# The class-number half of `τ`'s tower: the ordinary class sums at every level `pᵏ`

Tom, 2026-12-29: "Prove TowerShape". The route is `dag/plans/2026-12-29_towershape_route.md`. Over `𝔽_q`, `q = pᵏ`, the
curves with trace prime to `p` are counted by `H(4q − t²)` (Deuring), and the supersingular ones are fixed by the weights
4 and 6. What is left is an identity of class numbers alone, proved here from the Hurwitz relation at `p²`
(`RH.HurwitzP2.hurwitzH_p2`) and Eichler–Selberg at the levels `pᵏ` (taken as hypotheses `hES`, `hτ` in the form proved
in `Vendor/Whole/Dec29/EichlerSelbergLevel/`).

* `ord p k w = Σ_{t² < 4pᵏ, p ∤ t} h_w(t, pᵏ) H(4pᵏ − t²)`, the ordinary class sum;
* **`split_two`**: the traces divisible by `p` at level `pᵏ⁺²` are `p` times the traces at level `pᵏ`, with
  `h_w(ps, p²m) = p^w h_w(s, m)` (`symTrace_smul`);
* **`rec_level`**: with the Hurwitz relation, `A_{k+2} = O_{k+2} + p^w(p + 1)A_k − p^w O_k − p^{2w+1}A_{k−2}`
  (`A_k = weightedClassSum pᵏ w`, `O_k = ord p k w`), for `k ≥ 1`;
* **`classIdentity`**: `O^{(10)}_k − 2q⁴O^{(2)}_k − q³O^{(4)}_k = 4q⁴ + 2q³ − 2 − 2(τ(pᵏ) − p¹¹τ(pᵏ⁻²))` at every
  `k ≥ 1`, `p ≥ 5`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.WeilES RH.LefschetzTau

namespace RH.TowerShape

/-! ## The Hasse range as a finset -/

/-- The integers `t` with `t² < 4m`. -/
def hr (m : ℕ) : Finset ℤ := (hasseRange m).toFinset

theorem mem_hr {m : ℕ} {t : ℤ} : t ∈ hr m ↔ t ^ 2 < 4 * (m : ℤ) := by
  rw [hr, List.mem_toFinset, mem_hasseRange]

/-- The summand of the class sum at level `m`. -/
def term (m w : ℕ) (t : ℤ) : ℚ := (symTrace w t m : ℚ) * hurwitzH (4 * (m : ℤ) - t ^ 2).toNat

theorem wcs_eq (m w : ℕ) : weightedClassSum m w = ∑ t ∈ hr m, term m w t := by
  rw [weightedClassSum, hr, List.sum_toFinset _ (nodup_hasseRange m)]
  rfl

/-- The ordinary class sum at level `pᵏ`: the traces prime to `p`. -/
def ord (p k w : ℕ) : ℚ := ∑ t ∈ (hr (p ^ k)).filter (fun t => ¬ (p : ℤ) ∣ t), term (p ^ k) w t

/-- The class sum at level `pᵏ`. -/
def A (p k w : ℕ) : ℚ := weightedClassSum (p ^ k) w

/-! ## Homogeneity of `h_w` -/

theorem symTrace_smul (c : ℤ) : ∀ (k : ℕ) (a q : ℤ), symTrace k (c * a) (c ^ 2 * q) = c ^ k * symTrace k a q
  | 0, a, q => by simp [symTrace]
  | 1, a, q => by simp [symTrace]
  | k + 2, a, q => by
    simp only [symTrace]
    rw [symTrace_smul c (k + 1) a q, symTrace_smul c k a q]
    ring

/-! ## The traces divisible by `p` -/

theorem filter_dvd_eq_image (p : ℕ) (hp : 0 < p) (k : ℕ) :
    (hr (p ^ (k + 2))).filter (fun t => (p : ℤ) ∣ t) = (hr (p ^ k)).image (fun s => (p : ℤ) * s) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  ext t
  simp only [Finset.mem_filter, Finset.mem_image, mem_hr]
  push_cast
  constructor
  · rintro ⟨ht, s, rfl⟩
    refine ⟨s, ?_, rfl⟩
    have h2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
    have : (p : ℤ) ^ 2 * s ^ 2 < (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ k) := by
      rw [show (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ k) = 4 * (p : ℤ) ^ (k + 2) by ring, ← mul_pow]; exact ht
    exact lt_of_mul_lt_mul_left this h2.le
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, dvd_mul_right _ _⟩
    have h2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
    rw [mul_pow, show 4 * (p : ℤ) ^ (k + 2) = (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ k) by ring]
    exact mul_lt_mul_of_pos_left hs h2

theorem toNat_mul_sq (p : ℕ) (x : ℤ) (hx : 0 ≤ x) :
    ((p : ℤ) ^ 2 * x).toNat = p ^ 2 * x.toNat := by
  have : ((p : ℤ) ^ 2 * x) = ((p ^ 2 * x.toNat : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hx]
  rw [this, Int.toNat_natCast]

/-- **The traces divisible by `p` at level `pᵏ⁺²`** are `ps` for the traces `s` at level `pᵏ`. -/
theorem split_two (p : ℕ) (hp : 0 < p) (k w : ℕ) :
    A p (k + 2) w = ord p (k + 2) w +
      ∑ s ∈ hr (p ^ k), (p : ℚ) ^ w * ((symTrace w s (p ^ k : ℕ) : ℚ) *
        hurwitzH (p ^ 2 * (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat)) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [A, wcs_eq, ← Finset.sum_filter_add_sum_filter_not (hr (p ^ (k + 2))) (fun t => (p : ℤ) ∣ t), ord,
    add_comm]
  congr 1
  have hinj : Set.InjOn (fun s : ℤ => (p : ℤ) * s) (hr (p ^ k) : Set ℤ) := fun a _ b _ h =>
    mul_left_cancel₀ hp'.ne' h
  rw [filter_dvd_eq_image p hp k, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := mem_hr.1 hs
  unfold term
  have h1 : symTrace w ((p : ℤ) * s) ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) ^ w * symTrace w s ((p ^ k : ℕ) : ℤ) := by
    rw [show ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) by push_cast; ring]
    exact symTrace_smul _ _ _ _
  have h2 : (4 * ((p ^ (k + 2) : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2).toNat =
      p ^ 2 * (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat := by
    rw [← toNat_mul_sq p _ (by push_cast at hs' ⊢; linarith)]
    congr 1
    push_cast; ring
  rw [h1, h2]
  push_cast
  ring

/-! ## The Hurwitz relation, term by term -/

/-- The quadratic character of `−N` at `p`, for `N = 4pᵏ − s²`. -/
def chiN (p k : ℕ) [Fact p.Prime] (s : ℤ) : ℚ := (legendreSym p (-((4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat : ℤ)) : ℚ)

/-- The `N/p²` part of the Hurwitz relation for `N = 4pᵏ − s²`. -/
def lowN (p k : ℕ) (s : ℤ) : ℚ :=
  if p ^ 2 ∣ (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat then hurwitzH ((4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat / p ^ 2)
  else 0

theorem hurwitz_split (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (s : ℤ) :
    hurwitzH (p ^ 2 * (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat) =
      ((p : ℚ) + 1) * hurwitzH (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat -
        chiN p k s * hurwitzH (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat - p * lowN p k s := by
  have h := RH.HurwitzP2.hurwitzH_p2 p hp2 (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat
  unfold chiN lowN
  linear_combination h

/-- **The level recursion, unspecialized**: `A_{k+2} = O_{k+2} + p^w((p + 1)A_k − Σ χ h H − p Σ h H(N/p²))`. -/
theorem rec_raw (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (k w : ℕ) :
    A p (k + 2) w = ord p (k + 2) w + (p : ℚ) ^ w * (((p : ℚ) + 1) * A p k w -
      ∑ s ∈ hr (p ^ k), chiN p k s * term (p ^ k) w s -
      p * ∑ s ∈ hr (p ^ k), (symTrace w s (p ^ k : ℕ) : ℚ) * lowN p k s) := by
  rw [split_two p hp.out.pos k w, A, wcs_eq]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hurwitz_split p hp2 k s]
  unfold term
  ring

/-! ## The character and the `p²` part at levels `pᵏ`, `k ≥ 1` -/

theorem chiN_of_pos (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) (s : ℤ) (hs : s ∈ hr (p ^ k)) :
    chiN p k s = if (p : ℤ) ∣ s then 0 else 1 := by
  have hs' := mem_hr.1 hs
  have hpos : 0 ≤ 4 * ((p ^ k : ℕ) : ℤ) - s ^ 2 := by linarith
  unfold chiN
  rw [Int.toNat_of_nonneg hpos]
  have hmod : ((-(4 * ((p ^ k : ℕ) : ℤ) - s ^ 2) : ℤ) : ZMod p) = ((s ^ 2 : ℤ) : ZMod p) := by
    have : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    push_cast
    rw [pow_succ, this]
    ring
  rw [show legendreSym p (-(4 * ((p ^ k : ℕ) : ℤ) - s ^ 2)) = legendreSym p (s ^ 2) by
    unfold legendreSym; rw [hmod]]
  split_ifs with hd
  · have : ((s ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_pow hd two_ne_zero
    rw [(legendreSym.eq_zero_iff p (s ^ 2)).2 this]
    simp
  · have : ((s : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd
    rw [legendreSym.sq_one' p this]
    simp

/-- At `k ≥ 1`, the characters pick out the ordinary sum one level down. -/
theorem chi_sum (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) (w : ℕ) :
    ∑ s ∈ hr (p ^ k), chiN p k s * term (p ^ k) w s = ord p k w := by
  rw [ord, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [chiN_of_pos p hk s hs]
  split_ifs <;> simp

theorem sq_dvd_iff (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) (s : ℤ) (hs : s ∈ hr (p ^ k)) :
    p ^ 2 ∣ (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat ↔ (p : ℤ) ∣ s := by
  have hs' := mem_hr.1 hs
  have hpos : 0 ≤ 4 * ((p ^ k : ℕ) : ℤ) - s ^ 2 := by linarith
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos]
  push_cast
  have hpk : ((p : ℤ) ^ 2) ∣ 4 * (p : ℤ) ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    exact Dvd.intro (4 * (p : ℤ) ^ j) (by ring)
  rw [dvd_sub_right hpk, Int.pow_dvd_pow_iff two_ne_zero]

/-- At `k = 1` the `p²` part is empty (`p ≥ 5`). -/
theorem lowN_one (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (s : ℤ) (hs : s ∈ hr (p ^ 1)) : lowN p 1 s = 0 := by
  have hs' := mem_hr.1 hs
  have hpos : 0 ≤ 4 * ((p ^ 1 : ℕ) : ℤ) - s ^ 2 := by linarith
  unfold lowN
  rw [if_neg]
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos]
  push_cast
  intro h
  have hps : (p : ℤ) ∣ s := by
    have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 - s ^ 2 := (dvd_pow_self (p : ℤ) two_ne_zero).trans h
    have h2 : (p : ℤ) ∣ s ^ 2 := by
      have : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 := ⟨4, by ring⟩
      have := dvd_sub this h1
      simpa using this
    exact Int.Prime.dvd_pow' hp.out h2
  have hsq : (p : ℤ) ^ 2 ∣ s ^ 2 := pow_dvd_pow_of_dvd hps 2
  have h3 : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) := by
    have := dvd_add h hsq
    simpa using this
  have h4 : (p : ℤ) ∣ 4 := by
    have h3' : (p : ℤ) * p ∣ 4 * p := by rw [← pow_two]; exact h3
    exact (mul_dvd_mul_iff_right (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)).1 h3'
  have := Int.le_of_dvd (by norm_num) h4
  push_cast at this
  omega

/-- At `k ≥ 2` the `p²` part is `p^w` times the class sum two levels down. -/
theorem low_sum (p : ℕ) [hp : Fact p.Prime] (k w : ℕ) :
    ∑ s ∈ hr (p ^ (k + 2)), (symTrace w s (p ^ (k + 2) : ℕ) : ℚ) * lowN p (k + 2) s = (p : ℚ) ^ w * A p k w := by
  have hp0 : 0 < p := hp.out.pos
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp0
  rw [← Finset.sum_filter_add_sum_filter_not (hr (p ^ (k + 2))) (fun t => (p : ℤ) ∣ t)]
  have hzero : ∑ s ∈ (hr (p ^ (k + 2))).filter (fun t => ¬ (p : ℤ) ∣ t),
      (symTrace w s (p ^ (k + 2) : ℕ) : ℚ) * lowN p (k + 2) s = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    unfold lowN
    rw [if_neg (fun h => hs2 ((sq_dvd_iff p (by omega) s hs1).1 h))]
    simp
  rw [hzero, add_zero, filter_dvd_eq_image p hp0 k, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hp'.ne' h),
    A, wcs_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := mem_hr.1 hs
  have hmem : (p : ℤ) * s ∈ hr (p ^ (k + 2)) := by
    rw [mem_hr]
    push_cast at hs' ⊢
    rw [mul_pow, show 4 * (p : ℤ) ^ (k + 2) = (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ k) by ring]
    exact mul_lt_mul_of_pos_left hs' (by positivity)
  unfold lowN term
  rw [if_pos ((sq_dvd_iff p (by omega) _ hmem).2 (dvd_mul_right _ _))]
  have h1 : symTrace w ((p : ℤ) * s) ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) ^ w * symTrace w s ((p ^ k : ℕ) : ℤ) := by
    rw [show ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) by push_cast; ring]
    exact symTrace_smul _ _ _ _
  have h2 : (4 * ((p ^ (k + 2) : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2).toNat / p ^ 2 = (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2).toNat := by
    rw [show (4 * ((p ^ (k + 2) : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) = (p : ℤ) ^ 2 * (4 * ((p ^ k : ℕ) : ℤ) - s ^ 2) by
      push_cast; ring, toNat_mul_sq p _ (by push_cast at hs' ⊢; linarith)]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [h1, h2]
  push_cast
  ring

/-! ## The recursion at levels `pᵏ`, `k ≥ 1` -/

/-- **The level recursion** at `k ≥ 1`: `A_{k+4} = O_{k+4} + p^w(p + 1)A_{k+2} − p^w O_{k+2} − p^{2w+1}A_k`. -/
theorem rec_four (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (k w : ℕ) :
    A p (k + 4) w = ord p (k + 4) w + (p : ℚ) ^ w * (((p : ℚ) + 1) * A p (k + 2) w - ord p (k + 2) w) -
      (p : ℚ) ^ (2 * w + 1) * A p k w := by
  have h := rec_raw p hp2 (k + 2) w
  rw [chi_sum p (by omega) w, low_sum p k w] at h
  rw [h]
  ring

/-- The recursion at `k = 1` (level `p³`). -/
theorem rec_three (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (w : ℕ) :
    A p 3 w = ord p 3 w + (p : ℚ) ^ w * (((p : ℚ) + 1) * A p 1 w - ord p 1 w) := by
  have h := rec_raw p (by omega) 1 w
  rw [chi_sum p le_rfl w] at h
  rw [h, Finset.sum_eq_zero (fun s hs => by rw [lowN_one p h5 s hs, mul_zero])]
  ring

/-- The level `p`: the only trace divisible by `p` is `0`. -/
theorem split_one (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (w : ℕ) :
    A p 1 w = ord p 1 w + term (p ^ 1) w 0 := by
  rw [A, wcs_eq, ord, ← Finset.sum_filter_add_sum_filter_not (hr (p ^ 1)) (fun t => (p : ℤ) ∣ t), add_comm]
  congr 1
  have : (hr (p ^ 1)).filter (fun t => (p : ℤ) ∣ t) = {0} := by
    ext t
    simp only [Finset.mem_filter, mem_hr, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, s, rfl⟩
      push_cast at ht
      have hp5 : (5 : ℤ) ≤ p := by exact_mod_cast h5
      by_contra hs
      have hs0 : s ≠ 0 := fun h => hs (by simp [h])
      have hsq : 0 < s ^ 2 := by positivity
      have hs1 : 1 ≤ s ^ 2 := by linarith
      rw [mul_pow, pow_one] at ht
      nlinarith
    · rintro rfl
      refine ⟨?_, dvd_zero _⟩
      push_cast
      have : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
      nlinarith
  rw [this, Finset.sum_singleton]

/-- The level `p²`: the traces divisible by `p` are `0, ±p`. -/
theorem rec_two (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (w : ℕ) :
    A p 2 w = ord p 2 w + (p : ℚ) ^ w * (((p : ℚ) + 1) * A p 0 w -
      ∑ s ∈ hr (p ^ 0), chiN p 0 s * term (p ^ 0) w s) := by
  have h := rec_raw p (by omega) 0 w
  have hz : ∑ s ∈ hr (p ^ 0), (symTrace w s (p ^ 0 : ℕ) : ℚ) * lowN p 0 s = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs' := mem_hr.1 hs
    push_cast at hs'
    unfold lowN
    rw [if_neg, mul_zero]
    intro hd
    set N := (4 * ((p ^ 0 : ℕ) : ℤ) - s ^ 2).toNat with hN
    have hNz : (N : ℤ) = 4 - s ^ 2 := by
      rw [hN, Int.toNat_of_nonneg (by push_cast; linarith)]; push_cast; ring
    have h1 : 0 < N := by exact_mod_cast (show (0 : ℤ) < N by rw [hNz]; linarith)
    have h4 : N ≤ 4 := by exact_mod_cast (show (N : ℤ) ≤ 4 by rw [hNz]; nlinarith [sq_nonneg s])
    have hle := Nat.le_of_dvd h1 hd
    have h25 : 25 ≤ p ^ 2 := by nlinarith
    omega
  rw [hz, mul_zero, sub_zero, zero_add] at h
  exact h

/-! ## The defect `O_k − B_k` moves by `p^w` -/

/-- `B_k = A_k − p^{w+1}A_{k−2}`, with `A_{−1} = 0`. -/
def Bk (p k w : ℕ) : ℚ := A p k w - if 2 ≤ k then (p : ℚ) ^ (w + 1) * A p (k - 2) w else 0

/-- The defect of the ordinary sum. -/
def D (p k w : ℕ) : ℚ := ord p k w - Bk p k w

theorem D_step (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (w : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    D p (k + 2) w = (p : ℚ) ^ w * D p k w := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    have h := rec_three p h5 w
    simp only [D, Bk, show (2 : ℕ) ≤ 1 + 2 by norm_num, if_true, show ¬ (2 : ℕ) ≤ 1 by norm_num, if_false,
      show 1 + 2 - 2 = 1 by norm_num, sub_zero]
    rw [show (1 + 2 : ℕ) = 3 by norm_num, h]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h := rec_four p (by omega) j w
    simp only [D, Bk, show (2 : ℕ) ≤ j + 2 + 2 by omega, show (2 : ℕ) ≤ j + 2 by omega, if_true,
      show j + 2 + 2 - 2 = j + 2 by omega, show j + 2 - 2 = j by omega]
    rw [show j + 2 + 2 = j + 4 by omega, h]
    ring

/-! ## The combination of weights 12, 4 and 6 -/

/-- `E_k = D^{(10)}_k − 2q⁴D^{(2)}_k − q³D^{(4)}_k`, `q = pᵏ`. -/
def E (p k : ℕ) : ℚ := D p k 10 - 2 * ((p : ℚ) ^ k) ^ 4 * D p k 2 - ((p : ℚ) ^ k) ^ 3 * D p k 4

theorem E_step (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) : E p (k + 2) = (p : ℚ) ^ 10 * E p k := by
  simp only [E, D_step p h5 _ hk]
  ring

theorem symTrace_zero_even (q : ℤ) : ∀ j : ℕ, symTrace (2 * j) 0 q = (-q) ^ j
  | 0 => by simp [symTrace]
  | j + 1 => by
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    simp only [symTrace]
    rw [symTrace_zero_even q j]
    ring

theorem E_one (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : E p 1 = 0 := by
  have hD : ∀ w, D p 1 w = -term (p ^ 1) w 0 := fun w => by
    simp only [D, Bk, show ¬ (2 : ℕ) ≤ 1 by norm_num, if_false, sub_zero]
    rw [split_one p h5 w]
    ring
  have e10 : ∀ q : ℤ, symTrace 10 0 q = -q ^ 5 := fun q => by simp [symTrace]; ring
  have e2 : ∀ q : ℤ, symTrace 2 0 q = -q := fun q => by simp only [symTrace]; ring
  have e4 : ∀ q : ℤ, symTrace 4 0 q = q ^ 2 := fun q => by simp only [symTrace]; ring
  simp only [E, hD, term, e10, e2, e4]
  push_cast
  ring

theorem hr_one (p : ℕ) : hr (p ^ 0) = {-1, 0, 1} := by
  rw [pow_zero]
  ext t
  simp only [mem_hr, Finset.mem_insert, Finset.mem_singleton]
  push_cast
  constructor
  · intro h
    have : t ^ 2 ≤ 3 := by omega
    have h1 : -1 ≤ t := by nlinarith
    have h2 : t ≤ 1 := by nlinarith
    omega
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem E_two (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : E p 2 = 0 := by
  have hD : ∀ w, D p 2 w = (p : ℚ) ^ w * ∑ s ∈ hr (p ^ 0), (chiN p 0 s - 1) * term (p ^ 0) w s := fun w => by
    simp only [D, Bk, show (2 : ℕ) ≤ 2 by norm_num, if_true, show 2 - 2 = 0 by norm_num]
    rw [rec_two p h5 w, A, wcs_eq]
    simp only [sub_mul, Finset.sum_sub_distrib, one_mul]
    ring
  simp only [E, hD, hr_one p]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [term, pow_zero, Nat.cast_one]
  norm_num [symTrace]
  ring

theorem E_eq_zero (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) : ∀ k, 1 ≤ k → E p k = 0
  | 0, h => absurd h (by norm_num)
  | 1, _ => E_one p h5
  | 2, _ => E_two p h5
  | k + 3, _ => by
    rw [show k + 3 = (k + 1) + 2 by ring, E_step p h5 (by omega), E_eq_zero p h5 (k + 1) (by omega), mul_zero]

/-! ## The divisor term at prime powers -/

/-- `λ_j(m) = Σ_{d ∣ m} min(d, m/d)^j`. -/
def lam (m j : ℕ) : ℚ := ∑ d ∈ m.divisors, ((min d (m / d) : ℕ) : ℚ) ^ j

theorem lam_pow (p : ℕ) [hp : Fact p.Prime] (k j : ℕ) :
    lam (p ^ k) j = ∑ i ∈ Finset.range (k + 1), (p : ℚ) ^ (j * min i (k - i)) := by
  unfold lam
  rw [Nat.divisors_prime_pow hp.out k, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [Function.Embedding.coeFn_mk]
  have hm : min (p ^ i) (p ^ (k - i)) = p ^ (min i (k - i)) := by
    rcases le_total i (k - i) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right hp.out.pos h)]
    · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right hp.out.pos h)]
  rw [Nat.pow_div hik hp.out.pos, hm]
  push_cast
  rw [← pow_mul, mul_comm]

theorem lam_succ_succ (p : ℕ) [hp : Fact p.Prime] (k j : ℕ) :
    lam (p ^ (k + 2)) j = (p : ℚ) ^ j * lam (p ^ k) j + 2 := by
  rw [lam_pow, lam_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum]
  have h0 : min 0 (k + 2 - 0) = 0 := by simp
  have hl : min (k + 2) (k + 2 - (k + 2)) = 0 := by simp
  rw [h0, hl]
  simp only [mul_zero, pow_zero]
  have : ∀ i ∈ Finset.range (k + 1), (p : ℚ) ^ (j * min (i + 1) (k + 2 - (i + 1))) =
      (p : ℚ) ^ j * (p : ℚ) ^ (j * min i (k - i)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show min (i + 1) (k + 2 - (i + 1)) = min i (k - i) + 1 by omega, ← pow_add]
    ring_nf
  rw [Finset.sum_congr rfl this]
  ring

theorem lam_one (p : ℕ) [hp : Fact p.Prime] (j : ℕ) : lam (p ^ 1) j = 2 := by
  rw [lam_pow]
  norm_num [Finset.sum_range_succ]

/-! ## The class identity -/

/-- **The class-number half of the tower.** With Eichler–Selberg at the levels `pᵏ` in weights 4 and 6 (`hES2`, `hES4`)
and for `τ` (`hτ`, `T k = τ(pᵏ)`), for every `k ≥ 1`:
`O^{(10)}_k − 2q⁴O^{(2)}_k − q³O^{(4)}_k = 4q⁴ + 2q³ − 2 − 2(τ(pᵏ) − p¹¹τ(pᵏ⁻²))`, `q = pᵏ`. -/
theorem classIdentity (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (T : ℕ → ℚ)
    (hES2 : ∀ k, A p k 2 = -lam (p ^ k) 3 + if Even k then 3 * ((p : ℚ) ^ k) / 6 else 0)
    (hES4 : ∀ k, A p k 4 = -lam (p ^ k) 5 + if Even k then 5 * ((p : ℚ) ^ k) ^ 2 / 6 else 0)
    (hτ : ∀ k, T k = -(1 / 2) * A p k 10 - (1 / 2) * lam (p ^ k) 11 +
      if Even k then 11 * ((p : ℚ) ^ k) ^ 5 / 12 else 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ord p k 10 - 2 * ((p : ℚ) ^ k) ^ 4 * ord p k 2 - ((p : ℚ) ^ k) ^ 3 * ord p k 4 =
      4 * ((p : ℚ) ^ k) ^ 4 + 2 * ((p : ℚ) ^ k) ^ 3 - 2 -
        2 * (T k - if 2 ≤ k then (p : ℚ) ^ 11 * T (k - 2) else 0) := by
  have hE := E_eq_zero p h5 k hk
  have hA10 : ∀ k, A p k 10 = -2 * T k - lam (p ^ k) 11 + if Even k then 11 * ((p : ℚ) ^ k) ^ 5 / 6 else 0 := by
    intro k; rw [hτ k]; split_ifs <;> ring
  simp only [E, D, Bk] at hE
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    simp only [show ¬ (2 : ℕ) ≤ 1 by norm_num, if_false, sub_zero] at hE ⊢
    rw [hES2 1, hES4 1, hA10 1, lam_one, lam_one, lam_one] at hE
    simp only [show ¬ Even 1 from Nat.not_even_one, if_false, add_zero] at hE
    linear_combination hE
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [show (2 : ℕ) ≤ j + 2 by omega, if_true, show j + 2 - 2 = j by omega] at hE ⊢
    rw [hES2 (j + 2), hES4 (j + 2), hA10 (j + 2), hES2 j, hES4 j, hA10 j, lam_succ_succ, lam_succ_succ,
      lam_succ_succ] at hE
    have hev : Even (j + 2) ↔ Even j := by simp [Nat.even_add]
    by_cases he : Even j
    · simp only [he, hev.2 he, if_true] at hE
      linear_combination hE
    · simp only [he, mt hev.1 he, if_false, add_zero] at hE
      linear_combination hE

end RH.TowerShape
