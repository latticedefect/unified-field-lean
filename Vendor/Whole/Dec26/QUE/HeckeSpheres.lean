import Vendor.Whole.Dec26.QUE.HeckeTree
import Vendor.Whole.Dec24.GravityLaw.CoverSum

/-!
# Quantum unique ergodicity, second piece: the mass of a Hecke wave spreads over its Hecke spheres in `ℍ`

Tom 2026-12-26: "go after quantum unique ergodicity".

`HeckeTree.lean` proves the spreading estimate on the abstract `(q + 1)`-regular tree. Here it is put on the modular surface, for the
tree's own odd Hecke waves (`RH.BilliardBound.HeckeWave`). The sublattices of index `pᵏ` of the lattice `⟨1, z⟩` are the pairs
`a = p^{k−i}`, `d = pⁱ`, `0 ≤ b < pⁱ`, with shape `(a z + b)/d` (`allCovers`, `pt`); the sum of `F` over all of them is the tree's
`coverSum` (`RH.GravityLaw.HoleLattice`). The **Hecke sphere** of radius `k` around `z` is the primitive ones, `gcd(a, b, d) = 1`
(`heckeSet`): the vertices at distance `k` from `z` on the Hecke tree of `p` through `z`.

* **`cover_split`**: `coverSum_{k+2} F = sphere_{k+2} F + coverSum_k F`: the non-primitive sublattices of index `p^{k+2}` are `p` times
  those of index `pᵏ`, with the same shape. **`card_heckeSet`**: the sphere of radius `k ≥ 1` has `(p + 1) p^{k−1}` points.
* **`wave_sphere`**: for an odd Hecke wave `ψ` the sum over the sphere is `c_k(λ_p) ψ(z)`, `c_k = U_{k+1} − U_{k−1}` from the tree's
  `wave_coverSum` (`U` the Lucas sequence of `λ_p`, `p`); with `λ_p` real (`HeckeWave.lam_real`) these satisfy the sphere recurrence
  (`sphereSums_wave`).
* **`wave_pair_spread`**: for every odd Hecke wave, every prime `p`, every point `z` of `ℍ` and every `k ≥ 1`,
  `Σ_{sphere k} |ψ|² + Σ_{sphere k+1} |ψ|² ≥ p/(p+1) · ((p + 1)² − λ_p²)/(p² (1 + |λ_p|/(2√p))) · |ψ(z)|²`;
  **`wave_ball_spread`**: the Hecke ball of radius `2j` around `z` holds at least `j` times that. No Ramanujan bound is assumed; the
  constant is positive whenever `|λ_p| < p + 1`.

This is the estimate behind Lindenstrauss's Hecke recurrence, on the waves themselves. Not here: the passage to the limit measures
(`RH.GravityLaw.Root`'s `HeckeRecurrent`, `Vendor/Whole/Dec25/LimitsAreArea/Lindenstrauss.lean`), the positive entropy and the
classification. Standard axioms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QUE

open Finset RH.GravityLaw.HoleLattice RH.BilliardBound RH.LucasDiophantine

/-! ## The sublattices of index `pᵏ`, and the primitive ones -/

/-- The sublattices of index `pᵏ`: `⟨i, b⟩` is `a = p^{k−i}`, `d = pⁱ`, `0 ≤ b < pⁱ`. -/
def allCovers (p k : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (k + 1)).sigma fun i => range (p ^ i)

/-- The shape of the sublattice `⟨i, b⟩` of `⟨1, z⟩`: `(p^{k−i} z + b)/pⁱ`. -/
def pt (p k : ℕ) (x : Σ _ : ℕ, ℕ) (z : ℂ) : ℂ := ((p : ℂ) ^ (k - x.1) * z + (x.2 : ℂ)) / (p : ℂ) ^ x.1

/-- Primitive: `gcd(a, b, d) = 1`, i.e. `a = 1`, or `d = 1`, or `p ∤ b`. -/
def IsPrim (p k : ℕ) (x : Σ _ : ℕ, ℕ) : Prop := x.1 = 0 ∨ x.1 = k ∨ ¬ p ∣ x.2

instance (p k : ℕ) (x : Σ _ : ℕ, ℕ) : Decidable (IsPrim p k x) := by unfold IsPrim; infer_instance

/-- **The Hecke sphere of radius `k`** around `z`: the primitive sublattices of index `pᵏ`. -/
def heckeSet (p k : ℕ) : Finset (Σ _ : ℕ, ℕ) := (allCovers p k).filter (IsPrim p k)

/-- The sum of `F` over the Hecke sphere. -/
def heckeSphere (p k : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∑ x ∈ heckeSet p k, F (pt p k x z)

theorem coverSum_eq (p k : ℕ) (F : ℂ → ℂ) (z : ℂ) : coverSum p k F z = ∑ x ∈ allCovers p k, F (pt p k x z) := by
  rw [allCovers, sum_sigma]; rfl

/-- **The non-primitive sublattices of index `p^{k+2}` are `p` times those of index `pᵏ`.** -/
theorem cover_split {p : ℕ} (hp : 0 < p) (k : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    coverSum p (k + 2) F z = heckeSphere p (k + 2) F z + coverSum p k F z := by
  rw [coverSum_eq, coverSum_eq, heckeSphere, heckeSet, ← sum_filter_add_sum_filter_not (allCovers p (k + 2)) (IsPrim p (k + 2))]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  refine (sum_nbij' (fun x => ⟨x.1 - 1, x.2 / p⟩) (fun x => ⟨x.1 + 1, p * x.2⟩) ?_ ?_ ?_ ?_ ?_)
  · rintro ⟨i, b⟩ hx
    simp only [mem_filter, allCovers, mem_sigma, mem_range, IsPrim, not_or, not_not] at hx ⊢
    obtain ⟨⟨hi, hb⟩, hi0, hik, hpb⟩ := hx
    obtain ⟨c, rfl⟩ := hpb
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_div_cancel_left c hp]
    have : p ^ i = p * p ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this] at hb
    exact Nat.lt_of_mul_lt_mul_left hb
  · rintro ⟨i, b⟩ hx
    simp only [mem_filter, allCovers, mem_sigma, mem_range, IsPrim, not_or, not_not] at hx ⊢
    refine ⟨⟨by omega, ?_⟩, by omega, by omega, dvd_mul_right p b⟩
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hx.2 hp
  · rintro ⟨i, b⟩ hx
    simp only [mem_filter, allCovers, mem_sigma, mem_range, IsPrim, not_or, not_not] at hx
    obtain ⟨⟨hi, hb⟩, hi0, hik, c, rfl⟩ := hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    exact ⟨by omega, by rw [Nat.mul_div_cancel_left c hp]⟩
  · rintro ⟨i, b⟩ _
    simp only [Sigma.mk.injEq, heq_eq_eq]
    exact ⟨by omega, Nat.mul_div_cancel_left b hp⟩
  · rintro ⟨i, b⟩ hx
    simp only [mem_filter, allCovers, mem_sigma, mem_range, IsPrim, not_or, not_not] at hx
    obtain ⟨⟨hi, hb⟩, hi0, hik, c, rfl⟩ := hx
    simp only [pt, Nat.mul_div_cancel_left c hp]
    congr 1
    have e1 : k + 2 - i = (k - (i - 1)) + 1 := by omega
    have e2 : i = (i - 1) + 1 := by omega
    rw [e1, pow_succ]
    conv_lhs => rw [e2]
    rw [pow_succ]
    push_cast
    field_simp

/-- **The Hecke sphere of radius `k ≥ 1` has `(p + 1) p^{k−1}` points.** -/
theorem card_heckeSet {p : ℕ} (hp : 0 < p) (k : ℕ) (hk : 1 ≤ k) : (heckeSet p k).card = (p + 1) * p ^ (k - 1) := by
  have key : ∀ z : ℂ, ((heckeSet p k).card : ℂ) = heckeSphere p k (fun _ => 1) z := fun z => by
    simp [heckeSphere]
  apply Nat.cast_injective (R := ℂ)
  rw [key 0]
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · obtain rfl : k = 1 := by omega
    have : heckeSphere p 1 (fun _ => 1) 0 = coverSum p 1 (fun _ => 1) 0 := by
      rw [coverSum_eq, heckeSphere, heckeSet, filter_true_of_mem]
      rintro ⟨i, b⟩ hx
      simp only [allCovers, mem_sigma, mem_range] at hx
      simp only [IsPrim]; omega
    rw [this, cover_count]; simp [sum_range_succ]; ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h := cover_split hp j (fun _ => 1) 0
    rw [cover_count, cover_count] at h
    have : heckeSphere p (j + 2) (fun _ => 1) 0 = (p : ℂ) ^ (j + 1) + (p : ℂ) ^ (j + 2) := by
      rw [sum_range_succ, sum_range_succ] at h; linear_combination -h
    rw [this, show j + 2 - 1 = j + 1 by omega]; push_cast; ring

/-! ## The waves -/

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The sphere coefficients: `c_k = U_{k+1} − U_{k−1}`, over any commutative ring. -/
def sphereCoeff {R : Type*} [CommRing R] (P Q : R) (k : ℕ) : R :=
  lucasU P Q (k + 1) - if 2 ≤ k then lucasU P Q (k - 1) else 0

theorem lucasU_ofReal (P Q : ℝ) : ∀ n, lucasU (P : ℂ) (Q : ℂ) n = ((lucasU P Q n : ℝ) : ℂ)
  | 0 => by simp [lucasU]
  | 1 => by simp [lucasU]
  | n + 2 => by simp [lucasU_add_two, lucasU_ofReal P Q n, lucasU_ofReal P Q (n + 1)]

theorem sphereCoeff_ofReal (P Q : ℝ) (k : ℕ) : sphereCoeff (P : ℂ) (Q : ℂ) k = ((sphereCoeff P Q k : ℝ) : ℂ) := by
  unfold sphereCoeff; split_ifs <;> simp [lucasU_ofReal]

/-- **The sum of a Hecke wave over a Hecke sphere** is `c_k(λ_p) ψ(z)`. -/
theorem wave_sphere (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    heckeSphere p k ψ z = sphereCoeff (lam p) (p : ℂ) k * ψ z := by
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · have hall : heckeSet p k = allCovers p k := by
      rw [heckeSet, filter_true_of_mem]
      rintro ⟨i, b⟩ hx
      simp only [allCovers, mem_sigma, mem_range] at hx
      simp only [IsPrim]; omega
    rw [heckeSphere, hall, ← coverSum_eq, wave_coverSum h hp k z hz, sphereCoeff, if_neg (by omega), sub_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hs := cover_split hp.pos j ψ z
    rw [wave_coverSum h hp _ z hz, wave_coverSum h hp _ z hz] at hs
    rw [sphereCoeff, if_pos h2, show j + 2 - 1 = j + 1 by omega]
    linear_combination -hs

/-- With `λ_p` real the sphere coefficients satisfy the sphere recurrence of the `(p + 1)`-regular tree. -/
theorem sphereSums_wave (l q : ℝ) : SphereSums q l (sphereCoeff l q) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sphereCoeff, lucasU]
  · simp [sphereCoeff, lucasU]; ring
  · intro k hk
    simp only [sphereCoeff, if_pos (by omega : 2 ≤ k + 2), if_pos (by omega : 2 ≤ k + 1)]
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · obtain rfl : k = 1 := by omega
      simp [lucasU]; ring
    · rw [if_pos h2, show k + 2 - 1 = (k - 1) + 2 by omega, show k + 1 - 1 = k by omega,
        show k + 2 + 1 = (k + 1) + 2 by omega, show k + 1 + 1 = k + 2 by omega]
      rw [lucasU_add_two l q (k + 1), lucasU_add_two l q (k - 1), show k - 1 + 1 = k by omega]; ring

/-- Cauchy–Schwarz on a sphere: `‖Σ f‖² ≤ |S| Σ ‖f‖²`. -/
theorem norm_sum_sq_le {ι : Type*} (S : Finset ι) (f : ι → ℂ) : ‖∑ x ∈ S, f x‖ ^ 2 ≤ S.card * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  have h1 : ‖∑ x ∈ S, f x‖ ≤ ∑ x ∈ S, ‖f x‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => ‖f x‖)
  calc ‖∑ x ∈ S, f x‖ ^ 2 ≤ (∑ x ∈ S, ‖f x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- **The mass of a Hecke wave on two consecutive Hecke spheres around any point holds a fixed share of `|ψ(z)|²`.** -/
theorem wave_pair_spread (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) (k : ℕ) (hk : 1 ≤ k) :
    (p : ℝ) / (p + 1) * ((((p : ℝ) + 1) ^ 2 - (lam p).re ^ 2) / ((p : ℝ) ^ 2 * (1 + |(lam p).re| / (2 * √(p : ℝ))))) * ‖ψ z‖ ^ 2 ≤
      ∑ x ∈ heckeSet p k, ‖ψ (pt p k x z)‖ ^ 2 + ∑ x ∈ heckeSet p (k + 1), ‖ψ (pt p (k + 1) x z)‖ ^ 2 := by
  set l := (lam p).re
  set q : ℝ := (p : ℝ) with hqdef
  have hq : 0 < q := Nat.cast_pos.mpr hp.pos
  have hl : lam p = (l : ℂ) := by
    apply Complex.ext <;> simp [l, h.lam_real hp]
  have spread := sphere_spread hq (sphereSums_wave l q) k hk
  have c0 : sphereCoeff l q 0 = 1 := by simp [sphereCoeff, lucasU]
  rw [c0, one_pow, mul_one] at spread
  -- Cauchy–Schwarz on the sphere of radius j ≥ 1: q/(q+1) · c_j²/q^j · ‖ψ z‖² ≤ Σ ‖ψ‖²
  have cs : ∀ j, 1 ≤ j → q / (q + 1) * (sphereCoeff l q j ^ 2 / q ^ j) * ‖ψ z‖ ^ 2 ≤ ∑ x ∈ heckeSet p j, ‖ψ (pt p j x z)‖ ^ 2 := by
    intro j hj
    have hsum := wave_sphere h hp hz j
    have hc : sphereCoeff (lam p) ((p : ℕ) : ℂ) j = ((sphereCoeff l q j : ℝ) : ℂ) := by
      have e := sphereCoeff_ofReal l q j
      rw [hl]; convert e using 2
    rw [hc] at hsum
    have h1 := norm_sum_sq_le (heckeSet p j) (fun x => ψ (pt p j x z))
    rw [← heckeSphere, hsum, card_heckeSet hp.pos j hj, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    push_cast at h1
    try rw [← hqdef] at h1
    have hpow : q ^ j = q * q ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    have hqj : 0 < q ^ (j - 1) := pow_pos hq _
    have e2 : q / (q + 1) * (sphereCoeff l q j ^ 2 / q ^ j) * ‖ψ z‖ ^ 2 =
        sphereCoeff l q j ^ 2 * ‖ψ z‖ ^ 2 / ((q + 1) * q ^ (j - 1)) := by
      rw [hpow]; field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    nlinarith [h1]
  have c1 := cs k hk
  have c2 := cs (k + 1) (by omega)
  have hqm : 0 ≤ q / (q + 1) * ‖ψ z‖ ^ 2 := by positivity
  calc q / (q + 1) * (((q + 1) ^ 2 - l ^ 2) / (q ^ 2 * (1 + |l| / (2 * √q)))) * ‖ψ z‖ ^ 2
      = q / (q + 1) * ‖ψ z‖ ^ 2 * (((q + 1) ^ 2 - l ^ 2) / (q ^ 2 * (1 + |l| / (2 * √q)))) := by ring
    _ ≤ q / (q + 1) * ‖ψ z‖ ^ 2 * (sphereCoeff l q k ^ 2 / q ^ k + sphereCoeff l q (k + 1) ^ 2 / q ^ (k + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hqm
        simpa [mul_comm, mul_assoc, mul_left_comm] using spread
    _ = q / (q + 1) * (sphereCoeff l q k ^ 2 / q ^ k) * ‖ψ z‖ ^ 2 +
        q / (q + 1) * (sphereCoeff l q (k + 1) ^ 2 / q ^ (k + 1)) * ‖ψ z‖ ^ 2 := by ring
    _ ≤ _ := add_le_add c1 c2

/-- **The Hecke ball of radius `2j` around any point holds at least `j` shares of `|ψ(z)|²`.** -/
theorem wave_ball_spread (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) (j : ℕ) :
    (j : ℝ) * ((p : ℝ) / (p + 1) * ((((p : ℝ) + 1) ^ 2 - (lam p).re ^ 2) / ((p : ℝ) ^ 2 * (1 + |(lam p).re| / (2 * √(p : ℝ))))) *
      ‖ψ z‖ ^ 2) ≤ ∑ k ∈ range (2 * j + 1), ∑ x ∈ heckeSet p k, ‖ψ (pt p k x z)‖ ^ 2 := by
  induction j with
  | zero => simp; positivity
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have hp2 := wave_pair_spread h hp hz (2 * j + 1) (by omega)
    push_cast
    linarith

end RH.QUE
