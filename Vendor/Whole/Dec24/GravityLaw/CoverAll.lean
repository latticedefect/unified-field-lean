import Vendor.Whole.Dec24.GravityLaw.CoverEuler

/-!
# The covers of every degree, and Hecke's recursion for them

A cover of degree `n` of the symmetry torus is a sublattice of index `n` of its period lattice: a lattice with basis `(a, 0)`,
`(b, d)`, `a d = n`, `0 ≤ b < d`. On it the shape `z` of the torus becomes `(a z + b)/d`.

* `coverAll n F z = Σ_{a d = n} Σ_{b < d} F((a z + b)/d)`: the sum of `F` over all covers of degree `n`.
* **`coverOp_coverAll`**: for `F` of period one, a prime `p` and `n ≥ 1`:
  `coverOp p (coverAll n F) = coverAll (p n) F + [p ∣ n] · p · coverAll (n/p) F`. Covering the covers of degree `n` by the `p + 1`
  covers of degree `p` gives every cover of degree `p n` once and, when `p ∣ n`, every cover of degree `n/p` again `p` times (the
  lattice shrunk by `p`). It is Hecke's recursion `T_p T_n = T_{pn} + p T_{n/p}`, proved on the covers.
* `coverAll_one`, `coverAll_prime`, **`coverAll_prime_pow`**: degree `1` is `F`, degree `p` is `coverOp p`, and degree `pᵏ` is the
  `coverSum p k` of `CoverSum.lean`.
* **`coverAll_coprime`**: for `F` of period one and `m`, `n` coprime, the covers of degree `m` of the covers of degree `n` are
  the covers of degree `m n`, each once (`coverAll_per`: the sum over the covers of degree `n` again has period one).

The counting behind it: `sum_residues` (for `a` coprime to `p`, the numbers `a j + p b`, `j < p`, `b < d`, run once through the
residues mod `p d`), and the split of the pairs `a d = p n` by whether `p` divides `a` (`sum_dA_filter_dvd`,
`sum_dA_filter_not_dvd`, `sum_dA_dvd`).

On the proof path: with it the sum over the covers of every degree of an odd Hecke wave is computed in `CoverL.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Finset

/-! ## 1. Residues -/

theorem sum_range_zmod (d : ℕ) [NeZero d] (H : ZMod d → ℂ) : ∑ b ∈ range d, H (b : ZMod d) = ∑ x : ZMod d, H x :=
  Finset.sum_nbij' (fun b => (b : ZMod d)) ZMod.val (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) (fun _ hb => ZMod.val_cast_of_lt (Finset.mem_range.1 hb))
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)

theorem per_mod {G : ℕ → ℂ} {d : ℕ} (hG : ∀ r, G (r + d) = G r) (n : ℕ) : G n = G (n % d) := by
  have key : ∀ q r, G (r + d * q) = G r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.mul_succ, ← Nat.add_assoc, hG, ih]
  conv_lhs => rw [← Nat.mod_add_div n d]
  exact key _ _

/-- Multiplication by a unit permutes the residues. -/
theorem sum_mul_unit {G : ℕ → ℂ} {d a : ℕ} (hd : 0 < d) (hG : ∀ r, G (r + d) = G r) (ha : Nat.Coprime a d) :
    ∑ j ∈ range d, G (a * j) = ∑ r ∈ range d, G r := by
  have : NeZero d := ⟨hd.ne'⟩
  have hval : ∀ n : ℕ, G n = G ((n : ZMod d)).val := fun n => by rw [ZMod.val_natCast]; exact per_mod hG n
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime a ha
  have hu : (u : ZMod d) = (a : ZMod d) := ZMod.coe_unitOfCoprime a ha
  calc ∑ j ∈ range d, G (a * j) = ∑ j ∈ range d, G (((u : ZMod d) * (j : ZMod d))).val := by
        refine sum_congr rfl fun j _ => ?_
        rw [hval, hu]
        push_cast
        rfl
    _ = ∑ x : ZMod d, G ((u : ZMod d) * x).val := sum_range_zmod d fun x => G ((u : ZMod d) * x).val
    _ = ∑ x : ZMod d, G x.val := Fintype.sum_equiv (Units.mulLeft u) _ _ fun _ => rfl
    _ = ∑ r ∈ range d, G ((r : ZMod d)).val := (sum_range_zmod d fun x => G x.val).symm
    _ = ∑ r ∈ range d, G r := sum_congr rfl fun r _ => (hval r).symm

/-- For `a` coprime to `p`, the numbers `a j + p b`, `j < p`, `b < d`, run once through the residues mod `p d`. -/
theorem sum_residues {g : ℕ → ℂ} {p d a : ℕ} (hp : 0 < p) (hg : ∀ m, g (m + p * d) = g m) (ha : Nat.Coprime a p) :
    ∑ j ∈ range p, ∑ b ∈ range d, g (a * j + p * b) = ∑ m ∈ range (p * d), g m := by
  have hG : ∀ r, ∑ b ∈ range d, g (r + p + p * b) = ∑ b ∈ range d, g (r + p * b) := by
    intro r
    have h1 := Finset.sum_range_succ' (fun b => g (r + p * b)) d
    have h2 := Finset.sum_range_succ (fun b => g (r + p * b)) d
    have h3 : g (r + p * d) = g (r + p * 0) := by rw [hg, Nat.mul_zero, Nat.add_zero]
    have e : ∑ b ∈ range d, g (r + p + p * b) = ∑ b ∈ range d, g (r + p * (b + 1)) :=
      sum_congr rfl fun b _ => by congr 1; ring
    beta_reduce at h1 h2
    rw [e]
    linear_combination -h1 + h2 + h3
  calc ∑ j ∈ range p, ∑ b ∈ range d, g (a * j + p * b)
      = ∑ r ∈ range p, ∑ b ∈ range d, g (r + p * b) :=
        sum_mul_unit (G := fun r => ∑ b ∈ range d, g (r + p * b)) hp hG ha
    _ = ∑ b ∈ range d, ∑ r ∈ range p, g (r + p * b) := Finset.sum_comm
    _ = ∑ m ∈ range (d * p), g m := (sum_range_mul_eq g p d).symm
    _ = ∑ m ∈ range (p * d), g m := by rw [Nat.mul_comm]

/-! ## 2. The covers with `a`, `d` given -/

variable {F : ℂ → ℂ}

/-- The sum of `F` over the covers with basis `(a, 0)`, `(b, d)`, `b < d`. -/
def blk (a d : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∑ b ∈ range d, F (((a : ℂ) * z + b) / (d : ℂ))

/-- **The sum of `F` over all covers of degree `n`.** -/
def coverAll (n : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∑ x ∈ n.divisorsAntidiagonal, blk x.1 x.2 F z

theorem blk_mul (p a d : ℕ) (F : ℂ → ℂ) (z : ℂ) : blk a d F (p * z) = blk (p * a) d F z := by
  unfold blk
  refine sum_congr rfl fun b _ => ?_
  congr 1
  push_cast
  ring

/-- For `F` of period one and `a` coprime to `p`: the covers of degree `p` of the covers `(a, d)` are the covers `(a, p d)`. -/
theorem blk_div_coprime (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p d a : ℕ} (hp : 0 < p) (hd : 0 < d) (ha0 : 0 < a)
    (ha : Nat.Coprime a p) {z : ℂ} (hz : 0 < z.im) :
    ∑ j ∈ range p, blk a d F ((z + j) / p) = blk a (p * d) F z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hgper : ∀ m : ℕ, F (((a : ℂ) * z + ((m + p * d : ℕ) : ℂ)) / ((p * d : ℕ) : ℂ)) =
      F (((a : ℂ) * z + (m : ℂ)) / ((p * d : ℕ) : ℂ)) := by
    intro m
    have hw : 0 < (((a : ℂ) * z + (m : ℂ)) / ((p * d : ℕ) : ℂ)).im :=
      im_div_nat (im_add_nat (im_nat_mul hz ha0) m) (Nat.mul_pos hp hd)
    rw [← hper _ hw]
    congr 1
    push_cast
    field_simp
    ring
  have hR := sum_residues (g := fun m : ℕ => F (((a : ℂ) * z + (m : ℂ)) / ((p * d : ℕ) : ℂ))) hp hgper ha
  beta_reduce at hR
  unfold blk
  refine Eq.trans ?_ hR
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  congr 1
  push_cast
  field_simp
  ring

/-- For `F` of period one: the covers of degree `p` of the covers `(p a, d)` are the covers `(a, d)`, each `p` times. -/
theorem blk_div_dvd (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (a : ℕ) (ha : 0 < a)
    {z : ℂ} (hz : 0 < z.im) : ∑ j ∈ range p, blk (p * a) d F ((z + j) / p) = p * blk a d F z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have key : ∀ j ∈ range p, blk (p * a) d F ((z + j) / p) = blk a d F z := by
    intro j _
    have h := sum_shift_nat hper hd (a * j) (im_nat_mul hz ha)
    unfold blk
    rw [← h]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## 3. The pairs `a d = p n` -/

/-- The pairs `a d = p n` with `p ∣ a` are the pairs `a d = n` with `a` multiplied by `p`. -/
theorem sum_dA_filter_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ (p * n).divisorsAntidiagonal.filter (fun x => p ∣ x.1), f x.1 x.2 =
      ∑ y ∈ n.divisorsAntidiagonal, f (p * y.1) y.2 := by
  refine Finset.sum_nbij' (fun x => (x.1 / p, x.2)) (fun y => (p * y.1, y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx1
    obtain ⟨c, hc⟩ := hx2
    refine Nat.mem_divisorsAntidiagonal.2 ⟨?_, hn.ne'⟩
    show x.1 / p * x.2 = n
    rw [hc, Nat.mul_div_cancel_left _ hp.pos]
    rw [hc, Nat.mul_assoc] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  · intro y hy
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hy
    refine Finset.mem_filter.2 ⟨Nat.mem_divisorsAntidiagonal.2 ⟨?_, (Nat.mul_pos hp.pos hn).ne'⟩, Dvd.intro _ rfl⟩
    show p * y.1 * y.2 = p * n
    rw [Nat.mul_assoc, hmul]
  · intro x hx
    obtain ⟨_, hx2⟩ := Finset.mem_filter.1 hx
    exact Prod.ext (Nat.mul_div_cancel' hx2) rfl
  · intro y _
    exact Prod.ext (Nat.mul_div_cancel_left _ hp.pos) rfl
  · intro x hx
    obtain ⟨_, hx2⟩ := Finset.mem_filter.1 hx
    show f x.1 x.2 = f (p * (x.1 / p)) x.2
    rw [Nat.mul_div_cancel' hx2]

/-- The pairs `a d = p n` with `p ∤ a` are the pairs `a d = n` with `p ∤ a` and `d` multiplied by `p`. -/
theorem sum_dA_filter_not_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ (p * n).divisorsAntidiagonal.filter (fun x => ¬p ∣ x.1), f x.1 x.2 =
      ∑ y ∈ n.divisorsAntidiagonal.filter (fun y => ¬p ∣ y.1), f y.1 (p * y.2) := by
  have hdvd : ∀ x ∈ (p * n).divisorsAntidiagonal.filter (fun x => ¬p ∣ x.1), p ∣ x.2 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx1
    have h : p ∣ x.1 * x.2 := by rw [hmul]; exact Dvd.intro _ rfl
    exact (hp.dvd_mul.1 h).resolve_left hx2
  refine Finset.sum_nbij' (fun x => (x.1, x.2 / p)) (fun y => (y.1, p * y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx1
    obtain ⟨c, hc⟩ := hdvd x hx
    refine Finset.mem_filter.2 ⟨Nat.mem_divisorsAntidiagonal.2 ⟨?_, hn.ne'⟩, hx2⟩
    show x.1 * (x.2 / p) = n
    rw [hc, Nat.mul_div_cancel_left _ hp.pos]
    rw [hc, Nat.mul_left_comm] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  · intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hy1
    refine Finset.mem_filter.2 ⟨Nat.mem_divisorsAntidiagonal.2 ⟨?_, (Nat.mul_pos hp.pos hn).ne'⟩, hy2⟩
    show y.1 * (p * y.2) = p * n
    rw [Nat.mul_left_comm, hmul]
  · intro x hx
    exact Prod.ext rfl (Nat.mul_div_cancel' (hdvd x hx))
  · intro y _
    exact Prod.ext rfl (Nat.mul_div_cancel_left _ hp.pos)
  · intro x hx
    show f x.1 x.2 = f x.1 (p * (x.2 / p))
    rw [Nat.mul_div_cancel' (hdvd x hx)]

/-- The pairs `a d = n` with `p ∣ a`: none unless `p ∣ n`, and then the pairs `a d = n/p` with `a` multiplied by `p`. -/
theorem sum_dA_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (fun x => p ∣ x.1), f x.1 x.2 =
      if p ∣ n then ∑ y ∈ (n / p).divisorsAntidiagonal, f (p * y.1) y.2 else 0 := by
  split_ifs with hpn
  · obtain ⟨m, rfl⟩ := hpn
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [Nat.mul_div_cancel_left _ hp.pos]
    exact sum_dA_filter_dvd hp hm f
  · refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx1
    exact absurd (by rw [← hmul]; exact hx2.mul_right _) hpn

/-! ## 4. Hecke's recursion for the covers -/

theorem dA_pos {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ n.divisorsAntidiagonal) : 0 < x.1 ∧ 0 < x.2 := by
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  constructor <;> refine Nat.pos_of_ne_zero fun h0 => hn ?_
  · rw [← hmul, h0, Nat.zero_mul]
  · rw [← hmul, h0, Nat.mul_zero]

/-- **Hecke's recursion on the covers.** For `F` of period one, `p` prime and `n ≥ 1`: the covers of degree `p` of the covers of
degree `n` are the covers of degree `p n`, each once, and, when `p ∣ n`, the covers of degree `n/p`, each `p` times. -/
theorem coverOp_coverAll (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {z : ℂ}
    (hz : 0 < z.im) :
    coverOp p (coverAll n F) z = coverAll (p * n) F z + if p ∣ n then (p : ℂ) * coverAll (n / p) F z else 0 := by
  have e1 : coverAll n F (p * z) = ∑ x ∈ n.divisorsAntidiagonal, blk (p * x.1) x.2 F z := by
    unfold coverAll
    exact sum_congr rfl fun x _ => blk_mul p x.1 x.2 F z
  have e2 : ∑ j ∈ range p, coverAll n F ((z + j) / p) =
      (∑ x ∈ n.divisorsAntidiagonal.filter (fun x => p ∣ x.1), (p : ℂ) * blk (x.1 / p) x.2 F z) +
        ∑ x ∈ n.divisorsAntidiagonal.filter (fun x => ¬p ∣ x.1), blk x.1 (p * x.2) F z := by
    unfold coverAll
    rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not n.divisorsAntidiagonal (fun x => p ∣ x.1)]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, ⟨c, hc⟩⟩ := Finset.mem_filter.1 hx
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => by
        have := (dA_pos hx1).1
        rw [hc, h0, Nat.mul_zero] at this
        exact lt_irrefl _ this
      rw [hc, Nat.mul_div_cancel_left _ hp.pos]
      exact blk_div_dvd hper hp.pos (dA_pos hx1).2 c hc0 hz
    · refine sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact blk_div_coprime hper hp.pos (dA_pos hx1).2 (dA_pos hx1).1
        ((Nat.Prime.coprime_iff_not_dvd hp).2 hx2).symm hz
  have e3 := sum_dA_dvd hp hn (fun a d => (p : ℂ) * blk (a / p) d F z)
  have e4 := sum_dA_filter_dvd hp hn (fun a d => blk a d F z)
  have e5 := sum_dA_filter_not_dvd hp hn (fun a d => blk a d F z)
  have e6 := Finset.sum_filter_add_sum_filter_not (p * n).divisorsAntidiagonal (fun x => p ∣ x.1)
    (fun x => blk x.1 x.2 F z)
  beta_reduce at e3 e4 e5 e6
  have hall : coverAll (p * n) F z = ∑ y ∈ n.divisorsAntidiagonal, blk (p * y.1) y.2 F z +
      ∑ y ∈ n.divisorsAntidiagonal.filter (fun y => ¬p ∣ y.1), blk y.1 (p * y.2) F z := by
    unfold coverAll
    rw [← e6, e4, e5]
  have hite : (∑ x ∈ n.divisorsAntidiagonal.filter (fun x => p ∣ x.1), (p : ℂ) * blk (x.1 / p) x.2 F z) =
      if p ∣ n then (p : ℂ) * coverAll (n / p) F z else 0 := by
    rw [e3]
    split_ifs with h
    · unfold coverAll
      rw [Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Nat.mul_div_cancel_left _ hp.pos]
    · rfl
  unfold coverOp
  rw [e1, e2, hall, hite]
  ring

/-! ## 5. Degrees `1`, `p` and `pᵏ` -/

theorem coverAll_one (F : ℂ → ℂ) (z : ℂ) : coverAll 1 F z = F z := by
  simp [coverAll, blk]

/-- The covers of degree `p` are those of `coverOp p`. -/
theorem coverAll_prime (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) :
    coverAll p F z = coverOp p F z := by
  have h := coverOp_coverAll hper hp Nat.one_pos hz
  have hnd : ¬p ∣ 1 := fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)
  rw [if_neg hnd, add_zero, Nat.mul_one] at h
  rw [← h]
  unfold coverOp
  simp only [coverAll_one]

/-- **The covers of degree `pᵏ` are those of `coverSum p k`.** -/
theorem coverAll_prime_pow (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (z : ℂ), 0 < z.im → coverAll (p ^ k) F z = coverSum p k F z
  | 0, z, _ => by rw [pow_zero, coverAll_one, coverSum_zero]
  | 1, z, hz => by rw [pow_one, coverAll_prime hper hp hz, coverSum_one]
  | k + 2, z, hz => by
    have ih0 := coverAll_prime_pow hper hp k z hz
    have ih1 := coverAll_prime_pow hper hp (k + 1)
    have h1 := coverOp_coverAll hper hp (pow_pos hp.pos (k + 1)) hz
    have h2 := coverOp_coverSum hper hp.pos hz k
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [if_pos hdvd, hdiv, ← pow_succ'] at h1
    have hop : coverOp p (coverAll (p ^ (k + 1)) F) z = coverOp p (coverSum p (k + 1) F) z := by
      unfold coverOp
      rw [ih1 _ (im_nat_mul hz hp.pos)]
      congr 1
      exact Finset.sum_congr rfl fun j _ => ih1 _ (im_div_nat (im_add_nat hz j) hp.pos)
    linear_combination h1.symm + hop + h2 - (p : ℂ) * ih0

/-! ## 6. Covers of coprime degrees compose -/

theorem blk_per (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) {z : ℂ} (hz : 0 < z.im) :
    blk a d F (z + 1) = blk a d F z := by
  have h := sum_shift_nat hper hd a (im_nat_mul hz ha)
  unfold blk
  rw [← h]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  ring

/-- The sum over the covers of degree `n` of a function of period one has period one. -/
theorem coverAll_per (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) (n : ℕ) (w : ℂ) (hw : 0 < w.im) :
    coverAll n F (w + 1) = coverAll n F w := by
  unfold coverAll
  exact sum_congr rfl fun x hx => blk_per hper (dA_pos hx).1 (dA_pos hx).2 hw

theorem coverOp_congr {G H : ℂ → ℂ} (hG : ∀ w : ℂ, 0 < w.im → G w = H w) {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) :
    coverOp p G z = coverOp p H z := by
  unfold coverOp
  rw [hG _ (im_nat_mul hz hp), Finset.sum_congr rfl fun j _ => hG _ (im_div_nat (im_add_nat hz j) hp)]

/-- **Covers of coprime degrees compose.** For `F` of period one and `m`, `n` coprime: the covers of degree `m` of the covers of
degree `n` are the covers of degree `m n`, each once. -/
theorem coverAll_coprime (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ, 0 < m → Nat.Coprime m n → ∀ z : ℂ, 0 < z.im → coverAll m (coverAll n F) z = coverAll (m * n) F z := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmn z hz
    obtain rfl | h1 : m = 1 ∨ 1 < m := by omega
    · rw [coverAll_one, Nat.one_mul]
    · obtain ⟨p, hp, k, rfl⟩ : ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ, m = p * k :=
        ⟨m.minFac, Nat.minFac_prime h1.ne', Nat.minFac_dvd m⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      have hkm : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
      have hkn : Nat.Coprime k n := Nat.Coprime.coprime_dvd_left (Dvd.intro_left p rfl) hmn
      have hpn : ¬p ∣ n := fun hd => by
        have hg : p ∣ Nat.gcd (p * k) n := Nat.dvd_gcd (Dvd.intro k rfl) hd
        rw [Nat.Coprime.gcd_eq_one hmn] at hg
        exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
      have r1 := coverOp_coverAll (F := coverAll n F) (coverAll_per hper n) hp hk0 hz
      have r2 := coverOp_coverAll hper hp (Nat.mul_pos hk0 hn) hz
      have hop : coverOp p (coverAll k (coverAll n F)) z = coverOp p (coverAll (k * n) F) z :=
        coverOp_congr (fun w hw => ih k hkm hk0 hkn w hw) hp.pos hz
      rw [Nat.mul_assoc]
      by_cases hpk : p ∣ k
      · have hpkn : p ∣ k * n := hpk.mul_right n
        have hdiv : k * n / p = k / p * n := by rw [Nat.mul_comm k n, Nat.mul_div_assoc n hpk, Nat.mul_comm]
        have hq0 : 0 < k / p := Nat.div_pos (Nat.le_of_dvd hk0 hpk) hp.pos
        have hqm : k / p < p * k := lt_of_le_of_lt (Nat.div_le_self k p) hkm
        have hqn : Nat.Coprime (k / p) n := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hpk) hkn
        have ih2 := ih (k / p) hqm hq0 hqn z hz
        rw [if_pos hpk] at r1
        rw [if_pos hpkn, hdiv] at r2
        linear_combination -r1 + r2 + hop - (p : ℂ) * ih2
      · have hpkn : ¬p ∣ k * n := fun hd => (hp.dvd_mul.1 hd).elim hpk hpn
        rw [if_neg hpk, add_zero] at r1
        rw [if_neg hpkn, add_zero] at r2
        linear_combination -r1 + r2 + hop

end RH.GravityLaw.HoleLattice
