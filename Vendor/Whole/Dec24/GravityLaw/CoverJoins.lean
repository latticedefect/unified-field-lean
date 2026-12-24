import Vendor.Whole.Dec24.GravityLaw.CoverL
import Vendor.Whole.Dec21.BilliardBound.Hecke
import Vendor.FLT.Theorems.Thm_ModularCurve_card_primCosetReps_eq_dedekindPsi

/-!
# The covers joined to the Hecke operators, the Hecke tower and the coset representatives already in the tree

The search of every folder for the covers of every degree (`coverAll`, `CoverAll.lean`) found the same object three times.

**1. The Hecke operator of 2026-12-21** (`RH.BilliardBound.heckeOp`, `heckePQ`, `heckeOp_heckeOp`,
`Vendor/Whole/Dec21/BilliardBound/Hecke.lean`), on functions of the upper half-plane.
* `coverOp_eq_heckeOp`: `coverOp p` is `heckeOp p`.
* `blk_eq_gen`: the covers `(a, d)` are the maps `RH.BilliardBound.gen a d b`, `b < d`.
* `per_of_period_one`: period one on the upper half-plane is `RH.BilliardBound.Per`.
* **`heckePQ_eq_coverAll`**: for distinct primes `heckePQ p q` is `coverAll (p q)`; `heckeOp_heckeOp` (`T_p T_q = T_{pq}`) is the
  case `m = p`, `n = q` of `coverAll_coprime`.

**2. The Hecke tower of the thesis** (`RH.Thesis.HeckeTower`, `Definitions/Def_RH_Thesis_HeckeTower.lean`: the laws of a Brandt
tower, `T_one`, `multiplicative`, `recursion`, `ward_prime`; from them
`RHClose.BrandtHeckeMultiplication.realHeckeMatrix_mul_eq_sum_divisors` in
`intake/raw/thesis_rh/lean_rh_final/RHClose/BrandtHeckeMultiplication.lean` derives `T_m T_n = Σ_{d ∣ (m,n)} d T_{mn/d²}`).
* **`cover_tower`**: on functions of period one the covers satisfy those four laws: degree `1` is the identity, coprime degrees
  compose, `coverAll (p^(k+2)) = coverAll p ∘ coverAll (p^(k+1)) − p · coverAll (p^k)`, and the constant is an eigenfunction of
  the covers of degree `p` with eigenvalue `p + 1`.

**3. OpenAI's coset representatives** (`ModularCurve.primCosetReps N`: the `(a, b, d)` with `a d = N`, `b < d`,
`gcd(a, b, d) = 1`; `ModularCurve.card_primCosetReps_eq_dedekindPsi`: there are `ψ(N)` of them;
`PeriodPair.exists_mem_primCosetReps_and_jLattice_eq_of_isAddCyclic`: a sublattice `L' ⊆ L` of index `N` with cyclic quotient has
`j(L) = j(τ)`, `j(L') = j((aτ + b)/d)` for one of them).
* `primCover N F z`: the sum of `F` over the primitive covers of degree `N`.
* **`coverAll_eq_sum_primCover`**: `coverAll n F z = Σ_{g² ∣ n} primCover (n/g²) F z`. A cover of degree `n` is a primitive cover
  of degree `n/g²` of the torus scaled by `g`.
* `primCover_count`, **`sigma_eq_sum_dedekindPsi`**: counting, `σ₁(n) = Σ_{g² ∣ n} ψ(n/g²)`.

What is not here: that `coverAll m` and `coverAll n` commute when `m`, `n` share a prime (the tower's `commute`), and the
divisor-sum law `coverAll m ∘ coverAll n = Σ_{d ∣ (m,n)} d · coverAll (mn/d²)` on the covers.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Finset RH.BilliardBound RH.HeckeTau
open UpperHalfPlane hiding I

/-! ## 1. The Hecke operator of 2026-12-21 -/

theorem coverOp_eq_heckeOp (p : ℕ) [Fact p.Prime] (F : ℂ → ℂ) (z : ℍ) :
    coverOp p F z = heckeOp p (fun w : ℍ => F w) z := by
  simp only [coverOp, heckeOp, coe_up, coe_down, Int.cast_natCast]

theorem blk_eq_gen (a d : ℕ+) (F : ℂ → ℂ) (z : ℍ) :
    blk a d F z = ∑ b ∈ range d, F (gen a d (b : ℤ) z) := by
  simp only [blk, coe_gen, Int.cast_natCast]

theorem per_of_period_one {F : ℂ → ℂ} (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) : Per (fun w : ℍ => F w) := by
  have key : ∀ (k : ℕ) (w : ℂ), 0 < w.im → F (w + k) = F w := by
    intro k
    induction k with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw
      have h1 := hper (w + k) (by simpa using hw)
      rw [← ih w hw, ← h1]
      congr 1
      push_cast
      ring
  intro n z
  show F (((n : ℝ) +ᵥ z : ℍ) : ℂ) = F z
  rw [UpperHalfPlane.coe_vadd]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · calc F ((((k : ℤ) : ℝ) : ℂ) + z) = F ((z : ℂ) + k) := by congr 1; push_cast; ring
      _ = F z := key k z z.im_pos
  · have hw : 0 < (-(k : ℂ) + (z : ℂ)).im := by simpa using z.im_pos
    calc F ((((-(k : ℤ) : ℤ) : ℝ) : ℂ) + z) = F (-(k : ℂ) + z) := by congr 1; push_cast; ring
      _ = F (-(k : ℂ) + z + k) := (key k _ hw).symm
      _ = F z := by congr 1; ring

/-- **For distinct primes `heckePQ p q` is the sum over the covers of degree `p q`.** -/
theorem heckePQ_eq_coverAll {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q) {F : ℂ → ℂ}
    (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) (z : ℍ) :
    heckePQ p q (fun w : ℍ => F w) z = coverAll (p * q) F z := by
  have hz : 0 < (z : ℂ).im := z.im_pos
  have e : heckeOp q (fun w : ℍ => F w) = fun w : ℍ => coverOp q F w :=
    funext fun w => (coverOp_eq_heckeOp q F w).symm
  rw [← heckeOp_heckeOp (per_of_period_one hper) hpq z, e, ← coverOp_eq_heckeOp p (coverOp q F) z,
    coverOp_congr (fun w hw => (coverAll_prime hper hq.out hw).symm) hp.out.pos hz,
    ← coverAll_prime (coverAll_per hper q) hp.out hz]
  exact coverAll_coprime hper hq.out.pos p hp.out.pos ((Nat.coprime_primes hp.out hq.out).2 hpq) z hz

/-! ## 2. The laws of a Hecke tower -/

/-- **The covers satisfy the laws of a Hecke tower** (`RH.Thesis.HeckeTower`: `T_one`, `multiplicative`, `recursion`,
`ward_prime`), on functions of period one. -/
theorem cover_tower {F : ℂ → ℂ} (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) :
    (∀ z : ℂ, coverAll 1 F z = F z) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → ∀ z : ℂ, 0 < z.im →
      coverAll m (coverAll n F) z = coverAll (m * n) F z) ∧
    (∀ p k : ℕ, p.Prime → ∀ z : ℂ, 0 < z.im →
      coverAll (p ^ (k + 2)) F z = coverAll p (coverAll (p ^ (k + 1)) F) z - (p : ℂ) * coverAll (p ^ k) F z) ∧
    ∀ p : ℕ, p.Prime → ∀ z : ℂ, coverAll p (fun _ => 1) z = (p : ℂ) + 1 := by
  refine ⟨coverAll_one F, fun m n hm hn hmn z hz => coverAll_coprime hper hn m hm hmn z hz, fun p k hp z hz => ?_,
    fun p hp z => ?_⟩
  · have h1 := coverOp_coverAll hper hp (pow_pos hp.pos (k + 1)) hz
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [if_pos hdvd, hdiv, ← pow_succ'] at h1
    rw [coverAll_prime (coverAll_per hper _) hp hz]
    linear_combination -h1
  · rw [cover_count_all, ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]
    push_cast
    ring

/-! ## 3. The primitive covers are OpenAI's coset representatives -/

/-- The sum of `F` over the primitive covers of degree `N`: the `(a z + b)/d` with `(a, b, d)` in
`ModularCurve.primCosetReps N`. -/
def primCover (N : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ t ∈ ModularCurve.primCosetReps N, F (((t.1 : ℂ) * z + (t.2.1 : ℂ)) / (t.2.2 : ℂ))

theorem prim_forward {n a b d g : ℕ} (hn : 0 < n) (had : a * d = n) (hb : b < d) (hg : Nat.gcd a (Nat.gcd b d) = g) :
    0 < g ∧ g ≤ n ∧ g ^ 2 ∣ n ∧ a / g * (d / g) = n / g ^ 2 ∧ b / g < d / g ∧
      Nat.gcd (a / g) (Nat.gcd (b / g) (d / g)) = 1 ∧ g * (a / g) = a ∧ g * (b / g) = b ∧ g * (d / g) = d := by
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at had; omega)
  have hga : g ∣ a := hg ▸ Nat.gcd_dvd_left _ _
  have hgbd : g ∣ Nat.gcd b d := hg ▸ Nat.gcd_dvd_right _ _
  have hgb : g ∣ b := hgbd.trans (Nat.gcd_dvd_left _ _)
  have hgd : g ∣ d := hgbd.trans (Nat.gcd_dvd_right _ _)
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ ha0
  have hsq : g ^ 2 ∣ n := by rw [← had, sq]; exact Nat.mul_dvd_mul hga hgd
  refine ⟨hg0, ?_, hsq, ?_, ?_, ?_, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb, Nat.mul_div_cancel' hgd⟩
  · exact Nat.le_of_dvd hn (hga.trans (Dvd.intro d had))
  · rw [Nat.div_mul_div_comm hga hgd, had, sq]
  · exact Nat.div_lt_div_of_lt_of_dvd hgd hb
  · rw [Nat.gcd_div hgb hgd, Nat.gcd_div hga hgbd, hg]
    exact Nat.div_self hg0

theorem prim_backward {n g a b d : ℕ} (hg : 0 < g) (hsq : g ^ 2 ∣ n) (had : a * d = n / g ^ 2) (hb : b < d)
    (hgcd : Nat.gcd a (Nat.gcd b d) = 1) :
    g * a * (g * d) = n ∧ g * b < g * d ∧ Nat.gcd (g * a) (Nat.gcd (g * b) (g * d)) = g := by
  refine ⟨?_, (Nat.mul_lt_mul_left hg).2 hb, ?_⟩
  · calc g * a * (g * d) = g ^ 2 * (a * d) := by ring
      _ = n := by rw [had, Nat.mul_div_cancel' hsq]
  · rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hgcd, Nat.mul_one]

/-- **Every cover is a primitive cover of the torus scaled by `g`**: `coverAll n F z = Σ_{g² ∣ n} primCover (n/g²) F z`. -/
theorem coverAll_eq_sum_primCover {n : ℕ} (hn : 0 < n) (F : ℂ → ℂ) (z : ℂ) :
    coverAll n F z = ∑ g ∈ (range (n + 1)).filter (fun g => 0 < g ∧ g ^ 2 ∣ n), primCover (n / g ^ 2) F z := by
  unfold coverAll blk primCover
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨Nat.gcd x.1.1 (Nat.gcd x.2 x.1.2), x.1.1 / Nat.gcd x.1.1 (Nat.gcd x.2 x.1.2),
      x.2 / Nat.gcd x.1.1 (Nat.gcd x.2 x.1.2), x.1.2 / Nat.gcd x.1.1 (Nat.gcd x.2 x.1.2)⟩)
    (fun y => ⟨(y.1 * y.2.1, y.1 * y.2.2.2), y.1 * y.2.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, d⟩, b⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_range] at hx
    obtain ⟨⟨had, -⟩, hb⟩ := hx
    obtain ⟨hg0, hgn, hsq, h1, h2, h3, -, -, -⟩ := prim_forward hn had hb rfl
    have hN : n / (Nat.gcd a (Nat.gcd b d)) ^ 2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hsq) (pow_pos hg0 2)).ne'
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le hgn, hg0, hsq⟩, (ModularCurve.mem_primCosetReps hN).2 ⟨h1, h2, h3⟩⟩
  · rintro ⟨g, a, b, d⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨⟨-, hg0, hsq⟩, ht⟩ := hy
    have hN : n / g ^ 2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hsq) (pow_pos hg0 2)).ne'
    obtain ⟨had, hb, hgcd⟩ := (ModularCurve.mem_primCosetReps hN).1 ht
    obtain ⟨h1, h2, -⟩ := prim_backward hg0 hsq had hb hgcd
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_range]
    exact ⟨⟨h1, hn.ne'⟩, h2⟩
  · rintro ⟨⟨a, d⟩, b⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_range] at hx
    obtain ⟨⟨had, -⟩, hb⟩ := hx
    obtain ⟨-, -, -, -, -, -, e1, e2, e3⟩ := prim_forward hn had hb rfl
    simp only [e1, e2, e3]
  · rintro ⟨g, a, b, d⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨⟨-, hg0, hsq⟩, ht⟩ := hy
    have hN : n / g ^ 2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hsq) (pow_pos hg0 2)).ne'
    obtain ⟨had, hb, hgcd⟩ := (ModularCurve.mem_primCosetReps hN).1 ht
    obtain ⟨-, -, e⟩ := prim_backward hg0 hsq had hb hgcd
    simp only [e, Nat.mul_div_cancel_left _ hg0]
  · rintro ⟨⟨a, d⟩, b⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_range] at hx
    obtain ⟨⟨had, -⟩, hb⟩ := hx
    obtain ⟨g, hg⟩ : ∃ g : ℕ, Nat.gcd a (Nat.gcd b d) = g := ⟨_, rfl⟩
    obtain ⟨hg0, -, -, -, h2, -, e1, e2, e3⟩ := prim_forward hn had hb hg
    have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hdc : ((d / g : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ((Nat.zero_le _).trans_lt h2).ne'
    have e1' : (a : ℂ) = (g : ℂ) * ((a / g : ℕ) : ℂ) := by exact_mod_cast e1.symm
    have e2' : (b : ℂ) = (g : ℂ) * ((b / g : ℕ) : ℂ) := by exact_mod_cast e2.symm
    have e3' : (d : ℂ) = (g : ℂ) * ((d / g : ℕ) : ℂ) := by exact_mod_cast e3.symm
    simp only [hg]
    congr 1
    rw [e1', e2', e3']
    field_simp

/-- There are `ψ(N)` primitive covers of degree `N`. -/
theorem primCover_count {N : ℕ} (hN : N ≠ 0) (z : ℂ) :
    primCover N (fun _ => 1) z = (ModularCurve.dedekindPsi N : ℂ) := by
  simp [primCover, ModularCurve.card_primCosetReps_eq_dedekindPsi N hN]

/-- **`σ₁(n) = Σ_{g² ∣ n} ψ(n/g²)`**: the covers of degree `n` counted by their primitive parts. -/
theorem sigma_eq_sum_dedekindPsi {n : ℕ} (hn : 0 < n) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) =
      ∑ g ∈ (range (n + 1)).filter (fun g => 0 < g ∧ g ^ 2 ∣ n), (ModularCurve.dedekindPsi (n / g ^ 2) : ℂ) := by
  rw [← cover_count_all n 0, coverAll_eq_sum_primCover hn]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨-, hg0, hsq⟩ := Finset.mem_filter.1 hg
  exact primCover_count (Nat.div_pos (Nat.le_of_dvd hn hsq) (pow_pos hg0 2)).ne' 0

end RH.GravityLaw.HoleLattice
