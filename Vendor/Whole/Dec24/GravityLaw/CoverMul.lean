import Vendor.Whole.Dec24.GravityLaw.CoverJoins

/-!
# Hecke's multiplication law on the covers, and the covers commute

`coverAll n F` (`CoverAll.lean`) is the sum of `F` over the covers of degree `n` of the symmetry torus.

* **`coverAll_mul`**: for `F` of period one and `m, n ≥ 1`:
  `coverAll m (coverAll n F) = Σ_{d ∣ gcd(m, n)} d · coverAll (m n / d²) F`. The covers of degree `m` of the covers of degree `n`
  are, for each common divisor `d`, the covers of degree `m n/d²`, each `d` times (the torus scaled by `d`).
* **`coverAll_comm`**: `coverAll m (coverAll n F) = coverAll n (coverAll m F)`; covers of any two degrees commute.
* **`coverAll_prime_pow_mul`**: `coverAll (p^a) (coverAll (p^b) F) = Σ_{i ≤ min(a, b)} pⁱ · coverAll (p^(a+b−2i)) F`.
* **`wave_coeff_mul`**: for an odd Hecke wave, with the `b` of `wave_cover_sum` (the wave's Hecke-normalised Fourier coefficients):
  `b(m) b(n) = Σ_{d ∣ gcd(m, n)} b(m n/d²)`.

The proof of `coverAll_mul` is by induction on `m` from the prime step `coverOp_coverAll` alone, through an identity on sums over
common divisors (`hecke_divisor_identity`): the common divisors of `p k` and `n` are those of `k` and `n` together with the
`p d`, `d` a common divisor of `k` and `n` with `p d ∤ k`, `p d ∣ n` (`sum_cd_step`).

This is the law `RHClose.BrandtHeckeMultiplication.realHeckeMatrix_mul_eq_sum_divisors` and
`realHeckeMatrix_primePow_mul` (`intake/raw/thesis_rh/lean_rh_final/RHClose/BrandtHeckeMultiplication.lean`) prove for the Brandt
matrices of a Hecke tower from the tower's laws; here it is proved on the covers, and `coverAll_comm` is the tower's law
`commute` (`RH.Thesis.HeckeTower`), the one `cover_tower` left out.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Finset RH.BilliardBound

/-! ## 1. Sums over the common divisors -/

theorem mem_cd {m n d : ℕ} (hn : 0 < n) : d ∈ (Nat.gcd m n).divisors ↔ d ∣ m ∧ d ∣ n := by
  rw [Nat.mem_divisors, Nat.dvd_gcd_iff]
  exact and_iff_left (Nat.gcd_pos_of_pos_right m hn).ne'

theorem dvd_of_dvd_mul_not_dvd {p k e : ℕ} (hp : p.Prime) (h1 : e ∣ p * k) (h3 : ¬e ∣ k) : p ∣ e := by
  by_contra hpe
  exact h3 (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm h1)

/-- The common divisors of `p k` and `n` are those of `k` and `n`, together with the `p d` for `d` a common divisor of `k` and
`n` with `p d ∤ k` and `p d ∣ n`. -/
theorem sum_cd_step {p k n : ℕ} (hp : p.Prime) (hn : 0 < n) (f : ℕ → ℂ) :
    ∑ e ∈ (Nat.gcd (p * k) n).divisors, f e =
      ∑ d ∈ (Nat.gcd k n).divisors, (f d + if ¬p * d ∣ k ∧ p * d ∣ n then f (p * d) else 0) := by
  have hL : ∑ e ∈ (Nat.gcd (p * k) n).divisors, f e =
      ∑ e ∈ (Nat.gcd (p * k) n).divisors with e ∣ k, f e + ∑ e ∈ (Nat.gcd (p * k) n).divisors with ¬e ∣ k, f e :=
    (Finset.sum_filter_add_sum_filter_not (Nat.gcd (p * k) n).divisors (fun e => e ∣ k) f).symm
  have hR : ∑ d ∈ (Nat.gcd k n).divisors, (f d + if ¬p * d ∣ k ∧ p * d ∣ n then f (p * d) else 0) =
      ∑ d ∈ (Nat.gcd k n).divisors, f d + ∑ d ∈ (Nat.gcd k n).divisors with (¬p * d ∣ k ∧ p * d ∣ n), f (p * d) := by
    rw [Finset.sum_add_distrib, Finset.sum_filter]
  rw [hL, hR]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    rw [Finset.mem_filter, mem_cd hn, mem_cd hn]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.mul_left p, h2⟩, h1⟩
  · refine Finset.sum_nbij' (fun e => e / p) (fun d => p * d) ?_ ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, mem_cd hn] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      obtain ⟨d, rfl⟩ := dvd_of_dvd_mul_not_dvd hp h1 h3
      rw [Nat.mul_div_cancel_left _ hp.pos, Finset.mem_filter, mem_cd hn]
      exact ⟨⟨(Nat.mul_dvd_mul_iff_left hp.pos).1 h1, (Dvd.intro_left p rfl).trans h2⟩, h3, h2⟩
    · intro d hd
      rw [Finset.mem_filter, mem_cd hn] at hd
      obtain ⟨⟨h1, -⟩, h3, h4⟩ := hd
      rw [Finset.mem_filter, mem_cd hn]
      exact ⟨⟨Nat.mul_dvd_mul_left p h1, h4⟩, h3⟩
    · intro e he
      rw [Finset.mem_filter, mem_cd hn] at he
      exact Nat.mul_div_cancel' (dvd_of_dvd_mul_not_dvd hp he.1.1 he.2)
    · intro d _
      exact Nat.mul_div_cancel_left _ hp.pos
    · intro e he
      rw [Finset.mem_filter, mem_cd hn] at he
      show f e = f (p * (e / p))
      rw [Nat.mul_div_cancel' (dvd_of_dvd_mul_not_dvd hp he.1.1 he.2)]

/-- For `p ∣ k`, the common divisors of `k/p` and `n` are the common divisors `d` of `k` and `n` with `p d ∣ k`. -/
theorem sum_cd_div {p k n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpk : p ∣ k) (f : ℕ → ℂ) :
    ∑ d ∈ (Nat.gcd (k / p) n).divisors, f d = ∑ d ∈ (Nat.gcd k n).divisors, if p * d ∣ k then f d else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  obtain ⟨k₁, rfl⟩ := hpk
  rw [Nat.mul_div_cancel_left _ hp.pos, Finset.mem_filter, mem_cd hn, mem_cd hn, Nat.mul_dvd_mul_iff_left hp.pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.mul_left p, h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩
    exact ⟨h1, h2⟩

theorem cd_arith {p k n d : ℕ} (hp : p.Prime) (hdk : d ∣ k) (hdn : d ∣ n) (hd : 0 < d) :
    p * k * n / d ^ 2 = p * (k * n / d ^ 2) ∧
      (p ∣ k * n / d ^ 2 ↔ p * d ∣ k ∨ p * d ∣ n) ∧
      p * k * n / (p * d) ^ 2 = k * n / d ^ 2 / p ∧
      (p * d ∣ k → k / p * n / d ^ 2 = k * n / d ^ 2 / p) := by
  obtain ⟨k', rfl⟩ := hdk
  obtain ⟨n', rfl⟩ := hdn
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have e0 : d * k' * (d * n') / d ^ 2 = k' * n' := by
    rw [show d * k' * (d * n') = d ^ 2 * (k' * n') by ring, Nat.mul_div_cancel_left _ hd2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0, show p * (d * k') * (d * n') = d ^ 2 * (p * (k' * n')) by ring, Nat.mul_div_cancel_left _ hd2]
  · rw [e0, hp.dvd_mul, Nat.mul_comm p d, Nat.mul_dvd_mul_iff_left hd, Nat.mul_dvd_mul_iff_left hd]
  · rw [e0, show p * (d * k') * (d * n') = p * d ^ 2 * (k' * n') by ring, show (p * d) ^ 2 = p * d ^ 2 * p by ring,
      Nat.mul_div_mul_left _ _ (Nat.mul_pos hp.pos hd2)]
  · intro h
    rw [Nat.mul_comm p d, Nat.mul_dvd_mul_iff_left hd] at h
    obtain ⟨k'', rfl⟩ := h
    rw [e0, show d * (p * k'') = p * (d * k'') by ring, Nat.mul_div_cancel_left _ hp.pos,
      show d * k'' * (d * n') = d ^ 2 * (k'' * n') by ring, Nat.mul_div_cancel_left _ hd2,
      show p * k'' * n' = p * (k'' * n') by ring, Nat.mul_div_cancel_left _ hp.pos]

/-- **The identity on sums over common divisors behind Hecke's multiplication law**, for any `X : ℕ → ℂ`. -/
theorem hecke_divisor_identity {p k n : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : 0 < n) (X : ℕ → ℂ) :
    ∑ d ∈ (Nat.gcd k n).divisors,
        (d : ℂ) * (X (p * (k * n / d ^ 2)) + if p ∣ k * n / d ^ 2 then (p : ℂ) * X (k * n / d ^ 2 / p) else 0) =
      ∑ e ∈ (Nat.gcd (p * k) n).divisors, (e : ℂ) * X (p * k * n / e ^ 2) +
        if p ∣ k then (p : ℂ) * ∑ d ∈ (Nat.gcd (k / p) n).divisors, (d : ℂ) * X (k / p * n / d ^ 2) else 0 := by
  have h1 := sum_cd_step (k := k) hp hn (fun e => (e : ℂ) * X (p * k * n / e ^ 2))
  beta_reduce at h1
  have h2 : (if p ∣ k then (p : ℂ) * ∑ d ∈ (Nat.gcd (k / p) n).divisors, (d : ℂ) * X (k / p * n / d ^ 2) else 0) =
      ∑ d ∈ (Nat.gcd k n).divisors, if p * d ∣ k then (p : ℂ) * ((d : ℂ) * X (k / p * n / d ^ 2)) else 0 := by
    by_cases hpk : p ∣ k
    · rw [if_pos hpk, sum_cd_div hp hn hpk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : p * d ∣ k
      · rw [if_pos hd, if_pos hd]
      · rw [if_neg hd, if_neg hd, mul_zero]
    · rw [if_neg hpk]
      symm
      refine Finset.sum_eq_zero fun d _ => ?_
      exact if_neg fun h => hpk ((Dvd.intro d rfl).trans h)
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hdk, hdn⟩ := (mem_cd hn).1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdk hk
  obtain ⟨a1, a2, a3, a4⟩ := cd_arith hp hdk hdn hd0
  rw [a1]
  by_cases hA : p * d ∣ k
  · have hB : p ∣ k * n / d ^ 2 := a2.2 (Or.inl hA)
    rw [if_pos hB, if_neg (fun h => h.1 hA), if_pos hA, a4 hA]
    ring
  · by_cases hC : p * d ∣ n
    · have hB : p ∣ k * n / d ^ 2 := a2.2 (Or.inr hC)
      rw [if_pos hB, if_pos ⟨hA, hC⟩, if_neg hA, a3]
      push_cast
      ring
    · have hB : ¬p ∣ k * n / d ^ 2 := fun h => (a2.1 h).elim hA hC
      rw [if_neg hB, if_neg (fun h => hC h.2), if_neg hA]
      ring

/-! ## 2. Hecke's multiplication law on the covers -/

theorem coverOp_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (G : ι → ℂ → ℂ) (p : ℕ) (z : ℂ) :
    coverOp p (fun w => ∑ i ∈ s, c i * G i w) z = ∑ i ∈ s, c i * coverOp p (G i) z := by
  unfold coverOp
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  ring

variable {F : ℂ → ℂ}

/-- **Hecke's multiplication law on the covers.** For `F` of period one and `m, n ≥ 1`: the covers of degree `m` of the covers
of degree `n` are, for each common divisor `d` of `m` and `n`, the covers of degree `m n/d²`, each `d` times. -/
theorem coverAll_mul (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ, 0 < m → ∀ z : ℂ, 0 < z.im →
      coverAll m (coverAll n F) z = ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) * coverAll (m * n / d ^ 2) F z := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm z hz
    obtain rfl | h1 : m = 1 ∨ 1 < m := by omega
    · simp [coverAll_one]
    · obtain ⟨p, hp, k, rfl⟩ : ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ, m = p * k :=
        ⟨m.minFac, Nat.minFac_prime h1.ne', Nat.minFac_dvd m⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      have hkm : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
      have r1 := coverOp_coverAll (F := coverAll n F) (coverAll_per hper n) hp hk0 hz
      have hop : coverOp p (coverAll k (coverAll n F)) z =
          ∑ d ∈ (Nat.gcd k n).divisors, (d : ℂ) * coverOp p (coverAll (k * n / d ^ 2) F) z := by
        rw [coverOp_congr (fun w hw => ih k hkm hk0 w hw) hp.pos hz]
        exact coverOp_sum_mul _ (fun d : ℕ => (d : ℂ)) (fun d => coverAll (k * n / d ^ 2) F) p z
      have hterm : ∀ d ∈ (Nat.gcd k n).divisors, coverOp p (coverAll (k * n / d ^ 2) F) z =
          coverAll (p * (k * n / d ^ 2)) F z +
            if p ∣ k * n / d ^ 2 then (p : ℂ) * coverAll (k * n / d ^ 2 / p) F z else 0 := by
        intro d hd
        obtain ⟨hdk, hdn⟩ := (mem_cd hn).1 hd
        have hpos : 0 < k * n / d ^ 2 :=
          Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hk0 hn) (by rw [sq]; exact Nat.mul_dvd_mul hdk hdn))
            (pow_pos (Nat.pos_of_dvd_of_pos hdk hk0) 2)
        exact coverOp_coverAll hper hp hpos hz
      have hop2 : coverOp p (coverAll k (coverAll n F)) z =
          ∑ d ∈ (Nat.gcd k n).divisors, (d : ℂ) * (coverAll (p * (k * n / d ^ 2)) F z +
            if p ∣ k * n / d ^ 2 then (p : ℂ) * coverAll (k * n / d ^ 2 / p) F z else 0) := by
        rw [hop]
        exact Finset.sum_congr rfl fun d hd => by rw [hterm d hd]
      have hid := hecke_divisor_identity hp hk0 hn (fun j => coverAll j F z)
      beta_reduce at hid
      have hsec : (if p ∣ k then (p : ℂ) * coverAll (k / p) (coverAll n F) z else 0) =
          if p ∣ k then (p : ℂ) * ∑ d ∈ (Nat.gcd (k / p) n).divisors, (d : ℂ) * coverAll (k / p * n / d ^ 2) F z
          else 0 := by
        by_cases hpk : p ∣ k
        · rw [if_pos hpk, if_pos hpk,
            ih (k / p) (lt_of_le_of_lt (Nat.div_le_self k p) hkm) (Nat.div_pos (Nat.le_of_dvd hk0 hpk) hp.pos) z hz]
        · rw [if_neg hpk, if_neg hpk]
      rw [hsec] at r1
      linear_combination -r1 + hop2 + hid

/-- **The covers of any two degrees commute.** -/
theorem coverAll_comm (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {z : ℂ}
    (hz : 0 < z.im) : coverAll m (coverAll n F) z = coverAll n (coverAll m F) z := by
  rw [coverAll_mul hper hn m hm z hz, coverAll_mul hper hm n hn z hz, Nat.gcd_comm m n, Nat.mul_comm m n]

/-- **The prime-power law.** `coverAll (p^a) (coverAll (p^b) F) = Σ_{i ≤ min(a, b)} pⁱ · coverAll (p^(a+b−2i)) F`. -/
theorem coverAll_prime_pow_mul (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : p.Prime) (a b : ℕ) {z : ℂ}
    (hz : 0 < z.im) :
    coverAll (p ^ a) (coverAll (p ^ b) F) z =
      ∑ i ∈ range (min a b + 1), (p : ℂ) ^ i * coverAll (p ^ (a + b - 2 * i)) F z := by
  have hg : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, Nat.gcd_eq_left (pow_dvd_pow p hab)]
    · rw [min_eq_right hab, Nat.gcd_eq_right (pow_dvd_pow p hab)]
  rw [coverAll_mul hper (pow_pos hp.pos b) (p ^ a) (pow_pos hp.pos a) z hz, hg, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ min a b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h2 : 2 * i ≤ a + b := by
    have h3 := le_min_iff.1 hi'
    omega
  have e : p ^ a * p ^ b / (p ^ i) ^ 2 = p ^ (a + b - 2 * i) := by
    rw [← pow_add, ← pow_mul, Nat.mul_comm i 2, Nat.pow_div h2 hp.pos]
  rw [e]
  push_cast
  ring

/-! ## 3. The wave's coefficients -/

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

theorem coverAll_congr_mul {G H : ℂ → ℂ} {c : ℂ} (hG : ∀ w : ℂ, 0 < w.im → G w = c * H w) (n : ℕ) {z : ℂ}
    (hz : 0 < z.im) : coverAll n G z = c * coverAll n H z := by
  unfold coverAll blk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact hG _ (im_div_nat (im_add_nat (im_nat_mul hz (dA_pos hx).1) b) (dA_pos hx).2)

/-- **The wave's coefficients multiply by Hecke's law**: for an odd Hecke wave and `b` with Hecke's recursion and
`b(p) = λ_p/√p`, `b(m) b(n) = Σ_{d ∣ gcd(m, n)} b(m n/d²)` for `m, n ≥ 1`. -/
theorem wave_coeff_mul (h : HeckeWave ψ s lam) {b : ℕ → ℂ} (hb : HeckeRec b)
    (hbp : ∀ p : ℕ, p.Prime → b p = lam p / ((√(p : ℝ) : ℝ) : ℂ)) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    b m * b n = ∑ d ∈ (Nat.gcd m n).divisors, b (m * n / d ^ 2) := by
  have hall := wave_coverAll h hb hbp
  obtain ⟨q, hq, hψz⟩ := h.ne
  have hz : 0 < ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I).im := by simpa using hq.2.2.1
  generalize (q.1 : ℂ) + (q.2 : ℂ) * Complex.I = z at hz hψz
  have hmul := coverAll_mul (wave_per h) hn m hm z hz
  rw [coverAll_congr_mul (fun w hw => hall n hn w hw) m hz, hall m hm z hz] at hmul
  have hsm : (0 : ℝ) < m := by exact_mod_cast hm
  have hsn : (0 : ℝ) < n := by exact_mod_cast hn
  have hmc : ((√(m : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hsm).ne'
  have hnc : ((√(n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hsn).ne'
  have hterm : ∀ d ∈ (Nat.gcd m n).divisors, (d : ℂ) * coverAll (m * n / d ^ 2) ψ z =
      ((√(m : ℝ) : ℝ) : ℂ) * ((√(n : ℝ) : ℝ) : ℂ) * ψ z * b (m * n / d ^ 2) := by
    intro d hd
    obtain ⟨hdm, hdn⟩ := (mem_cd hn).1 hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
    have hdvd : d ^ 2 ∣ m * n := by rw [sq]; exact Nat.mul_dvd_mul hdm hdn
    have hpos : 0 < m * n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm hn) hdvd) (pow_pos hd0 2)
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    have hsq : √(((m * n / d ^ 2 : ℕ) : ℝ)) = √(m : ℝ) * √(n : ℝ) / d := by
      rw [Nat.cast_div hdvd (by positivity), Nat.cast_mul, Nat.cast_pow, Real.sqrt_div (by positivity),
        Real.sqrt_sq hdr.le, Real.sqrt_mul hsm.le]
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [hall _ hpos z hz, hsq]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hmul
  have hne : ((√(m : ℝ) : ℝ) : ℂ) * ((√(n : ℝ) : ℝ) : ℂ) * ψ z ≠ 0 := mul_ne_zero (mul_ne_zero hmc hnc) hψz
  refine mul_left_cancel₀ hne ?_
  rw [← hmul]
  ring

end RH.GravityLaw.HoleLattice
