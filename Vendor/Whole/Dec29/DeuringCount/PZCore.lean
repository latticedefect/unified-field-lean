import Vendor.Whole.Dec29.DeuringCount.PZTree

/-!
# Every coset holds weight one: the Kronecker–Hurwitz relation at every prime

Fix a prime `p ≥ 5` and `0 ≤ r < p`, and the point `P = (r, p)` (`M = (p r; 0 1)`). The terms of `N12 p r` are the
elliptic `Mγ` with fixed point in `F⁻`: to `γ = (a b; c d)` belongs the triple `(t, c, B)` with `t = pa + rc + d` the
trace and `B = d − rc − pa` (`tri`).

* `inTP_of_wt`: for `0 ≤ r ≤ p − 1`, a `γ` with `d ≥ 1` whose triangle contains `P` is a node of `T⁺`;
  `inTP_of_wt_neg`: one with `d ≤ −1` is `γ₀S` for a node `γ₀`. Every triangle that meets the strip
  `0 ≤ x ≤ y − 1` and has `d ≠ 0` is one of the tree's (Popa–Zagier's `R = C(U)`);
* `sum_pos`, `sum_neg`, `sum_zero`: the terms of `N12 p r` with `d ≥ 1`, `d ≤ −1`, `d = 0` are `Σ_{T⁺} wt(γ)`,
  `Σ_{T⁺} wt(γS)`, and `6[r = 0] + 6[r = p − 1]` (the triangle `Δ((a −1; 1 0))`);
* `kPlus_rootU`: `κ⁺(U)(r, p) = 12 − 6[r = 0] − 6[r = p − 1]`;
* **`pzCoset`**: `N12 p r = 12` for every prime `p ≥ 5` and `r < p` (Popa–Zagier's Theorem 3 at the integer points
  `(r, p)`), with `sum_TP_wt`;
* **`khPrime`**: `Σ_{t² < 4p} H(4p − t²) = 2p` at every prime `p ≥ 5`, the Kronecker–Hurwitz class number relation;
* **`deuringCount_iff_deuringUpper`**: `DeuringCount p ↔ DeuringUpper p` at every prime `p ≥ 5`. Deuring's count is
  now the one CM statement, the upper bound.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.LefschetzTau RH.WeilES

namespace RH.DeuringCount

/-! ## The root cone and the tree's triangles -/

theorem kPlus_rootU (x y : ℤ) (hy : 2 ≤ y) (hx0 : 0 ≤ x) (hx1 : x ≤ y - 1) :
    kPlus x y rootU + (if x = 0 then 6 else 0) + (if x = y - 1 then 6 else 0) = 12 := by
  have e1 : (1 : ℤ) + (-1 * x - 0 * y) = 1 - x := by ring
  have e2 : (-1 : ℤ) * x - -1 * y = y - x := by ring
  simp only [kPlus, plusW, rootU, fCoord, gCoord, e1, e2]
  by_cases h0 : x = 0 <;> by_cases h1 : x = y - 1 <;> simp only [h0, h1, if_true, if_false] <;>
    split_ifs <;> omega

/-- The determinant `ad − bc`. -/
def detQ (γ : Quad) : ℤ := γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1

theorem wt_ne_zero_iff (x y : ℤ) (γ : Quad) : wt x y γ ≠ 0 ↔
    (1 ≤ γ.2.2.1 ∧ 0 ≤ γ.2.2.2 + fCoord x y γ ∧ γ.2.2.2 + fCoord x y γ ≤ γ.2.2.1 ∧ γ.2.2.1 ≤ gCoord x y γ) := by
  simp only [wt, triW]
  constructor
  · intro h
    by_contra hc
    exact h (if_neg hc)
  · intro h
    rw [if_pos h]
    unfold chiMinus12
    split_ifs <;> omega

/-- **A triangle with `d ≥ 1` meeting the strip `0 ≤ x ≤ y − 1` belongs to a node of `T⁺`.** -/
theorem inTP_of_wt (x y : ℤ) (hy : 1 ≤ y) (hx0 : 0 ≤ x) (hx1 : x ≤ y - 1) {γ : Quad} (hdet : detQ γ = 1)
    (hd : 1 ≤ γ.2.2.2) (hw : wt x y γ ≠ 0) : inTP γ := by
  rw [wt_ne_zero_iff] at hw
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hc, hB0, hBc, hcC⟩ := hw
  simp only [detQ, fCoord, gCoord] at hdet hd hc hB0 hBc hcC
  refine ⟨hdet, hc, hd, ?_, ?_⟩
  · -- `a + c ≥ 1`, from `B ≤ c`: `(a + c) y ≥ d ≥ 1`
    have h1 : (a + c) * y ≥ d := by nlinarith
    have h2 : 1 ≤ a + c := by
      by_contra hcon
      push Not at hcon
      have : (a + c) * y ≤ 0 := by nlinarith
      omega
    -- `cb = ad − 1 ≥ −cd`
    have h3 : c * b = a * d - 1 := by linarith
    nlinarith
  · -- `by ≤ −1 − dx ≤ −1`
    by_contra hcon
    push Not at hcon
    nlinarith

/-- **A triangle with `d ≤ −1` meeting the strip is `γ₀S` for a node `γ₀ = (−b a; −d c)` of `T⁺`.** -/
theorem inTP_of_wt_neg (x y : ℤ) (hy : 1 ≤ y) (hx0 : 0 ≤ x) (hx1 : x ≤ y - 1) {γ : Quad} (hdet : detQ γ = 1)
    (hd : γ.2.2.2 ≤ -1) (hw : wt x y γ ≠ 0) :
    inTP (-γ.2.1, γ.1, -γ.2.2.2, γ.2.2.1) ∧ mulS (-γ.2.1, γ.1, -γ.2.2.2, γ.2.2.1) = γ := by
  have hfg := det_fg x y hdet
  rw [wt_ne_zero_iff] at hw
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hc, hB0, hBc, hcC⟩ := hw
  simp only [detQ, fCoord, gCoord] at hdet hd hc hB0 hBc hcC hfg
  refine ⟨⟨by simp only; linarith, by simp only; omega, by simp only; omega, ?_, ?_⟩, by simp [mulS]⟩
  · -- `a ≥ −c`
    simp only
    by_contra hcon
    push Not at hcon
    -- then `y ≤ −d`, and `y = cg − df ≥ 1 + y²`
    have h1 : (c + 1) * y ≤ -a * y := by nlinarith
    have h2 : -a * y ≤ c * y - d := by nlinarith
    have h3 : y ≤ -d := by nlinarith
    have h4 : -d ≤ d - c * x - a * y - d + -d := by linarith
    nlinarith
  · -- `a ≤ −1`
    simp only
    by_contra hcon
    push Not at hcon
    nlinarith

/-! ## The terms of `N12` as matrices -/

section Terms

variable (p r : ℕ)

/-- The index set of `N12 p r`: triples `(t, a, j)`. -/
def idx : Finset (Σ _ : ℤ, Σ _ : ℕ, ℕ) :=
  (hasseRange p).toFinset.sigma fun t =>
    (Finset.Icc 1 (Nat.sqrt (4 * p - t ^ 2).toNat)).sigma fun a => Finset.range (a + 1)

/-- The term of `N12 p r` at `(t, a, j)`. -/
def term (x : Σ _ : ℤ, Σ _ : ℕ, ℕ) : ℕ := cosetTerm p r x.1 x.2.1 (x.2.2 : ℤ)

/-- The entry `d = (t + j)/2` of the matrix of a triple. -/
def dOf (x : Σ _ : ℤ, Σ _ : ℕ, ℕ) : ℤ := (x.1 + x.2.2) / 2

theorem N12_eq_sum_idx : N12 p r = ∑ x ∈ idx p, term p r x := by
  unfold N12 idx term
  rw [← List.sum_toFinset _ (nodup_hasseRange p), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_sigma]

/-- The triple of `γ`: the trace `t = pa + rc + d`, `c`, and `B = d − rc − pa`. -/
def tri (γ : Quad) : Σ _ : ℤ, Σ _ : ℕ, ℕ :=
  ⟨p * γ.1 + r * γ.2.2.1 + γ.2.2.2, ⟨γ.2.2.1.toNat, (γ.2.2.2 + fCoord r p γ).toNat⟩⟩

/-- The coset term at `(t, a, b)` when `b² + (4p − t²) = 4aC` and the residue condition holds. -/
theorem cosetTerm_of {t : ℤ} {a : ℕ} {b C : ℤ} (ha : 1 ≤ a)
    (hq : b ^ 2 + ((4 * (p : ℤ) - t ^ 2).toNat : ℤ) = 4 * a * C) (hres : ((t - b) / 2 - r * a) % (p : ℤ) = 0) :
    cosetTerm p r t a b = if (a : ℤ) ≤ C then chiMinus12 a b C else 0 := by
  have ha' : (4 : ℤ) * a ≠ 0 := by have : (1 : ℤ) ≤ a := by exact_mod_cast ha
                                   omega
  have hC : (b ^ 2 + ((4 * (p : ℤ) - t ^ 2).toNat : ℤ)) / (4 * a) = C := by
    rw [hq, Int.mul_ediv_cancel_left _ ha']
  unfold cosetTerm minusTerm
  rw [if_pos hres]
  simp only [hq, dvd_mul_right, true_and, Int.mul_ediv_cancel_left _ ha']

/-- **The triple of a `γ` whose triangle contains `(r, p)` is a term of `N12 p r`, with the same weight.** -/
theorem tri_spec {γ : Quad} (hdet : detQ γ = 1) (hw : wt r p γ ≠ 0) :
    tri p r γ ∈ idx p ∧ term p r (tri p r γ) = wt r p γ ∧ dOf (tri p r γ) = γ.2.2.2 := by
  have hfg := det_fg r p hdet
  have hw' := (wt_ne_zero_iff _ _ _).1 hw
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hc, hB0, hBc, hcC⟩ := hw'
  simp only [detQ, fCoord, gCoord] at hdet hfg hc hB0 hBc hcC
  set B := d + (-c * r - a * p) with hB
  set g := -d * r - b * p with hg
  set t := (p : ℤ) * a + r * c + d with ht
  have hT : tri p r (a, b, c, d) = ⟨t, ⟨c.toNat, B.toNat⟩⟩ := rfl
  have hwv : wt r p (a, b, c, d) = chiMinus12 c B g := by
    show triW c B g = _
    simp only [triW]; rw [if_pos ⟨hc, hB0, hBc, hcC⟩]
  have htB : t + B = 2 * d := by rw [ht, hB]; ring
  have htB' : t - B = 2 * (r * c + p * a) := by rw [ht, hB]; ring
  have htsq : t ^ 2 = B ^ 2 - 4 * c * g + 4 * p := by
    rw [ht, hB, hg]; linear_combination 4 * hfg
  have hcg : c * c ≤ c * g := mul_le_mul_of_nonneg_left hcC (by omega)
  have hBB : B * B ≤ c * c := mul_le_mul hBc hBc hB0 (by omega)
  have ht4 : t ^ 2 < 4 * p := by nlinarith
  have hD : ((4 * (p : ℤ) - t ^ 2).toNat : ℤ) = 4 * c * g - B ^ 2 := by
    rw [Int.toNat_of_nonneg (by omega)]; linarith
  have hc' : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hB' : (((B).toNat : ℕ) : ℤ) = B := Int.toNat_of_nonneg hB0
  rw [hT, hwv]
  refine ⟨?_, ?_, ?_⟩
  · simp only [idx, Finset.mem_sigma, List.mem_toFinset, mem_hasseRange, Finset.mem_Icc, Finset.mem_range]
    refine ⟨ht4, ⟨by omega, ?_⟩, by omega⟩
    rw [Nat.le_sqrt]
    have : ((c.toNat * c.toNat : ℕ) : ℤ) ≤ ((4 * (p : ℤ) - t ^ 2).toNat : ℤ) := by
      push_cast; rw [hc', hD]; nlinarith
    exact_mod_cast this
  · show cosetTerm p r t c.toNat ((B.toNat : ℕ) : ℤ) = _
    have hres : ((t - ((B.toNat : ℕ) : ℤ)) / 2 - r * ((c.toNat : ℕ) : ℤ)) % (p : ℤ) = 0 := by
      rw [hB', hc', htB', Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0),
        show (r : ℤ) * c + p * a - r * c = p * a by ring]
      exact Int.mul_emod_right _ _
    have hq : ((B.toNat : ℕ) : ℤ) ^ 2 + ((4 * (p : ℤ) - t ^ 2).toNat : ℤ) = 4 * ((c.toNat : ℕ) : ℤ) * g := by
      rw [hB', hc', hD]; ring
    rw [cosetTerm_of p r (by omega) hq hres, hc', hB', if_pos hcC]
  · show (t + ((B.toNat : ℕ) : ℤ)) / 2 = d
    rw [hB', htB, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- **Each term of `N12 p r` with nonzero weight is the triple of a `γ ∈ SL₂(ℤ)`.** -/
theorem exists_of_term (hp : p.Prime) (h5 : 5 ≤ p) {x : Σ _ : ℤ, Σ _ : ℕ, ℕ} (hx : x ∈ idx p)
    (hF : term p r x ≠ 0) : ∃ γ : Quad, detQ γ = 1 ∧ tri p r γ = x ∧ γ.2.2.2 = dOf x ∧ wt r p γ = term p r x := by
  obtain ⟨t, a, j⟩ := x
  simp only [idx, Finset.mem_sigma, List.mem_toFinset, mem_hasseRange, Finset.mem_Icc, Finset.mem_range] at hx
  obtain ⟨ht4, ⟨ha1, haD⟩, hja⟩ := hx
  have hap : a < p := lt_of_mem_Icc_sqrt h5 (by have := sq_nonneg t; omega) (Finset.mem_Icc.2 ⟨ha1, haD⟩)
  have ha1' : (1 : ℤ) ≤ a := by exact_mod_cast ha1
  have hja' : (j : ℤ) ≤ a := by omega
  simp only [term, cosetTerm, minusTerm] at hF ⊢
  split_ifs at hF ⊢ with hres hdiv
  · obtain ⟨⟨q, hq⟩, haC⟩ := hdiv
    have hD : ((4 * (p : ℤ) - t ^ 2).toNat : ℤ) = 4 * p - t ^ 2 := Int.toNat_of_nonneg (by omega)
    have hCq : ((j : ℤ) ^ 2 + ((4 * (p : ℤ) - t ^ 2).toNat : ℤ)) / (4 * a) = q := by
      rw [hq, Int.mul_ediv_cancel_left _ (by omega : (4 : ℤ) * a ≠ 0)]
    rw [hCq] at haC ⊢
    rw [hD] at hq
    -- parity: `j ≡ t mod 2`
    have h4 : ((j : ℤ) ^ 2 - t ^ 2) % 4 = 0 := by
      have : (j : ℤ) ^ 2 - t ^ 2 = 4 * (a * q - p) := by linear_combination hq
      rw [this]; exact Int.mul_emod_right _ _
    have hpar : (t - j) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one t with h | h <;> rcases Int.emod_two_eq_zero_or_one (j : ℤ) with h' | h'
      · omega
      · exfalso
        obtain ⟨u, hu⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
        obtain ⟨v, hv⟩ : ∃ v, (j : ℤ) = 2 * v + 1 := ⟨(j : ℤ) / 2, by omega⟩
        rw [hu, hv] at h4; ring_nf at h4; omega
      · exfalso
        obtain ⟨u, hu⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
        obtain ⟨v, hv⟩ : ∃ v, (j : ℤ) = 2 * v := ⟨(j : ℤ) / 2, by omega⟩
        rw [hu, hv] at h4; ring_nf at h4; omega
      · omega
    obtain ⟨e, he⟩ : ∃ e, t - j = 2 * e := ⟨(t - j) / 2, by omega⟩
    have hte : (t - j) / 2 = e := by rw [he, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    rw [hte] at hres
    obtain ⟨aγ, haγ⟩ : (p : ℤ) ∣ e - r * a := Int.dvd_of_emod_eq_zero hres
    set d : ℤ := j + e with hd
    have ht' : t = j + 2 * e := by linarith
    have he' : e = r * a + p * aγ := by linarith
    -- `aq = p − e(j + e)`
    have hX : (a : ℤ) * q - p + e * (j + e) = 0 := by
      have h4' : (4 : ℤ) * ((a : ℤ) * q - p + e * (j + e)) = 0 := by
        rw [ht'] at hq; linear_combination (-1 : ℤ) * hq
      have := mul_eq_zero.1 h4'
      rcases this with h | h
      · norm_num at h
      · exact h
    -- `a (q + r d) = p (1 − aγ d)`
    have hkey : (a : ℤ) * (q + r * d) = p * (1 - aγ * d) := by
      rw [hd]; linear_combination hX - (j + e) * he'
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd : (p : ℤ) ∣ q + r * d := by
      rcases hpZ.dvd_or_dvd ⟨1 - aγ * d, hkey⟩ with h | h
      · exfalso
        have h' := Int.le_of_dvd (by omega) h
        omega
      · exact h
    obtain ⟨m, hm⟩ := hdvd
    have hp0 : (p : ℤ) ≠ 0 := by omega
    have ham : (a : ℤ) * m = 1 - aγ * d := by
      apply mul_left_cancel₀ hp0
      rw [← hkey, hm]; ring
    have hB : d + (-(a : ℤ) * r - aγ * p) = j := by rw [hd]; linarith
    have hg : -d * r - -m * p = q := by linarith
    refine ⟨(aγ, -m, a, d), ?_, ?_, ?_, ?_⟩
    · show aγ * d - -m * a = 1
      linarith
    · show (⟨p * aγ + r * a + d, ⟨(a : ℤ).toNat, (d + (-(a : ℤ) * r - aγ * p)).toNat⟩⟩ : Σ _ : ℤ, Σ _ : ℕ, ℕ) =
        ⟨t, ⟨a, j⟩⟩
      rw [hB]
      simp only [Int.toNat_natCast, Sigma.mk.injEq, heq_eq_eq, and_true]
      rw [hd]; linarith
    · show d = (t + j) / 2
      rw [show t + (j : ℤ) = 2 * (j + e) by linarith, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    · show triW a (d + (-(a : ℤ) * r - aγ * p)) (-d * r - -m * p) = _
      simp only [hB, hg, triW]
      rw [if_pos ⟨ha1', by positivity, hja', haC⟩]
  · exact absurd rfl hF
  · exact absurd rfl hF

end Terms

/-- The triple determines the matrix. -/
theorem tri_inj {p r : ℕ} (hp0 : 0 < p) {γ₁ γ₂ : Quad} (h1 : detQ γ₁ = 1) (h2 : detQ γ₂ = 1)
    (hw1 : wt r p γ₁ ≠ 0) (hw2 : wt r p γ₂ ≠ 0) (h : tri p r γ₁ = tri p r γ₂) : γ₁ = γ₂ := by
  have hw1' := (wt_ne_zero_iff _ _ _).1 hw1
  have hw2' := (wt_ne_zero_iff _ _ _).1 hw2
  obtain ⟨a₁, b₁, c₁, d₁⟩ := γ₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := γ₂
  simp only [tri, fCoord, Sigma.mk.injEq, heq_eq_eq] at h hw1' hw2'
  simp only [detQ] at h1 h2
  obtain ⟨ht, hc, hB⟩ := h
  have hc' : c₁ = c₂ := by omega
  have hB' : d₁ + (-c₁ * r - a₁ * p) = d₂ + (-c₂ * r - a₂ * p) := by omega
  subst hc'
  have hd : d₁ = d₂ := by linarith
  subst hd
  have hp0' : (p : ℤ) ≠ 0 := by omega
  have ha : a₁ = a₂ := by
    have : (p : ℤ) * a₁ = p * a₂ := by linarith
    exact mul_left_cancel₀ hp0' this
  subst ha
  have hc0 : c₁ ≠ 0 := by omega
  have hb : b₁ = b₂ := by
    have : b₁ * c₁ = b₂ * c₁ := by linarith
    exact mul_right_cancel₀ hc0 this
  subst hb
  rfl

theorem detQ_mulS (γ : Quad) : detQ (mulS γ) = detQ γ := by
  obtain ⟨a, b, c, d⟩ := γ; simp only [detQ, mulS]; ring

theorem mulS_injective : Function.Injective mulS := by
  rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  simp only [mulS, Prod.mk.injEq, neg_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1 h2 h3 h4; rfl

theorem kPlus_ne_zero_of_wt {x y : ℤ} {γ : Quad} (h : inTP γ) (hw : wt x y γ ≠ 0 ∨ wt x y (mulS γ) ≠ 0) :
    kPlus x y γ ≠ 0 := by
  have := (wt_le_kPlus x y h).1
  omega

section Sums

variable {p : ℕ} (r : ℕ)

/-- **The terms with `d ≥ 1` are the triangles of `T⁺`.** -/
theorem sum_pos (hp : p.Prime) (h5 : 5 ≤ p) (hr : r < p) :
    ∑ x ∈ (idx p).filter (fun x => 1 ≤ dOf x), term p r x = ∑ γ ∈ TP p, wt r p γ := by
  have hp1 : (1 : ℤ) ≤ p := by omega
  refine (Finset.sum_bij_ne_zero (fun γ _ _ => tri p r γ) (fun γ hγ hne => ?_) (fun γ₁ hγ₁ hne₁ γ₂ hγ₂ hne₂ h => ?_)
    (fun x hx hne => ?_) (fun γ hγ hne => ?_)).symm
  · have h := (mem_TP.1 hγ).1
    obtain ⟨hidx, -, hd⟩ := tri_spec p r h.1 hne
    exact Finset.mem_filter.2 ⟨hidx, by rw [hd]; exact h.2.2.1⟩
  · exact tri_inj (by omega) (mem_TP.1 hγ₁).1.1 (mem_TP.1 hγ₂).1.1 hne₁ hne₂ h
  · obtain ⟨hx, hdx⟩ := Finset.mem_filter.1 hx
    obtain ⟨γ, hdet, htri, hd, hwt⟩ := exists_of_term p r hp h5 hx hne
    have hw : wt r p γ ≠ 0 := by rw [hwt]; exact hne
    have hT := inTP_of_wt r p hp1 (by positivity) (by omega) hdet (by rw [hd]; exact hdx) hw
    have hb := le_of_kPlus_ne_zero (r : ℤ) p hT (kPlus_ne_zero_of_wt hT (Or.inl hw))
    exact ⟨γ, mem_TP.2 ⟨hT, hb.1, hb.2⟩, hw, htri⟩
  · exact (tri_spec p r (mem_TP.1 hγ).1.1 hne).2.1.symm

/-- **The terms with `d ≤ −1` are the triangles of `T⁻ = T⁺S`.** -/
theorem sum_neg (hp : p.Prime) (h5 : 5 ≤ p) (hr : r < p) :
    ∑ x ∈ (idx p).filter (fun x => dOf x ≤ -1), term p r x = ∑ γ ∈ TP p, wt r p (mulS γ) := by
  have hp1 : (1 : ℤ) ≤ p := by omega
  refine (Finset.sum_bij_ne_zero (fun γ _ _ => tri p r (mulS γ)) (fun γ hγ hne => ?_)
    (fun γ₁ hγ₁ hne₁ γ₂ hγ₂ hne₂ h => ?_) (fun x hx hne => ?_) (fun γ hγ hne => ?_)).symm
  · have h := (mem_TP.1 hγ).1
    obtain ⟨hidx, -, hd⟩ := tri_spec p r (by rw [detQ_mulS]; exact h.1) hne
    refine Finset.mem_filter.2 ⟨hidx, ?_⟩
    rw [hd]; show -γ.2.2.1 ≤ -1; have := h.2.1; omega
  · have e1 : detQ (mulS γ₁) = 1 := by rw [detQ_mulS]; exact (mem_TP.1 hγ₁).1.1
    have e2 : detQ (mulS γ₂) = 1 := by rw [detQ_mulS]; exact (mem_TP.1 hγ₂).1.1
    exact mulS_injective (tri_inj (by omega) e1 e2 hne₁ hne₂ h)
  · obtain ⟨hx, hdx⟩ := Finset.mem_filter.1 hx
    obtain ⟨γ, hdet, htri, hd, hwt⟩ := exists_of_term p r hp h5 hx hne
    have hw : wt r p γ ≠ 0 := by rw [hwt]; exact hne
    obtain ⟨hT, hS⟩ := inTP_of_wt_neg r p hp1 (by positivity) (by omega) hdet (by rw [hd]; exact hdx) hw
    set γ₀ : Quad := (-γ.2.1, γ.1, -γ.2.2.2, γ.2.2.1)
    have hw0 : wt r p (mulS γ₀) ≠ 0 := by rw [hS]; exact hw
    have hb := le_of_kPlus_ne_zero (r : ℤ) p hT (kPlus_ne_zero_of_wt hT (Or.inr hw0))
    exact ⟨γ₀, mem_TP.2 ⟨hT, hb.1, hb.2⟩, hw0, by rw [hS]; exact htri⟩
  · exact (tri_spec p r (by rw [detQ_mulS]; exact (mem_TP.1 hγ).1.1) hne).2.1.symm

theorem neg_emod_eq_zero_iff {p r : ℕ} (hr : r < p) : (-(r : ℤ)) % p = 0 ↔ r = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, Int.dvd_neg]
  constructor
  · intro h
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) (by exact_mod_cast hr) h
    exact_mod_cast this
  · rintro rfl; simp

theorem neg_one_sub_emod_eq_zero_iff {p r : ℕ} (hr : r < p) : (-1 - (r : ℤ)) % p = 0 ↔ r = p - 1 := by
  rw [← Int.dvd_iff_emod_eq_zero, show -1 - (r : ℤ) = -(r + 1) by ring, Int.dvd_neg]
  constructor
  · intro h
    have h' := Int.le_of_dvd (by positivity) h
    obtain ⟨k, hk⟩ := h
    have hk1 : k = 1 := by
      have hk0 : 0 < k := by
        by_contra hcon; push Not at hcon
        have : (p : ℤ) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon
        omega
      by_contra hne
      have : (2 : ℤ) ≤ k := by omega
      have : (p : ℤ) * 2 ≤ p * k := by nlinarith
      omega
    subst hk1
    omega
  · intro h
    refine ⟨1, ?_⟩
    have : (r : ℤ) = p - 1 := by omega
    rw [this]; ring

/-- **The terms with `d = 0`**: the triangle `Δ((a −1; 1 0))` meets the point `(r, p)` only at `r = 0` (form
`(1, 0, p)`) and `r = p − 1` (form `(1, 1, p)`), each on an edge of `F⁻`. -/
theorem sum_zero (hp : p.Prime) (h5 : 5 ≤ p) (hr : r < p) :
    ∑ x ∈ (idx p).filter (fun x => dOf x = 0), term p r x = (if r = 0 then 6 else 0) + (if r = p - 1 then 6 else 0) := by
  set x0 : Σ _ : ℤ, Σ _ : ℕ, ℕ := ⟨0, ⟨1, 0⟩⟩
  set x1 : Σ _ : ℤ, Σ _ : ℕ, ℕ := ⟨-1, ⟨1, 1⟩⟩
  have hp1 : (1 : ℤ) < p := by omega
  have hsq : 1 ≤ Nat.sqrt (4 * p - 1) := by rw [Nat.le_sqrt]; omega
  have hsq' : 1 ≤ Nat.sqrt (4 * p) := by rw [Nat.le_sqrt]; omega
  have hx0 : x0 ∈ (idx p).filter (fun x => dOf x = 0) := by
    refine Finset.mem_filter.2 ⟨?_, by simp [x0, dOf]⟩
    simp only [x0, idx, Finset.mem_sigma, List.mem_toFinset, mem_hasseRange, Finset.mem_Icc, Finset.mem_range]
    refine ⟨by norm_num; omega, ⟨le_refl _, ?_⟩, by norm_num⟩
    have : (4 * (p : ℤ) - 0 ^ 2).toNat = 4 * p := by norm_num; omega
    rw [this]; exact hsq'
  have hx1 : x1 ∈ (idx p).filter (fun x => dOf x = 0) := by
    refine Finset.mem_filter.2 ⟨?_, by simp [x1, dOf]⟩
    simp only [x1, idx, Finset.mem_sigma, List.mem_toFinset, mem_hasseRange, Finset.mem_Icc, Finset.mem_range]
    refine ⟨by norm_num; omega, ⟨le_refl _, ?_⟩, by norm_num⟩
    have : (4 * (p : ℤ) - (-1) ^ 2).toNat = 4 * p - 1 := by omega
    rw [this]; exact hsq
  have hne01 : x0 ≠ x1 := by simp [x0, x1]
  -- every other term vanishes
  have hzero : ∀ x ∈ (idx p).filter (fun x => dOf x = 0), x ∉ ({x0, x1} : Finset _) → term p r x = 0 := by
    intro x hx hnot
    by_contra hne
    obtain ⟨hx', hdx⟩ := Finset.mem_filter.1 hx
    obtain ⟨γ, hdet, htri, hd, hwt⟩ := exists_of_term p r hp h5 hx' hne
    have hw : wt r p γ ≠ 0 := by rw [hwt]; exact hne
    have hw' := (wt_ne_zero_iff _ _ _).1 hw
    obtain ⟨a, b, c, d⟩ := γ
    simp only [detQ, fCoord, gCoord] at hdet hd hw'
    rw [hdx] at hd
    subst hd
    obtain ⟨hc, hB0, hB1, hC⟩ := hw'
    have hbc : b * c = -1 := by linarith
    have hc1 : c = 1 := by
      have := Int.eq_one_or_neg_one_of_mul_eq_neg_one' hbc
      omega
    subst hc1
    have hr' : (r : ℤ) < p := by exact_mod_cast hr
    have hr0 : (0 : ℤ) ≤ r := by positivity
    apply hnot
    rw [← htri]
    simp only [tri, fCoord, Finset.mem_insert, Finset.mem_singleton, x0, x1, Sigma.mk.injEq, heq_eq_eq]
    have ha : a = 0 ∨ a = -1 := by
      by_cases h : 1 ≤ a
      · exfalso; nlinarith
      · by_cases h' : a ≤ -2
        · exfalso; nlinarith
        · omega
    rcases ha with rfl | rfl
    · left; refine ⟨by omega, by simp, ?_⟩; omega
    · right; refine ⟨by omega, by simp, ?_⟩; omega
  rw [← Finset.sum_subset (s₁ := {x0, x1}) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hx0
    · exact hx1) hzero]
  rw [Finset.sum_pair hne01]
  have hr' : (r : ℤ) < p := by exact_mod_cast hr
  congr 1
  · show cosetTerm p r 0 1 ((0 : ℕ) : ℤ) = _
    unfold cosetTerm minusTerm
    have e : ((0 : ℤ) - ((0 : ℕ) : ℤ)) / 2 - r * ((1 : ℕ) : ℤ) = -(r : ℤ) := by push_cast; ring
    rw [e]
    have hp0 : (0 : ℤ) ≤ p := by positivity
    have e2 : ((((0 : ℕ) : ℤ)) ^ 2 + ((4 * (p : ℤ) - 0 ^ 2).toNat : ℤ)) = 4 * ((1 : ℕ) : ℤ) * p := by
      rw [Int.toNat_of_nonneg (by nlinarith)]; push_cast; ring
    simp only [e2, dvd_mul_right, true_and, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) * ((1 : ℕ) : ℤ) ≠ 0),
      neg_emod_eq_zero_iff hr]
    have h1p : (1 : ℤ) ≤ p := by omega
    have hne : (1 : ℤ) ≠ p := by omega
    unfold chiMinus12
    by_cases h0 : r = 0
    · simp [h0, h1p, hne]
    · simp [h0]
  · show cosetTerm p r (-1) 1 ((1 : ℕ) : ℤ) = _
    unfold cosetTerm minusTerm
    have e : ((-1 : ℤ) - ((1 : ℕ) : ℤ)) / 2 - r * ((1 : ℕ) : ℤ) = -1 - (r : ℤ) := by push_cast; norm_num
    rw [e]
    have e2 : ((((1 : ℕ) : ℤ)) ^ 2 + ((4 * (p : ℤ) - (-1) ^ 2).toNat : ℤ)) = 4 * ((1 : ℕ) : ℤ) * p := by
      rw [Int.toNat_of_nonneg (by nlinarith)]; push_cast; ring
    simp only [e2, dvd_mul_right, true_and, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) * ((1 : ℕ) : ℤ) ≠ 0),
      neg_one_sub_emod_eq_zero_iff hr]
    have h1p : (1 : ℤ) ≤ p := by omega
    have hne : (1 : ℤ) ≠ p := by omega
    unfold chiMinus12
    by_cases h1 : r = p - 1
    · simp [h1, h1p, hne]
    · simp [h1]

end Sums

/-! ## The theorem -/

/-- **Popa–Zagier at every prime, coset by coset**: `N12 p r = 12` for every prime `p ≥ 5` and `r < p`. -/
theorem pzCoset {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : PZCoset p := by
  intro r hr
  rw [N12_eq_sum_idx, ← Finset.sum_filter_add_sum_filter_not (idx p) (fun x => 1 ≤ dOf x),
    ← Finset.sum_filter_add_sum_filter_not ((idx p).filter fun x => ¬ 1 ≤ dOf x) (fun x => dOf x ≤ -1)]
  have e1 : ((idx p).filter fun x => ¬ 1 ≤ dOf x).filter (fun x => dOf x ≤ -1) =
      (idx p).filter (fun x => dOf x ≤ -1) := by
    rw [Finset.filter_filter]; congr 1; ext x; constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  have e2 : ((idx p).filter fun x => ¬ 1 ≤ dOf x).filter (fun x => ¬ dOf x ≤ -1) =
      (idx p).filter (fun x => dOf x = 0) := by
    rw [Finset.filter_filter]; congr 1; ext x; constructor
    · rintro ⟨h1, h2⟩; omega
    · intro h; constructor <;> omega
  rw [e1, e2, sum_pos r hp h5 hr, sum_neg r hp h5 hr, sum_zero r hp h5 hr, ← add_assoc, ← Finset.sum_add_distrib,
    sum_TP_wt (r : ℤ) p (by omega) p le_rfl]
  have h := kPlus_rootU (r : ℤ) p (by omega) (by positivity) (by omega)
  have c0 : ((r : ℤ) = 0) ↔ r = 0 := by omega
  have c1 : ((r : ℤ) = p - 1) ↔ r = p - 1 := by omega
  simp only [c0, c1] at h
  omega

/-- **The Kronecker–Hurwitz class number relation at every prime `p ≥ 5`**: `Σ_{t² < 4p} H(4p − t²) = 2p`. -/
theorem khPrime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : KHPrime p :=
  khPrime_of_pzCoset hp h5 (pzCoset hp h5)

/-- **Deuring's count at `p` is the upper bound alone**: `DeuringCount p ↔ DeuringUpper p`, at every prime `p ≥ 5`. -/
theorem deuringCount_iff_deuringUpper (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : DeuringCount p ↔ DeuringUpper p := by
  rw [deuringCount_iff_upper p h5]
  exact ⟨And.left, fun h => ⟨h, khPrime hp.out h5⟩⟩

end RH.DeuringCount
