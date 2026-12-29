import Vendor.Whole.Dec29.EichlerSelbergLevel.PZCosetLevel
import Vendor.Whole.Dec29.EichlerSelberg.TraceSide

/-!
# The matrices of determinant `n`, sorted by right coset

Every integer matrix `M` of determinant `n ≥ 1` with `c ≥ 1` is `(y x; 0 D)γ` for exactly one `D ∣ n`, `y = n/D`,
`0 ≤ x < y` and one `γ ∈ SL₂(ℤ)` (Hermite normal form):

* `exists_coset`: `D = gcd(c, d)`, `γ` has bottom row `(c, d)/D` completed by Bézout, and `x` is reduced mod `y`;
* `coset_unique`: `D` divides `D'` and conversely (from `det γ = 1`), and `y ∣ x' − x` with `|x' − x| < y`.

With `pzW M = 12 χ⁻(z_M)` (the form `(c, d − a, −b)` in `F⁻`), which at `(y x; 0 D)γ` is `wtD D x y γ`:

**`sum_pzW`**: `Σ_{det M = n} pzW(M) = Σ_{D ∣ n} Σ_{0 ≤ x < n/D} cosetW D x (n/D)`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.DeuringCount RH.EichlerSelberg

namespace RH.EichlerSelbergLevel

/-- `12 χ⁻` at the fixed point of `M` in `F⁻`: the form `(c, d − a, −b)`. -/
def pzW (M : Mat) : ℕ := triW M.c (M.d - M.a) (-M.b)

/-- `(y x; 0 D) γ`. -/
def cosetMat (D x y : ℤ) (γ : Quad) : Mat :=
  ⟨y * γ.1 + x * γ.2.2.1, y * γ.2.1 + x * γ.2.2.2, D * γ.2.2.1, D * γ.2.2.2⟩

theorem pzW_cosetMat (D x y : ℤ) (γ : Quad) : pzW (cosetMat D x y γ) = wtD D x y γ := by
  show triW (D * γ.2.2.1) (D * γ.2.2.2 - (y * γ.1 + x * γ.2.2.1)) (-(y * γ.2.1 + x * γ.2.2.2)) =
    triW (D * γ.2.2.1) (D * γ.2.2.2 + (-γ.2.2.1 * x - γ.1 * y)) (-γ.2.2.2 * x - γ.2.1 * y)
  congr 1 <;> ring

theorem det_cosetMat (D x y : ℤ) (γ : Quad) : (cosetMat D x y γ).det = y * D * detQ γ := by
  simp only [cosetMat, Mat.det, detQ]; ring

/-- The box of radius `R` in `ℤ⁴`. -/
def boxQ (R : ℤ) : Finset Quad := Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-R) R

theorem mem_boxQ {R : ℤ} {γ : Quad} : γ ∈ boxQ R ↔
    (-R ≤ γ.1 ∧ γ.1 ≤ R) ∧ (-R ≤ γ.2.1 ∧ γ.2.1 ≤ R) ∧ (-R ≤ γ.2.2.1 ∧ γ.2.2.1 ≤ R) ∧
      (-R ≤ γ.2.2.2 ∧ γ.2.2.2 ≤ R) := by
  simp only [boxQ, mem_product, mem_Icc]

/-- The support of a coset's weight lies in the box of radius `y`. -/
theorem support_cosetW_box {D x y : ℤ} (hD : 1 ≤ D) (hx : 0 ≤ x) (hxy : x < y) {γ : Quad}
    (hdet : detQ γ = 1) (hw : wtD D x y γ ≠ 0) : γ ∈ boxQ y := by
  have hmem : γ ∈ Function.support (fun γ : Quad => if detQ γ = 1 then (wtD D x y γ : ℤ) else 0) := by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp, Nat.cast_eq_zero]
    exact ⟨hdet, hw⟩
  have hs := support_cosetW hD hx hxy hmem
  have hy : 1 ≤ y := by omega
  rw [mem_boxQ]
  simp only [coe_union, coe_image, coe_insert, coe_singleton, Set.mem_union, Set.mem_image, mem_coe,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with (h | ⟨γ₀, h, rfl⟩) | h | h
  · obtain ⟨hT, hc, hd⟩ := mem_TP.1 h
    have ha := a_bounds hT
    obtain ⟨-, hc1, hd1, hb1, hb2⟩ := hT
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · obtain ⟨hT, hc, hd⟩ := mem_TP.1 h
    have ha := a_bounds hT
    obtain ⟨-, hc1, hd1, hb1, hb2⟩ := hT
    simp only [mulS]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · subst h; simp only [q0]; omega
  · subst h; simp only [q1]; omega

theorem cosetW_eq_sum {D x y : ℤ} (hD : 1 ≤ D) (hx : 0 ≤ x) (hxy : x < y) {R : ℤ} (hR : y ≤ R) :
    cosetW D x y = ∑ γ ∈ boxQ R, if detQ γ = 1 then (wtD D x y γ : ℤ) else 0 := by
  unfold cosetW
  refine finsum_eq_sum_of_support_subset _ fun γ hγ => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp, Nat.cast_eq_zero] at hγ
  have h := mem_boxQ.1 (support_cosetW_box hD hx hxy hγ.1 hγ.2)
  rw [Finset.mem_coe, mem_boxQ]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ## Hermite normal form -/

/-- **Every `M` of determinant `n ≥ 1` with `c ≥ 1` lies in a coset `(y x; 0 D)Γ`, `y = n/D`, `0 ≤ x < y`.** -/
theorem exists_coset {n : ℕ} (hn : 0 < n) (M : Mat) (hM : M.det = n) (hc : 1 ≤ M.c) :
    ∃ D x : ℕ, D ∈ n.divisors ∧ x < n / D ∧ ∃ γ : Quad, detQ γ = 1 ∧ cosetMat D x ((n / D : ℕ) : ℤ) γ = M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [Mat.det] at hM hc
  set D : ℕ := Int.gcd c d with hDdef
  have hD0 : 0 < D := Int.gcd_pos_of_ne_zero_left d (by omega)
  have hDZ : (0 : ℤ) < D := by exact_mod_cast hD0
  have hbez : (D : ℤ) = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab c d
  obtain ⟨c', hc'⟩ := Int.gcd_dvd_left c d
  obtain ⟨d', hd'⟩ := Int.gcd_dvd_right c d
  rw [← hDdef] at hc' hd'
  set u := Int.gcdA c d
  set v := Int.gcdB c d
  have h1 : c' * u + d' * v = 1 := by
    have : (D : ℤ) * (c' * u + d' * v) = D * 1 := by rw [hc', hd'] at hbez; linear_combination -hbez
    exact mul_left_cancel₀ hDZ.ne' this
  set y0 : ℤ := a * d' - b * c' with hy0
  have hyD : y0 * D = n := by rw [← hM, hc', hd']; ring
  have hy0pos : 0 < y0 := by
    have : (0 : ℤ) < n := by exact_mod_cast hn
    by_contra h; push Not at h
    have : y0 * D ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h hDZ.le
    omega
  set x0 : ℤ := a * u + b * v with hx0
  set k : ℤ := x0 / y0
  set x : ℤ := x0 % y0
  have hxk : x + y0 * k = x0 := by rw [mul_comm]; exact Int.emod_add_ediv_mul x0 y0
  have hx0' : 0 ≤ x := Int.emod_nonneg _ hy0pos.ne'
  have hx1 : x < y0 := Int.emod_lt_of_pos _ hy0pos
  have hnD : n = y0.toNat * D := by
    have : ((y0.toNat * D : ℕ) : ℤ) = y0 * D := by push_cast; rw [Int.toNat_of_nonneg hy0pos.le]
    exact_mod_cast (hyD.symm.trans this.symm)
  have hq : n / D = y0.toNat := by rw [hnD, Nat.mul_div_cancel _ hD0]
  have hqZ : ((n / D : ℕ) : ℤ) = y0 := by rw [hq, Int.toNat_of_nonneg hy0pos.le]
  refine ⟨D, x.toNat, Nat.mem_divisors.2 ⟨⟨y0.toNat, by rw [hnD]; ring⟩, hn.ne'⟩, by omega,
    (v + k * c', -u + k * d', c', d'), ?_, ?_⟩
  · simp only [detQ]; linear_combination h1
  · rw [hqZ, Int.toNat_of_nonneg hx0']
    simp only [cosetMat, Mat.mk.injEq]
    refine ⟨?_, ?_, by rw [hc'], by rw [hd']⟩
    · rw [hy0]; rw [hx0] at hxk; linear_combination c' * hxk + a * h1
    · rw [hy0]; rw [hx0] at hxk; linear_combination d' * hxk + b * h1

/-- **The coset is unique.** -/
theorem coset_unique {n : ℕ} (hn : 0 < n) {D x D' x' : ℕ} (hD : D ∈ n.divisors) (hx : x < n / D)
    (hD' : D' ∈ n.divisors) (hx' : x' < n / D') {γ γ' : Quad} (h1 : detQ γ = 1) (h2 : detQ γ' = 1)
    (h : cosetMat D x ((n / D : ℕ) : ℤ) γ = cosetMat D' x' ((n / D' : ℕ) : ℤ) γ') : D = D' ∧ x = x' ∧ γ = γ' := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨a', b', c', d'⟩ := γ'
  simp only [detQ] at h1 h2
  simp only [cosetMat, Mat.mk.injEq] at h
  obtain ⟨ha, hb, hc, hd⟩ := h
  have hD0 : 0 < D := Nat.pos_of_mem_divisors hD
  have hD0' : 0 < D' := Nat.pos_of_mem_divisors hD'
  -- `D = D'(ad' − bc')` and `D' = D(a'd − b'c)`
  have e1 : (D : ℤ) = D' * (a * d' - b * c') := by linear_combination (-(D : ℤ)) * h1 + a * hd - b * hc
  have e2 : (D' : ℤ) = D * (a' * d - b' * c) := by linear_combination (-(D' : ℤ)) * h2 - a' * hd + b' * hc
  have hdvd1 : D' ∣ D := Int.natCast_dvd_natCast.mp ⟨_, e1⟩
  have hdvd2 : D ∣ D' := Int.natCast_dvd_natCast.mp ⟨_, e2⟩
  have hDD : D = D' := Nat.dvd_antisymm hdvd2 hdvd1
  subst hDD
  have hDZ : (D : ℤ) ≠ 0 := by exact_mod_cast hD0.ne'
  have hcc : c = c' := mul_left_cancel₀ hDZ hc
  have hdd : d = d' := mul_left_cancel₀ hDZ hd
  subst hcc; subst hdd
  have hy0 : (0 : ℤ) < ((n / D : ℕ) : ℤ) := by
    have : 0 < n / D := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hD)) hD0
    exact_mod_cast this
  have hxb : (x : ℤ) < ((n / D : ℕ) : ℤ) := by exact_mod_cast hx
  have hxb' : (x' : ℤ) < ((n / D : ℕ) : ℤ) := by exact_mod_cast hx'
  generalize ((n / D : ℕ) : ℤ) = y at ha hb hy0 hxb hxb'
  have hxx : ((x' : ℤ) - x) = y * (a' * b - a * b') := by
    linear_combination (-(x' - x : ℤ)) * h1 + b * ha - a * hb
  have hm : a' * b - a * b' = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : y * (a' * b - a * b') ≤ -y := by nlinarith
      omega
    · have : y ≤ y * (a' * b - a * b') := by nlinarith
      omega
  have hxe : (x : ℤ) = x' := by rw [hm, mul_zero] at hxx; omega
  have hxe' : x = x' := by exact_mod_cast hxe
  subst hxe'
  have haa : a = a' := mul_left_cancel₀ hy0.ne' (by linarith)
  have hbb : b = b' := mul_left_cancel₀ hy0.ne' (by linarith)
  subst haa; subst hbb
  exact ⟨rfl, rfl, rfl⟩

/-! ## The sum by cosets -/

theorem Ar_eq_triW (M : Mat) : Ar M = (triW M.c (M.a - M.d) (-M.b) : ℤ) := by
  unfold Ar triW
  by_cases h : 1 ≤ M.c ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ M.c ∧ M.c ≤ -M.b
  · rw [if_pos h, if_pos (by omega), if_pos h.2.1, if_pos h.2.2.1, if_pos h.2.2.2, chi_eq_wChain _ _ _ h.1]
  · rw [if_neg h, Nat.cast_zero]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- `M ↦ (d b; c a)`. -/
def swapAD (M : Mat) : Mat := ⟨M.d, M.b, M.c, M.a⟩

def swapEquiv : Mat ≃ Mat where
  toFun := swapAD
  invFun := swapAD
  left_inv M := by ext <;> simp [swapAD]
  right_inv M := by ext <;> simp [swapAD]

theorem Ar_swap (M : Mat) : Ar (swapAD M) = (pzW M : ℤ) := by
  rw [Ar_eq_triW]; rfl

theorem det_swap (M : Mat) : (swapAD M).det = M.det := by simp only [swapAD, Mat.det]; ring

theorem inBox_pzW {n : ℤ} (hn : 0 < n) {M : Mat} (hd : M.det = n) (h : pzW M ≠ 0) : InBox n M := by
  have h' : Ar (swapAD M) ≠ 0 := by rw [Ar_swap]; exact_mod_cast h
  obtain ⟨h1, h2, h3, h4⟩ := bound_Ar (swapAD M) n hn (by rw [det_swap, hd]) h'
  exact ⟨h4, h2, h3, h1⟩

/-- **The matrices of determinant `n`, sorted by coset**:
`Σ_{det M = n} pzW(M) = Σ_{D ∣ n} Σ_{0 ≤ x < n/D} cosetW D x (n/D)`. -/
theorem sum_pzW {n : ℕ} (hn : 0 < n) :
    ∑ᶠ M : Mat, (if M.det = n then (pzW M : ℤ) else 0) =
      ∑ D ∈ n.divisors, ∑ x ∈ Finset.range (n / D), cosetW D x ((n / D : ℕ) : ℤ) := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  set I : Finset (Σ _ : ℕ, ℕ) := n.divisors.sigma fun D => Finset.range (n / D) with hI
  set G : (Σ _ : ℕ, ℕ) × Quad → ℤ := fun p =>
    if detQ p.2 = 1 then (wtD p.1.1 p.1.2 ((n / p.1.1 : ℕ) : ℤ) p.2 : ℤ) else 0 with hG
  -- the right side as one finite sum
  have hR : ∑ D ∈ n.divisors, ∑ x ∈ Finset.range (n / D), cosetW D x ((n / D : ℕ) : ℤ) =
      ∑ p ∈ I ×ˢ boxQ n, G p := by
    rw [Finset.sum_product, hI, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun x hx => ?_
    have hD0 : 0 < D := Nat.pos_of_mem_divisors hD
    have hx' := Finset.mem_range.1 hx
    rw [cosetW_eq_sum (by exact_mod_cast hD0) (by positivity) (by exact_mod_cast hx')
      (R := n) (by exact_mod_cast Nat.div_le_self n D)]
  rw [hR]
  -- the left side as a sum over the box
  rw [finsum_eq_sum_of_support_subset _ (s := boxF n) (fun M hM => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp, Nat.cast_eq_zero] at hM
    exact mem_boxF (inBox_pzW hnZ hM.1 hM.2))]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => cosetMat p.1.1 p.1.2 ((n / p.1.1 : ℕ) : ℤ) p.2) ?_ ?_ ?_ ?_
  · -- into the box
    rintro ⟨⟨D, x⟩, γ⟩ hp hne
    simp only [hG] at hne
    have hdet : detQ γ = 1 := by by_contra h; exact hne (if_neg h)
    rw [if_pos hdet] at hne
    have hw : wtD D x ((n / D : ℕ) : ℤ) γ ≠ 0 := by exact_mod_cast hne
    obtain ⟨hpI, -⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, hx⟩ := Finset.mem_sigma.1 hpI
    have hD0 : 0 < D := Nat.pos_of_mem_divisors hD
    have hmul : (n / D) * D = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hD)
    refine mem_boxF (inBox_pzW hnZ ?_ (by rw [pzW_cosetMat]; exact hw))
    rw [det_cosetMat, hdet, mul_one]
    exact_mod_cast hmul
  · -- injective
    rintro ⟨⟨D, x⟩, γ⟩ hp hne ⟨⟨D', x'⟩, γ'⟩ hp' hne' h
    simp only [hG] at hne hne'
    have hdet : detQ γ = 1 := by by_contra h; exact hne (if_neg h)
    have hdet' : detQ γ' = 1 := by by_contra h; exact hne' (if_neg h)
    obtain ⟨hpI, -⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, hx⟩ := Finset.mem_sigma.1 hpI
    obtain ⟨hpI', -⟩ := Finset.mem_product.1 hp'
    obtain ⟨hD', hx'⟩ := Finset.mem_sigma.1 hpI'
    obtain ⟨rfl, rfl, rfl⟩ := coset_unique hn hD (Finset.mem_range.1 hx) hD' (Finset.mem_range.1 hx') hdet hdet' h
    rfl
  · -- surjective
    intro M hM hne
    have hdM : M.det = n := by by_contra h; exact hne (if_neg h)
    rw [if_pos hdM] at hne
    have hpz : pzW M ≠ 0 := by exact_mod_cast hne
    have hc : 1 ≤ M.c := by
      by_contra h; apply hpz; unfold pzW triW; rw [if_neg (by omega)]
    obtain ⟨D, x, hD, hx, γ, hdet, rfl⟩ := exists_coset hn M hdM hc
    have hw : wtD D x ((n / D : ℕ) : ℤ) γ ≠ 0 := by rw [← pzW_cosetMat]; exact hpz
    have hD0 : 0 < D := Nat.pos_of_mem_divisors hD
    have hbox := support_cosetW_box (by exact_mod_cast hD0) (by positivity) (by exact_mod_cast hx) hdet hw
    refine ⟨⟨⟨D, x⟩, γ⟩, Finset.mem_product.2 ⟨Finset.mem_sigma.2 ⟨hD, Finset.mem_range.2 hx⟩, ?_⟩, ?_, rfl⟩
    · show γ ∈ boxQ n
      rw [mem_boxQ] at hbox ⊢
      have hle : ((n / D : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.div_le_self n D
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · simp only [hG, if_pos hdet]; exact_mod_cast hw
  · -- values
    rintro ⟨⟨D, x⟩, γ⟩ hp hne
    simp only [hG] at hne ⊢
    have hdet : detQ γ = 1 := by by_contra h; exact hne (if_neg h)
    obtain ⟨hpI, -⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, -⟩ := Finset.mem_sigma.1 hpI
    have hmul : (n / D) * D = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hD)
    have hdet' : (cosetMat D x ((n / D : ℕ) : ℤ) γ).det = n := by
      rw [det_cosetMat, hdet, mul_one]; exact_mod_cast hmul
    rw [if_pos hdet, if_pos hdet', pzW_cosetMat]

end RH.EichlerSelbergLevel
