import Vendor.Whole.Jan01.EichlerTrace.PartD4a

/-!
# Part D4b: Hermite normal form, and `SL₂(ℤ)`-equivalence of forms is equality of ideal classes
-/

set_option autoImplicit false

open scoped MatrixGroups

namespace RH.EichlerTrace.D4

open QuadraticAlgebra RH.HurwitzP2

variable {t n : ℤ}

/-! ## Hermite normal form -/

theorem int_ideal (I : Ideal ℤ) : ∃ g : ℤ, 0 ≤ g ∧ ∀ v, v ∈ I ↔ g ∣ v := by
  obtain ⟨g0, hg0⟩ := (IsPrincipalIdealRing.principal I).principal
  refine ⟨|g0|, abs_nonneg _, fun v => ?_⟩
  rw [hg0, abs_dvd, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, by rw [smul_eq_mul, mul_comm]⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, by rw [smul_eq_mul, mul_comm]⟩

/-- The integers in `J`. -/
def zPart (J : Ideal (Ord t n)) : Ideal ℤ where
  carrier := {u | (u : Ord t n) ∈ J}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, Int.cast_add] at *
    exact J.add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, Int.cast_mul] at *
    exact J.mul_mem_left _ hx

/-- The `ω`-coordinates of `J`. -/
def imPart (J : Ideal (Ord t n)) : Ideal ℤ where
  carrier := {v | ∃ x ∈ J, x.im = v}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, J.add_mem hx hy, rfl⟩
  zero_mem' := ⟨0, J.zero_mem, rfl⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨(c : Ord t n) * x, J.mul_mem_left _ hx, by simp [smul_eq_mul]⟩

theorem intCast_norm (x : Ord t n) : ((QuadraticAlgebra.norm x : ℤ) : Ord t n) = x * star x := by
  ext <;> simp [norm_def] <;> ring

/-- **Hermite normal form**: every nonzero ideal is `(g)·(a, k + ω)` with `g, a > 0`, `a ∣ k² + tk + n`. -/
theorem exists_hnf [hF : Fact (0 < 4 * n - t ^ 2)] {J : Ideal (Ord t n)} (hJ : J ≠ ⊥) :
    ∃ g a k : ℤ, 0 < g ∧ 0 < a ∧ a ∣ k * k + t * k + n ∧ J = Ideal.span {(g : Ord t n)} * lat t n a k := by
  obtain ⟨m, hm0, hm⟩ := int_ideal (zPart J)
  obtain ⟨g, hg0, hg⟩ := int_ideal (imPart J)
  have hmJ : ∀ u : ℤ, (u : Ord t n) ∈ J ↔ m ∣ u := hm
  have hgJ : ∀ v : ℤ, (∃ x ∈ J, x.im = v) ↔ g ∣ v := hg
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hN : ((QuadraticAlgebra.norm x : ℤ) : Ord t n) ∈ J := by
    rw [intCast_norm]; exact J.mul_mem_right _ hxJ
  have hNpos := norm_pos hF.out hx0
  have hmpos : 0 < m := by
    rcases hm0.lt_or_eq with h | h
    · exact h
    · obtain ⟨c, hc⟩ := (hmJ _).1 hN
      rw [← h, zero_mul] at hc; omega
  have hmg : g ∣ m := by
    refine (hgJ m).1 ⟨QuadraticAlgebra.omega * (m : Ord t n), J.mul_mem_left _ ((hmJ m).2 dvd_rfl), ?_⟩
    simp [QuadraticAlgebra.omega]
  have hgpos : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · obtain ⟨c, hc⟩ := hmg; rw [← h, zero_mul] at hc; omega
  obtain ⟨y, hyJ, hyim⟩ := (hgJ g).2 dvd_rfl
  have hgr : g ∣ y.re := by
    have h1 : g ∣ y.re + t * g := by
      refine (hgJ _).1 ⟨y * QuadraticAlgebra.omega, J.mul_mem_right _ hyJ, ?_⟩
      simp [QuadraticAlgebra.omega, hyim]
    exact (Int.dvd_add_left (dvd_mul_left g t)).1 h1
  obtain ⟨a, ha⟩ := hmg
  obtain ⟨k, hk⟩ := hgr
  have hapos : 0 < a := by
    rcases lt_trichotomy a 0 with h | h | h
    · nlinarith
    · rw [h] at ha; omega
    · exact h
  have hy : y = (g : Ord t n) * sig k := by
    ext
    · simp [hk]
    · simp [hyim]
  have hdiv : a ∣ k * k + t * k + n := by
    have hmem : ((-(g * (k * k + t * k + n)) : ℤ) : Ord t n) ∈ J := by
      have e : ((-(g * (k * k + t * k + n)) : ℤ) : Ord t n) =
          y * QuadraticAlgebra.omega - ((k + t : ℤ) : Ord t n) * y := by
        rw [hy]; ext <;> simp [QuadraticAlgebra.omega] <;> ring
      rw [e]
      exact J.sub_mem (J.mul_mem_right _ hyJ) (J.mul_mem_left _ hyJ)
    have h1 := (hmJ _).1 hmem
    rw [dvd_neg, ha] at h1
    exact (Int.dvd_of_mul_dvd_mul_left hgpos.ne' h1)
  refine ⟨g, a, k, hgpos, hapos, hdiv, ?_⟩
  ext x
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := (hgJ x.im).1 ⟨x, hx, rfl⟩
    have hmem : ((x.re - j * y.re : ℤ) : Ord t n) ∈ J := by
      have e : ((x.re - j * y.re : ℤ) : Ord t n) = x - (j : Ord t n) * y := by
        ext
        · simp
        · simp [hyim, hj]; ring
      rw [e]; exact J.sub_mem hx (J.mul_mem_left _ hyJ)
    obtain ⟨i, hi⟩ := (hmJ _).1 hmem
    refine ⟨⟨i * a + j * k, j⟩, (mem_lat hdiv).2 ⟨i, by ring⟩, ?_⟩
    ext
    · simp only [re_mul, re_intCast', im_intCast']
      rw [hk] at hi; rw [ha] at hi
      linear_combination -hi
    · simp only [im_mul, re_intCast', im_intCast']
      linear_combination -hj
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, hu⟩ := (mem_lat hdiv).1 hz
    have e : (g : Ord t n) * z = (u : Ord t n) * (m : Ord t n) + (z.im : Ord t n) * y := by
      rw [hy, ha]
      ext
      · simp only [re_mul, re_add, re_intCast', im_intCast', re_sig, im_sig, Int.cast_mul, im_mul]
        linear_combination g * hu
      · simp only [im_mul, im_add, re_intCast', im_intCast', re_sig, im_sig, Int.cast_mul, re_mul]
        ring
    rw [e]
    exact J.add_mem (J.mul_mem_left _ ((hmJ m).2 dvd_rfl)) (J.mul_mem_left _ hyJ)

/-! ## Equivalent forms give one class -/

/-- **`SL₂(ℤ)`-equivalent forms give ideals in one class**: with `w₁ = M₀₀a + M₁₀σ`, `w̄₁(a, σ) = (a)(a', σ')`. -/
theorem lat_equiv {a k c : ℤ} (hc : a * c = k * k + t * k + n) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) {k' : ℤ} (hk' : (act (a, 2 * k + t, c) M).2.1 = 2 * k' + t) :
    Ideal.span {star ((M 0 0 : Ord t n) * (a : Ord t n) + (M 1 0 : Ord t n) * sig k)} * lat t n a k =
      Ideal.span {(a : Ord t n)} * lat t n (act (a, 2 * k + t, c) M).1 k' := by
  set w1 : Ord t n := (M 0 0 : Ord t n) * (a : Ord t n) + (M 1 0 : Ord t n) * sig k with hw1
  set w2 : Ord t n := (M 0 1 : Ord t n) * (a : Ord t n) + (M 1 1 : Ord t n) * sig k with hw2
  set a' := (act (a, 2 * k + t, c) M).1 with ha'
  simp only [act] at hk' ha'
  have b1 : star w1 * w1 = ((a * a' : ℤ) : Ord t n) := by
    rw [hw1]
    ext
    · simp only [re_mul, re_star, im_star, re_add, im_add, im_mul, re_intCast', im_intCast', re_sig, im_sig]
      rw [ha']
      simp only [val]
      linear_combination (-(M 1 0) ^ 2) * hc
    · simp only [re_mul, re_star, im_star, re_add, im_add, im_mul, re_intCast', im_intCast', re_sig, im_sig]
      ring
  have b1' : star w1 * w1 = (a : Ord t n) * (a' : Ord t n) := by rw [b1, Int.cast_mul]
  have b2 : star w1 * w2 = (a : Ord t n) * sig k' := by
    rw [hw1, hw2]
    ext
    · simp only [re_mul, re_star, im_star, re_add, im_add, im_mul, re_intCast', im_intCast', re_sig, im_sig]
      have h2 : 2 * ((M 0 0 * a + M 1 0 * k + t * M 1 0) * (M 0 1 * a + M 1 1 * k) + n * M 1 0 * M 1 1) =
          2 * (a * k') := by
        linear_combination (-a * t) * hdet + (-2 * M 1 0 * M 1 1) * hc + a * hk'
      apply mul_left_cancel₀ (two_ne_zero' ℤ)
      linear_combination h2
    · simp only [re_mul, re_star, im_star, re_add, im_add, im_mul, re_intCast', im_intCast', re_sig, im_sig]
      linear_combination a * hdet
  have hd : ((M 0 0 : ℤ) : Ord t n) * (M 1 1 : Ord t n) - (M 0 1 : Ord t n) * (M 1 0 : Ord t n) = 1 := by
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, hdet, Int.cast_one]
  have ea : (a : Ord t n) = (M 1 1 : Ord t n) * w1 - (M 1 0 : Ord t n) * w2 := by
    rw [hw1, hw2]; linear_combination (-(a : Ord t n)) * hd
  have es : sig k = -(M 0 1 : Ord t n) * w1 + (M 0 0 : Ord t n) * w2 := by
    rw [hw1, hw2]; linear_combination (-(sig k : Ord t n)) * hd
  rw [lat, lat, span_mul_pair, span_mul_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · rw [SetLike.mem_coe, Ideal.mem_span_pair]
      refine ⟨(M 1 1 : Ord t n), -(M 1 0 : Ord t n), ?_⟩
      rw [← b1', ← b2, ea]; ring
    · rw [SetLike.mem_coe, Ideal.mem_span_pair]
      refine ⟨-(M 0 1 : Ord t n), (M 0 0 : Ord t n), ?_⟩
      rw [← b1', ← b2, es]; ring
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · rw [SetLike.mem_coe, Ideal.mem_span_pair]
      refine ⟨(M 0 0 : Ord t n), (M 1 0 : Ord t n), ?_⟩
      rw [← b1', hw1]; ring
    · rw [SetLike.mem_coe, Ideal.mem_span_pair]
      refine ⟨(M 0 1 : Ord t n), (M 1 1 : Ord t n), ?_⟩
      rw [← b2, hw2]; ring

/-! ## One class gives equivalent forms -/

/-- `Im(x̄y)`, the orientation of the pair `(x, y)`. -/
def om (x y : Ord t n) : ℤ := x.re * y.im - x.im * y.re

theorem om_mul (p x y : Ord t n) : om (p * x) (p * y) = QuadraticAlgebra.norm p * om x y := by
  simp only [om, re_mul, im_mul, norm_def]; ring

theorem om_lin (A S : Ord t n) (u1 v1 u2 v2 : ℤ) :
    om ((u1 : Ord t n) * A + (v1 : Ord t n) * S) ((u2 : Ord t n) * A + (v2 : Ord t n) * S) =
      (u1 * v2 - v1 * u2) * om A S := by
  simp only [om, re_mul, im_mul, re_add, im_add, re_intCast', im_intCast']; ring

theorem lat_coords {a k : ℤ} (hd : a ∣ k * k + t * k + n) {z : Ord t n} (hz : z ∈ lat t n a k) :
    ∃ u v : ℤ, z = (u : Ord t n) * (a : Ord t n) + (v : Ord t n) * sig k := by
  obtain ⟨u, hu⟩ := (mem_lat hd).1 hz
  refine ⟨u, z.im, ?_⟩
  ext
  · simp only [re_add, re_mul, re_intCast', im_intCast', re_sig, im_sig]; linarith
  · simp only [im_add, im_mul, re_intCast', im_intCast', re_sig, im_sig]; ring

/-- **Ideals in one class give `SL₂(ℤ)`-equivalent forms.** -/
theorem act_eq_of_lat [hF : Fact (0 < 4 * n - t ^ 2)] {a k c a2 k2 c2 : ℤ} (ha : 0 < a) (ha2 : 0 < a2)
    (hc : a * c = k * k + t * k + n) (hc2 : a2 * c2 = k2 * k2 + t * k2 + n) {p q : Ord t n} (hp : p ≠ 0)
    (hq : q ≠ 0) (h : Ideal.span {p} * lat t n a k = Ideal.span {q} * lat t n a2 k2) :
    ∃ γ : SL(2, ℤ), actS (a2, 2 * k2 + t, c2) γ = (a, 2 * k + t, c) := by
  have hd : a ∣ k * k + t * k + n := ⟨c, hc.symm⟩
  have hd2 : a2 ∣ k2 * k2 + t * k2 + n := ⟨c2, hc2.symm⟩
  have mem1 : ∀ z ∈ lat t n a k, ∃ w ∈ lat t n a2 k2, q * w = p * z := fun z hz =>
    Ideal.mem_span_singleton_mul.1 (h ▸ Ideal.mem_span_singleton_mul.2 ⟨z, hz, rfl⟩)
  have mem2 : ∀ z ∈ lat t n a2 k2, ∃ w ∈ lat t n a k, p * w = q * z := fun z hz =>
    Ideal.mem_span_singleton_mul.1 (h.symm ▸ Ideal.mem_span_singleton_mul.2 ⟨z, hz, rfl⟩)
  have hA : (a : Ord t n) ∈ lat t n a k := Ideal.subset_span (by simp)
  have hS : sig k ∈ lat t n a k := Ideal.subset_span (by simp)
  have hA2 : (a2 : Ord t n) ∈ lat t n a2 k2 := Ideal.subset_span (by simp)
  have hS2 : sig k2 ∈ lat t n a2 k2 := Ideal.subset_span (by simp)
  obtain ⟨z1, hz1, e1⟩ := mem1 _ hA
  obtain ⟨z2, hz2, e2⟩ := mem1 _ hS
  obtain ⟨z3, hz3, e3⟩ := mem2 _ hA2
  obtain ⟨z4, hz4, e4⟩ := mem2 _ hS2
  obtain ⟨u1, v1, rfl⟩ := lat_coords hd2 hz1
  obtain ⟨u2, v2, rfl⟩ := lat_coords hd2 hz2
  obtain ⟨u3, v3, rfl⟩ := lat_coords hd hz3
  obtain ⟨u4, v4, rfl⟩ := lat_coords hd hz4
  have omA : om (a : Ord t n) (sig k) = a := by simp [om]
  have omA2 : om (a2 : Ord t n) (sig k2) = a2 := by simp [om]
  have o1 : QuadraticAlgebra.norm p * a = QuadraticAlgebra.norm q * ((u1 * v2 - v1 * u2) * a2) := by
    rw [← omA, ← om_mul, ← e1, ← e2, om_mul, om_lin, omA2]
  have o2 : QuadraticAlgebra.norm q * a2 = QuadraticAlgebra.norm p * ((u3 * v4 - v3 * u4) * a) := by
    rw [← omA2, ← om_mul, ← e3, ← e4, om_mul, om_lin, omA]
  have hNp := norm_pos hF.out hp
  have hNq := norm_pos hF.out hq
  have hD1 : 0 < u1 * v2 - v1 * u2 := by
    by_contra hneg
    push Not at hneg
    have : QuadraticAlgebra.norm q * ((u1 * v2 - v1 * u2) * a2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hNq.le (mul_nonpos_of_nonpos_of_nonneg hneg ha2.le)
    nlinarith [mul_pos hNp ha]
  have hD : (u1 * v2 - v1 * u2) * (u3 * v4 - v3 * u4) = 1 := by
    have hpa : QuadraticAlgebra.norm p * a ≠ 0 := (mul_pos hNp ha).ne'
    apply mul_left_cancel₀ hpa
    rw [mul_one]
    calc QuadraticAlgebra.norm p * a * ((u1 * v2 - v1 * u2) * (u3 * v4 - v3 * u4))
        = (u1 * v2 - v1 * u2) * (QuadraticAlgebra.norm p * ((u3 * v4 - v3 * u4) * a)) := by ring
      _ = (u1 * v2 - v1 * u2) * (QuadraticAlgebra.norm q * a2) := by rw [o2]
      _ = QuadraticAlgebra.norm p * a := by rw [o1]; ring
  have hD1' : u1 * v2 - v1 * u2 = 1 := Int.eq_one_of_mul_eq_one_right hD1.le hD
  have hNN : QuadraticAlgebra.norm p * a = QuadraticAlgebra.norm q * a2 := by rw [o1, hD1', one_mul]
  have hval : ∀ x y : ℤ, val (a, 2 * k + t, c) x y =
      val (a2, 2 * k2 + t, c2) (u1 * x + u2 * y) (v1 * x + v2 * y) := by
    intro x y
    have ex : p * ((x : Ord t n) * (a : Ord t n) + (y : Ord t n) * sig k) =
        q * (((u1 * x + u2 * y : ℤ) : Ord t n) * (a2 : Ord t n) + ((v1 * x + v2 * y : ℤ) : Ord t n) * sig k2) := by
      push_cast
      linear_combination (-(x : Ord t n)) * e1 - (y : Ord t n) * e2
    have hn := congrArg QuadraticAlgebra.norm ex
    rw [norm_mul', norm_mul', norm_lat hc, norm_lat hc2] at hn
    have hpa : QuadraticAlgebra.norm p * a ≠ 0 := (mul_pos hNp ha).ne'
    apply mul_left_cancel₀ hpa
    simp only [val]
    calc QuadraticAlgebra.norm p * a * (a * x ^ 2 + (2 * k + t) * x * y + c * y ^ 2)
        = QuadraticAlgebra.norm p * (a * (a * x ^ 2 + (2 * k + t) * x * y + c * y ^ 2)) := by ring
      _ = _ := hn
      _ = QuadraticAlgebra.norm q * a2 * (a2 * (u1 * x + u2 * y) ^ 2 + (2 * k2 + t) * (u1 * x + u2 * y) *
            (v1 * x + v2 * y) + c2 * (v1 * x + v2 * y) ^ 2) := by ring
      _ = _ := by rw [← hNN]
  refine ⟨⟨!![u1, u2; v1, v2], by rw [Matrix.det_fin_two_of]; linarith⟩, ?_⟩
  have h10 := hval 1 0
  have h01 := hval 0 1
  have h11 := hval 1 1
  simp only [actS, act]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  simp only [val] at h10 h01 h11 ⊢
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; linarith
  · simp only; linarith
  · simp only; linarith

end RH.EichlerTrace.D4
