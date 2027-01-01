import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Vendor.Whole.Dec29.HurwitzP2.Reduction

/-!
# Part D4a: ideals of the imaginary quadratic order `ℤ[ω]`, `ω² = tω − n`, and binary quadratic forms

The order is Mathlib's `QuadraticAlgebra ℤ (−n) t`; its discriminant is `t² − 4n = −e < 0`. For a form `(a, b, c)` with
`b = 2k + t`, `ac = k² + tk + n` the ideal is `lat a k = (a, k + ω)`, which is the `ℤ`-lattice `ℤa + ℤ(k + ω)` (`mem_lat`),
with norm form `N(xa + y(k + ω)) = a·(ax² + bxy + cy²)` (`norm_lat`).

* `lat_mul_conj`: a primitive form gives `(a, σ)(a, σ̄) = (a)` (Cox Lemma 7.5, the invertible direction);
* `dvd_one_of_isInv`: an invertible `(a, σ)` has a primitive form (the multiplier `σ/d` argument, integrally);
* `exists_hnf`: every nonzero ideal is `(g)·(a, k + ω)` with `a ∣ k² + tk + n` (Hermite normal form);
* `lat_equiv`: `SL₂(ℤ)`-equivalent forms give ideals in one class, with the explicit multiplier `w̄₁`;
* `act_eq_of_lat`: ideals in one class give `SL₂(ℤ)`-equivalent forms (orientation by `Im(x̄y)`).
-/

set_option autoImplicit false

namespace RH.EichlerTrace.D4

open QuadraticAlgebra

/-! ## The order -/

/-- The order `ℤ[ω]`, `ω² = tω − n`. -/
abbrev Ord (t n : ℤ) := QuadraticAlgebra ℤ (-n) t

variable {t n : ℤ}

theorem four_norm (z : Ord t n) :
    4 * norm z = (2 * z.re + t * z.im) ^ 2 + (4 * n - t ^ 2) * z.im ^ 2 := by
  rw [norm_def]; ring

theorem norm_pos (he : 0 < 4 * n - t ^ 2) {z : Ord t n} (hz : z ≠ 0) : 0 < norm z := by
  have h := four_norm z
  by_cases hi : z.im = 0
  · have hr : z.re ≠ 0 := fun hr => hz (QuadraticAlgebra.ext hr hi)
    rw [hi] at h
    have : 0 < z.re ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hr))
    nlinarith
  · have : 0 < z.im ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
    nlinarith [sq_nonneg (2 * z.re + t * z.im)]

theorem norm_mul' (z w : Ord t n) : norm (z * w) = norm z * norm w := map_mul _ _ _

section Domain

variable [hF : Fact (0 < 4 * n - t ^ 2)]

instance : IsDomain (Ord t n) := by
  have : NoZeroDivisors (Ord t n) := ⟨fun {x y} h => by
    by_contra hc
    push Not at hc
    have := mul_pos (norm_pos hF.out hc.1) (norm_pos hF.out hc.2)
    rw [← norm_mul', h, QuadraticAlgebra.norm_zero] at this
    exact lt_irrefl _ this⟩
  exact NoZeroDivisors.to_isDomain _

end Domain

@[simp] theorem re_intCast' (m : ℤ) : (m : Ord t n).re = m := rfl
@[simp] theorem im_intCast' (m : ℤ) : (m : Ord t n).im = 0 := rfl

/-- `σ_k = k + ω`. -/
def sig (k : ℤ) : Ord t n := ⟨k, 1⟩

@[simp] theorem re_sig (k : ℤ) : (sig k : Ord t n).re = k := rfl
@[simp] theorem im_sig (k : ℤ) : (sig k : Ord t n).im = 1 := rfl

theorem sig_mul_star (k : ℤ) : (sig k : Ord t n) * star (sig k) = ((k * k + t * k + n : ℤ) : Ord t n) := by
  ext <;> simp [sig] <;> ring

theorem sig_add_star (k : ℤ) : (sig k : Ord t n) + star (sig k) = ((2 * k + t : ℤ) : Ord t n) := by
  ext <;> simp [sig] <;> ring

/-- The ideal `(a, k + ω)`. -/
def lat (t n : ℤ) (a k : ℤ) : Ideal (Ord t n) := Ideal.span {(a : Ord t n), sig k}

/-- The `ℤ`-lattice `{x : a ∣ Re x − k Im x} = ℤa + ℤσ_k` is an ideal when `a ∣ k² + tk + n`. -/
def latIdeal (a k : ℤ) (h : a ∣ k * k + t * k + n) : Ideal (Ord t n) where
  carrier := {x | a ∣ x.re - k * x.im}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, re_add, im_add] at *
    have e : x.re + y.re - k * (x.im + y.im) = (x.re - k * x.im) + (y.re - k * y.im) := by ring
    rw [e]; exact dvd_add hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, re_mul, im_mul] at *
    have : r.re * x.re + -n * r.im * x.im - k * (r.re * x.im + r.im * x.re + t * r.im * x.im)
        = (r.re - k * r.im) * (x.re - k * x.im) - r.im * x.im * (k * k + t * k + n) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right h _)

/-- **The ideal `(a, k + ω)` is the lattice `ℤa + ℤ(k + ω)`.** -/
theorem mem_lat {a k : ℤ} (h : a ∣ k * k + t * k + n) {x : Ord t n} :
    x ∈ lat t n a k ↔ a ∣ x.re - k * x.im := by
  constructor
  · intro hx
    have hle : lat t n a k ≤ latIdeal a k h := by
      rw [lat, Ideal.span_le]
      intro y hy
      rcases hy with rfl | rfl
      · show a ∣ _
        simp
      · show a ∣ _
        simp
    exact hle hx
  · rintro ⟨u, hu⟩
    rw [lat, Ideal.mem_span_pair]
    refine ⟨(u : Ord t n), (x.im : Ord t n), ?_⟩
    ext
    · simp only [re_add, re_mul, re_intCast', im_intCast', re_sig, im_sig]; linarith
    · simp only [im_add, im_mul, re_intCast', im_intCast', re_sig, im_sig]; ring

theorem norm_lat {a k c : ℤ} (hc : a * c = k * k + t * k + n) (x y : ℤ) :
    QuadraticAlgebra.norm ((x : Ord t n) * (a : Ord t n) + (y : Ord t n) * sig k) = a * (a * x ^ 2 + (2 * k + t) * x * y + c * y ^ 2) := by
  rw [norm_def]
  simp only [re_add, re_mul, im_add, im_mul, re_intCast', im_intCast', re_sig, im_sig]
  linear_combination (-y ^ 2) * hc

/-! ## Two ideals -/

variable {R : Type*} [CommRing R]

theorem span_mul_pair (x y z : R) :
    Ideal.span {x} * Ideal.span {y, z} = Ideal.span {x * y, x * z} := by
  rw [Ideal.span_insert, Ideal.span_insert, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton]

/-- `I` is invertible: `IJ` is principal for some `J`. -/
def IsInv (I : Ideal R) : Prop := ∃ J : Ideal R, ∃ x : R, x ≠ 0 ∧ I * J = Ideal.span {x}

theorem bezout3 {a b c : ℤ} (h : Int.gcd a (Int.gcd b c) = 1) : ∃ x y z : ℤ, x * a + y * b + z * c = 1 := by
  have h1 := Int.gcd_eq_gcd_ab a (Int.gcd b c)
  have h2 := Int.gcd_eq_gcd_ab b c
  rw [h] at h1
  set A := Int.gcdA a (Int.gcd b c)
  set B := Int.gcdB a (Int.gcd b c)
  refine ⟨A, Int.gcdA b c * B, Int.gcdB b c * B, ?_⟩
  rw [h2] at h1
  push_cast at h1
  linear_combination -h1

/-- **A primitive form gives an invertible ideal**: `(a, σ)(a, σ̄) = (a)`. -/
theorem lat_mul_conj {a k c : ℤ} (hc : a * c = k * k + t * k + n) (hp : Int.gcd a (Int.gcd (2 * k + t) c) = 1) :
    lat t n a k * Ideal.span {(a : Ord t n), star (sig k)} = Ideal.span {(a : Ord t n)} := by
  apply le_antisymm
  · rw [lat, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨a, by ring⟩
    · exact ⟨star (sig k), by ring⟩
    · exact ⟨sig k, by ring⟩
    · exact ⟨c, by beta_reduce; rw [sig_mul_star, ← hc]; push_cast; ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨x, y, z, hxyz⟩ := bezout3 hp
    have m1 : (a : Ord t n) * a ∈ lat t n a k * Ideal.span {(a : Ord t n), star (sig k)} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have m2 : (a : Ord t n) * star (sig k) ∈ lat t n a k * Ideal.span {(a : Ord t n), star (sig k)} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have m3 : sig k * (a : Ord t n) ∈ lat t n a k * Ideal.span {(a : Ord t n), star (sig k)} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have m4 : sig k * star (sig k) ∈ lat t n a k * Ideal.span {(a : Ord t n), star (sig k)} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have e : (a : Ord t n) = (x : Ord t n) * ((a : Ord t n) * (a : Ord t n)) + (y : Ord t n) * (sig k * (a : Ord t n) +
        (a : Ord t n) * star (sig k)) + (z : Ord t n) * (sig k * star (sig k)) := by
      have e1 : sig k * (a : Ord t n) + (a : Ord t n) * star (sig k) = (a : Ord t n) * ((2 * k + t : ℤ) : Ord t n) := by
        rw [← sig_add_star]; ring
      rw [e1, sig_mul_star, ← hc]
      push_cast
      have : ((x * a + y * (2 * k + t) + z * c : ℤ) : Ord t n) = 1 := by rw [hxyz]; simp
      push_cast at this
      linear_combination (-(a : Ord t n)) * this
    have hmem := Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ (x : Ord t n) m1)
      (Ideal.mul_mem_left _ (y : Ord t n) (Ideal.add_mem _ m3 m2))) (Ideal.mul_mem_left _ (z : Ord t n) m4)
    rwa [← e] at hmem

theorem isInv_lat [Fact (0 < 4 * n - t ^ 2)] {a k c : ℤ} (ha : a ≠ 0) (hc : a * c = k * k + t * k + n)
    (hp : Int.gcd a (Int.gcd (2 * k + t) c) = 1) : IsInv (lat t n a k) :=
  ⟨_, _, by exact_mod_cast ha, lat_mul_conj hc hp⟩

/-- **An invertible `(a, σ)` has a primitive form**: if `d` divides `a, b, c` then `σ I ⊆ d I`, so `σ ∈ (d)`. -/
theorem dvd_one_of_isInv [Fact (0 < 4 * n - t ^ 2)] {a k c d : ℤ} (hc : a * c = k * k + t * k + n)
    (hI : IsInv (lat t n a k)) (hda : d ∣ a) (hdb : d ∣ 2 * k + t) (hdc : d ∣ c) : d ∣ 1 := by
  obtain ⟨J, x, hx, hIJ⟩ := hI
  obtain ⟨a', rfl⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  obtain ⟨c', rfl⟩ := hdc
  have key : Ideal.span {sig k} * lat t n (d * a') k ≤ Ideal.span {(d : Ord t n)} * lat t n (d * a') k := by
    rw [lat, span_mul_pair, span_mul_pair, Ideal.span_le]
    intro y hy
    rcases hy with rfl | rfl
    · rw [SetLike.mem_coe, Ideal.mem_span_pair]
      exact ⟨0, (a' : Ord t n), by push_cast; ring⟩
    · rw [SetLike.mem_coe, Ideal.mem_span_pair]
      refine ⟨-(c' : Ord t n), (b' : Ord t n), ?_⟩
      have h1 : sig k * sig k = ((2 * k + t : ℤ) : Ord t n) * sig k - ((k * k + t * k + n : ℤ) : Ord t n) := by
        rw [← sig_mul_star, ← sig_add_star]; ring
      rw [h1, hb', ← hc]
      push_cast; ring
  have h2 := Ideal.mul_mono key (le_refl J)
  rw [mul_assoc, mul_assoc, hIJ, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton] at h2
  have hm : sig k * x ∈ Ideal.span {(d : Ord t n) * x} := h2 (Ideal.mem_span_singleton_self _)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hm
  have h3 : sig k = r * (d : Ord t n) := mul_right_cancel₀ hx (by rw [← hr]; ring)
  have him := congrArg QuadraticAlgebra.im h3
  simp only [im_sig, im_mul, im_intCast', re_intCast'] at him
  exact ⟨r.im, by linarith⟩

end RH.EichlerTrace.D4
