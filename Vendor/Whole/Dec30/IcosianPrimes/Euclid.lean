import Vendor.Whole.Dec30.IcosianPrimes.RealFold
import Vendor.Whole.Dec25.PenroseTiles.PenroseTiles

/-!
# The icosians are norm-Euclidean

Tom, 2026-12-30: "Aim at 120 (N π + 1) for every prime π of ℤ[φ]".

An icosian `x` is read at both real places of `ℚ(√5)`: at `φ` it is `x` itself, at `ψ` its Galois conjugate `conjG x`. Its field norm is
`N x = |x|² · |conjG x|²`, the norm from `ℚ(√5)` to `ℚ` of its reduced norm, a whole number.

**What was there**, used by name: `RH.SeedShell.mem_iff`, `ico`, `two_lengths` (the reduced norm of an icosian is `n + mφ` with `n`, `m`
whole, and `n + mψ` at the other place), `normSq_R`, `gold`, `even_norm`; `GoldenIcosian.R_mulRaw_vendored`, `R_twice_vendored`,
`R_add_vendored`, `R_injective_phi_vendored`; `RH.PenroseTiles.five_sq` (`m² = 5n²` only at `0`); this folder's `G_lattice`,
`twisted_real`, `norm_product_le`, `Lfold_bijective`, `rounding`, `DE8_range`.

* `conjG`, `conjG_R`, `conjG_add`, `conjG_neg`, `conjG_sub`, `conjG_mul`: the Galois conjugate is additive and multiplicative on the
  icosians.
* `N`, **`N_int`**: the field norm is a whole number `n² + nm − m²`; `N_eq_zero`: it vanishes only at `0`; `N_mul`: it is multiplicative.
* **`euclid`**: for icosians `x` and `y ≠ 0` there is an icosian `q` with `N (x − q y) ≤ (45/64) N y`: the icosians are norm-Euclidean.

**What it teaches.** Division with remainder in the icosians is rounding in `E₈`: `x y⁻¹` is a point of `ℝ⁸` through the fold at the two
places, the nearest lattice point is within `3/2`, and the twisted trace turns that into a field norm at most `45/64`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IcosianPrimes

open Real GoldenIcosian RH.Connect.H4Fold RH.SeedShell
open scoped goldenRatio

/-! ### The Galois conjugate -/

/-- The lattice vector of an icosian. -/
def vec (x : Quaternion ℝ) : Fin 8 → ℤ :=
  if h : x ∈ icosianRing then Classical.choose ((RH.SeedShell.mem_iff x).1 h) else 0

theorem vec_spec {x : Quaternion ℝ} (hx : x ∈ icosianRing) : R φ (ico (vec x)) = x := by
  rw [vec, dif_pos hx]; exact Classical.choose_spec ((RH.SeedShell.mem_iff x).1 hx)

/-- The Galois conjugate of an icosian: the same icosian read at `ψ`. -/
def conjG (x : Quaternion ℝ) : Quaternion ℝ := R ψ (ico (vec x))

/-- If `x = R φ p` then `conjG x = R ψ p`. -/
theorem conjG_R {x : Quaternion ℝ} (hx : x ∈ icosianRing) {p : Q8} (hp : R φ p = x) : conjG x = R ψ p := by
  have := R_injective_phi_vendored ((vec_spec hx).trans hp.symm)
  rw [conjG, this]

theorem ico_mem (v : Fin 8 → ℤ) : R φ (ico v) ∈ icosianRing := (RH.SeedShell.mem_iff _).2 ⟨v, rfl⟩

theorem conjG_ico (v : Fin 8 → ℤ) : conjG (R φ (ico v)) = R ψ (ico v) := conjG_R (ico_mem v) rfl

theorem conjG_add {x y : Quaternion ℝ} (hx : x ∈ icosianRing) (hy : y ∈ icosianRing) :
    conjG (x + y) = conjG x + conjG y := by
  have hp := vec_spec hx
  have hq := vec_spec hy
  rw [conjG_R (add_mem hx hy) (p := (ico (vec x)).add (ico (vec y))) (by rw [R_add_vendored, hp, hq]),
    R_add_vendored, conjG, conjG]

theorem R_zero_Q8 (t : ℝ) : R t ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩ = 0 := by
  ext <;> simp [R, cv] <;> rfl

theorem conjG_zero : conjG 0 = 0 := by
  rw [conjG_R (zero_mem _) (R_zero_Q8 φ), R_zero_Q8]

theorem conjG_neg {x : Quaternion ℝ} (hx : x ∈ icosianRing) : conjG (-x) = -conjG x := by
  have h := conjG_add hx (neg_mem hx)
  rw [add_neg_cancel, conjG_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem conjG_sub {x y : Quaternion ℝ} (hx : x ∈ icosianRing) (hy : y ∈ icosianRing) :
    conjG (x - y) = conjG x - conjG y := by
  rw [sub_eq_add_neg, conjG_add hx (neg_mem hy), conjG_neg hy, ← sub_eq_add_neg]

theorem conjG_mul {x y : Quaternion ℝ} (hx : x ∈ icosianRing) (hy : y ∈ icosianRing) :
    conjG (x * y) = conjG x * conjG y := by
  have hxy := icosianRing_mul_mem hx hy
  have hp := vec_spec hx
  have hq := vec_spec hy
  have hr := vec_spec hxy
  have e : (ico (vec x)).mulRaw (ico (vec y)) = (ico (vec (x * y))).twice := by
    apply R_injective_phi_vendored
    rw [R_mulRaw_vendored _ goldenRatio_sq, R_twice_vendored, hp, hq, hr]
  have e2 := congrArg (R ψ) e
  rw [R_mulRaw_vendored _ goldenConj_sq, R_twice_vendored] at e2
  exact (smul_right_injective (Quaternion ℝ) (two_ne_zero (α := ℝ)) e2).symm

/-! ### The field norm -/

/-- The field norm of an icosian: `|x|² |conjG x|²`. -/
def N (x : Quaternion ℝ) : ℝ := Quaternion.normSq x * Quaternion.normSq (conjG x)

theorem N_nonneg (x : Quaternion ℝ) : 0 ≤ N x := mul_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg

/-- The two squared lengths of an icosian: `n + mφ` and `n + mψ` with `n`, `m` whole. -/
theorem two_places {x : Quaternion ℝ} (hx : x ∈ icosianRing) :
    ∃ n m : ℤ, Quaternion.normSq x = n + m * φ ∧ Quaternion.normSq (conjG x) = n + m * ψ := by
  obtain ⟨n, hn⟩ := even_norm (vec x)
  obtain ⟨m, hm, ha⟩ := two_lengths (vec x) hn
  refine ⟨n, m, ?_, ?_⟩
  · rw [← vec_spec hx, normSq_R, hm]; simp only [gold]; push_cast; ring
  · exact ha

/-- **The field norm is a whole number**, `n² + nm − m²`. -/
theorem N_int {x : Quaternion ℝ} (hx : x ∈ icosianRing) : ∃ k : ℕ, N x = k := by
  obtain ⟨n, m, h1, h2⟩ := two_places hx
  have e : N x = ((n ^ 2 + n * m - m ^ 2 : ℤ) : ℝ) := by
    rw [N, h1, h2]; push_cast
    have hψ : ψ = 1 - φ := one_sub_goldenConj.symm
    rw [hψ]; linear_combination (-(m : ℝ) ^ 2) * goldenRatio_sq
  have h0 : (0 : ℝ) ≤ ((n ^ 2 + n * m - m ^ 2 : ℤ) : ℝ) := e ▸ N_nonneg x
  have h0' : 0 ≤ n ^ 2 + n * m - m ^ 2 := by exact_mod_cast h0
  refine ⟨(n ^ 2 + n * m - m ^ 2).toNat, ?_⟩
  rw [e]; have := Int.toNat_of_nonneg h0'; exact_mod_cast this.symm

/-- **The field norm vanishes only at `0`.** -/
theorem N_eq_zero {x : Quaternion ℝ} (hx : x ∈ icosianRing) (h : N x = 0) : x = 0 := by
  obtain ⟨n, m, h1, h2⟩ := two_places hx
  have e : ((n ^ 2 + n * m - m ^ 2 : ℤ) : ℝ) = 0 := by
    rw [← h]; rw [N, h1, h2]; push_cast
    have hψ : ψ = 1 - φ := one_sub_goldenConj.symm
    rw [hψ]; linear_combination (m : ℝ) ^ 2 * goldenRatio_sq
  have e' : (2 * n + m) ^ 2 = 5 * m ^ 2 := by
    have : n ^ 2 + n * m - m ^ 2 = 0 := by exact_mod_cast e
    linear_combination 4 * this
  have hm : m = 0 := RH.PenroseTiles.five_sq e'
  subst hm
  have hn : n = 0 := by simpa using e'
  subst hn
  simpa using h1

theorem N_pos {x : Quaternion ℝ} (hx : x ∈ icosianRing) (h0 : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (N_nonneg x) (fun h => h0 (N_eq_zero hx h.symm))

theorem N_mul {x y : Quaternion ℝ} (hx : x ∈ icosianRing) (hy : y ∈ icosianRing) : N (x * y) = N x * N y := by
  rw [N, N, N, conjG_mul hx hy, map_mul, map_mul]; ring

theorem conjG_ne_zero {y : Quaternion ℝ} (hy : y ∈ icosianRing) (h0 : y ≠ 0) : conjG y ≠ 0 := by
  intro h
  have := N_pos hy h0
  rw [N, h, map_zero, mul_zero] at this
  exact lt_irrefl 0 this

/-! ### Euclid -/

/-- **The icosians are norm-Euclidean**: for icosians `x` and `y ≠ 0` there is an icosian `q` with `N (x − q y) ≤ (45/64) N y`. -/
theorem euclid {x y : Quaternion ℝ} (hx : x ∈ icosianRing) (hy : y ∈ icosianRing) (hy0 : y ≠ 0) :
    ∃ q ∈ icosianRing, N (x - q * y) ≤ 45 / 64 * N y := by
  have hc0 := conjG_ne_zero hy hy0
  obtain ⟨s, hs⟩ := Lfold_bijective.2 (x * y⁻¹, conjG x * (conjG y)⁻¹)
  have hA : G φ s = x * y⁻¹ := congrArg Prod.fst hs
  have hB : G ψ s = conjG x * (conjG y)⁻¹ := congrArg Prod.snd hs
  obtain ⟨w, hw, hdist⟩ := rounding s
  obtain ⟨v, hv⟩ := DE8_range hw
  set q := R φ (ico v) with hqdef
  have hq : q ∈ icosianRing := ico_mem v
  have hsre : sreR v = fun k => (w k : ℝ) / 2 := by funext k; simp [sreR, hv]
  have hGφ : G φ (sreR v) = q := G_lattice φ goldenRatio_sq v
  have hGψ : G ψ (sreR v) = conjG q := by rw [G_lattice ψ goldenConj_sq v, conjG_ico]; rfl
  set e := s - sreR v with he
  have hx1 : x - q * y = G φ e * y := by
    rw [he, G_sub, hA, hGφ, sub_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
  have hx2 : conjG (x - q * y) = G ψ e * conjG y := by
    rw [conjG_sub hx (icosianRing_mul_mem hq hy), conjG_mul hq hy, he, G_sub, hB, hGψ, sub_mul, mul_assoc,
      inv_mul_cancel₀ hc0, mul_one]
  refine ⟨q, hq, ?_⟩
  have hN : N (x - q * y) = (Quaternion.normSq (G φ e) * Quaternion.normSq (G ψ e)) * N y := by
    rw [N, hx2, hx1, map_mul, map_mul, N]; ring
  have hsum : ∑ k, e k ^ 2 ≤ 3 / 2 := by
    have : ∀ k, e k = s k - (w k : ℝ) / 2 := fun k => by simp [he, hsre]
    simp only [this]; exact hdist
  have hprod := norm_product_le e
  have hs0 : 0 ≤ ∑ k, e k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (e k)
  have hsq : (∑ k, e k ^ 2) ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ hs0 hsum 2
  have hb : Quaternion.normSq (G φ e) * Quaternion.normSq (G ψ e) ≤ 45 / 64 := by nlinarith
  rw [hN]
  exact mul_le_mul_of_nonneg_right hb (N_nonneg y)

theorem euclid_lt {x y : Quaternion ℝ} (hx : x ∈ icosianRing) (hy : y ∈ icosianRing) (hy0 : y ≠ 0) :
    ∃ q ∈ icosianRing, N (x - q * y) < N y := by
  obtain ⟨q, hq, h⟩ := euclid hx hy hy0
  have := N_pos hy hy0
  exact ⟨q, hq, by linarith⟩

end RH.IcosianPrimes
