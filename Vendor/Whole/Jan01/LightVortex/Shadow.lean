import Vendor.Whole.Jan01.LightVortex.FourJoins
import Theorems.Thm_RH_DLadder_ZE8_eq_zeta
import Theorems.Thm_RH_DLadder_mellin_P8reg_eq_zero_iff_zeta
import Theorems.Thm_RH_riemann_hypothesis

/-!
# The shadow: four dimensions keep everything of the ten, light casts a mass, and the shadow of `E₈` counts the primes

Tom, 2027-01-01: "wire it and the impact the shadow proof is central and improtant"; 2026-12-27: "4d is the projection into time"; 2026-12-26: "this is really just about trapping light into mass". `Leaf.lean` has the leaf: space-time of four dimensions in the ten of `E₈ ⊕ U`. Here is what follows.

**1. Nothing is lost.**
* **`ray_knows_all`**: a continuous function on the torus of the ten dimensions is fixed by what one ray of light in the four meets of it, after any time however late. So two worlds on the ten that look alike along one ray, from some time on, are one.
* **`shade`**, `shade_orth`: the shadow of a vector of the ten, its orthogonal projection onto space-time. **`shade_injective`**: different points of the lattice have different shadows. **`shade_step`**: the lattice's step moves the shadows by the Lorentz map of scale `log λ` and turn `x`: the set of shadows is carried onto itself by a return.

**2. Light casts a mass.** **`shadow_mass`**: the interval of the shadow of a lattice point `n ≠ 0` is a positive number less the norm of `n`. **`light_casts_mass`**, `light_exists`: so a charge that is light in the ten, of norm zero, has a shadow with a positive interval, inside the light cone: in four dimensions it has a mass. No lattice point but zero has a shadow that is light and is light itself.

**3. The shadow counts the primes.** The golden shadow of `E₈` is the icosian ring: points `q` of four-dimensional space (`RH.Connect.H4Fold.foldEquiv`), each with the whole number `weigh q`, twice a sum of the squared lengths of `q` and of its Galois conjugate (`weigh_eq`).
* **`shadow_shell`**: `240 σ₃(n)` of the points have the number `2n`. **`prime_iff_shell`**: `n ≥ 2` is prime exactly if they are `240 (n³ + 1)`.
* **`shadow_zeta`**: the sum over the points of the shadow of `weigh^(−s)` is `240 · 2^(−s) ζ(s) ζ(s − 3)`. **`shadow_euler`**: so it is Euler's product over the primes, twice.
* **`shadow_zeros`**: the zeros of its heat, in the strip, are on two lines, by the Riemann hypothesis.

* **`the_shadow`**: parts 1 and 2 for one leaf together, for each of the four turns.

**What it teaches.** A projection usually forgets. This one does not, because it is irrational: that is the whole use of the degree ten and of `ψ ∉ ℚ`. Four dimensions are enough to hold the ten, one ray of light is enough to read them, and the price of the projection is mass.

**Triviality check.** `ray_knows_all` is Kronecker's theorem and continuity. `light_casts_mass` is the sign of `E₈ ⊕ U` across the leaf, with the fact that the leaf holds no lattice point. Part 3 is the tree's count of `E₈` carried by the tree's fold; the sum is over points of four-dimensional space, but the number `weigh` needs both conjugates of a point, and the point alone fixes it. The golden leaf has no time; the same count in real time, by the light of `E₈ ⊕ U` and its shadows in `3 + 1`, is in `TimeCount.lean`.

**Not here.** That `shadow_mass` gives the mass of any particle. What forces the shadow: `Forced.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set Matrix RH.PlaneJoins RH.LehmerMahler

/-! ## 1. Nothing is lost -/

/-- **What one ray meets fixes the whole**: two continuous functions on the torus that agree along a ray whose rates have no relation, from some time on, are equal. -/
theorem ray_knows_all {d : Type*} [Fintype d] {Y : Type*} [TopologicalSpace Y] [T2Space Y] {v : d → ℝ} (h : Free v) {f g : UnitAddTorus d → Y} (hf : Continuous f) (hg : Continuous g) (he : ∀ᶠ t in atTop, f (line v t) = g (line v t)) : f = g := by
  by_contra hne
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
  have ho : IsOpen {z | f z ≠ g z} := (isClosed_eq hf hg).isOpen_compl
  exact (visits h ho ⟨z, hz⟩) (he.mono fun t ht hn => hn ht)

/-- The interval of an event. -/
def interval (X : Fin 4 → ℝ) : ℝ := X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2

section Leaf

variable {u w p q : Fin 10 → ℝ}

theorem wind_add (X Y : Fin 4 → ℝ) : wind u w p q (X + Y) = wind u w p q X + wind u w p q Y := by
  funext i; simp [wind]; ring

theorem wind_split (X : Fin 4 → ℝ) : wind u w p q X = X 0 • wind u w p q ![1, 0, 0, 0] + X 1 • wind u w p q ![0, 1, 0, 0] + X 2 • wind u w p q ![0, 0, 1, 0] + X 3 • wind u w p q ![0, 0, 0, 1] := by
  funext i; simp [wind]; ring

/-- **The shadow of a vector of the ten**: the event it is above. -/
def shade (u w p q n : Fin 10 → ℝ) : Fin 4 → ℝ := ![-pr (wind u w p q ![1, 0, 0, 0]) n, pr (wind u w p q ![0, 1, 0, 0]) n, pr (wind u w p q ![0, 0, 1, 0]) n, pr (wind u w p q ![0, 0, 0, 1]) n]

theorem pr_wind (X : Fin 4 → ℝ) (n : Fin 10 → ℝ) : pr (wind u w p q X) n = -(X 0 * shade u w p q n 0) + X 1 * shade u w p q n 1 + X 2 * shade u w p q n 2 + X 3 * shade u w p q n 3 := by
  rw [wind_split X]
  simp only [pr_add_left, pr_smul_left, shade, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

variable (hf : ∀ X, pr (wind u w p q X) (wind u w p q X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2))

include hf

theorem pr_wind_wind (X Y : Fin 4 → ℝ) : pr (wind u w p q X) (wind u w p q Y) = -(X 0 * Y 0 - X 1 * Y 1 - X 2 * Y 2 - X 3 * Y 3) := by
  have h := hf (X + Y)
  rw [wind_add, pr_add_left, pr_add_right, pr_add_right, hf X, hf Y, pr_symm (wind u w p q Y)] at h
  simp only [Pi.add_apply] at h
  linarith

/-- What is left of a vector without its shadow is orthogonal to space-time. -/
theorem shade_orth (n : Fin 10 → ℝ) (Y : Fin 4 → ℝ) : pr (wind u w p q Y) (n - wind u w p q (shade u w p q n)) = 0 := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ, pr_add_right, pr_smul_right, pr_wind, pr_wind_wind hf]; ring

theorem shade_split (n : Fin 10 → ℝ) : pr n n = pr (n - wind u w p q (shade u w p q n)) (n - wind u w p q (shade u w p q n)) - interval (shade u w p q n) := by
  obtain ⟨r, hr⟩ : ∃ r, r = n - wind u w p q (shade u w p q n) := ⟨_, rfl⟩
  have e : n = r + wind u w p q (shade u w p q n) := by rw [hr]; abel
  have h0 : pr (wind u w p q (shade u w p q n)) r = 0 := by rw [hr]; exact shade_orth hf n _
  rw [← hr]
  conv_lhs => rw [e]
  rw [pr_add_left, pr_add_right, pr_add_right, h0, pr_symm r (wind u w p q (shade u w p q n)), h0, hf, interval]; ring

omit hf in
/-- **The step of the lattice moves the shadows as a return moves events.** -/
theorem shade_step {η x : ℝ} (hs : ∀ X, stepM ℝ *ᵥ wind u w p q X = wind u w p q (lor η x X)) (n : Fin 10 → ℝ) : shade u w p q (stepM ℝ *ᵥ n) = lor η x (shade u w p q n) := by
  have back : ∀ X, lor η x (lor (-η) (-x) X) = X := fun X => by
    have h1 := Real.cosh_sq η
    have h2 := Real.sin_sq_add_cos_sq x
    funext i
    fin_cases i <;> simp [lor]
    · linear_combination X 0 * h1
    · linear_combination X 1 * h2
    · linear_combination X 2 * h2
    · linear_combination X 3 * h1
  have h : ∀ X, pr (wind u w p q X) (stepM ℝ *ᵥ n) = pr (wind u w p q (lor (-η) (-x) X)) n := fun X => by
    rw [← pr_step (wind u w p q (lor (-η) (-x) X)) n, hs, back]
  have h0 := h ![1, 0, 0, 0]
  have h1 := h ![0, 1, 0, 0]
  have h2 := h ![0, 0, 1, 0]
  have h3 := h ![0, 0, 0, 1]
  simp only [pr_wind] at h0 h1 h2 h3
  simp [lor] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [lor] <;> linarith

end Leaf

/-- A whole-number vector among the real ones. -/
def whole (n : Fin 10 → ℤ) : Fin 10 → ℝ := fun i => (n i : ℝ)

theorem whole_zero {n : Fin 10 → ℤ} {v : Fin 10 → ℝ} (hv : Free v) (h : pr v (whole n) = 0) : n = 0 := by
  have h1 : starG *ᵥ n = 0 := hv _ (by
    rw [← h, pr, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]; congr 1
    simp [mulVec, dotProduct, whole, formG])
  have := congrArg (starGInv *ᵥ ·) h1
  simpa [mulVec_mulVec, starG_unimodular.2] using this

/-- **Different points of the lattice have different shadows.** -/
theorem shade_injective {u w p q : Fin 10 → ℝ} (hr : Free (wind u w p q ![1, 0, 0, 1])) {m n : Fin 10 → ℤ} (h : shade u w p q (whole m) = shade u w p q (whole n)) : m = n := by
  have h1 : pr (wind u w p q ![1, 0, 0, 1]) (whole (m - n)) = 0 := by
    have e : whole (m - n) = whole m + (-1 : ℝ) • whole n := by funext i; simp [whole]; ring
    rw [e, pr_add_right, pr_smul_right, pr_wind, pr_wind, h]; ring
  exact sub_eq_zero.1 (whole_zero hr h1)

/-! ## 2. Light casts a mass -/

/-- Across a ray of light the form of `E₈ ⊕ U` is not negative, and zero on the ray only. -/
theorem across_light {r v : Fin 10 → ℝ} (r9 : r 9 ≠ 0) (rr : pr r r = 0) (h : pr r v = 0) : 0 ≤ pr v v ∧ (pr v v = 0 → v = (v 9 / r 9) • r) := by
  have h9 : (v - (v 9 / r 9) • r) 9 = 0 := by simp [r9]
  have e : pr (v - (v 9 / r 9) • r) (v - (v 9 / r 9) • r) = pr v v := by
    rw [sub_eq_add_neg, ← neg_smul, pr_add_left, pr_add_right, pr_add_right]
    simp only [pr_smul_left, pr_smul_right, rr, h, pr_symm v r]; ring
  exact ⟨by rw [← e]; exact flat_nonneg h9, fun h0 => sub_eq_zero.1 (flat_zero h9 (by rw [e, h0]))⟩

/-- **The mass of a shadow.** The interval of the shadow of a lattice point `n ≠ 0` is a positive number less the norm of `n`. -/
theorem shadow_mass {u w p q : Fin 10 → ℝ} (hf : ∀ X, pr (wind u w p q X) (wind u w p q X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2))
    (hz : ∀ (X : Fin 4 → ℝ) (n : Fin 10 → ℤ), (wind u w p q X = fun i => (n i : ℝ)) → X = 0) (hr : Free (wind u w p q ![1, 0, 0, 1])) {n : Fin 10 → ℤ} (hn : n ≠ 0) :
    0 < interval (shade u w p q (whole n)) + pr (whole n) (whole n) := by
  have hs := shade_split hf (whole n)
  have ho := shade_orth hf (whole n)
  obtain ⟨r, hrr⟩ : ∃ r, r = whole n - wind u w p q (shade u w p q (whole n)) := ⟨_, rfl⟩
  rw [← hrr] at hs ho
  have r9 : wind u w p q ![1, 0, 0, 1] 9 ≠ 0 := fun h => by
    have := hr (Pi.single 9 1) (by simp [Pi.single_apply, h])
    simpa using congrFun this 9
  obtain ⟨a, b⟩ := across_light r9 (by rw [hf]; simp) (ho _)
  have hpos : 0 < pr r r := by
    refine lt_of_le_of_ne a fun h0 => hn ?_
    have h1 := b h0.symm
    have h2 := ho ![1, 0, 0, -1]
    rw [h1, pr_smul_right, pr_wind_wind hf] at h2
    simp at h2
    have h3 : r = 0 := by
      rw [h1]
      rcases h2 with h2 | h2
      · rw [h2]; simp
      · exact absurd h2 r9
    have h4 : wind u w p q (shade u w p q (whole n)) = fun i => (n i : ℝ) := by rw [h3] at hrr; exact (sub_eq_zero.1 hrr.symm).symm
    have h5 := hz _ n h4
    rw [h5] at h4
    funext i
    have h6 := congrFun h4 i
    simp [wind] at h6
    exact_mod_cast h6.symm
  linarith

/-- **Light casts a mass**: a lattice point that is light in the ten dimensions has a shadow inside the light cone of the four. -/
theorem light_casts_mass {u w p q : Fin 10 → ℝ} (hf : ∀ X, pr (wind u w p q X) (wind u w p q X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2))
    (hz : ∀ (X : Fin 4 → ℝ) (n : Fin 10 → ℤ), (wind u w p q X = fun i => (n i : ℝ)) → X = 0) (hr : Free (wind u w p q ![1, 0, 0, 1])) {n : Fin 10 → ℤ} (hn : n ≠ 0) (h0 : pr (whole n) (whole n) = 0) :
    0 < interval (shade u w p q (whole n)) := by
  have := shadow_mass hf hz hr hn
  rwa [h0, add_zero] at this

/-- There is such light: the null root of the affine `E₈` in the lattice. -/
theorem light_exists : ∃ n : Fin 10 → ℤ, n ≠ 0 ∧ pr (whole n) (whole n) = 0 := by
  refine ⟨![3, 2, 4, 0, 1, 2, 3, 4, 5, 6], by decide, ?_⟩
  have h : (![3, 2, 4, 0, 1, 2, 3, 4, 5, 6] : Fin 10 → ℤ) ⬝ᵥ (starG *ᵥ ![3, 2, 4, 0, 1, 2, 3, 4, 5, 6]) = 0 := by decide
  have h1 := congrArg (Int.cast : ℤ → ℝ) h
  rw [Int.cast_zero] at h1
  rw [← h1]
  simp only [pr, formG, whole, dotProduct, mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

/-- **The shadow.** For each of the four turns `y = 2 cos x` of Lehmer's polynomial there is space-time of four dimensions in the ten of `E₈ ⊕ U` such that: it has its own metric there; the lattice's step is on it the return of scale `log λ` and turn `x`, and moves the shadows of the lattice by that return; a continuous function of the ten is fixed by what one ray of light in the four meets of it, however late; different lattice points have different shadows; and every lattice point that is light in the ten, but zero, has a mass in the four. -/
theorem the_shadow {y : ℝ} (hT : T y = 0) (hy : y ^ 2 < 4) : ∃ (x : ℝ) (u w p q : Fin 10 → ℝ), 2 * Real.cos x = y ∧
    (∀ X, pr (wind u w p q X) (wind u w p q X) = -interval X) ∧
    (∀ X, stepM ℝ *ᵥ wind u w p q X = wind u w p q (lor (Real.log lehmerNumber) x X)) ∧
    (∀ n, shade u w p q (stepM ℝ *ᵥ n) = lor (Real.log lehmerNumber) x (shade u w p q n)) ∧
    (∀ f g : UnitAddTorus (Fin 10) → ℂ, Continuous f → Continuous g → (∀ᶠ t in atTop, f (line (wind u w p q ![1, 0, 0, 1]) t) = g (line (wind u w p q ![1, 0, 0, 1]) t)) → f = g) ∧
    (∀ m n : Fin 10 → ℤ, shade u w p q (whole m) = shade u w p q (whole n) → m = n) ∧
    ∀ n : Fin 10 → ℤ, n ≠ 0 → pr (whole n) (whole n) = 0 → 0 < interval (shade u w p q (whole n)) := by
  obtain ⟨x, u, w, p, q, hx, hf, hs, hz, hr⟩ := leaf hT hy
  exact ⟨x, u, w, p, q, hx, hf, hs, shade_step hs, fun f g h1 h2 h => ray_knows_all hr h1 h2 h, fun m n h => shade_injective hr h, fun n hn h0 => light_casts_mass hf hz hr hn h0⟩

/-! ## 3. The shadow of `E₈` counts the primes -/

open RH.Connect.H4Fold RH.DLadder RH.E8Absorption

/-- The whole number of a point of the shadow: the norm of the one vector of `E₈` above it. -/
def weigh (q : icosianRing) : ℤ := Qi (foldEquiv.symm q)

/-- The Galois conjugate of a point of the shadow: the other shadow of the same vector. -/
def other (q : icosianRing) : Quaternion ℝ := GoldenIcosian.R Real.goldenConj (foldZ (toSRE (foldEquiv.symm q))).half

/-- **The number of a point, from its length and that of its conjugate.** -/
theorem weigh_eq (q : icosianRing) : (weigh q : ℝ) = 2 * (Quaternion.normSq (q : Quaternion ℝ) / ((5 + √5) / 2) + Quaternion.normSq (other q) / ((5 - √5) / 2)) := by
  have h := norm_eq_twisted_trace (foldEquiv.symm q)
  have e : (q : Quaternion ℝ) = GoldenIcosian.R Real.goldenRatio (foldZ (toSRE (foldEquiv.symm q))).half := by
    have h1 := congrArg Subtype.val (foldEquiv.apply_symm_apply q)
    exact h1.symm
  rw [e]; exact h

/-- **The shells of the shadow**: `240 σ₃(n)` points have the number `2n`. -/
theorem shadow_shell {n : ℕ} (hn : 1 ≤ n) : Nat.card {q : icosianRing // weigh q = 2 * (n : ℤ)} = 240 * ArithmeticFunction.sigma 3 n := by
  rw [← rE8_eq n hn, rE8]
  exact Nat.card_congr (foldEquiv.symm.toEquiv.subtypeEquiv fun q => Iff.rfl)

/-- **The shadow knows the primes**: `n ≥ 2` is prime exactly if `240 (n³ + 1)` points of the shadow have the number `2n`. -/
theorem prime_iff_shell {n : ℕ} (hn : 2 ≤ n) : n.Prime ↔ Nat.card {q : icosianRing // weigh q = 2 * (n : ℤ)} = 240 * (n ^ 3 + 1) := by
  rw [shadow_shell (by omega), Nat.mul_right_inj (by norm_num), ArithmeticFunction.sigma_apply]
  constructor
  · intro h
    rw [h.divisors, Finset.sum_pair h.one_lt.ne]; ring
  · intro h
    by_contra hp
    have h1 := Nat.minFac_dvd n
    have h2 : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
    have h3 : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun e => hp (e ▸ Nat.minFac_prime (by omega))
    have hsub : ({1, n.minFac, n} : Finset ℕ) ⊆ n.divisors := fun d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      rcases hd with rfl | rfl | rfl
      exacts [⟨one_dvd _, by omega⟩, ⟨h1, by omega⟩, ⟨dvd_rfl, by omega⟩]
    have h4 := Finset.sum_le_sum_of_subset (f := fun d => d ^ 3) hsub
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair h3.ne, h] at h4
    have h5 : 0 < n.minFac ^ 3 := by positivity
    omega

/-- The points of the shadow but zero, and the vectors of `E₈` but zero. -/
def pointsEquiv : {q : icosianRing // q ≠ 0} ≃ ZNz := foldEquiv.symm.toEquiv.subtypeEquiv fun q => by simp

/-- **The zeta function of the shadow**: the sum over its points, but zero, is `240 · 2^(−s) ζ(s) ζ(s − 3)`. -/
theorem shadow_zeta {s : ℂ} (hs : 4 < s.re) : ∑' q : {q : icosianRing // q ≠ 0}, ((weigh q : ℝ) : ℂ) ^ (-s) = 240 * (2 : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 3)) := by
  rw [← ZE8_eq_zeta hs, ZE8, epstein, ← pointsEquiv.tsum_eq]
  rfl

/-- **And it is Euler's product over the primes.** -/
theorem shadow_euler {s : ℂ} (hs : 4 < s.re) : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ * (1 - ((p : ℕ) : ℂ) ^ (-(s - 3)))⁻¹)
    ((∑' q : {q : icosianRing // q ≠ 0}, ((weigh q : ℝ) : ℂ) ^ (-s)) / (240 * (2 : ℂ) ^ (-s))) := by
  have h0 : (240 * (2 : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero (by norm_num) ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by rw [neg_ne_zero]; rintro rfl; norm_num at hs)).2 two_ne_zero)
  rw [shadow_zeta hs, mul_div_cancel_left₀ _ h0]
  exact (riemannZeta_eulerProduct_hasProd (by linarith)).mul (riemannZeta_eulerProduct_hasProd (by simp; linarith))

/-- **The zeros of the shadow's heat are on two lines.** `P8reg` is the sum of Gaussians over the vectors of `E₈`, one for each point of the shadow, with its leading part taken away; in the strip `0 < Re s < 8` its Mellin transform vanishes, but perhaps at `2`, only for `Re s = 1` and `Re s = 7`. By the Riemann hypothesis. -/
theorem shadow_zeros {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) (h2 : s ≠ 2) (h : mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0) : s.re = 1 ∨ s.re = 7 := by
  have hre : (s / 2).re = s.re / 2 := by simp
  rcases (mellin_P8reg_eq_zero_iff_zeta h0 h1 h2).1 h with h3 | h3
  · left
    have := RH.riemann_hypothesis (s / 2) h3 (by
      rintro ⟨n, hn⟩
      have h4 := congrArg Complex.re hn
      rw [hre] at h4
      simp at h4
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith) (fun e => h2 (by linear_combination 2 * e))
    rw [hre] at this; linarith
  · right
    have := RH.riemann_hypothesis (s / 2 - 3) h3 (by
      rintro ⟨n, hn⟩
      have h4 := congrArg Complex.re hn
      rw [Complex.sub_re, hre] at h4
      simp at h4
      have h5 : (n : ℝ) < 1 := by linarith
      have h6 : n = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast h5)
      subst h6
      exact h2 (by push_cast at hn; linear_combination 2 * hn)) (fun e => by
      have h4 := congrArg Complex.re e
      rw [Complex.sub_re, hre] at h4
      simp at h4
      linarith)
    rw [Complex.sub_re, hre] at this
    simp at this
    linarith

end RH.LightVortex

end

#print axioms RH.LightVortex.ray_knows_all
#print axioms RH.LightVortex.shade_orth
#print axioms RH.LightVortex.shade_step
#print axioms RH.LightVortex.shade_injective
#print axioms RH.LightVortex.shadow_mass
#print axioms RH.LightVortex.light_casts_mass
#print axioms RH.LightVortex.light_exists
#print axioms RH.LightVortex.the_shadow
#print axioms RH.LightVortex.weigh_eq
#print axioms RH.LightVortex.shadow_shell
#print axioms RH.LightVortex.prime_iff_shell
#print axioms RH.LightVortex.shadow_zeta
#print axioms RH.LightVortex.shadow_euler
#print axioms RH.LightVortex.shadow_zeros
