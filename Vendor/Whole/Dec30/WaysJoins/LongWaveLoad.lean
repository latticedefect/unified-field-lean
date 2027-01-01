import Vendor.Whole.Dec30.WaysJoins.WaveLoad

/-!
# A long wave loads the lattice by its energy

Tom, 2026-12-31: "Prove a long wave loads the lattice by its energy, as light does; position conditions later".

* **`wave_load`**: put a wave of the metric along `q κ` and another against it on all edges of the lattice, ways and diagonals (`lay`). The work that the second order of Regge's equation does in an even stretch `H` of the ground (`loadWork`: the 15 edges of a site, each once) is `−q² Σ H_ab τ_ab(κ) + o(q²)`, at every site, with `τ` Einstein's stress of the pair (`waveStress`). Any two waves, any wave vector.
* **`wave_weighs`**, `wave_weighs_limit`: for a null wave that is transverse and traceless, along `i q k`, it is `q² ½ (h₁·h₂) Σ H_ab k_a k_b`: strength squared times `k k`. `weighs_something`: it is not 0. `wave_as_light`: this table and that of the wave without mass of `OpenWays.lean` (`light_stress`, a spinor, called light there) are multiples of one, `k_a k_b`; no sign or size is compared.
* **`einForm_stretch`**: why this table. `τ` is what Einstein's quadratic form of the pair loses when the ground under it is stretched. `both_symm` (`WaveTable.lean`) is the lattice's side of it: what three edges of a simplex give together does not depend on which of them the equation belongs to, so the work of the second order in `H` is the change of the first order's form when the ground is stretched by `H`.
* `reggeTwo_turn`, `turn_work`: over a quarter turn the parts at twice the wave vector cancel and a quarter of the pair's work is left. `reggeTwo_ofReal`: over `ℂ` the second order is the one that `regge_second` has over `ℝ`.
* `even_work`, **`mean_ground`**: linear algebra. If the equation of a way is `−¼ (Ric(v,v) − ⅔ R)`, its work is `−H·(Ric − ½ R)`; and that plus a quarter of `wave_weighs`, per `q²`, is 0 for every `H` exactly when `Ric = ⅛ (h₁·h₂) k k`.

**Where it was.** The tree had the wave of the lattice to first order, with its speed and its two shapes (`WaveSpeed`, `CellWaves`), and the load of a wave without mass (`light_load`). In smooth space it has waves of any strength with the ground they bend (`Gowdy.gowdy_isVacuum_iff`). A wave of the lattice itself weighed nothing: `FreeWays` and `Regge` stop at the first order.

**What it teaches.** No source has to be put in for the waves of the lattice to have energy. Regge's equation, taken one order further, has the wave as a source (`second_order_solves`, for the ways). The work of that source in an even stretch, ways and diagonals together, is `k k` times the strength squared. It is not so on the ways alone.

**Known.** For Einstein's equations this is Isaacson's (Phys. Rev. 166, 1263 and 1272, 1968): a gravitational wave that is short against the curvature of its ground bends the ground in the mean with `¼ ⟨∂_a h ∂_b h⟩`, which is `⅛ |h|² k_a k_b` for `Re(h e^{ik·x})` with `|h|² = Σ |h_ab|²`; `mean_ground` has his number. The waves here are long against the lattice. That Regge's action tends to Einstein's is known (`Regge.lean`), and it requires this factor. By numbers, the second order on this lattice is in preprints of R. Kulkarni (2026, not reviewed). New, as far as we have found, is a closed form of the second order about this flat lattice (`SecondRegge.lean`), checked by the kernel, and the proof that its long-wave term is Einstein's.

**Triviality check.** The identity behind it (`simplices_stress`, `WaveForm.lean`) is 13,848 products of three lengths and a phase against Einstein's stress, checked by the kernel through one number. That the lattice's own form is `einForm` on every flat ground, stretched or not, is computed and not proved here.
**By hand.** That `even_work` and `mean_ground` are about the two orders of the lattice: `regge_is_wayCurv` and `wayCurv_is_linRicci` for the first, `turn_work` and `wave_weighs` for the second. That for a real wave vector the pair `h`, `h` conjugate, halved, is a real wave. All four signs are plus here, so a null `k` is complex and the pair is no real set of lengths: the null case is the wave of real time after the sign of time is turned, `k₀ = i ω`, and `Ric₀₀ = −⅛ |h|² ω²` is then an energy `+⅛ |h|² ω²`.
**What it is not.**
* The work in an even stretch, summed over the 15 edges of a site. Edge by edge the load is not `(k·v)²` (computed), as it is for a wave without mass.
* The diagonals have the length that the metric of the wave gives them. Their own equation has no first order (`regge_diagonal`), so its second order has to vanish by itself, and with these lengths it does not (computed). `mean_ground` counts their work; the ways alone, with these lengths, ask for another table. If each diagonal is repaired by its small root, of the order `q²`, the `⅛` stays in the limit (computed for one real wave, not proved). That is the condition on the positions, left for later.
* `lay` solves the first-order equation up to the order `q⁴` and not exactly (computed), and the answer of the lattice, a `χ` with `wayCurv χ = 4 reggeTwo ψ ψ` on every way, is not constructed.
* The parts at twice the wave vector are only shown to cancel in the mean. One long wave alone makes nothing there that works on a true wave, to this order; two that cross make a source at the sum of their wave vectors (both computed).
* Second order in the strength, and leading order in a long wave.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix Filter Topology Asymptotics
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. A wave of the metric on the edges -/

/-- **A wave of the metric on the lattice**: the change of the square of the length of the edge from `x` to `x + v`, for the metric `1 + h e^{κ·x}`: `v·h·v` times the mean of `e^{κ·x}` along the edge. A real wave vector is `κ = i k`. -/
def lay (κ : Fin 4 → ℂ) (h : Fin 4 → Fin 4 → ℂ) (x v : V4) : ℂ := len2 h v * ∫ s in (0 : ℝ)..1, Complex.exp (climb κ x + s * climb κ v)

theorem climb_add {R : Type*} [CommRing R] (κ : Fin 4 → R) (x y : V4) : climb κ (x + y) = climb κ x + climb κ y := by
  simp only [climb, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by simp; ring

theorem climb_sub {R : Type*} [CommRing R] (κ : Fin 4 → R) (x y : V4) : climb κ (x - y) = climb κ x - climb κ y := by
  simp only [climb, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by simp; ring

theorem climb_neg {R : Type*} [CommRing R] (κ : Fin 4 → R) (x : V4) : climb κ (-x) = -climb κ x := by
  simp only [climb, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by simp

theorem climb_smul {R : Type*} [CommRing R] (q : R) (κ : Fin 4 → R) (x : V4) : climb (fun a => q * κ a) x = q * climb κ x := by
  simp only [climb, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

theorem len2_neg {R : Type*} [CommRing R] (h : Fin 4 → Fin 4 → R) (v : V4) : len2 h (-v) = len2 h v := by
  simp only [len2]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp

/-- An edge has one length, from either end. -/
theorem lay_symm (κ : Fin 4 → ℂ) (h : Fin 4 → Fin 4 → ℂ) (x v : V4) : lay κ h (x + v) (-v) = lay κ h x v := by
  rw [lay, lay, len2_neg]; congr 1
  have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun s : ℝ => Complex.exp (climb κ x + s * climb κ v)) 1
  simp only [sub_self, sub_zero] at this; rw [← this]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [climb_add, climb_neg]; congr 1; push_cast; ring

/-- The mean of a phase along an edge, to second order. -/
theorem mean_jet (a b : ℂ) : Jet (fun q : ℂ => ∫ s in (0 : ℝ)..1, Complex.exp (q * a + s * (q * b))) 1 (a + b / 2) (a ^ 2 / 2 + a * b / 2 + b ^ 2 / 6) := by
  set C : ℝ := ‖a‖ + ‖b‖ with hC
  have C0 : 0 ≤ C := by positivity
  have poly : ∀ q : ℂ, ∫ s in (0 : ℝ)..1, (1 + q * (a + s * b) + q ^ 2 * (a + s * b) ^ 2 / 2) = 1 + (a + b / 2) * q + (a ^ 2 / 2 + a * b / 2 + b ^ 2 / 6) * q ^ 2 := fun q => by
    have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) + q * (a * s + b * s ^ 2 / 2) + q ^ 2 * (a ^ 2 * s + a * b * s ^ 2 + b ^ 2 * s ^ 3 / 3) / 2) (1 + q * (a + s * b) + q ^ 2 * (a + s * b) ^ 2 / 2) s := fun s => by
      have i := hasDerivAt_id (s : ℂ)
      have i2 := i.fun_pow 2; have i3 := i.fun_pow 3
      simp only [id] at i i2 i3
      have := ((i.add (((i.const_mul a).add ((i2.const_mul b).div_const 2)).const_mul q)).add (((((i.const_mul (a ^ 2)).add (i2.const_mul (a * b))).add ((i3.const_mul (b ^ 2)).div_const 3)).const_mul (q ^ 2)).div_const 2)).comp_ofReal
      refine this.congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    push_cast; ring
  have near : ∀ᶠ q : ℂ in 𝓝 0, ‖q‖ * C ≤ 1 := by
    have : Continuous fun q : ℂ => ‖q‖ * C := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).eventually (ge_mem_nhds one_pos)
  have O : (fun q : ℂ => (∫ s in (0 : ℝ)..1, Complex.exp (q * a + s * (q * b))) - (1 + (a + b / 2) * q + (a ^ 2 / 2 + a * b / 2 + b ^ 2 / 6) * q ^ 2)) =O[𝓝 0] fun q : ℂ => q ^ 3 := by
    refine IsBigO.of_bound (C ^ 3) (near.mono fun q hq => ?_)
    rw [← poly q, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have B := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C ^ 3 * ‖q ^ 3‖) (f := fun s : ℝ => Complex.exp (q * a + s * (q * b)) - (1 + q * (a + s * b) + q ^ 2 * (a + s * b) ^ 2 / 2)) fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      set z : ℂ := q * a + s * (q * b) with hz
      have nz : ‖z‖ ≤ ‖q‖ * C := by
        have e : z = q * (a + s * b) := by rw [hz]; ring
        rw [e, norm_mul]; refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
        rw [hC, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        have := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg b); linarith
      have E := Complex.exp_bound (nz.trans hq) (n := 3) (by norm_num)
      have p : ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + q * (a + s * b) + q ^ 2 * (a + s * b) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial, hz]; ring
      rw [p] at E
      refine E.trans ?_
      have c : ‖z‖ ^ 3 ≤ (‖q‖ * C) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) nz 3
      rw [norm_pow]; norm_num [Nat.factorial]
      nlinarith [pow_nonneg (norm_nonneg z) 3]
    simpa using B
  have l : (fun q : ℂ => q ^ 3) =o[𝓝 0] fun q : ℂ => q ^ 2 := isLittleO_pow_pow (by norm_num)
  exact O.trans_isLittleO l

/-- A long wave on an edge, to second order in its wave vector. -/
theorem lay_jet (κ : Fin 4 → ℂ) (h : Fin 4 → Fin 4 → ℂ) (x v : V4) : Jet (fun q : ℂ => lay (fun a => q * κ a) h x v) (len2 h v) (len2 h v * (climb κ x + climb κ v / 2)) (len2 h v * (climb κ x ^ 2 / 2 + climb κ x * climb κ v / 2 + climb κ v ^ 2 / 6)) :=
  ((mean_jet (climb κ x) (climb κ v)).const_mul (len2 h v)).congr (Eventually.of_forall fun q => by simp only [lay, climb_smul]) (mul_one _) rfl rfl

/-- **A wave on one edge and its mirror on another**: the phases of the place cancel. -/
theorem pair_jet (κ : Fin 4 → ℂ) (h₁ h₂ : Fin 4 → Fin 4 → ℂ) (y P Q R S : V4) :
    Jet (fun q : ℂ => lay (fun a => q * κ a) h₁ (y + P) (Q - P) * lay (fun a => q * -κ a) h₂ (y + R) (S - R)) (len2 h₁ (Q - P) * len2 h₂ (S - R) * (fourPhases 1 0 0 (climb κ P) (climb κ Q) (climb κ R) (climb κ S) / 12))
      (len2 h₁ (Q - P) * len2 h₂ (S - R) * (fourPhases 0 1 0 (climb κ P) (climb κ Q) (climb κ R) (climb κ S) / 12)) (len2 h₁ (Q - P) * len2 h₂ (S - R) * (fourPhases 0 0 1 (climb κ P) (climb κ Q) (climb κ R) (climb κ S) / 12)) := by
  have n : ∀ v, climb (fun a => -κ a) v = -climb κ v := fun v => by have := climb_smul (-1) κ v; simpa using this
  refine ((lay_jet κ h₁ (y + P) (Q - P)).mul (lay_jet (fun a => -κ a) h₂ (y + R) (S - R))).congr (Eventually.of_forall fun q => rfl) ?_ ?_ ?_ <;> simp only [n, climb_add, climb_sub, fourPhases] <;> ring

/-! ## 2. Pairs of edges, each once -/

section
variable {R : Type*} [CommRing R]

theorem S4_pairs (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → R) : S4 F = ∑ u : Fin 5 × Fin 5, ∑ w : Fin 5 × Fin 5, F u.1 u.2 w.1 w.2 := by simp only [S4, Fintype.sum_prod_type]

theorem S4_swap (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → R) : S4 (fun p q r s => F r s p q) = S4 F := by rw [S4_pairs, S4_pairs, Finset.sum_comm]

theorem S4_edges (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → R) (z₁ : ∀ p r s, F p p r s = 0) (z₂ : ∀ p q r, F p q r r = 0) : S4 F = ∑ x, ∑ y, (F (pr x).1 (pr x).2 (pr y).1 (pr y).2 + F (pr x).1 (pr x).2 (pr y).2 (pr y).1 + (F (pr x).2 (pr x).1 (pr y).1 (pr y).2 + F (pr x).2 (pr x).1 (pr y).2 (pr y).1)) := by
  rw [S4, sum_pairs (fun p q => ∑ r, ∑ s, F p q r s) (fun p => by simp [z₁])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_pairs _ (z₂ _ _), sum_pairs _ (z₂ _ _), ← Finset.sum_add_distrib]

/-- `bothZ` in terms of `simpZ`. -/
theorem bothZ_eq (e x y : Fin 10) : bothZ e x y =
    (simpZ (pr e).1 (pr e).2 (pr x).1 (pr x).2 (pr y).1 (pr y).2 + simpZ (pr e).1 (pr e).2 (pr y).1 (pr y).2 (pr x).1 (pr x).2 + (simpZ (pr e).2 (pr e).1 (pr x).1 (pr x).2 (pr y).1 (pr y).2 + simpZ (pr e).2 (pr e).1 (pr y).1 (pr y).2 (pr x).1 (pr x).2)
    + (simpZ (pr e).1 (pr e).2 (pr x).2 (pr x).1 (pr y).1 (pr y).2 + simpZ (pr e).1 (pr e).2 (pr y).1 (pr y).2 (pr x).2 (pr x).1 + (simpZ (pr e).2 (pr e).1 (pr x).2 (pr x).1 (pr y).1 (pr y).2 + simpZ (pr e).2 (pr e).1 (pr y).1 (pr y).2 (pr x).2 (pr x).1)))
    + (simpZ (pr e).1 (pr e).2 (pr x).1 (pr x).2 (pr y).2 (pr y).1 + simpZ (pr e).1 (pr e).2 (pr y).2 (pr y).1 (pr x).1 (pr x).2 + (simpZ (pr e).2 (pr e).1 (pr x).1 (pr x).2 (pr y).2 (pr y).1 + simpZ (pr e).2 (pr e).1 (pr y).2 (pr y).1 (pr x).1 (pr x).2)
    + (simpZ (pr e).1 (pr e).2 (pr x).2 (pr x).1 (pr y).2 (pr y).1 + simpZ (pr e).1 (pr e).2 (pr y).2 (pr y).1 (pr x).2 (pr x).1 + (simpZ (pr e).2 (pr e).1 (pr x).2 (pr x).1 (pr y).2 (pr y).1 + simpZ (pr e).2 (pr e).1 (pr y).2 (pr y).1 (pr x).2 (pr x).1))) := by
  have k : ∀ i j p q r s, ((rest i j).map fun t => twoZ i j t.1 t.2.1 t.2.2 p q r s + twoZ i j t.1 t.2.1 t.2.2 r s p q).sum = simpZ i j p q r s + simpZ i j r s p q := fun i j p q r s => by
    rw [List.sum_map_add, simpZ, simpZ, sum_rest i j fun l m n => twoZ i j l m n p q r s, sum_rest i j fun l m n => twoZ i j l m n r s p q]
  simp only [bothZ, k]

/-- The sums over all edges in both directions, from the table. -/
theorem both_sum (g : Fin 5 → Fin 5 → R) (g0 : ∀ i, g i i = 0) (gs : ∀ i j, g i j = g j i) (Φ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → R) (z₁ : ∀ p r s, Φ p p r s = 0) (z₂ : ∀ p q r, Φ p q r r = 0) (t₁ : ∀ p q r s, Φ q p r s = Φ p q r s) (t₂ : ∀ p q r s, Φ p q s r = Φ p q r s) :
    ∑ i, ∑ j, g i j * (S4 (fun p q r s => (simpZ i j p q r s : R) * Φ p q r s) + S4 (fun p q r s => (simpZ i j p q r s : R) * Φ r s p q)) = 384 * ∑ e, ∑ x, ∑ y, (bothT e x y : R) * (g (pr e).1 (pr e).2 * Φ (pr x).1 (pr x).2 (pr y).1 (pr y).2) := by
  have a : ∀ i j, S4 (fun p q r s => (simpZ i j p q r s : R) * Φ p q r s) + S4 (fun p q r s => (simpZ i j p q r s : R) * Φ r s p q) = ∑ x, ∑ y, ((simpZ i j (pr x).1 (pr x).2 (pr y).1 (pr y).2 + simpZ i j (pr y).1 (pr y).2 (pr x).1 (pr x).2 + (simpZ i j (pr x).2 (pr x).1 (pr y).1 (pr y).2 + simpZ i j (pr y).1 (pr y).2 (pr x).2 (pr x).1)
      + (simpZ i j (pr x).1 (pr x).2 (pr y).2 (pr y).1 + simpZ i j (pr y).2 (pr y).1 (pr x).1 (pr x).2 + (simpZ i j (pr x).2 (pr x).1 (pr y).2 (pr y).1 + simpZ i j (pr y).2 (pr y).1 (pr x).2 (pr x).1)) : ℤ) : R) * Φ (pr x).1 (pr x).2 (pr y).1 (pr y).2 := fun i j => by
    rw [← S4_swap (fun p q r s => (simpZ i j p q r s : R) * Φ r s p q), ← S4_add, S4_edges _ (fun p r s => by simp [z₁]) (fun p q r => by simp [z₂])]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [t₁ (pr x).1 (pr x).2, t₂]; push_cast; ring
  simp only [a]
  rw [sum_pairs _ (fun i => by rw [g0, zero_mul]), Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
  rw [gs (pr e).2 (pr e).1, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
  have t : ((bothZ e x y : ℤ) : R) = 384 * (bothT e x y : R) := by rw [both_table]; push_cast; ring
  rw [bothZ_eq] at t; push_cast at t ⊢; linear_combination (g (pr e).1 (pr e).2 * Φ (pr x).1 (pr x).2 (pr y).1 (pr y).2) * t
end

/-! ## 3. The load of a wave and its mirror -/

/-- The 30 directions of the edges of a site: the 24 ways, and the three diagonals in both directions. -/
def roads : Finset V4 := RH.ThesisDirac.ways ∪ Finset.univ.image spine ∪ Finset.univ.image fun c => -spine c

theorem roads_card : roads.card = 30 := by decide +kernel

theorem roads_edges : ∀ c s₁ s₂ s₃ i j, vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i ∈ roads ↔ i ≠ j := by decide +kernel

/-- **What a wave along `κ` and one against it load on an edge together**: the part of the second order of Regge's equation (`reggeTwo`) that has both. -/
def pairLoad (κ : Fin 4 → ℂ) (h₁ h₂ : Fin 4 → Fin 4 → ℂ) (x v : V4) : ℂ := reggeTwo (lay κ h₁) (lay (fun a => -κ a) h₂) x v + reggeTwo (lay (fun a => -κ a) h₂) (lay κ h₁) x v

/-- **The work of the load** in an even stretch `H` of the ground, for one site: every edge once, with the change `v·H·v` of the square of its length. -/
def loadWork (H : Fin 4 → Fin 4 → ℂ) (κ : Fin 4 → ℂ) (h₁ h₂ : Fin 4 → Fin 4 → ℂ) (x : V4) : ℂ := (∑ v ∈ roads, len2 H v * pairLoad κ h₁ h₂ x v) / 2

theorem len2_zero {R : Type*} [CommRing R] (h : Fin 4 → Fin 4 → R) : len2 h 0 = 0 := by simp [len2]

theorem len2_symm {R : Type*} [CommRing R] (h : Fin 4 → Fin 4 → R) (v w : V4) : len2 h (v - w) = len2 h (w - v) := by rw [← len2_neg, neg_sub]

theorem pulled_lay (κ : Fin 4 → ℂ) (h : Fin 4 → Fin 4 → ℂ) (y : V4) (T : Fin 5 → V4) (p q : Fin 5) : pulledOn (lay κ h) y T p q = lay κ h (y + T p) (T q - T p) := by
  rw [pulledOn]; split_ifs with e
  · subst e; rw [sub_self, lay, len2_zero, zero_mul]
  · rfl

theorem reggeTwo_vx (ψ χ : V4 → V4 → ℂ) (x v : V4) : reggeTwo ψ χ x v = ∑ σ : Sx, ∑ i, ∑ j, if vx σ j - vx σ i = v then
    S4 (fun p q r s => (simpZ i j p q r s : ℂ) * (pulledOn ψ (x - vx σ i) (vx σ) p q * pulledOn χ (x - vx σ i) (vx σ) r s)) / 36864 else 0 := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Fintype.sum_prod_type]; rfl

/-- The work, simplex by simplex. -/
theorem loadWork_eq (H : Fin 4 → Fin 4 → ℂ) (κ : Fin 4 → ℂ) (h₁ h₂ : Fin 4 → Fin 4 → ℂ) (x : V4) : loadWork H κ h₁ h₂ x = 1 / 73728 * ∑ σ : Sx, ∑ i, ∑ j, len2 H (vx σ j - vx σ i) *
    (S4 (fun p q r s => (simpZ i j p q r s : ℂ) * (lay κ h₁ (x - vx σ i + vx σ p) (vx σ q - vx σ p) * lay (fun a => -κ a) h₂ (x - vx σ i + vx σ r) (vx σ s - vx σ r)))
      + S4 (fun p q r s => (simpZ i j p q r s : ℂ) * (lay κ h₁ (x - vx σ i + vx σ r) (vx σ s - vx σ r) * lay (fun a => -κ a) h₂ (x - vx σ i + vx σ p) (vx σ q - vx σ p)))) := by
  have a : ∀ v, pairLoad κ h₁ h₂ x v = ∑ σ : Sx, ∑ i, ∑ j, if vx σ j - vx σ i = v then
      (S4 (fun p q r s => (simpZ i j p q r s : ℂ) * (lay κ h₁ (x - vx σ i + vx σ p) (vx σ q - vx σ p) * lay (fun a => -κ a) h₂ (x - vx σ i + vx σ r) (vx σ s - vx σ r)))
      + S4 (fun p q r s => (simpZ i j p q r s : ℂ) * (lay κ h₁ (x - vx σ i + vx σ r) (vx σ s - vx σ r) * lay (fun a => -κ a) h₂ (x - vx σ i + vx σ p) (vx σ q - vx σ p)))) / 36864 else 0 := fun v => by
    simp only [pairLoad, reggeTwo_vx, pulled_lay, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases w : vx σ j - vx σ i = v
    · rw [if_pos w, if_pos w, if_pos w, add_div]
      have sw : (fun p q r s => (simpZ i j p q r s : ℂ) * (lay (fun a => -κ a) h₂ (x - vx σ i + vx σ p) (vx σ q - vx σ p) * lay κ h₁ (x - vx σ i + vx σ r) (vx σ s - vx σ r)))
          = fun p q r s => (simpZ i j p q r s : ℂ) * (lay κ h₁ (x - vx σ i + vx σ r) (vx σ s - vx σ r) * lay (fun a => -κ a) h₂ (x - vx σ i + vx σ p) (vx σ q - vx σ p)) := by
        funext p q r s; rw [mul_comm (lay (fun a => -κ a) h₂ _ _)]
      rw [sw]
    · rw [if_neg w, if_neg w, if_neg w, add_zero]
  rw [loadWork]; simp only [a, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
  have m := roads_edges σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 i j
  by_cases e : i = j
  · subst e
    rw [sub_self, len2_zero, Finset.sum_eq_zero, zero_div]
    · ring
    · intro v hv
      rw [if_neg, mul_zero]; rintro rfl
      exact (roads_edges σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 i i).1 (by rwa [sub_self]) rfl
  · rw [Finset.sum_eq_single (vx σ j - vx σ i)]
    · rw [if_pos rfl]; ring
    · intro v _ h; rw [if_neg h.symm, mul_zero]
    · intro h; exact absurd (m.2 e) h

/-- **A long wave loads the lattice by its stress.** For every wave `h₁` along `q κ` and every wave `h₂` against it, the work of their load in an even stretch `H` of the ground is, at every site, `−q² Σ H_ab τ_ab(κ) + o(q²)`, with `τ` the stress of the pair in Einstein's form. No condition on the waves is asked. -/
theorem wave_load {H h₁ h₂ : Fin 4 → Fin 4 → ℂ} (sH : ∀ a b, H a b = H b a) (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) (κ : Fin 4 → ℂ) (x : V4) :
    Jet (fun q : ℂ => loadWork H (fun a => q * κ a) h₁ h₂ x) 0 0 (-∑ a, ∑ b, H a b * waveStress h₁ h₂ κ a b) := by
  -- the three orders of a pair of edges
  let Φ : ℂ → ℂ → ℂ → Sx → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ := fun α β γ σ p q r s => len2 h₁ (vx σ q - vx σ p) * len2 h₂ (vx σ s - vx σ r) * (fourPhases α β γ (climb κ (vx σ p)) (climb κ (vx σ q)) (climb κ (vx σ r)) (climb κ (vx σ s)) / 12)
  have S4J : ∀ {F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ → ℂ} {A B C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ}, (∀ p q r s, Jet (F p q r s) (A p q r s) (B p q r s) (C p q r s)) → Jet (fun t => S4 (fun p q r s => F p q r s t)) (S4 A) (S4 B) (S4 C) := fun h =>
    Jet.sum _ fun p _ => Jet.sum _ fun q _ => Jet.sum _ fun r _ => Jet.sum _ fun s _ => h p q r s
  have value : ∀ α β γ : ℂ, 1 / 73728 * ∑ σ : Sx, ∑ i, ∑ j, len2 H (vx σ j - vx σ i) * (S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ α β γ σ p q r s) + S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ α β γ σ r s p q)) = -(γ * ∑ a, ∑ b, H a b * waveStress h₁ h₂ κ a b) := fun α β γ => by
    have e : ∀ σ : Sx, ∑ i, ∑ j, len2 H (vx σ j - vx σ i) * (S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ α β γ σ p q r s) + S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ α β γ σ r s p q))
        = 32 * ∑ e, ∑ x, ∑ y, (bothT e x y : ℂ) * (len2 H (vx σ (pr e).2 - vx σ (pr e).1) * (len2 h₁ (vx σ (pr x).2 - vx σ (pr x).1) * (len2 h₂ (vx σ (pr y).2 - vx σ (pr y).1)
          * fourPhases α β γ (climb κ (vx σ (pr x).1)) (climb κ (vx σ (pr x).2)) (climb κ (vx σ (pr y).1)) (climb κ (vx σ (pr y).2))))) := fun σ => by
      rw [both_sum (fun i j => len2 H (vx σ j - vx σ i)) (fun i => by simp only [sub_self, len2_zero]) (fun i j => len2_symm _ _ _) (Φ α β γ σ) (fun p r s => by simp only [Φ, sub_self, len2_zero, zero_mul]) (fun p q r => by simp only [Φ, sub_self, len2_zero, zero_mul, mul_zero])
        (fun p q r s => by simp only [Φ, len2_symm h₁ (vx σ p) (vx σ q), fourPhases]; ring) (fun p q r s => by simp only [Φ, len2_symm h₂ (vx σ r) (vx σ s), fourPhases]; ring)]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [Φ]; ring
    rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.mul_sum, simplices_stress sH s₁ s₂]; ring
  have J : Jet (fun q : ℂ => loadWork H (fun a => q * κ a) h₁ h₂ x)
      (1 / 73728 * ∑ σ : Sx, ∑ i, ∑ j, len2 H (vx σ j - vx σ i) * (S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ 1 0 0 σ p q r s) + S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ 1 0 0 σ r s p q)))
      (1 / 73728 * ∑ σ : Sx, ∑ i, ∑ j, len2 H (vx σ j - vx σ i) * (S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ 0 1 0 σ p q r s) + S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ 0 1 0 σ r s p q)))
      (1 / 73728 * ∑ σ : Sx, ∑ i, ∑ j, len2 H (vx σ j - vx σ i) * (S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ 0 0 1 σ p q r s) + S4 (fun p q r s => (simpZ i j p q r s : ℂ) * Φ 0 0 1 σ r s p q))) := by
    simp only [loadWork_eq, ← mul_neg]
    refine (Jet.sum _ fun σ _ => Jet.sum _ fun i _ => Jet.sum _ fun j _ => Jet.const_mul _ ((S4J fun p q r s => ?_).add (S4J fun p q r s => ?_))).const_mul _
    · exact (pair_jet κ h₁ h₂ (x - vx σ i) (vx σ p) (vx σ q) (vx σ r) (vx σ s)).const_mul _
    · exact (pair_jet κ h₁ h₂ (x - vx σ i) (vx σ r) (vx σ s) (vx σ p) (vx σ q)).const_mul _
  exact J.congr (Eventually.of_forall fun q => rfl) (by rw [value]; ring) (by rw [value]; ring) (by rw [value]; ring)

/-! ## 4. For a wave vector `i k`, and for a null wave -/

theorem act_smul {R : Type*} [Field R] (h : Fin 4 → Fin 4 → R) (c : R) (k : Fin 4 → R) : act h (fun a => c * k a) = fun a => c * act h k a := by
  funext a; simp only [act, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

theorem dots_smul {R : Type*} [Field R] (c d : R) (k l : Fin 4 → R) : dots (fun a => c * k a) (fun a => d * l a) = c * d * dots k l := by
  simp only [dots, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

/-- The stress is of the second degree in the wave vector. -/
theorem waveStress_smul {R : Type*} [Field R] (h₁ h₂ : Fin 4 → Fin 4 → R) (c : R) (k : Fin 4 → R) (a b : Fin 4) : waveStress h₁ h₂ (fun a => c * k a) a b = c ^ 2 * waveStress h₁ h₂ k a b := by
  simp only [waveStress, einForm, act_smul, dots_smul]; split_ifs <;> ring

/-- `wave_load` for the wave `h₁ e^{iq k·x}` and its mirror `h₂ e^{−iq k·x}`: the work is `q² Σ H_ab τ_ab(k) + o(q²)`. -/
theorem wave_load_i {H h₁ h₂ : Fin 4 → Fin 4 → ℂ} (sH : ∀ a b, H a b = H b a) (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) (k : Fin 4 → ℂ) (x : V4) :
    Jet (fun q : ℂ => loadWork H (fun a => q * (Complex.I * k a)) h₁ h₂ x) 0 0 (∑ a, ∑ b, H a b * waveStress h₁ h₂ k a b) := by
  refine (wave_load sH s₁ s₂ (fun a => Complex.I * k a) x).congr (Eventually.of_forall fun q => rfl) rfl rfl ?_
  simp only [waveStress_smul, Complex.I_sq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **A long wave loads the lattice by its energy, as light does.** For a null wave vector `k` and waves that are transverse and traceless the work of the load is `q² ½ (h₁·h₂) Σ H_ab k_a k_b`: strength squared times `k k`. -/
theorem wave_weighs {H h₁ h₂ : Fin 4 → Fin 4 → ℂ} (sH : ∀ a b, H a b = H b a) (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) {k : Fin 4 → ℂ} (n : dots k k = 0) (t₁ : ∀ a, act h₁ k a = 0) (t₂ : ∀ a, act h₂ k a = 0)
    (z₁ : tr4 h₁ = 0) (z₂ : tr4 h₂ = 0) (x : V4) : Jet (fun q : ℂ => loadWork H (fun a => q * (Complex.I * k a)) h₁ h₂ x) 0 0 (pair4 h₁ h₂ / 2 * ∑ a, ∑ b, H a b * (k a * k b)) := by
  refine (wave_load_i sH s₁ s₂ k x).congr (Eventually.of_forall fun q => rfl) rfl rfl ?_
  simp only [waveStress_null n t₁ t₂ z₁ z₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The same as a limit. -/
theorem wave_weighs_limit {H h₁ h₂ : Fin 4 → Fin 4 → ℂ} (sH : ∀ a b, H a b = H b a) (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) {k : Fin 4 → ℂ} (n : dots k k = 0) (t₁ : ∀ a, act h₁ k a = 0) (t₂ : ∀ a, act h₂ k a = 0)
    (z₁ : tr4 h₁ = 0) (z₂ : tr4 h₂ = 0) (x : V4) : Tendsto (fun q : ℂ => loadWork H (fun a => q * (Complex.I * k a)) h₁ h₂ x / q ^ 2) (𝓝[≠] 0) (𝓝 (pair4 h₁ h₂ / 2 * ∑ a, ∑ b, H a b * (k a * k b))) := by
  have J := wave_weighs sH s₁ s₂ n t₁ t₂ z₁ z₂ x
  have J' : (fun q : ℂ => loadWork H (fun a => q * (Complex.I * k a)) h₁ h₂ x - (0 + 0 * q + pair4 h₁ h₂ / 2 * (∑ a, ∑ b, H a b * (k a * k b)) * q ^ 2)) =o[𝓝 0] fun q : ℂ => q ^ 2 := J
  have l := (J'.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero.add_const (pair4 h₁ h₂ / 2 * ∑ a, ∑ b, H a b * (k a * k b))
  rw [zero_add] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [zero_mul, zero_add, zero_add, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hq), sub_add_cancel]

/-- The stress of a wave without mass of the same `k` (`light_stress`) and that of the wave of the lattice are multiples of one table, `k_a k_b`. -/
theorem wave_as_light {h₁ h₂ : Fin 4 → Fin 4 → ℂ} {k e : Fin 4 → ℂ} (n : dots k k = 0) (t₁ : ∀ a, act h₁ k a = 0) (t₂ : ∀ a, act h₂ k a = 0) (z₁ : tr4 h₁ = 0) (z₂ : tr4 h₂ = 0)
    (he : e ᵥ* RH.ThesisDirac.kslash k = 0) (w : Fin 4 → ℂ) (a b : Fin 4) :
    2 * Complex.I * (e ⬝ᵥ w) * waveStress h₁ h₂ k a b = pair4 h₁ h₂ / 2 * RH.ThesisDirac.stress k e (RH.ThesisDirac.kslash k *ᵥ w) a b := by
  rw [waveStress_null n t₁ t₂ z₁ z₂, RH.ThesisDirac.light_stress he]; ring

/-! ## 5. A wave and the same wave a quarter turn later -/

/-- **The parts of twice the wave vector cancel over a quarter turn.** For `ψ = (A + B)/2` and the same a quarter turn later, `i(A − B)/2`, the second orders of Regge's equation add up to half of what `A` and `B` load together. -/
theorem reggeTwo_turn (A B : V4 → V4 → ℂ) (x v : V4) :
    reggeTwo (fun y w => (A y w + B y w) / 2) (fun y w => (A y w + B y w) / 2) x v + reggeTwo (fun y w => Complex.I * (A y w - B y w) / 2) (fun y w => Complex.I * (A y w - B y w) / 2) x v = (reggeTwo A B x v + reggeTwo B A x v) / 2 := by
  simp only [reggeTwo, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases w : vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v
  · simp only [if_pos w]
    rw [← add_div, ← add_div, ← S4_add, ← S4_add, div_right_comm]; congr 1
    rw [div_eq_inv_mul, ← S4_mul]; refine congrArg S4 ?_; funext p q r s
    simp only [pulledOn]; split_ifs <;> first | (ring_nf; done) | (ring_nf; rw [Complex.I_sq]; ring)
  · simp only [if_neg w, add_zero, zero_div]

/-- For real changes of the lengths the second order over `ℂ` is the one over `ℝ`, that of `regge_second`. -/
theorem reggeTwo_ofReal (ψ χ : V4 → V4 → ℝ) (x v : V4) : ((reggeTwo ψ χ x v : ℝ) : ℂ) = reggeTwo (fun y w => (ψ y w : ℂ)) (fun y w => (χ y w : ℂ)) x v := by
  have p : ∀ (ξ : V4 → V4 → ℝ) (y : V4) (T : Fin 5 → V4) (i j : Fin 5), pulledOn (fun y w => (ξ y w : ℂ)) y T i j = ((pulledOn ξ y T i j : ℝ) : ℂ) := fun ξ y T i j => by
    simp only [pulledOn]; split_ifs <;> simp
  simp only [reggeTwo, p, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases w : vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v
  · rw [if_pos w, if_pos w]; simp only [S4]; push_cast; rfl
  · rw [if_neg w, if_neg w, Complex.ofReal_zero]

/-! ## 6. Why it is this stress -/

/-- `Σ g_ab u_a v_b`. -/
def dotAt (g : Fin 4 → Fin 4 → ℂ) (u v : Fin 4 → ℂ) : ℂ := ∑ a, ∑ b, g a b * (u a * v b)

/-- `Σ g_ac g_bd h₁_ab h₂_cd`. -/
def pairAt (g h₁ h₂ : Fin 4 → Fin 4 → ℂ) : ℂ := ∑ a, ∑ b, ∑ c, ∑ d, g a c * g b d * (h₁ a b * h₂ c d)

/-- Einstein's quadratic form of the pair on a flat ground with inverse metric `g` and volume `ν`; `einForm` is the case `g = 1`, `ν = 1` (`einAt_one`). -/
def einAt (g : Fin 4 → Fin 4 → ℂ) (ν : ℂ) (h₁ h₂ : Fin 4 → Fin 4 → ℂ) (k : Fin 4 → ℂ) : ℂ :=
  ν * (-dotAt g (act h₁ (act g k)) (act h₂ (act g k)) + dots k (act g k) * pairAt g h₁ h₂ / 2 + pair4 g h₁ * dots (act g k) (act h₂ (act g k)) / 2 + pair4 g h₂ * dots (act g k) (act h₁ (act g k)) / 2 - dots k (act g k) * (pair4 g h₁ * pair4 g h₂) / 2)

/-- The flat metric. -/
def one4 (a b : Fin 4) : ℂ := if a = b then 1 else 0

theorem act_one (k : Fin 4 → ℂ) : act one4 k = k := by funext a; simp [act, one4]
theorem dotAt_one (u v : Fin 4 → ℂ) : dotAt one4 u v = dots u v := by simp [dotAt, dots, one4]
theorem pair_one (h : Fin 4 → Fin 4 → ℂ) : pair4 one4 h = tr4 h := by simp [pair4, tr4, one4]
theorem pairAt_one (h₁ h₂ : Fin 4 → Fin 4 → ℂ) : pairAt one4 h₁ h₂ = pair4 h₁ h₂ := by simp [pairAt, pair4, one4]

theorem einAt_one (h₁ h₂ : Fin 4 → Fin 4 → ℂ) (k : Fin 4 → ℂ) : einAt one4 1 h₁ h₂ k = einForm h₁ h₂ k := by
  rw [einAt, einForm, act_one, dotAt_one, pair_one, pair_one, pairAt_one, one_mul]

section
variable {g h : ℂ → Fin 4 → Fin 4 → ℂ} {g' h' : Fin 4 → Fin 4 → ℂ} {k l : ℂ → Fin 4 → ℂ} {k' l' : Fin 4 → ℂ}

theorem act_rate (dh : ∀ a b, HasDerivAt (fun t => h t a b) (h' a b) 0) (dk : ∀ a, HasDerivAt (fun t => k t a) (k' a) 0) (a : Fin 4) : HasDerivAt (fun t => act (h t) (k t) a) (act h' (k 0) a + act (h 0) k' a) 0 := by
  simp only [act, ← Finset.sum_add_distrib]; exact HasDerivAt.fun_sum fun c _ => (dh a c).fun_mul (dk c)

theorem dots_rate (dk : ∀ a, HasDerivAt (fun t => k t a) (k' a) 0) (dl : ∀ a, HasDerivAt (fun t => l t a) (l' a) 0) : HasDerivAt (fun t => dots (k t) (l t)) (dots k' (l 0) + dots (k 0) l') 0 := by
  simp only [dots, ← Finset.sum_add_distrib]; exact HasDerivAt.fun_sum fun c _ => (dk c).fun_mul (dl c)

theorem dotAt_rate (dg : ∀ a b, HasDerivAt (fun t => g t a b) (g' a b) 0) (dk : ∀ a, HasDerivAt (fun t => k t a) (k' a) 0) (dl : ∀ a, HasDerivAt (fun t => l t a) (l' a) 0) :
    HasDerivAt (fun t => dotAt (g t) (k t) (l t)) (dotAt g' (k 0) (l 0) + (dotAt (g 0) k' (l 0) + dotAt (g 0) (k 0) l')) 0 := by
  simp only [dotAt, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ((dg a b).fun_mul ((dk a).fun_mul (dl b))).congr_deriv ?_
  ring

theorem pair_rate (dg : ∀ a b, HasDerivAt (fun t => g t a b) (g' a b) 0) (m : Fin 4 → Fin 4 → ℂ) : HasDerivAt (fun t => pair4 (g t) m) (pair4 g' m) 0 := by
  simp only [pair4]; exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (dg a b).mul_const _

theorem pairAt_rate (dg : ∀ a b, HasDerivAt (fun t => g t a b) (g' a b) 0) (g0 : g 0 = one4) {h₁ h₂ : Fin 4 → Fin 4 → ℂ} (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) :
    HasDerivAt (fun t => pairAt (g t) h₁ h₂) (2 * ∑ a, ∑ b, g' a b * ∑ c, h₁ a c * h₂ c b) 0 := by
  have d : HasDerivAt (fun t => pairAt (g t) h₁ h₂) (∑ a, ∑ b, ∑ c, ∑ d, (g' a c * one4 b d + one4 a c * g' b d) * (h₁ a b * h₂ c d)) 0 := by
    simp only [pairAt]
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ => ?_
    have := ((dg a c).fun_mul (dg b d)).mul_const (h₁ a b * h₂ c d); rwa [g0] at this
  refine d.congr_deriv ?_
  have p : ∑ a, ∑ b, ∑ c, ∑ d, (g' a c * one4 b d) * (h₁ a b * h₂ c d) = ∑ a, ∑ b, g' a b * ∑ c, h₁ a c * h₂ c b := by
    simp only [one4, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [s₂ b c]
  have q : ∑ a, ∑ b, ∑ c, ∑ d, (one4 a c * g' b d) * (h₁ a b * h₂ c d) = ∑ a, ∑ b, g' a b * ∑ c, h₁ a c * h₂ c b := by
    have : ∀ a b, ∑ c, ∑ d, (one4 a c * g' b d) * (h₁ a b * h₂ c d) = ∑ d, g' b d * (h₁ b a * h₂ a d) := fun a b => by
      rw [Finset.sum_eq_single a]
      · exact Finset.sum_congr rfl fun d _ => by rw [s₁ a b]; simp [one4]
      · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [one4, Ne.symm hc]
      · simp
    simp only [this]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, p, q]; ring
end

theorem dots_act {h : Fin 4 → Fin 4 → ℂ} (s : ∀ a b, h a b = h b a) (u v : Fin 4 → ℂ) : dots (act h u) v = dots u (act h v) := by
  simp only [dots, act, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [s b a]; ring

theorem dots_comm (u v : Fin 4 → ℂ) : dots u v = dots v u := by simp only [dots, mul_comm]

/-- The work of the stress, term by term. -/
theorem stress_work (H h₁ h₂ : Fin 4 → Fin 4 → ℂ) (k : Fin 4 → ℂ) : ∑ a, ∑ b, H a b * waveStress h₁ h₂ k a b =
    -(dots (act h₁ k) (act H (act h₂ k)) + dots (act h₁ (act h₂ k)) (act H k) + dots (act h₂ (act h₁ k)) (act H k)) + dots k (act H k) * pair4 h₁ h₂ / 2 + dots k k * ∑ a, ∑ b, H a b * ∑ c, h₁ a c * h₂ c b
    + pair4 H h₁ * dots k (act h₂ k) / 2 + tr4 h₁ * dots (act h₂ k) (act H k) + pair4 H h₂ * dots k (act h₁ k) / 2 + tr4 h₂ * dots (act h₁ k) (act H k)
    - dots k (act H k) * (tr4 h₁ * tr4 h₂) / 2 - dots k k * (pair4 H h₁ * tr4 h₂) / 2 - dots k k * (tr4 h₁ * pair4 H h₂) / 2 - tr4 H * einForm h₁ h₂ k / 2 := by
  simp only [waveStress]
  generalize einForm h₁ h₂ k = E; generalize act h₁ (act h₂ k) = p; generalize act h₂ (act h₁ k) = q
  generalize dots k (act h₁ k) = r₁; generalize dots k (act h₂ k) = r₂; generalize act h₁ k = u₁; generalize act h₂ k = u₂
  generalize dots k k = n; generalize pair4 h₁ h₂ = w; generalize tr4 h₁ = t₁; generalize tr4 h₂ = t₂
  have e : ∀ a b, ∑ c, h₁ a c * h₂ c b = (Matrix.of h₁ * Matrix.of h₂) a b := fun a b => by simp [Matrix.mul_apply]
  simp only [e]; generalize Matrix.of h₁ * Matrix.of h₂ = M
  simp only [dots, act, pair4, tr4, Fin.sum_univ_four]
  simp; ring

/-- **The stress is what the wave's own form loses when the ground is stretched.** Let the ground change with a parameter, its inverse metric by `−H` and its volume by `½ tr H` to first order, as it does for the metric `1 + ε H`. Then Einstein's form of the pair, with `h₁`, `h₂` and `k` held, changes by `−Σ H_ab τ_ab`. -/
theorem einForm_stretch {H h₁ h₂ : Fin 4 → Fin 4 → ℂ} (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) (k : Fin 4 → ℂ)
    {g : ℂ → Fin 4 → Fin 4 → ℂ} {ν : ℂ → ℂ} (g0 : g 0 = one4) (ν0 : ν 0 = 1) (dg : ∀ a b, HasDerivAt (fun ε => g ε a b) (-H a b) 0) (dν : HasDerivAt ν (tr4 H / 2) 0) :
    HasDerivAt (fun ε => einAt (g ε) (ν ε) h₁ h₂ k) (-∑ a, ∑ b, H a b * waveStress h₁ h₂ k a b) 0 := by
  have ck : ∀ a, HasDerivAt (fun _ : ℂ => k a) 0 0 := fun a => hasDerivAt_const _ _
  have ch : ∀ (h : Fin 4 → Fin 4 → ℂ) a b, HasDerivAt (fun _ : ℂ => h a b) 0 0 := fun h a b => hasDerivAt_const _ _
  have dK := act_rate (h := g) (h' := fun a b => -H a b) (k := fun _ => k) (k' := fun _ => 0) dg ck
  have dU := fun h : Fin 4 → Fin 4 → ℂ => act_rate (h := fun _ => h) (h' := fun _ _ => 0) (k := fun ε => act (g ε) k) (ch h) dK
  have D1 := dotAt_rate (g' := fun a b => -H a b) dg (dU h₁) (dU h₂)
  have D2 := dots_rate (k := fun _ => k) (k' := fun _ => 0) ck dK
  have D3 := pairAt_rate (g' := fun a b => -H a b) dg g0 s₁ s₂
  have D4 := pair_rate (g' := fun a b => -H a b) dg h₁
  have D5 := pair_rate (g' := fun a b => -H a b) dg h₂
  have D6 := dots_rate dK (dU h₂)
  have D7 := dots_rate dK (dU h₁)
  have T := dν.fun_mul ((((D1.fun_neg.fun_add ((D2.fun_mul D3).div_const 2)).fun_add ((D4.fun_mul D6).div_const 2)).fun_add ((D5.fun_mul D7).div_const 2)).fun_sub ((D2.fun_mul (D4.fun_mul D5)).div_const 2))
  refine T.congr_deriv ?_
  have z : ∀ h : Fin 4 → Fin 4 → ℂ, act h (fun _ => (0 : ℂ)) = fun _ => 0 := fun h => by funext a; simp [act]
  have z' : ∀ k : Fin 4 → ℂ, act (fun _ _ => (0 : ℂ)) k = fun _ => 0 := fun h => by funext a; simp [act]
  have nk : act (fun a b => -H a b) k = fun a => -act H k a := by funext a; simp [act]
  have nh : ∀ h : Fin 4 → Fin 4 → ℂ, act h (fun a => -act H k a) = fun a => -act h (act H k) a := fun h => by funext a; simp [act]
  have np : ∀ h : Fin 4 → Fin 4 → ℂ, pair4 (fun a b => -H a b) h = -pair4 H h := fun h => by simp [pair4]
  have nd : ∀ u v : Fin 4 → ℂ, dotAt (fun a b => -H a b) u v = -dots u (act H v) := fun u v => by
    simp only [dotAt, dots, act, Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have n1 : ∀ u v : Fin 4 → ℂ, dots (fun a => -u a) v = -dots u v := fun u v => by simp [dots]
  have n2 : ∀ u v : Fin 4 → ℂ, dots u (fun a => -v a) = -dots u v := fun u v => by simp [dots]
  have n3 : ∑ a, ∑ b, -H a b * ∑ c, h₁ a c * h₂ c b = -∑ a, ∑ b, H a b * ∑ c, h₁ a c * h₂ c b := by simp
  have zz : ∀ v : Fin 4 → ℂ, dots (fun _ => (0 : ℂ)) v = 0 := fun v => by simp [dots]
  simp only [g0, ν0, act_one, z, z', nk, nh, np, nd, dotAt_one, n1, n2, n3, zz, zero_add, add_zero, pair_one, pairAt_one]
  rw [stress_work, dots_act s₁ (act H k) (act h₂ k), dots_comm (act H k) (act h₁ (act h₂ k)), ← dots_act s₂ (act h₁ k) (act H k), dots_comm (act H k) (act h₂ k), dots_comm (act H k) (act h₁ k), ← dots_act s₂ k (act H k), ← dots_act s₁ k (act H k), einForm]
  ring

/-! ## 7. The ground that carries it -/

/-- The mean over a quarter turn of the wave `(A + B)/2`, `A` the wave and `B` its mirror, does a quarter of the work of the pair. -/
theorem turn_work (H : Fin 4 → Fin 4 → ℂ) (κ : Fin 4 → ℂ) (h₁ h₂ : Fin 4 → Fin 4 → ℂ) (x : V4) :
    (∑ v ∈ roads, len2 H v * ((reggeTwo (fun y w => (lay κ h₁ y w + lay (fun a => -κ a) h₂ y w) / 2) (fun y w => (lay κ h₁ y w + lay (fun a => -κ a) h₂ y w) / 2) x v
      + reggeTwo (fun y w => Complex.I * (lay κ h₁ y w - lay (fun a => -κ a) h₂ y w) / 2) (fun y w => Complex.I * (lay κ h₁ y w - lay (fun a => -κ a) h₂ y w) / 2) x v) / 2)) / 2 = loadWork H κ h₁ h₂ x / 4 := by
  simp only [reggeTwo_turn, loadWork, pairLoad, Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **The work of the first order is Einstein's tensor**, for any symmetric table `Ric`. The equation of a way is `−¼ (Ric(v,v) − ⅔ R)` to first order (`regge_is_wayCurv`, `wayCurv_is_linRicci`), that of a diagonal 0 (`regge_diagonal`). Their work in an even stretch `H`, every edge once, is `−H·(Ric − ½ R)`. -/
theorem even_work {H Ric : Fin 4 → Fin 4 → ℂ} (sH : ∀ a b, H a b = H b a) (sR : ∀ a b, Ric a b = Ric b a) :
    (∑ v ∈ RH.ThesisDirac.ways, len2 H v * (-(1 / 4) * (len2 Ric v - 2 / 3 * tr4 Ric))) / 2 = -(pair4 H Ric - tr4 H * tr4 Ric / 2) := by
  rw [RH.ThesisDirac.ways_sum]
  simp [len2, tr4, pair4, Fin.sum_univ_four]
  rw [sH 1 0, sH 2 0, sH 3 0, sH 2 1, sH 3 1, sH 3 2, sR 1 0, sR 2 0, sR 3 0, sR 2 1, sR 3 1, sR 3 2]; ring

/-- **The curvature that carries a long wave**, per `q²`. The work of the first order of the ground's curvature `Ric` (`even_work`) and the mean work of a null wave (`turn_work`, `wave_weighs`) cancel in every even stretch exactly when `Ric = ⅛ (h₁·h₂) k k`. For `h₂` the conjugate of `h₁` it is Isaacson's `¼ ⟨∂h ∂h⟩` with `|h|² = Σ |h_ab|²`. -/
theorem mean_ground {Ric h₁ h₂ : Fin 4 → Fin 4 → ℂ} {k : Fin 4 → ℂ} (sR : ∀ a b, Ric a b = Ric b a) (n : dots k k = 0) :
    (∀ H : Fin 4 → Fin 4 → ℂ, (∀ a b, H a b = H b a) → -(pair4 H Ric - tr4 H * tr4 Ric / 2) + pair4 h₁ h₂ / 2 * (∑ a, ∑ b, H a b * (k a * k b)) / 4 = 0) ↔ ∀ a b, Ric a b = pair4 h₁ h₂ / 8 * (k a * k b) := by
  generalize pair4 h₁ h₂ = c
  constructor
  · intro all a b
    have t := all one4 (fun a b => by simp only [one4, eq_comm])
    have k0 : ∑ a, ∑ b, one4 a b * (k a * k b) = 0 := by rw [← n]; simp [one4, dots]
    have t4 : tr4 one4 = 4 := by simp [tr4, one4]
    rw [k0, pair_one, t4] at t
    have r0 : tr4 Ric = 0 := by linear_combination t
    have u := all (fun i j => (if i = a then (if j = b then 1 else 0) else 0) + (if i = b then (if j = a then 1 else 0) else 0)) (fun i j => by split_ifs <;> simp)
    rw [r0] at u
    simp only [pair4, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at u
    rw [sR b a] at u; linear_combination -(1 / 2 : ℂ) * u
  · intro e H _
    have r0 : tr4 Ric = 0 := by
      simp only [tr4, e, ← Finset.mul_sum]; rw [show ∑ a, k a * k a = 0 from n, mul_zero]
    have p : pair4 H Ric = c / 8 * ∑ a, ∑ b, H a b * (k a * k b) := by
      simp only [pair4, e, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [r0, p]; ring

/-- The load is not 0: a circular wave along `(1, i, 0, 0)` and its mirror, in a stretch of the first direction, do the work `2 q²`. -/
theorem weighs_something : ∃ (H h₁ h₂ : Fin 4 → Fin 4 → ℂ) (k : Fin 4 → ℂ), (∀ a b, H a b = H b a) ∧ (∀ a b, h₁ a b = h₁ b a) ∧ (∀ a b, h₂ a b = h₂ b a) ∧ dots k k = 0 ∧ (∀ a, act h₁ k a = 0) ∧ (∀ a, act h₂ k a = 0) ∧ tr4 h₁ = 0 ∧ tr4 h₂ = 0
    ∧ ∀ x, Tendsto (fun q : ℂ => loadWork H (fun a => q * (Complex.I * k a)) h₁ h₂ x / q ^ 2) (𝓝[≠] 0) (𝓝 2) := by
  let u : Fin 4 → ℂ := ![0, 0, 1, Complex.I]
  let w : Fin 4 → ℂ := ![0, 0, 1, -Complex.I]
  let e : Fin 4 → ℂ := ![1, 0, 0, 0]
  let k : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
  have sH : ∀ a b, (fun a b => e a * e b) a b = (fun a b => e a * e b) b a := fun a b => mul_comm _ _
  have s₁ : ∀ a b, (fun a b => u a * u b) a b = (fun a b => u a * u b) b a := fun a b => mul_comm _ _
  have s₂ : ∀ a b, (fun a b => w a * w b) a b = (fun a b => w a * w b) b a := fun a b => mul_comm _ _
  have n : dots k k = 0 := by simp [dots, k, Fin.sum_univ_four]
  have t₁ : ∀ a, act (fun a b => u a * u b) k a = 0 := fun a => by simp [act, u, k, Fin.sum_univ_four]
  have t₂ : ∀ a, act (fun a b => w a * w b) k a = 0 := fun a => by simp [act, w, k, Fin.sum_univ_four]
  have z₁ : tr4 (fun a b => u a * u b) = 0 := by simp [tr4, u, Fin.sum_univ_four]
  have z₂ : tr4 (fun a b => w a * w b) = 0 := by simp [tr4, w, Fin.sum_univ_four]
  refine ⟨_, _, _, k, sH, s₁, s₂, n, t₁, t₂, z₁, z₂, fun x => ?_⟩
  have := wave_weighs_limit sH s₁ s₂ n t₁ t₂ z₁ z₂ x
  have v : pair4 (fun a b => u a * u b) (fun a b => w a * w b) / 2 * ∑ a, ∑ b, (fun a b => e a * e b) a b * (k a * k b) = 2 := by
    simp [pair4, u, w, e, k, Fin.sum_univ_four]; ring_nf
  rwa [v] at this

end RH.WaysJoins
