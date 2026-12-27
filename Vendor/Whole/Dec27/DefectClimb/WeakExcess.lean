import Vendor.Whole.Dec27.DefectClimb.TwistHeat

/-!
# The flux at weak coupling: one step of time contracts it by `tanh (β · area)`

Tom, 2026-12-27: "now bound the excess at weak coupling in lean".

`TwistHeat.lean` left one number to bound, the sum of the excesses, and showed that it is the free energy of the flux on the big box. This file bounds that energy at every coupling, with no hypothesis, and says where the bound is enough and where
it is not.

**What the tree had**, used by name: the centre flip of a slice as a twist of the transfer kernel (`Twist`, `boxTwist`), its odd and even kernels and their iterates (`Twist.ker`, `iter_ker`), the two sectors `fluxZ` and `noFluxZ`; the exchange of
the two sides of the twist plane (`fluxZ_swap`, `noFluxZ_swap`); at a fixed side the twist loses a quarter of the partition function at large `β` (`RH.YmChainJoins.twisted_le`).

**The contraction.**
* **`odd_contract`**: for any positive kernel with a flip `κ`, if `K(x, κy) ≥ ρ K(x, y)`, the odd kernel is at most `(1 − ρ)/(1 + ρ)` of the even one, and `n` steps give the `n`-th power.
* `siteKernel_flip`: for the lattice `ρ = e^{−2β b c}`: the flip changes one plane of links, so its worst cost is an **area**, `b c`, not the volume of the slice.
* **`flux_le_tanh`**: so, for `SU(N)`, a central `z` with `z² = 1`, every `β ≥ 0` and every box `t × a × b × c`: `fluxZ ≤ tanh (β b c)^t · noFluxZ`. The length `a` along the flux does not enter. `flux_le_tanh_side`: the same with `a` in the
  place of `t`.
* **`flux_le_exp`**: at weak coupling this is `fluxZ ≤ exp (−t e^{−2β b c}) · noFluxZ`. `flux_angle_ge`: the angle of the flux is at least `½ t e^{−2β b c}`.

**Where it is enough.**
* **`long_box_passes`**: the angle has passed 1 on every box with `t ≥ 2 e^{2β b c}`, at every coupling. **`slab_passes`**: so on the slab `L × L × ℓ × ℓ` of fixed thickness, from a side `L = 2 e^{2β ℓ²}` on: a length exponential in `β`, proved.

**Where it is not.**
* **`cube_energy_le`**, **`excess_le`**: on the cube of side `L` it gives a flux energy of at most `2β L²`, and so a sum of excesses of at most `2β (2^k m)²` more than the small box's own. This grows with the area. The bound `¼` that `flux_passes_of_heat` asks for is **not proved**.
* **`fixed_side_fails`**, **`steps_must_grow`**: and at a fixed even side it is **false** at every large `β`: there the twist is below `tanh 1`. The number of steps has to grow with `β`.

**What is open, in one line.** On `t × L × L × L` the angle passes 1 at some time, at the latest at `2 e^{2β L²}`, and at a fixed `L` after `t = L` when `β` is large. The flux half of the gap at `β` asks for one side `L` at which it has passed by the time
`t = L`. To get there the exponent has to come down from the area `L²` to the logarithm of `L`. The states without flux need their own bound besides.

**Triviality check.** `odd_contract` is three lines on `iter_ker`; the content is that the cost of the flip is an area and does not see `a`. `cube_energy_le` alone is also what flipping `L²` plaquettes at a cost of `2β` each gives.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open MeasureTheory Filter StatementsV3 RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling RH.ToricCode RH.OneBox RH.CubeGlue
open Real

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### 1. One step contracts the odd sector -/

section Kernel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

/-- **The odd kernel against the even one**, after `n + 1` steps: the factor `(1 − ρ)/(1 + ρ)` for each, `ρ` the least share of the kernel that is left after the flip. -/
theorem odd_contract (τ : Twist μ K) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (h : ∀ x y, ρ * K (x, y) ≤ K (x, τ.κ y)) (n : ℕ) (x y : X) :
    |iter μ (τ.ker (-1)) n (x, y)| ≤ ((1 - ρ) / (1 + ρ)) ^ (n + 1) * iter μ (τ.ker 1) n (x, y) := by
  have hθ : 0 ≤ (1 - ρ) / (1 + ρ) := div_nonneg (by linarith) (by linarith)
  have base : ∀ x y, |τ.ker (-1) (x, y)| ≤ (1 - ρ) / (1 + ρ) * τ.ker 1 (x, y) := fun x y => by
    have a := h x y
    have b := h x (τ.κ y)
    rw [τ.invol] at b
    have hp : 0 < 1 + ρ := by linarith
    rw [τ.ker_apply, τ.ker_apply, div_mul_eq_mul_div]
    refine abs_le.2 ⟨?_, ?_⟩
    · rw [← neg_div, div_le_iff₀ hp]; nlinarith
    · rw [le_div_iff₀ hp]; nlinarith
  induction n generalizing x y with
  | zero => rw [zero_add, pow_one]; exact base x y
  | succ n ih =>
    have c : ∀ (s : ℝ), Continuous fun z => τ.ker s (x, z) * iter μ (τ.ker s) n (z, y) := fun s =>
      ((τ.ker s).continuous.comp (Continuous.prodMk_right x)).mul ((iter μ (τ.ker s) n).continuous.comp (Continuous.prodMk_left y))
    show |∫ z, τ.ker (-1) (x, z) * iter μ (τ.ker (-1)) n (z, y) ∂μ| ≤ _ * ∫ z, τ.ker 1 (x, z) * iter μ (τ.ker 1) n (z, y) ∂μ
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (cint μ (c (-1)).abs) (cint μ (continuous_const.mul (c 1))) fun z => ?_)
    simp only [abs_mul]
    calc _ ≤ (1 - ρ) / (1 + ρ) * τ.ker 1 (x, z) * (((1 - ρ) / (1 + ρ)) ^ (n + 1) * iter μ (τ.ker 1) n (z, y)) :=
          mul_le_mul (base x z) (ih z y) (abs_nonneg _) ((abs_nonneg _).trans (base x z))
      _ = _ := by rw [pow_succ _ (n + 1)]; ring

/-- The odd sector's trace against the even one's. -/
theorem sec_contract (τ : Twist μ K) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (h : ∀ x y, ρ * K (x, y) ≤ K (x, τ.κ y)) {t : ℕ} (ht : 1 ≤ t) :
    τ.sec (-1) t ≤ ((1 - ρ) / (1 + ρ)) ^ t * τ.sec 1 t := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have c : ∀ s : ℝ, Continuous fun x => iter μ (τ.ker s) n (x, x) := fun s => (iter μ (τ.ker s) n).continuous.comp (continuous_id.prodMk continuous_id)
  show ∫ x, iter μ (τ.ker (-1)) n (x, x) ∂μ ≤ _ * ∫ x, iter μ (τ.ker 1) n (x, x) ∂μ
  rw [← integral_const_mul]
  exact integral_mono (cint μ (c (-1))) (cint μ (continuous_const.mul (c 1))) fun x => (le_abs_self _).trans (odd_contract τ h0 h1 h n x x)

end Kernel

/-! ### 2. The flip costs an area -/

section Lattice

variable {N : ℕ}

/-- **Flipping the plane changes the action of the step by at most `2` for each of its `b c` links.** -/
theorem tAct_flip (z : SUN N) (a b c : ℕ) (U V : Links N (Fin a × Fin b × Fin c)) (W : Rungs N (Fin a × Fin b × Fin c)) :
    tAct (sliceSh a b c) U W (twistLinks (RH.OneBox.flip z a b c) V) ≤ tAct (sliceSh a b c) U W V + 2 * (b * c) := by
  have h1 : ∀ (x : Fin a × Fin b × Fin c) (i : Fin 3), plaq N (tPlaq (sliceSh a b c) U W (twistLinks (RH.OneBox.flip z a b c) V) x i) ≤
      plaq N (tPlaq (sliceSh a b c) U W V x i) + if i = 0 then (if (x.1 : ℕ) = 0 then 2 else 0) else 0 := fun x i => by
    by_cases h : i = 0 ∧ (x.1 : ℕ) = 0
    · rw [if_pos h.1, if_pos h.2]
      linarith [RH.OneBox.plaq_le_two N (tPlaq (sliceSh a b c) U W (twistLinks (RH.OneBox.flip z a b c) V) x i), plaq_nonneg N (tPlaq (sliceSh a b c) U W V x i)]
    · have e : twistLinks (RH.OneBox.flip z a b c) V x i = V x i := by
        show RH.OneBox.flip z a b c x i * V x i = V x i
        rw [RH.OneBox.flip, if_neg h, one_mul]
      have e2 : tPlaq (sliceSh a b c) U W (twistLinks (RH.OneBox.flip z a b c) V) x i = tPlaq (sliceSh a b c) U W V x i := by unfold tPlaq; rw [e]
      rw [e2]
      have : (0 : ℝ) ≤ if i = 0 then (if (x.1 : ℕ) = 0 then 2 else 0) else 0 := by split_ifs <;> norm_num
      linarith
  have h2 : ∑ p : Fin a, (if (p : ℕ) = 0 then (2 : ℝ) else 0) ≤ 2 := by
    cases a with
    | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; norm_num
    | succ a => rw [Fin.sum_univ_succ]; simp
  have h3 : ∑ x : Fin a × Fin b × Fin c, (if (x.1 : ℕ) = 0 then (2 : ℝ) else 0) ≤ 2 * (b * c) := by
    refine (le_of_eq (Fintype.sum_prod_type' (f := fun (p : Fin a) (_ : Fin b × Fin c) => if (p : ℕ) = 0 then (2 : ℝ) else 0))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [← Finset.mul_sum]
    have : (0 : ℝ) ≤ b * c := by positivity
    nlinarith
  have h4 : ∑ x : Fin a × Fin b × Fin c, ∑ i : Fin 3, (if i = 0 then (if (x.1 : ℕ) = 0 then (2 : ℝ) else 0) else 0) = ∑ x : Fin a × Fin b × Fin c, (if (x.1 : ℕ) = 0 then (2 : ℝ) else 0) :=
    Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 3) fun _ => if (x.1 : ℕ) = 0 then (2 : ℝ) else 0, if_pos (Finset.mem_univ _)]
  have h5 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin a × Fin b × Fin c))) => Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => h1 x i
  simp only [Finset.sum_add_distrib] at h5
  unfold tAct
  linarith

/-- **The transfer kernel keeps at least `e^{−2β b c}` of itself under the flip.** -/
theorem siteKernel_flip {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) (a b c : ℕ) (U V : Links N (Fin a × Fin b × Fin c)) :
    exp (-(2 * (β * (b * c)))) * siteKernel N (sliceSh a b c) β (U, V) ≤ siteKernel N (sliceSh a b c) β (U, (boxTwist N hz hz2 β a b c).κ V) := by
  show _ ≤ siteKernel N (sliceSh a b c) β (U, twistLinks (RH.OneBox.flip z a b c) V)
  have hs : exp (-(2 * (β * (b * c)))) * stepKernel (sliceSh a b c) β U V ≤ stepKernel (sliceSh a b c) β U (twistLinks (RH.OneBox.flip z a b c) V) := by
    have hc : ∀ V' : Links N (Fin a × Fin b × Fin c), Integrable (fun W => exp (-(β * tAct (sliceSh a b c) U W V'))) (rungHaar N (Fin a × Fin b × Fin c)) := fun V' =>
      ((continuous_stepIntegrand (sliceSh a b c) β).comp (Continuous.prodMk_right (U, V'))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold stepKernel
    rw [← integral_const_mul]
    refine integral_mono ((hc V).const_mul _) (hc _) fun W => ?_
    show exp _ * exp _ ≤ exp _
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (tAct_flip z a b c U V W) hβ]
  rw [siteKernel_apply, siteKernel_apply, sAct_twist (centreTwist_flip hz hz2 a b c)]
  have h1 := exp_pos (-(β / 2 * sAct (sliceSh a b c) U))
  have h2 := exp_pos (-(β / 2 * sAct (sliceSh a b c) V))
  calc _ = exp (-(β / 2 * sAct (sliceSh a b c) U)) * (exp (-(2 * (β * (b * c)))) * stepKernel (sliceSh a b c) β U V) * exp (-(β / 2 * sAct (sliceSh a b c) V)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs h1.le) h2.le

theorem tanh_ratio (x : ℝ) : (1 - exp (-(2 * x))) / (1 + exp (-(2 * x))) = tanh x := by
  have e : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
  have e1 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have hp := exp_pos x
  have hn := exp_pos (-x)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, div_div_div_cancel_right₀ two_ne_zero, e, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * exp (-x)) * e1

/-- **One step of time contracts the flux by `tanh (β · area)`**, at every coupling: `SU(N)`, a central `z` with `z² = 1`, every box `t × a × b × c`. The area is that of the two directions across the twist plane, and `a` does not enter. -/
theorem flux_le_tanh (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : 1 ≤ t) (a b c : ℕ) :
    fluxZ N hz hz2 β t a b c ≤ tanh (β * (b * c)) ^ t * noFluxZ N hz hz2 β t a b c := by
  have hx : exp (-(2 * (β * (b * c)))) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h := sec_contract (boxTwist N hz hz2 β a b c) (exp_pos (-(2 * (β * (b * c))))) hx (fun U V => siteKernel_flip hz hz2 hβ a b c U V) ht
  rwa [tanh_ratio] at h

/-- The same with the other side of the twist plane. -/
theorem flux_le_tanh_side (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) (b c : ℕ) :
    fluxZ N hz hz2 β t a b c ≤ tanh (β * (b * c)) ^ a * noFluxZ N hz hz2 β t a b c := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero a := ⟨by omega⟩
  rw [fluxZ_swap, noFluxZ_swap]
  exact flux_le_tanh N hz hz2 hβ ha t b c

theorem tanh_pow_le {x : ℝ} (hx : 0 ≤ x) (t : ℕ) : tanh x ^ t ≤ exp (-(t * exp (-(2 * x)))) := by
  have h0 : 0 ≤ tanh x := by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.2 hx) (cosh_pos x).le
  have he := exp_pos (-(2 * x))
  have h1 : exp (-(2 * x)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h2 : tanh x ≤ 1 - exp (-(2 * x)) := by
    rw [← tanh_ratio, div_le_iff₀ (by linarith)]; nlinarith
  have h3 : tanh x ≤ exp (-exp (-(2 * x))) := h2.trans (by linarith [add_one_le_exp (-exp (-(2 * x)))])
  calc _ ≤ exp (-exp (-(2 * x))) ^ t := pow_le_pow_left₀ h0 h3 t
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring

theorem noFluxZ_pos' (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) : 0 < noFluxZ N hz hz2 β t a b c :=
  (fluxZ_nonneg hβ ht a b c).trans_lt (fluxZ_lt t a b c)

/-- **At weak coupling**: `fluxZ ≤ exp (−t e^{−2β b c}) · noFluxZ`. -/
theorem flux_le_exp (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) :
    fluxZ N hz hz2 β t a b c ≤ exp (-(t * exp (-(2 * (β * (b * c)))))) * noFluxZ N hz hz2 β t a b c :=
  (flux_le_tanh N hz hz2 hβ (by omega) a b c).trans (mul_le_mul_of_nonneg_right (tanh_pow_le (by positivity) t) (noFluxZ_pos' N hz hz2 hβ ht a b c).le)

/-- **The angle of the flux is at least `½ t e^{−2β b c}`**, at every coupling and whatever `a` is. -/
theorem flux_angle_ge (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ)
    (hF : 0 < fluxZ N hz hz2 β t a b c) : t * exp (-(2 * (β * (b * c)))) / 2 ≤ fluxOff (boxZ N β t a b c) (fluxZ N hz hz2 β t a b c) := by
  have : NeZero t := ⟨by omega⟩
  have h1 := (fluxOff_eq hF ((fluxBox_boxZ N hz hz2 hβ).lt_half t a b c ht).le).1
  have hP := noFluxZ_pos' N hz hz2 hβ ht a b c
  have e : boxZ N β t a b c - fluxZ N hz hz2 β t a b c = noFluxZ N hz hz2 β t a b c := by rw [boxZ_eq_sec N hz hz2]; ring
  have h2 := (div_le_iff₀ hP).2 (flux_le_exp N hz hz2 hβ ht a b c)
  rw [← e, ← h1, exp_le_exp] at h2
  linarith

/-! ### 3. Where it is enough -/

/-- **The flux is confined past the length `2 e^{2β b c}`**, at every coupling: the sector with flux is at most `e^{−2}` of the other. -/
theorem long_box_passes (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (a b c : ℕ) (ht : 2 * exp (2 * (β * (b * c))) ≤ t) :
    fluxZ N hz hz2 β t a b c ≤ exp (-2) * noFluxZ N hz hz2 β t a b c := by
  have h1 : (1 : ℝ) ≤ exp (2 * (β * (b * c))) := one_le_exp (by positivity)
  have h2 : 2 ≤ t := by exact_mod_cast (by linarith : (2 : ℝ) ≤ t)
  refine (flux_le_exp N hz hz2 hβ h2 a b c).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (noFluxZ_pos' N hz hz2 hβ h2 a b c).le)
  have h3 := mul_le_mul_of_nonneg_right ht (exp_pos (-(2 * (β * (b * c))))).le
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h3
  linarith

/-- **On a slab of fixed thickness the flux is confined at every coupling**, from a side exponential in `β` on. -/
theorem slab_passes (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) (ℓ : ℕ) :
    ∀ L : ℕ, 2 * exp (2 * (β * (ℓ * ℓ))) ≤ L → fluxZ N hz hz2 β L L ℓ ℓ ≤ exp (-2) * noFluxZ N hz hz2 β L L ℓ ℓ :=
  fun L hL => long_box_passes N hz hz2 hβ L ℓ ℓ hL

end Lattice

/-! ### 4. Where it is not -/

/-- **On the cube the energy of the flux is at most `2β L²`**: it grows with the area. -/
theorem cube_energy_le {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero L] (q : Pair) :
    exp (-(2 * (β * (L * L)))) ≤ twist (wilson 2 hβ) L q ∧ -Real.log (twist (wilson 2 hβ) L q) ≤ 2 * β * L ^ 2 := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  obtain ⟨-, h2, h3⟩ := sectors_of_twist hβ L q
  have hZ := wilsonPartitionFunction_pos 2 L β
  have h := flux_le_tanh 2 negOne_central negOne_sq hβ hL L L L
  have hx : (0 : ℝ) ≤ β * (L * L) := by positivity
  have t0 : 0 ≤ tanh (β * (L * L)) := by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.2 hx) (cosh_pos _).le
  have t1 : tanh (β * (L * L)) ≤ 1 := (tanh_lt_one _).le
  have hw := twist_pos (wilson 2 hβ) L q
  have h4 : tanh (β * (L * L)) ^ L ≤ tanh (β * (L * L)) := pow_le_of_le_one t0 t1 (by omega)
  rw [h2, h3] at h
  generalize twist (wilson 2 hβ) L q = y at *
  have h5 : 1 - y ≤ tanh (β * (L * L)) * (1 + y) := by
    have h6 : wilsonPartitionFunction 2 L β * (1 - y) ≤ wilsonPartitionFunction 2 L β * (tanh (β * (L * L)) * (1 + y)) := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ wilsonPartitionFunction 2 L β * (1 + y))]
    exact le_of_mul_le_mul_left h6 hZ
  have he := exp_pos (-(2 * (β * (L * L))))
  have key : exp (-(2 * (β * (L * L)))) ≤ y := by
    rw [← tanh_ratio, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h5
    nlinarith
  refine ⟨key, ?_⟩
  have := (Real.le_log_iff_exp_le hw).2 key
  nlinarith

/-- **The sum of the excesses at weak coupling**, on every cube and for every number of steps: at most `2β` for each face of the big box's plane, beyond what the small box has itself. -/
theorem excess_le {β : ℝ} (hβ : 0 ≤ β) (q : Pair) (m k : ℕ) [NeZero m] [NeZero (2 ^ k * m)] :
    totalExcess q m k (wilson 2 hβ) ≤ 2 * β * ((2 ^ k * m : ℕ) : ℝ) ^ 2 + Real.log (twist (mkIter k (wilson 2 hβ)) m q) := by
  rw [excess_is_flux_energy]
  linarith [(cube_energy_le hβ (L := 2 ^ k * m) q).2]

theorem tanh_one_gt : 761 / 1000 < tanh 1 := by
  have h2 := exp_one_gt_d9
  have e1 : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
  have hp := exp_pos (-1)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, div_div_div_cancel_right₀ two_ne_zero, lt_div_iff₀ (by positivity)]
  nlinarith

/-- **At a fixed even side the twist is below `tanh 1` at every large `β`**: the angle of the flux has not passed 1. -/
theorem fixed_side_fails (n : ℕ) (q : Pair) : ∀ᶠ β : ℝ in atTop, ∀ hβ : 0 ≤ β, twist (wilson 2 hβ) (n + n + 2) q < tanh 1 := by
  filter_upwards [RH.YmChainJoins.twisted_le RH.YmChainJoins.unit_quat negOne_central negOne_sq RH.YmChainJoins.negOne_odd (n + n) n (n + n + 2) (n + n + 2) (by omega) (by omega)
    (ε := 1 / 100) (by norm_num)] with β h hβ
  obtain ⟨h1, h2, -⟩ := sectors_of_twist hβ (n + n + 2) q
  have hZ := wilsonPartitionFunction_pos 2 (n + n + 2) β
  rw [← twisted_boxZ, twisted, h1, h2] at h
  have h3 : (1 : ℝ) - 1 / (Fintype.card (Fin 4) : ℝ) + 1 / 100 = 76 / 100 := by norm_num
  rw [h3] at h
  have h4 : wilsonPartitionFunction 2 (n + n + 2) β * twist (wilson 2 hβ) (n + n + 2) q ≤ wilsonPartitionFunction 2 (n + n + 2) β * (76 / 100) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hZ
  linarith [tanh_one_gt]

/-- **The number of steps has to grow with `β`**: with `k` and `m` fixed, `2^k m = 2n + 2`, the sum of the excesses is over the threshold of `passes_iff` at every large `β`. -/
theorem steps_must_grow (q : Pair) (m k n : ℕ) [NeZero m] [NeZero (2 ^ k * m)] (hL : 2 ^ k * m = n + n + 2) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : 0 ≤ β, Real.log (twist (mkIter k (wilson 2 hβ)) m q / tanh 1) < totalExcess q m k (wilson 2 hβ) := by
  filter_upwards [fixed_side_fails n q] with β h hβ
  have h1 := h hβ
  rw [← twist_cast (wilson 2 hβ) hL q] at h1
  have h2 : 0 < tanh 1 := by linarith [tanh_one_gt]
  by_contra hc
  exact absurd ((passes_iff (wilson 2 hβ) q m k h2).2 (not_lt.1 hc)) (not_le.2 h1)

end RH.DefectClimb

end
