import Vendor.Whole.Dec30.ThesisDirac.WaysTree
import Vendor.Whole.Dec24.GravityLaw.Identities.LowDim

/-!
# Einstein's equation on the ways

Thirty-first file of the folder. The curvature of the ways (`FreeWays.lean`, `WaysTree.lean`) set equal to their load.

**Weak fields, on the lattice.**
* **`load_by_length`**, **`load_one_mass`**: let the weights follow the lengths. The energy then changes with the length of each way by `−1/16` of `T(v, v) − ⅓ tr T`, so by `−⅛` of it for a link, which is met from both ends. All of it together is `−½ h·T`, as the stress tensor is defined. It is the same in two conventions: with the volume in the weights and the mass weighed with it (`weights_of_metric`), or without it and one mass at all sites (`weights_one_mass`).
* **`way_by_way`**: `Ric(v, v) − ⅓ R g(v, v) = κ (T(v, v) − ⅓ tr T)` on all 24 ways exactly if `Ric − ½ R = κ T`. No number is left free. **`ways_weak_einstein`**: so the curvature of the 24 ways of a site is `κ` times their load exactly if Einstein's weak equation holds there for the Ricci tensor of the tree, for quadratic fields `h`, and to leading order for others.
* **Why `⅓`.** **`third_is_einstein`**: summed over the ways, `Ric(v,v) − 2b R` against a change `h` is `8 h·(Ric − ½ R)`, up to sign and factor the change of Einstein and Hilbert's action, for `b = ⅓` only. **`third_keeps`**: the load `T(v,v) − b tr T`, along the 24 ways of a site, adds up to `4 ∂·T` for `b = ⅓` only. So the identity that the curvature obeys (`wayCurv_kept`) asks of the load just that the stress is kept.
* **`light_twice`**: put Einstein's field of a body on the ways. In both conventions the energy of matter at rest falls by 1 and the speed of light by 2.
* **`load_kept`**: if the curvature is `κ` times a load on every way, the loads of the 24 ways of each site, along their ways, add up to nothing.

**Strong fields, in smooth space.**
* **`einstein_iff`**, `ways_give_einstein`: let `g` be a metric on a connected open part of ℝ⁴, three times continuously differentiable, `T` symmetric and differentiable, `κ ≠ 0`. At every point `Ric(v, v) − κ T(v, v) = l g(v, v)` on the 24 ways, with a number `l` of the point, and `∇·T = 0`: that is so exactly if `G + Λ g = κ T` with one constant `Λ`. `ricci_of_rest`, `number_moves`: the two steps.
* **`one_number_too_much`**: if `l` is the same for all of space the trace of the load cannot change from place to place.

**One number for a site.**
* **`one_site_number`**: if the curvature of every way is `c` times its load and a number of the site it starts from, the numbers of any two neighbours are equal. **`own_number`**: with a number from each of its two ends it is not so, and then they take up what the load does not keep.
* **`momentum_kept`**: with weights that are the same at all sites, what hops between a wave and a second solution moved by `s` is kept at every site.

**What it teaches.** The factor 2 of light is in the cost. With the load that belongs to it every positive cost gives light less than `4/3` (`light_share`; computed for both conventions). A curvature that no move can change, and that is the slope of an action, has `⅓ R` in it, and with that there is nothing left to choose but `κ`: the 24 equations of the ways are the 10 of Einstein, and light has its 2. Such an action is not positive, on the lattice as in Einstein's theory (there for the volume: Gibbons, Hawking and Perry 1978), so the ways are at rest here and not at a least. Where the volume is counted, in the weights or not, is bookkeeping; but the two must not be mixed, or light gets `2/3`.

**Triviality check.** `way_by_way` is linear algebra: 24 directions are enough for a symmetric tensor (`quad_inj`). `einstein_iff` is the contracted Bianchi identity of the tree. The argument is known: Einstein's equation without its trace and a load that is kept (Einstein 1919, unimodular gravity), and from the heat balance of every horizon (Jacobson 1995).
**Put in:** the curvature `wayCurv` as the slope of the cost, with one strength `a`. The energy of matter as the sum `Σ ω T(v,v)/12` and the mass as `tr T`: for the operator of the folder that is shown for long plane waves (`load_is_stress`, `loads_are_mass`). In `einstein_iff` the number with `g(v, v)`. **The sign of `κ` follows** (by hand): at rest `a K + ⅛ load = 0`, so `κ = −1/(8a)`, and in a metric with four plus signs and the energy of a body counted positive `κ < 0` draws. That is so if the waves of the metric have a positive cost, `a > 0`.
**What it does not have.** The step of this folder does not lead here. Its curvature is another one (`WaysRicci.lean`), its spread is not blind to moves, and it takes the weight of a way down where the curvature is positive, which makes the way longer: with Ricci's curvature in it that would be Ricci's flow run backwards. A law for the lengths themselves, `ℓ` falling with the curvature, would run forwards; with the rule for `Ric(v, v)` no wave then grows (computed), though that rule is not the slope of an action and its rest is Einstein's only for the load `T(v,v) − tr T`. The load of the lattice is `T(v, v)` for long waves only, and there it is kept up to a relative size `k²` (computed), where `load_kept` asks for all of it.

What is not here: a step that leads to this rest; large curvature on the lattice itself.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix Filter Topology
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## What the load has to keep -/

section Kept

/-- **At rest the site's own number takes up what the load does not keep.** Let the curvature of every way be `c` times its load and the numbers of its two ends. Then the loads of the 24 ways, each along its way, are balanced by the numbers of the neighbours. -/
theorem own_number {ψ T : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} {l : (Fin 4 → ℤ) → ℝ} {c : ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (h : ∀ x, ∀ v ∈ ways, wayCurv ψ x v = c * T x v + (l x + l (x + v))) (x : Fin 4 → ℤ) (μ : Fin 4) :
    c * ∑ v ∈ ways, (v μ : ℝ) * T x v + ∑ v ∈ ways, (v μ : ℝ) * l (x + v) = 0 := by
  have k := wayCurv_kept hψ x μ
  rw [Finset.sum_congr rfl fun v hv => by rw [h x v hv]] at k
  have z : ∑ v ∈ ways, (v μ : ℝ) = 0 := by
    have q : ∀ μ, ∑ v ∈ ways, v μ = 0 := by decide +kernel
    exact_mod_cast q μ
  have e : ∑ v ∈ ways, (v μ : ℝ) * (c * T x v + (l x + l (x + v))) = c * ∑ v ∈ ways, (v μ : ℝ) * T x v + l x * ∑ v ∈ ways, (v μ : ℝ) + ∑ v ∈ ways, (v μ : ℝ) * l (x + v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, z, mul_zero, add_zero] at k; exact k

/-- **If the number belongs to the site, it is one for all**: let the curvature of every way be `c` times its load and one number `l x` of the site it starts from, as `near_rest` has it for the spread. Since curvature and load are the same from both ends, the numbers of the two ends are equal. -/
theorem one_site_number {ψ T : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} {l : (Fin 4 → ℤ) → ℝ} {c : ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (hT : ∀ x v, T (x + v) (-v) = T x v) (h : ∀ x, ∀ v ∈ ways, wayCurv ψ x v = c * T x v + l x) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) : l (x + v) = l x := by
  have a := h (x + v) (-v) (ways_neg v hv)
  rw [wayCurv_back hψ x hv, hT, h x v hv] at a; linarith

/-- **What the curvature of the ways asks of a load**: if on every way it is `κ` times the load, with nothing left free, the loads of the 24 ways of every site, each along its way, add up to nothing. -/
theorem load_kept {ψ t : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} {κ : ℝ} (hκ : κ ≠ 0) (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (h : ∀ x, ∀ v ∈ ways, wayCurv ψ x v = κ * t x v) (x : Fin 4 → ℤ) (μ : Fin 4) : ∑ v ∈ ways, (v μ : ℝ) * t x v = 0 := by
  have k := wayCurv_kept hψ x μ
  have e : ∑ v ∈ ways, (v μ : ℝ) * wayCurv ψ x v = κ * ∑ v ∈ ways, (v μ : ℝ) * t x v := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v hv => by rw [h x v hv]; ring
  rw [e] at k; exact (mul_eq_zero.1 k).resolve_left hκ

/-- With weights that are the same at all sites, a wave moved by `s` is again a solution, and what hops between it and `η`, any solution from the other side, is kept at every site, for every `s`. -/
theorem momentum_kept {ω : (Fin 4 → ℤ) → ℝ} {m : ℂ} {η χ : (Fin 4 → ℤ) → Fin 4 → ℂ} (hχ : ∀ x, openWilson (fun _ => ω) (fun _ => m) (fun _ _ => 1) χ x = 0)
    (hη : ∀ x, stays (fun _ => ω) (fun _ => m) x • η x + ∑ v ∈ ways, (1 / 12 * ((ω v : ℂ) * 1)) • (η (x - v) ᵥ* (slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) = 0) (s x : Fin 4 → ℤ) :
    ∑ v ∈ ways, sent (fun _ => ω) (fun _ _ => 1) η (fun y => χ (y + s)) x v = ∑ v ∈ ways, sent (fun _ => ω) (fun _ _ => 1) η (fun y => χ (y + s)) (x - v) v := by
  refine current_kept (m := fun _ => m) ?_ (hη x)
  have := hχ (x + s)
  rw [openWilson] at this ⊢
  rw [← this]; congr 2
  exact Finset.sum_congr rfl fun v _ => by rw [show x + v + s = x + s + v by abel]

end Kept

/-! ## Einstein's weak equation, way by way -/

section WayByWay

theorem quad_sum (T : Matrix (Fin 4) (Fin 4) ℝ) : ∑ v ∈ ways, quad T v = 12 * ∑ α, T α α := by
  have p : ∀ μ ν, ∑ v ∈ ways, ((v μ : ℝ) * v ν) = if μ = ν then 12 else 0 := fun μ ν => by exact_mod_cast ways_pair μ ν
  simp only [quad]
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun β _ => by rw [← Finset.mul_sum, p], Finset.sum_congr rfl fun β _ => by rw [mul_ite, mul_zero], Finset.sum_ite_eq]; simp; ring

/-- Two tensors on the ways: `Σ A(v,v) B(v,v) = 4 (2 A·B + tr A tr B)`. -/
theorem quad_pair {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ μ ν, A μ ν = A ν μ) : ∑ v ∈ ways, quad A v * quad B v = 4 * (2 * ∑ μ, ∑ ν, A μ ν * B μ ν + (∑ μ, A μ μ) * ∑ μ, B μ μ) := by
  have e : ∑ v ∈ ways, quad A v * quad B v = ∑ μ, ∑ ν, B μ ν * ∑ v ∈ ways, quad A v * ((v μ : ℝ) * v ν) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    nth_rw 2 [quad]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  rw [e]; simp only [quad_moment]
  simp only [Fin.sum_univ_four, hA 1 0, hA 2 0, hA 3 0, hA 2 1, hA 3 1, hA 3 2]; simp; ring

/-- **Why a third.** Summed over the ways against a change `h` of the metric, `Ric(v,v) − ⅓ R g(v,v)` is `8 h·(Ric − ½ R)`: up to sign and factor the change of Einstein and Hilbert's action. With any other number in the place of `⅓` it is not. -/
theorem third_is_einstein {h Ric : Matrix (Fin 4) (Fin 4) ℝ} (hh : ∀ μ ν, h μ ν = h ν μ) (b : ℝ) :
    ∑ v ∈ ways, quad h v * (quad Ric v - 2 * b * ∑ μ, Ric μ μ) = 8 * (∑ μ, ∑ ν, h μ ν * Ric μ ν - 1 / 2 * (∑ μ, Ric μ μ) * ∑ μ, h μ μ) + 24 * (1 / 3 - b) * ((∑ μ, Ric μ μ) * ∑ μ, h μ μ) := by
  generalize hr : ∑ μ, Ric μ μ = r
  have e : ∑ v ∈ ways, quad h v * (quad Ric v - 2 * b * r) = ∑ v ∈ ways, quad h v * quad Ric v - 2 * b * r * ∑ v ∈ ways, quad h v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, quad_pair hh, quad_sum, hr]; ring

/-- **The load of a way by its length**, for weights that carry the volume. Let the weights of the ways follow their lengths as `weights_of_metric` has it, the logarithm `−¾` of the change `ψ` less its mean over the site, and let the mass of the site be weighed with its volume, `1 + ½ tr h`, `tr h = Σψ/12`. The energy `Σ ω T(v,v)/12 − tr T` then changes with the lengths by `−(1/16) Σ ψ(v) (T(v,v) − ⅓ tr T)`. -/
theorem load_by_length (T : Matrix (Fin 4) (Fin 4) ℝ) (ψ : (Fin 4 → ℤ) → ℝ) :
    HasDerivAt (fun s : ℝ => ∑ v ∈ ways, Real.exp (-(s * (3 / 4 * (ψ v - (∑ w ∈ ways, ψ w) / 12)))) * (quad T v / 12) - (∑ α, T α α) * Real.exp (s * ((∑ w ∈ ways, ψ w) / 24)))
      (-(1 / 16) * ∑ v ∈ ways, ψ v * (quad T v - (∑ α, T α α) / 3)) 0 := by
  have d : ∀ v ∈ ways, HasDerivAt (fun s : ℝ => Real.exp (-(s * (3 / 4 * (ψ v - (∑ w ∈ ways, ψ w) / 12)))) * (quad T v / 12)) (-(3 / 4 * (ψ v - (∑ w ∈ ways, ψ w) / 12)) * (quad T v / 12)) 0 := fun v _ => by
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const _).neg.exp).mul_const _).congr_deriv ?_; simp
  have m : HasDerivAt (fun s : ℝ => (∑ α, T α α) * Real.exp (s * ((∑ w ∈ ways, ψ w) / 24))) ((∑ α, T α α) * ((∑ w ∈ ways, ψ w) / 24)) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).mul_const _).exp.const_mul _).congr_deriv ?_; simp
  refine ((HasDerivAt.fun_sum d).fun_sub m).congr_deriv ?_
  have a : ∑ v ∈ ways, -(3 / 4 * (ψ v - (∑ w ∈ ways, ψ w) / 12)) * (quad T v / 12) = -(1 / 16) * ∑ v ∈ ways, ψ v * quad T v + (∑ w ∈ ways, ψ w) / 192 * ∑ v ∈ ways, quad T v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  have b : ∑ v ∈ ways, ψ v * (quad T v - (∑ α, T α α) / 3) = ∑ v ∈ ways, ψ v * quad T v - (∑ w ∈ ways, ψ w) * ((∑ α, T α α) / 3) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [a, b, quad_sum]; ring

/-- **Einstein's weak equation, way by way.** The curvature `Ric(v,v) − ⅓ R g(v,v)` is `κ` times the load `T(v,v) − ⅓ tr T` on all 24 ways exactly if `Ric − ½ R = κ T`. No number is left free. -/
theorem way_by_way {Ric T : Matrix (Fin 4) (Fin 4) ℝ} (hR : ∀ μ ν, Ric μ ν = Ric ν μ) (hT : ∀ μ ν, T μ ν = T ν μ) (κ : ℝ) :
    (∀ v ∈ ways, quad Ric v - 2 / 3 * ∑ μ, Ric μ μ = κ * (quad T v - (∑ μ, T μ μ) / 3)) ↔ ∀ μ ν, Ric μ ν - (if μ = ν then 1 / 2 * ∑ α, Ric α α else 0) = κ * T μ ν := by
  set r := ∑ μ, Ric μ μ with hr
  set t := ∑ μ, T μ μ with ht
  have q : ∀ v ∈ ways, quad (Ric - κ • T - ((r / 3) - κ * t / 6) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v = quad Ric v - 2 / 3 * r - κ * (quad T v - t / 3) := fun v hv => by
    have e : quad (Ric - κ • T - ((r / 3) - κ * t / 6) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v = quad Ric v - κ * quad T v - quad (((r / 3) - κ * t / 6) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v := by
      simp only [quad, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e, quad_smul_one _ v hv]; ring
  constructor
  · intro h
    have z := quad_inj (H := Ric - κ • T - ((r / 3) - κ * t / 6) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun μ ν => by simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hR μ ν, hT μ ν, eq_comm (a := μ) (b := ν)]) fun v hv => by rw [q v hv, h v hv]; ring
    have en : ∀ μ ν, Ric μ ν = κ * T μ ν + if μ = ν then (r / 3) - κ * t / 6 else 0 := fun μ ν => by
      have := congrFun (congrFun z μ) ν
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul] at this
      split_ifs at this ⊢ <;> linarith
    have tr : r = -(κ * t) := by
      have : r = κ * t + 4 * ((r / 3) - κ * t / 6) := by
        have : r = ∑ μ, (κ * T μ μ + ((r / 3) - κ * t / 6)) := by nth_rw 1 [hr]; exact Finset.sum_congr rfl fun μ _ => by rw [en μ μ, if_pos rfl]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ht] at this
        push_cast at this; linarith
      linarith
    intro μ ν
    rw [en μ ν]; split_ifs <;> linarith
  · intro h v hv
    have en : ∀ μ ν, Ric μ ν = κ * T μ ν + if μ = ν then 1 / 2 * r else 0 := fun μ ν => by have := h μ ν; split_ifs at this ⊢ <;> linarith
    have tr : r = κ * t + 2 * r := by
      have : r = ∑ μ, (κ * T μ μ + 1 / 2 * r) := by nth_rw 1 [hr]; exact Finset.sum_congr rfl fun μ _ => by rw [en μ μ, if_pos rfl]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ht] at this
      push_cast at this; linarith
    have e : Ric = κ • T + (1 / 2 * r) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by ext μ ν; rw [en μ ν]; simp [Matrix.one_apply]
    have f : quad Ric v = κ * quad T v + 2 * (1 / 2 * r) := by
      rw [e, quad_add, quad_smul_one _ v hv]; congr 1
      simp only [quad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [f]; linarith

/-- **Einstein's weak equation on the ways is Einstein's weak equation.** Put on every way the integral of `h(w, w)` along it, `h` a quadratic field of symmetric matrices. The curvature of each of the 24 ways is `κ` times its load `T(v,v) − ⅓ tr T` exactly if `Ric − ½ R = κ T`, with the first-order Ricci tensor of the tree. -/
theorem ways_weak_einstein {q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hq : ∀ a b c d, q a b c d = q b a c d) {T : Matrix (Fin 4) (Fin 4) ℝ} (hT : ∀ μ ν, T μ ν = T ν μ) (κ : ℝ) :
    (∀ v ∈ ways, wayCurv (fun y w => ∫ s in (0 : ℝ)..1, quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) 0 v = κ * (quad T v - (∑ μ, T μ μ) / 3))
      ↔ ∀ μ ν, RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) μ ν 0 - (if μ = ν then 1 / 2 * ∑ α, RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) α α 0 else 0) = κ * T μ ν := by
  have sy : ∀ μ ν, RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) μ ν 0 = RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) ν μ 0 := fun μ ν => by
    simp only [linRicci_bent]; congr 1; exact Finset.sum_congr rfl fun a _ => by rw [hq μ ν]; ring
  refine Iff.trans ?_ (way_by_way (Ric := Matrix.of fun μ ν => RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) μ ν 0) sy hT κ)
  refine forall₂_congr fun v hv => ?_
  rw [wayCurv_is_linRicci hq hv]
  have e : quad (Matrix.of fun μ ν => RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) μ ν 0) v = ∑ k, ∑ j, (v k : ℝ) * v j * RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) k j 0 :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e]; rfl

/-- The change of the metric around a body in Einstein's weak field, for the potential `−1`. -/
def bodyField : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-2, 2, 2, 2]

/-- **The same field in the other convention.** The weights `e^{−v·H·v}` with `H = ¾ h − ⅛ tr h` make the inverse coframe without the volume, `1 − ½ h`; the logarithm is `−¾` of the change of the square of the length, and a quarter of the trace is given back. -/
theorem weights_one_mass {h : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ μ ν, h μ ν = h ν μ) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => coframe (fun v => Real.exp (-(t * quad ((3 / 4 : ℝ) • h - ((∑ α, h α α) / 8) • 1) v))) μ ν) (-(h μ ν / 2)) 0 ∧ ∀ v ∈ ways, quad ((3 / 4 : ℝ) • h - ((∑ α, h α α) / 8) • 1) v = 3 / 4 * quad h v - (∑ α, h α α) / 4 := by
  constructor
  · refine (coframe_slope ((3 / 4 : ℝ) • h - ((∑ α, h α α) / 8) • 1) μ ν).congr_deriv ?_
    have t : ∑ α, ((3 / 4 : ℝ) • h - ((∑ α, h α α) / 8) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) α α = (∑ α, h α α) / 4 := by
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [t]; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hs ν μ, eq_comm (a := ν) (b := μ)]
    split_ifs <;> ring
  · intro v hv
    have e : quad ((3 / 4 : ℝ) • h - ((∑ α, h α α) / 8) • 1) v = 3 / 4 * quad h v - quad (((∑ α, h α α) / 8) • 1) v := by
      simp only [quad, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e, quad_smul_one _ v hv]; ring

/-- **The load of a way by its length, with one mass at all sites**: for the weights of `weights_one_mass` it is the same. So the volume on the mass is bookkeeping. -/
theorem load_one_mass (T : Matrix (Fin 4) (Fin 4) ℝ) (ψ : (Fin 4 → ℤ) → ℝ) :
    HasDerivAt (fun s : ℝ => ∑ v ∈ ways, Real.exp (-(s * (3 / 4 * ψ v - (∑ w ∈ ways, ψ w) / 12 / 4))) * (quad T v / 12) - ∑ α, T α α)
      (-(1 / 16) * ∑ v ∈ ways, ψ v * (quad T v - (∑ α, T α α) / 3)) 0 := by
  have d : ∀ v ∈ ways, HasDerivAt (fun s : ℝ => Real.exp (-(s * (3 / 4 * ψ v - (∑ w ∈ ways, ψ w) / 12 / 4))) * (quad T v / 12)) (-(3 / 4 * ψ v - (∑ w ∈ ways, ψ w) / 12 / 4) * (quad T v / 12)) 0 := fun v _ => by
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const _).neg.exp).mul_const _).congr_deriv ?_; simp
  refine ((HasDerivAt.fun_sum d).sub_const _).congr_deriv ?_
  have a : ∑ v ∈ ways, -(3 / 4 * ψ v - (∑ w ∈ ways, ψ w) / 12 / 4) * (quad T v / 12) = -(1 / 16) * ∑ v ∈ ways, ψ v * quad T v + (∑ w ∈ ways, ψ w) / 576 * ∑ v ∈ ways, quad T v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  have b : ∑ v ∈ ways, ψ v * (quad T v - (∑ α, T α α) / 3) = ∑ v ∈ ways, ψ v * quad T v - (∑ w ∈ ways, ψ w) * ((∑ α, T α α) / 3) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [a, b, quad_sum]; ring

/-- **The load keeps itself where the stress does.** Let the stress tensor have an even slope, `T_ab(y) = Σ_c t_abc y_c`, and take the load `T(v,v) − b tr T` at the middle of each way. Along the 24 ways of the site it adds up to `4 ∂·T` and `(2 − 6b) ∂ tr T`: for `b = ⅓`, and only for it, to `4 ∂·T`. -/
theorem third_keeps (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (ht : ∀ a b c, t a b c = t b a c) (b : ℝ) (μ : Fin 4) :
    ∑ v ∈ ways, (v μ : ℝ) * (quad (Matrix.of fun α β => ∑ c, t α β c * ((v c : ℝ) / 2)) v - b * ∑ α, ∑ c, t α α c * ((v c : ℝ) / 2)) = 4 * ∑ ν, t μ ν ν + (2 - 6 * b) * ∑ α, t α α μ := by
  have p4 : ∀ c α β, ∑ v ∈ ways, ((v μ : ℝ) * v c * (v α * v β)) = 4 * ((if μ = c then 1 else 0) * (if α = β then 1 else 0) + (if μ = α then 1 else 0) * (if c = β then 1 else 0) + (if μ = β then 1 else 0) * (if c = α then 1 else 0)) := fun c α β => by exact_mod_cast ways_four μ c α β
  have p2 : ∀ c, ∑ v ∈ ways, ((v μ : ℝ) * v c) = if μ = c then 12 else 0 := fun c => by exact_mod_cast ways_pair μ c
  have one : ∑ v ∈ ways, (v μ : ℝ) * quad (Matrix.of fun α β => ∑ c, t α β c * ((v c : ℝ) / 2)) v = ∑ α, ∑ β, ∑ c, t α β c / 2 * ∑ v ∈ ways, ((v μ : ℝ) * v c * (v α * v β)) := by
    simp only [quad, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => by ring
  have two : ∑ v ∈ ways, (v μ : ℝ) * ∑ α, ∑ c, t α α c * ((v c : ℝ) / 2) = ∑ α, ∑ c, t α α c / 2 * ∑ v ∈ ways, ((v μ : ℝ) * v c) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => by ring
  have sp : ∑ v ∈ ways, (v μ : ℝ) * (quad (Matrix.of fun α β => ∑ c, t α β c * ((v c : ℝ) / 2)) v - b * ∑ α, ∑ c, t α α c * ((v c : ℝ) / 2)) = ∑ v ∈ ways, (v μ : ℝ) * quad (Matrix.of fun α β => ∑ c, t α β c * ((v c : ℝ) / 2)) v - b * ∑ v ∈ ways, (v μ : ℝ) * ∑ α, ∑ c, t α α c * ((v c : ℝ) / 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  have x1 : ∑ α, ∑ β, ∑ c, t α β c / 2 * ∑ v ∈ ways, ((v μ : ℝ) * v c * (v α * v β)) = 2 * ∑ α, t α α μ + 4 * ∑ ν, t μ ν ν := by
    simp only [p4]
    have s : ∀ α β, ∑ c, t α β c / 2 * (4 * ((if μ = c then 1 else 0) * (if α = β then 1 else 0) + (if μ = α then 1 else 0) * (if c = β then 1 else 0) + (if μ = β then 1 else 0) * (if c = α then 1 else 0))) = 2 * (t α β μ * if α = β then 1 else 0) + 2 * ((if μ = α then 1 else 0) * t α β β) + 2 * ((if μ = β then 1 else 0) * t α β α) := fun α β => by
      have : ∀ c, t α β c / 2 * (4 * ((if μ = c then 1 else 0) * (if α = β then 1 else 0) + (if μ = α then 1 else 0) * (if c = β then 1 else 0) + (if μ = β then 1 else 0) * (if c = α then 1 else 0))) = 2 * (if α = β then 1 else 0) * (t α β c * if μ = c then 1 else 0) + 2 * (if μ = α then 1 else 0) * (t α β c * if c = β then 1 else 0) + 2 * (if μ = β then 1 else 0) * (t α β c * if c = α then 1 else 0) := fun c => by ring
      have d1 : ∀ (f : Fin 4 → ℝ) a, ∑ c, f c * (if a = c then 1 else 0) = f a := fun f a => by simp
      have d2 : ∀ (f : Fin 4 → ℝ) a, ∑ c, f c * (if c = a then 1 else 0) = f a := fun f a => by simp
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [d1 (t α β), d2 (t α β), d2 (t α β)]; ring
    simp only [s, Finset.sum_add_distrib, ← Finset.mul_sum]
    have u1 : ∑ α, ∑ β, (t α β μ * if α = β then 1 else 0) = ∑ α, t α α μ := Finset.sum_congr rfl fun α _ => by simp
    have u2 : ∑ α, (if μ = α then 1 else 0) * ∑ β, t α β β = ∑ ν, t μ ν ν := by simp
    have u3 : ∑ α, ∑ β, (if μ = β then 1 else 0) * t α β α = ∑ ν, t μ ν ν := Finset.sum_congr rfl fun α _ => by simp [ht α μ]
    rw [u1, u2, u3]; ring
  have x2 : ∑ α, ∑ c, t α α c / 2 * ∑ v ∈ ways, ((v μ : ℝ) * v c) = 6 * ∑ α, t α α μ := by
    simp only [p2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
  rw [sp, one, two, x1, x2]; ring

/-- **Light twice.** Put Einstein's weak field of a body on the ways, by either convention: the weights with the volume in them and the mass weighed with it, or the weights without it and one mass at all sites. In both the energy of matter at rest falls by 1 and the speed of light by 2. -/
theorem light_twice : (let E := fun (t : ℝ) (μ : Fin 4) => coframe (fun v => Real.exp (-(t * quad ((3 / 4 : ℝ) • (bodyField - ((∑ α, bodyField α α) / 2) • 1)) v))) μ μ;
      HasDerivAt (fun t : ℝ => (1 + t * ((∑ α, bodyField α α) / 2)) / E t 0) (-1) 0 ∧ HasDerivAt (fun t : ℝ => E t 1 / E t 0) (-2) 0) ∧
    (let E := fun (t : ℝ) (μ : Fin 4) => coframe (fun v => Real.exp (-(t * quad ((3 / 4 : ℝ) • bodyField - ((∑ α, bodyField α α) / 8) • 1) v))) μ μ;
      HasDerivAt (fun t : ℝ => 1 / E t 0) (-1) 0 ∧ HasDerivAt (fun t : ℝ => E t 1 / E t 0) (-2) 0) := by
  have tr : ∑ α, bodyField α α = 4 := by simp [bodyField, Fin.sum_univ_four]; norm_num
  have sy : ∀ μ ν, bodyField μ ν = bodyField ν μ := fun μ ν => by have := Matrix.diagonal_transpose (![-2, 2, 2, 2] : Fin 4 → ℝ); exact (congrFun (congrFun this μ) ν).symm
  constructor
  · intro E
    have d0 : HasDerivAt (fun t => E t 0) 3 0 := ((weights_of_metric sy 0 0).1).congr_deriv (by rw [if_pos rfl, tr]; simp [bodyField]; norm_num)
    have d1 : HasDerivAt (fun t => E t 1) 1 0 := ((weights_of_metric sy 1 1).1).congr_deriv (by rw [if_pos rfl, tr]; simp [bodyField]; norm_num)
    have z : ∀ μ, E 0 μ = 1 := fun μ => by have := coframe_one μ μ; rw [if_pos rfl] at this; simpa [E] using this
    have v : HasDerivAt (fun t : ℝ => 1 + t * ((∑ α, bodyField α α) / 2)) 2 0 := (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add 1).congr_deriv (by rw [tr]; norm_num)
    refine ⟨(v.fun_div d0 (by rw [z]; norm_num)).congr_deriv ?_, (d1.fun_div d0 (by rw [z]; norm_num)).congr_deriv ?_⟩ <;> simp [z] <;> norm_num
  · intro E
    have d0 : HasDerivAt (fun t => E t 0) 1 0 := ((weights_one_mass sy 0 0).1).congr_deriv (by simp [bodyField])
    have d1 : HasDerivAt (fun t => E t 1) (-1) 0 := ((weights_one_mass sy 1 1).1).congr_deriv (by simp [bodyField])
    have z : ∀ μ, E 0 μ = 1 := fun μ => by have := coframe_one μ μ; rw [if_pos rfl] at this; simpa [E] using this
    refine ⟨((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div d0 (by rw [z]; norm_num)).congr_deriv ?_, (d1.fun_div d0 (by rw [z]; norm_num)).congr_deriv ?_⟩ <;> simp [z] <;> norm_num

end WayByWay

/-! ## Einstein's equation -/

section Einstein

open RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities

variable {g T : MetricField 4} {V : Set (Coord 4)} {κ : ℝ}

theorem covDiv_smul (g T : MetricField 4) (κ : ℝ) (j : Fin 4) (p : Coord 4) : covDiv g (fun q => κ • T q) j p = κ * covDiv g T j p := by
  simp only [covDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have e : covDeriv g (fun q => κ • T q) i k j p = κ * covDeriv g T i k j p := by
    simp only [covDeriv, Matrix.smul_apply, smul_eq_mul]
    rw [Calculus.coordPartial_const_mul]
    simp only [mul_sub, Finset.mul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    · exact Finset.sum_congr rfl fun s _ => by ring
  rw [e]; ring

/-- If all 24 ways of a point rest with one number, the Ricci tensor is the load and that number. -/
theorem ricci_of_rest (hV : IsOpen V) (hg : IsMetricOn g V) {q : Coord 4} (hq : q ∈ V) (hTs : (T q).IsSymm) {l : ℝ} (h : ∀ v ∈ ways, ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v = l * ThesisDirac.quad (g q) v) : ricM g q = κ • T q + l • g q := by
  have sR : ∀ μ ν, ricM g q μ ν = ricM g q ν μ := fun μ ν => ricci_symm hV hg hq μ ν
  have sg : ∀ μ ν, g q μ ν = g q ν μ := fun μ ν => ((hg.symm q hq).apply ν μ).symm ▸ rfl
  have sT : ∀ μ ν, T q μ ν = T q ν μ := fun μ ν => (hTs.apply ν μ).symm ▸ rfl
  have z := quad_inj (H := ricM g q - (κ • T q + l • g q)) (fun μ ν => by simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, sR μ ν, sg μ ν, sT μ ν]) fun v hv => by
    have := h v hv
    have e : ThesisDirac.quad (ricM g q - (κ • T q + l • g q)) v = ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v - l * ThesisDirac.quad (g q) v := by
      simp only [ThesisDirac.quad, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]; linarith
  exact sub_eq_zero.1 z

/-- The change of the number of a point, from the contracted Bianchi identity and a load that is kept: `∂R = 2 ∂l`. -/
theorem number_moves (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hdiv : ∀ q ∈ V, ∀ j, covDiv g T j q = 0) {l : Coord 4 → ℝ} (h : ∀ q ∈ V, ricM g q = κ • T q + l q • g q) :
    (∀ q ∈ V, DifferentiableAt ℝ l q) ∧ ∀ q ∈ V, ∀ m, coordPartial m (scalarCurvature g) q = 2 * coordPartial m l q := by
  have inv : ∀ q ∈ V, (g q)⁻¹ * g q = 1 := fun q hq => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg q hq))
  have mix : ∀ q ∈ V, ricciMixed g q = (g q)⁻¹ * (κ • T q) + l q • (1 : Matrix (Fin 4) (Fin 4) ℝ) := fun q hq => by
    rw [ricciMixed, h q hq, Matrix.mul_add, Matrix.mul_smul _ (l q), inv q hq]
  have dP : ∀ q ∈ V, DiffM (fun q => (g q)⁻¹ * (κ • T q)) q := fun q hq =>
    (((hg.smooth q hq).inv (hg.nondeg q hq)).diffM (by norm_num)).mul fun a b => ((hT q hq) a b).const_mul κ
  have dR : ∀ q ∈ V, DiffM (ricciMixed g) q := fun q hq => diffM_ricciMixed hV hg hq (h3 q hq)
  have dl : ∀ q ∈ V, DifferentiableAt ℝ l q := fun q hq => by
    have e : l =ᶠ[𝓝 q] fun r => ricciMixed g r 0 0 - ((g r)⁻¹ * (κ • T r)) 0 0 := Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr => by
      show l r = ricciMixed g r 0 0 - ((g r)⁻¹ * (κ • T r)) 0 0; rw [mix r hr]; simp
    exact ((dR q hq 0 0).sub (dP q hq 0 0)).congr_of_eventuallyEq e
  refine ⟨dl, fun q hq m => ?_⟩
  have b := contracted_bianchi hV hg hq (h3 q hq) m
  have ev : (fun r => ricciMixed g r - l r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =ᶠ[𝓝 q] fun r => (g r)⁻¹ * (κ • T r) := Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr => by
    show ricciMixed g r - _ = _; rw [mix r hr, add_sub_cancel_right]
  have d1 : DiffM (fun r => l r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) q := fun a b => (dl q hq).mul_const _
  have s := mixedDiv_congr (g := g) ev m
  rw [mixedDiv_sub (dR q hq) d1, mixedDiv_smul_one] at s
  have c : mixedDiv g (fun r => (g r)⁻¹ * (κ • T r)) m q = 0 := by
    rw [← covDiv_eq_mixedDiv hV hg hq (T := fun r => κ • T r) (fun a b => ((hT q hq) a b).const_mul κ), covDiv_smul g T κ m q, hdiv q hq m, mul_zero]
  rw [b]; linarith

/-- **Einstein's equation, from the 24 ways of every point and a load that is kept.** If at every point `Ric(v, v) − κ T(v, v) = l g(v, v)` on all ways, with a number `l` of the point, and `∇·T = 0`, then Einstein's equation holds, for the metric itself and not only for weak fields, and of the numbers one constant `Λ` is left. -/
theorem ways_give_einstein (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hTs : ∀ q ∈ V, (T q).IsSymm) (hdiv : ∀ q ∈ V, ∀ j, covDiv g T j q = 0)
    (rest : ∀ q ∈ V, ∃ l : ℝ, ∀ v ∈ ways, ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v = l * ThesisDirac.quad (g q) v) : ∃ Λ : ℝ, EinsteinEquation g Λ κ T V := by
  classical
  let l : Coord 4 → ℝ := fun q => if hq : q ∈ V then (rest q hq).choose else 0
  have R : ∀ q ∈ V, ricM g q = κ • T q + l q • g q := fun q hq => by
    refine ricci_of_rest hV hg hq (hTs q hq) ?_
    have := (rest q hq).choose_spec; simpa only [l, dif_pos hq] using this
  obtain ⟨dl, step⟩ := number_moves hV hg h3 hT hdiv R
  have dS : ∀ q ∈ V, DifferentiableAt ℝ (scalarCurvature g) q := fun q hq => differentiableAt_scalarCurvature hV hg hq (h3 q hq)
  have dF : ∀ q ∈ V, DifferentiableAt ℝ (fun r => scalarCurvature g r - 2 * l r) q := fun q hq => (dS q hq).sub ((dl q hq).const_mul 2)
  obtain ⟨c, hc⟩ := hV.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) hc (fun q hq => (dF q hq).differentiableWithinAt) (fun q hq => by
    ext v
    rw [fderiv_vec _ q v]
    have z : ∀ m, coordPartial m (fun r => scalarCurvature g r - 2 * l r) q = 0 := fun m => by
      rw [Calculus.coordPartial_sub (dS q hq) ((dl q hq).const_mul 2), Calculus.coordPartial_const_mul, step q hq m, sub_self]
    simp [z])
  refine ⟨c / 2, fun q hq k j => ?_⟩
  have e := congrFun (congrFun (R q hq) k) j
  have f : scalarCurvature g q - 2 * l q = c := hc q hq
  simp only [ricM, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
  rw [einsteinTensor, e, ← f]; ring

/-- **Without its trace, and a load that is kept: that is Einstein's equation**, and nothing more or less. For `κ ≠ 0`, on a connected open part of ℝ⁴: the 24 ways of every point have `Ric(v,v) − κ T(v,v) = l g(v,v)` with a number `l` of the point, and `∇·T = 0`, exactly if `G + Λ g = κ T` with one constant. -/
theorem einstein_iff (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hTs : ∀ q ∈ V, (T q).IsSymm) (hκ : κ ≠ 0) :
    ((∀ q ∈ V, ∀ j, covDiv g T j q = 0) ∧ ∀ q ∈ V, ∃ l : ℝ, ∀ v ∈ ways, ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v = l * ThesisDirac.quad (g q) v) ↔ ∃ Λ : ℝ, EinsteinEquation g Λ κ T V := by
  constructor
  · rintro ⟨hdiv, rest⟩; exact ways_give_einstein hV hc hg h3 hT hTs hdiv rest
  · rintro ⟨Λ, h⟩
    refine ⟨fun q hq j => source_conserved hV hg h3 hκ h hq j, fun q hq => ⟨1 / 2 * scalarCurvature g q - Λ, fun v _ => ?_⟩⟩
    have e : ∀ k j, ricM g q k j - κ * T q k j = (1 / 2 * scalarCurvature g q - Λ) * g q k j := fun k j => by
      have := h q hq k j; simp only [einsteinTensor] at this; show ricci g k j q - _ = _; linarith
    simp only [ThesisDirac.quad, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by linear_combination ((v a : ℝ) * v b) * e a b

/-- **One number for all of space is too much**: then the trace of the load cannot change from place to place, so a body with a mass has no edge. -/
theorem one_number_too_much (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hTs : ∀ q ∈ V, (T q).IsSymm) (hdiv : ∀ q ∈ V, ∀ j, covDiv g T j q = 0) {l : ℝ}
    (rest : ∀ q ∈ V, ∀ v ∈ ways, ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v = l * ThesisDirac.quad (g q) v) : ∀ q ∈ V, ∀ m, coordPartial m (fun r => κ * ((g r)⁻¹ * T r).trace) q = 0 := by
  have R : ∀ q ∈ V, ricM g q = κ • T q + (fun _ => l) q • g q := fun q hq => ricci_of_rest hV hg hq (hTs q hq) (rest q hq)
  obtain ⟨-, step⟩ := number_moves hV hg h3 hT hdiv R
  intro q hq m
  have s := step q hq m
  rw [Calculus.coordPartial_const, mul_zero] at s
  have e : scalarCurvature g =ᶠ[𝓝 q] fun r => κ * ((g r)⁻¹ * T r).trace + 4 * l := Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr => by
    show scalarCurvature g r = _
    rw [scalarCurvature_eq_trace hg hr]
    show (ricciMixed g r).trace = _
    rw [ricciMixed, R r hr, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg r hr)), Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp; ring
  rw [Calculus.coordPartial_congr e] at s
  have dt : DifferentiableAt ℝ (fun r => κ * ((g r)⁻¹ * T r).trace) q := by
    have d : DiffM (fun r => (g r)⁻¹ * T r) q := (((hg.smooth q hq).inv (hg.nondeg q hq)).diffM (by norm_num)).mul (hT q hq)
    exact (DifferentiableAt.fun_sum fun i _ => d i i).const_mul κ
  rwa [Calculus.coordPartial_add dt (differentiableAt_const _), Calculus.coordPartial_const, add_zero] at s

end Einstein

end RH.ThesisDirac
