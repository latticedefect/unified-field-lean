import Vendor.Whole.Jan01.OneThread.Every
import Vendor.Whole.Jan01.OneAction.EinsteinMaxwell

/-!
# The one action and the one law

`OneAction` has one action on the 24 ways for the electron, light and the lengths. `Thread.lean` has one law of gravity with one number `Λ`, and puts the strength of its source in by hand. Here the two are joined. The source and its strength come from the action, and the action gets the law's number.

**In plain words.** The lattice's time is one of four alike directions, the law's time has the sign of special relativity. That does not part them: a law that turns with every frame of the same volume has the same strength and the same number whatever the signs (`any_signs`). On the lattice its number is the cost of volume: one load, the same on each of the 24 ways. Then the action at rest against the lengths is that law, for weak fields, with the stress of light as its source and `3κ/2a` as its strength, `a` the strength of the curvature and `κ` that of light. With this strength the field of `Thread.lean` at rest holds up a universe at rest exactly if `Λ κ = a`, and by the heat of empty space `a = 12π²T² κ`.

* `Everywhere`, **`any_signs`**: one strength and one number for all signs.
* `weak`: the curvature of `1 + h` to first order, `h` a quadratic field. `weak_ric`: its Ricci tensor is the tree's `linRicci`.
* `wholeWith`: the one action with the cost of volume. **`lengths_with_number`**: against the lengths.
* **`action_is_law`**: for long waves that is the law, for every `Λ`. With `Λ = 0` it is the action of `OneAction`.
* **`rest_in_action`**, **`heat_in_action`**: `Λ κ = a`, and `a = 12π²T² κ`.
* **`one_action_one_law`**: all of it for one law.

**What it is not.** The join on the lattice is for weak fields, a field of light that is the same everywhere, and turned time; the universe at rest is exact, in real time, and its light is the `SU(2)` field. They share the law and the strength; that the lattice itself carries that universe is not proved. `a` and `κ` stay two numbers: nothing here fixes `Λ`.

Used by name: `light_and_matter`, `curving_varied`, `light_lengths`, `electron_lengths`, `same_rest` (`OneAction`); `flux_einstein`, `enough_special` (`FromSymmetry`); `rup_bent`, `ric_bent` (`TorsionForms`); `static_iff` (`GaugeUniverse`); `linRicci_bent` (`ThesisDirac`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneThread

open Finset Matrix RH.FromSymmetry RH.TorsionForms RH.ThesisDirac RH.OneAction
open RH.CascadeBoxes hiding ways
open RH.OneLagrangian (Back Way)
open RH.GravityLaw (MetricField coordPartial)
open RH.GravityLaw.Linearised (linRicci)
open scoped Real
attribute [-instance] Classical.decEq Classical.propDecidable

variable {i₀ : Fin 4} {Φ : Flux} {N Λ : ℝ}

/-! ## One law for all signs -/

/-- **For all signs of the metric the law has the strength `N` and the number `Λ`.** -/
def Everywhere (Φ : Flux) (N Λ : ℝ) : Prop := ∀ ε : Fin 4 → ℝ, (∀ a, ε a * ε a = 1) → ∀ R : Alg 4, RH.FromSymmetry.star ε Φ R.1 = N • ric ε R.1 + (-(N / 2) * scal ε R.1 + N * Λ) • diagonal ε

/-- The constant curvature with its indices up does not know the signs. -/
theorem cu_bent {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) (K : ℝ) (r : Fin 3 → Fin 4) :
    cu ε (bent ε K) r = ![Matrix.of (con K (r 1) (r 2)), Matrix.of (con K (r 2) (r 0)), Matrix.of (con K (r 0) (r 1))] := by
  have h : ∀ j k, RH.FromSymmetry.up ε (bent ε K) j k = Matrix.of (con K j k) := fun j k => congrArg Matrix.of (congrFun (congrFun (rup_bent hε K) j) k)
  simp only [cu, h]

/-- **The strength and the number do not depend on the signs.** A law that is a form, turns with every frame of the same volume and reads the curvature has one strength and one number, for special relativity and for four alike directions. -/
theorem any_signs (i₀ : Fin 4) (hF : IsForm Φ) (hQ : ∀ M : Mat 4, M.det = 1 → TurnsForm Φ M)
    (reads : ∃ a r, ∃ R : Alg 4, Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) ≠ Φ a (fun i => ax (r i)) 0) : ∃ N Λ : ℝ, Number i₀ Φ N Λ ∧ Everywhere Φ N Λ := by
  let s : ℝ → ℝ := fun K => ∑ r : Fin 3 → Fin 4, after (ax 0) (fun i => ax (r i)) * Φ 0 (fun i => ax (r i)) ![Matrix.of (con K (r 1) (r 2)), Matrix.of (con K (r 2) (r 0)), Matrix.of (con K (r 0) (r 1))]
  have each : ∀ ε : Fin 4 → ℝ, (∀ a, ε a * ε a = 1) → ∃ α l : ℝ, (∀ R : Alg 4, RH.FromSymmetry.star ε Φ R.1 = α • ric ε R.1 + (-(α / 2) * scal ε R.1 + l) • diagonal ε) ∧ l = s 0 ∧ α = (s 0 - s 1) / 3 := fun ε hε => by
    obtain ⟨α, l, h⟩ := flux_einstein hε (enough_special (by norm_num) hε) hF fun M hM => hQ _ (by
      rw [det_mul, det_mul, det_transpose, hM.2, mul_one, ← det_mul, diagonal_mul_diagonal, show (fun i => ε i * ε i) = fun _ => 1 from funext hε, diagonal_one, det_one])
    have e0 : ε 0 ≠ 0 := fun e => by have := hε 0; rw [e] at this; norm_num at this
    have key : ∀ K, l - 3 * α * K = s K := fun K => by
      have a1 := congrFun (congrFun (h ⟨bent ε K, bent_mem ε K⟩) 0) 0
      rw [(ric_bent hε K).1, (ric_bent hε K).2] at a1
      simp only [RH.FromSymmetry.star, Matrix.of_apply, cu_bent hε, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at a1
      refine mul_left_cancel₀ e0 ?_
      show _ = ε 0 * ∑ r : Fin 3 → Fin 4, _
      linear_combination -a1
    have k0 := key 0
    have k1 := key 1
    exact ⟨α, l, h, by linarith, by linarith⟩
  obtain ⟨N, Λ, hN⟩ := exists_number i₀ hF (fun M hM => hQ M hM.2.1) reads
  obtain ⟨α, l, h, hl, ha⟩ := each (lz i₀) (lz_sq i₀)
  have hα : α ≠ 0 := fun h0 => by
    obtain ⟨a, r, R, hR⟩ := reads
    refine hR (blind (lz_sq i₀) hF R ?_ a r)
    have z := h 0
    rw [h R, h0] at *
    rw [show ((0 : Alg 4) : Cu 4) = 0 from rfl] at z
    rw [z]; simp
  refine ⟨α, l / α, number_of_table hα h, fun ε hε R => ?_⟩
  obtain ⟨α', l', h', hl', ha'⟩ := each ε hε
  rw [h', mul_div_cancel₀ _ hα, show α' = α by rw [ha, ha'], show l' = l by rw [hl, hl']]

/-! ## The weak curvature of the lattice's long waves -/

/-- **The curvature of `1 + h` to first order** at the site `0`, `h` a quadratic field. -/
def weak (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Cu 4 := fun a b c d => 1 / 2 * (coordPartial b (coordPartial c fun y => bentMetric q y a d) 0 + coordPartial a (coordPartial d fun y => bentMetric q y b c) 0 -
  coordPartial a (coordPartial c fun y => bentMetric q y b d) 0 - coordPartial b (coordPartial d fun y => bentMetric q y a c) 0)

theorem weak_mem {q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hq : ∀ a b c d, q a b c d = q b a c d) : weak q ∈ Alg 4 := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;> simp only [weak, bent_second]
  · ring
  · ring
  · simp only [hq d c, hq d b, hq c b]; ring

/-- Its Ricci tensor is the tree's, to first order. -/
theorem weak_ric {q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hq : ∀ a b c d, q a b c d = q b a c d) (k j : Fin 4) : ric (fun _ => 1) (weak q) k j = linRicci 1 (bentMetric q) k j 0 := by
  rw [linRicci_bent, Finset.mul_sum]
  simp only [ric, Matrix.of_apply, weak, bent_second, one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hq k a]; ring

/-! ## The one action with the cost of volume -/

section Closed
variable {S : Type*} [AddCommGroup S] [Fintype S] (d : Way →+ S)

/-- **The one action with the number `Λ`**: beside the curvature, light and the electron each site costs `16 a Λ` times its volume, `1 + ½ tr h`. -/
def wholeWith (Λ a κ : ℝ) (m : S → ℂ) (ψ θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) : ℂ := whole d a κ m ψ θ η χ + ((16 * a * Λ * ∑ x, (1 + 1 / 2 * mean ψ x) : ℝ) : ℂ)

/-- **Vary the lengths**: the number of the law is one more load, `(4/3) a Λ` on every way. -/
theorem lengths_with_number (Λ a κ : ℝ) (m : S → ℂ) {ψ θ : S → Way → ℝ} (hψ : Same d ψ) (hθ : Back d θ) (η χ : S → Fin 4 → ℂ) :
    (∀ φ : S → Way → ℝ, Same d φ → HasDerivAt (fun s : ℝ => wholeWith d Λ a κ m (fun x v => ψ x v + s * φ x v) θ η χ) 0 0) ↔
      ∀ x, ∀ v ∈ ways, ((2 * a * bend d ψ x v + κ * lightLoad d θ x v + 4 / 3 * a * Λ : ℝ) : ℂ) + electronLoad d m θ η χ x v = 0 := by
  let G : S → Way → ℂ := fun x v => ((a * bend d ψ x v + κ * pressed d θ x v + 2 / 3 * a * Λ : ℝ) : ℂ) + weighs d m θ η χ x v
  have vol : ∀ φ : S → Way → ℝ, HasDerivAt (fun s : ℝ => 16 * a * Λ * ∑ x, (1 + 1 / 2 * mean (fun x v => ψ x v + s * φ x v) x)) (∑ x, ∑ v ∈ ways, φ x v * (2 / 3 * a * Λ)) 0 := fun φ => by
    have e : (fun s : ℝ => 16 * a * Λ * ∑ x, (1 + 1 / 2 * mean (fun x v => ψ x v + s * φ x v) x)) = fun s => 16 * a * Λ * ∑ x, (1 + 1 / 2 * mean ψ x) + s * ∑ x, ∑ v ∈ ways, φ x v * (2 / 3 * a * Λ) := by
      funext s
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e1 : RH.OneAction.mean (fun x v => ψ x v + s * φ x v) x = RH.OneAction.mean ψ x + s * ((∑ v ∈ ways, φ x v) / 12) := by
        simp only [RH.OneAction.mean, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [e1, ← Finset.sum_mul]; ring
    rw [e]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (∑ x, ∑ v ∈ ways, φ x v * (2 / 3 * a * Λ))).const_add (16 * a * Λ * ∑ x, (1 + 1 / 2 * mean ψ x))
  have D : ∀ φ : S → Way → ℝ, HasDerivAt (fun s : ℝ => wholeWith d Λ a κ m (fun x v => ψ x v + s * φ x v) θ η χ) (∑ x, ∑ v ∈ ways, (φ x v : ℂ) * G x v) 0 := fun φ => by
    have h := (((((curving_varied d ψ φ).const_mul a).add ((light_lengths d ψ hθ φ).const_mul κ)).ofReal_comp).add (electron_lengths d ψ φ m θ η χ)).add (vol φ).ofReal_comp
    refine h.congr_deriv ?_
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, G]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by push_cast; ring
  rw [show (∀ φ : S → Way → ℝ, Same d φ → HasDerivAt (fun s : ℝ => wholeWith d Λ a κ m (fun x v => ψ x v + s * φ x v) θ η χ) 0 0) ↔ ∀ φ, Same d φ → ∑ x, ∑ v ∈ ways, (φ x v : ℂ) * G x v = 0 from
    forall₂_congr fun φ _ => ⟨fun h => (D φ).unique h, fun h => (D φ).congr_deriv h⟩, same_rest d G]
  refine forall_congr' fun x => forall₂_congr fun v hv => ?_
  rw [show G x v + G (x + d v) (-v) = ((2 * a * bend d ψ x v + κ * lightLoad d θ x v + 4 / 3 * a * Λ : ℝ) : ℂ) + electronLoad d m θ η χ x v by simp only [G, bend_back d hψ x hv, lightLoad, electronLoad]; push_cast; ring]

end Closed

/-! ## The action is the law -/

local notation "here" => AddMonoidHom.id Way

/-- **The one action at rest against the lengths is the law of gravity**, for long waves: on the 24 ways of the site the curvature, the load of an even field of light and the cost of volume balance exactly if the law `Φ`, in four alike directions, reads the stress of light with `3κ/2a` times its strength. The number `Λ` is the law's. -/
theorem action_is_law (hN : N ≠ 0) (h : Everywhere Φ N Λ) {a κ : ℝ} (ha : a ≠ 0) {q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hq : ∀ a b c d, q a b c d = q b a c d) {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) :
    (∀ v ∈ ways, 2 * a * bend here (fun y w => ∫ s in (0 : ℝ)..1, quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) 0 v + κ * lightLoad here (evenLight F) 0 v + 4 / 3 * a * Λ = 0) ↔
      RH.FromSymmetry.star (fun _ => 1) Φ (weak q) = (N * (3 * κ / (2 * a))) • Matrix.of (lightStress F) := by
  have l := light_and_matter hq (M := diagonal fun _ => -Λ) (fun μ ν => by rw [← transpose_apply (diagonal _), diagonal_transpose]) hF (3 * κ / (2 * a))
  have t := h (fun _ => 1) (fun _ => by norm_num) ⟨weak q, weak_mem hq⟩
  rw [show (⟨weak q, weak_mem hq⟩ : Alg 4).1 = weak q from rfl] at t
  have sc : scal (fun _ => 1) (weak q) = ∑ α, linRicci 1 (bentMetric q) α α 0 := by simp only [scal, one_mul, weak_ric hq]
  have lhs : (∀ v ∈ ways, 2 * a * bend here (fun y w => ∫ s in (0 : ℝ)..1, quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) 0 v + κ * lightLoad here (evenLight F) 0 v + 4 / 3 * a * Λ = 0) ↔
      ∀ v ∈ ways, bend here (fun y w => ∫ s in (0 : ℝ)..1, quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) 0 v = (quad (diagonal fun _ => -Λ) v - (∑ μ, (diagonal fun _ : Fin 4 => -Λ : Matrix (Fin 4) (Fin 4) ℝ) μ μ) / 3) - 3 * κ / (2 * a) / 3 * lightLoad here (evenLight F) 0 v := by
    refine forall₂_congr fun v hv => ?_
    have n : ∑ i, (v i : ℝ) * v i = 2 := by
      have h : ∀ v ∈ ways, ∑ i, v i * v i = 2 := by decide +kernel
      exact_mod_cast h v hv
    have qd : quad (diagonal fun _ => -Λ) v = -Λ * ∑ i, (v i : ℝ) * v i := by
      simp [quad, diagonal_apply, ite_mul, Finset.mul_sum]
    have tr : ∑ μ, (diagonal fun _ : Fin 4 => -Λ : Matrix (Fin 4) (Fin 4) ℝ) μ μ = -4 * Λ := by simp
    rw [qd, n, tr]
    constructor
    · intro e; field_simp; linear_combination 3 * e
    · intro e; rw [e]; field_simp; ring
  rw [lhs, l, t, ← Matrix.ext_iff]
  refine forall₂_congr fun μ ν => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, weak_ric hq, sc, diagonal_apply, Matrix.of_apply]
  constructor
  · intro e; rw [mul_assoc, show 3 * κ / (2 * a) * lightStress F μ ν = _ from (sub_eq_iff_eq_add'.2 e).symm]; split_ifs <;> ring
  · intro e
    refine mul_left_cancel₀ hN ?_
    rw [mul_add, ← mul_assoc N (3 * κ / (2 * a)), ← e]; split_ifs <;> ring

/-! ## The universe at rest and the heat, in the strengths of the action -/

/-- **With the strength of the action** an `SU(2)` field at rest holds up a universe at rest exactly if `Λ > 0` and `Λ κ = a`. -/
theorem rest_in_action (h : Number i₀ Φ N Λ) {a κ : ℝ} (ha : a ≠ 0) :
    (∃ c : ℝ, c ≠ 0 ∧ Holds i₀ Φ (N * (3 * κ / (2 * a))) 1 (fun _ => c) (fun _ => 0) Set.univ) ↔ 0 < Λ ∧ Λ * κ = a := by
  simp only [h.holds_iff]
  rw [RH.GaugeUniverse.static_iff one_ne_zero]
  refine and_congr_right fun _ => ?_
  constructor
  · intro e; field_simp at e; linarith
  · intro e; field_simp; linarith

/-- **And so by the heat of empty space**: an observer in the law's empty space is warm at `T`; then it does exactly if `a = 12π²T² κ`. -/
theorem heat_in_action (h : Number i₀ Φ N Λ) (hL : 0 < Λ) {d : ℕ} (hd : 1 ≤ d) (s : ℝ) [Fact (0 < s)] {W : ℝ → ℂ} (hW : SphereField.Sees (SphereField.lapse d hd s (rate Λ)) (π / rate Λ) W) {T : ℝ} (hT : 0 < T)
    (warm : SphereField.Heat (1 / T) W) {a κ : ℝ} (ha : a ≠ 0) :
    (∃ c : ℝ, c ≠ 0 ∧ Holds i₀ Φ (N * (3 * κ / (2 * a))) 1 (fun _ => c) (fun _ => 0) Set.univ) ↔ a = 12 * π ^ 2 * T ^ 2 * κ := by
  rw [rest_in_action h ha, ← (heat_iff hd s hL hW hT).1 warm]
  exact ⟨fun e => e.2.symm, fun e => ⟨hL, e.symm⟩⟩

/-- **One action and one law.** Take a law of gravity that is a form, turns with every frame of the same volume and reads the curvature. It has one strength `N` and one number `Λ`, in real time and in the lattice's, and for the two strengths `a ≠ 0` and `κ` of the one action: (1) in real time, with any source, it is Einstein's equation with `Λ`; (2) on the lattice, for long waves and an even field of light, the action with the cost `16 a Λ` of volume is at rest against the lengths of the site exactly if the law reads the stress of light with the strength `N · 3κ/2a`; (3) with that strength an `SU(2)` field at rest holds up a universe at rest exactly if `Λ > 0` and `Λ κ = a`. -/
theorem one_action_one_law (i₀ : Fin 4) (hF : IsForm Φ) (hQ : ∀ M : Mat 4, M.det = 1 → TurnsForm Φ M)
    (reads : ∃ a r, ∃ R : Alg 4, Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) ≠ Φ a (fun i => ax (r i)) 0) :
    ∃ N Λ : ℝ, Number i₀ Φ N Λ ∧ ∀ a κ : ℝ, a ≠ 0 →
      (∀ q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b c d, q a b c d = q b a c d) → ∀ F : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, F μ ν = -F ν μ) →
        ((∀ v ∈ ways, 2 * a * bend here (fun y w => ∫ s in (0 : ℝ)..1, quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) 0 v + κ * lightLoad here (evenLight F) 0 v + 4 / 3 * a * Λ = 0) ↔
          RH.FromSymmetry.star (fun _ => 1) Φ (weak q) = (N * (3 * κ / (2 * a))) • Matrix.of (lightStress F))) ∧
      ((∃ c : ℝ, c ≠ 0 ∧ Holds i₀ Φ (N * (3 * κ / (2 * a))) 1 (fun _ => c) (fun _ => 0) Set.univ) ↔ 0 < Λ ∧ Λ * κ = a) := by
  obtain ⟨N, Λ, h, e⟩ := any_signs i₀ hF hQ reads
  exact ⟨N, Λ, h, fun a κ ha => ⟨fun q hq F hF' => action_is_law h.ne e ha hq hF', rest_in_action h ha⟩⟩

end RH.OneThread
