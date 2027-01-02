import Vendor.Whole.Jan01.OneAction.Whole

/-!
# What light presses on the ways is its stress, and the equation of the lengths is Einstein's

Third file of the folder. `Whole.lean` has one action and its equation for the lengths. Here is what that equation says for long waves.

* `evenLight F`: the angles of a field `F` that is the same everywhere, the potential `½ x·F` summed along each way. `evenLight_back`; **`round_even`**: round a triangle they add up to half of `u·F·w`.
* **`light_is_stress`**: for such a field the squares round the eight triangles of a way, less the mean over the triangles of its two ends, are `T(v, v)`, exactly and on each of the 24 ways, with `T = F Fᵀ − ¼ |F|²`, the stress tensor of light. `light_presses`: so its load is `−3 T(v, v)`. `stress_trace`: `T` has no trace.
* **`light_curves`**: put the even field of light and a metric `1 + h`, `h` a quadratic field, on the ways. The equation of the lengths without the electron holds on the 24 ways of the site exactly if `Ric − ½ R = (3κ/2a) T`: Einstein's weak equation with the stress of light as its source. The same `κ` stands in Maxwell's equation.
* **`light_and_matter`**: the same with any further stress `M` beside it.

**What it teaches.** The network inside a cell does not feel light (`light_no_load`), so what it does to matter is no gravity. The ways do. Light's load on them is its stress tensor, with nothing put in but that a triangle costs less if its sides are longer and more if there is more volume. So in one action on 24 ways light is the field that the charge feels, and a weight that bends the ways.

**Triviality check.** `light_is_stress` is one moment of the 8 ways beside a way, `Σ w wᵀ = 4`. `light_curves` is `ways_weak_einstein` with this stress. That Einstein's and Maxwell's equations follow from one action is from every book; new here is the action on the ways, and that its load is the stress way by way and not only in the sum.
**Put in, and not here:** what `Whole.lean` lists. A field of light that changes from place to place loads the ways by its stress to leading order only. Strong fields.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneAction

open Matrix Filter Topology RH.ThesisDirac
open RH.OneLagrangian hiding round
attribute [-instance] Classical.decEq Classical.propDecidable

local notation "rnd" => RH.OneLagrangian.round
local notation "here" => AddMonoidHom.id Way

/-- `u·F·w`. -/
def cross2 (F : Matrix (Fin 4) (Fin 4) ℝ) (u w : Way) : ℝ := ∑ μ, ∑ ν, F μ ν * ((u μ : ℝ) * w ν)

theorem cross2_add_left (F : Matrix (Fin 4) (Fin 4) ℝ) (a b w : Way) : cross2 F (a + b) w = cross2 F a w + cross2 F b w := by
  simp only [cross2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Pi.add_apply]; push_cast; ring

theorem cross2_sub_right (F : Matrix (Fin 4) (Fin 4) ℝ) (a b w : Way) : cross2 F w (a - b) = cross2 F w a - cross2 F w b := by
  simp only [cross2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Pi.sub_apply]; push_cast; ring

theorem cross2_neg_right (F : Matrix (Fin 4) (Fin 4) ℝ) (a w : Way) : cross2 F w (-a) = -cross2 F w a := by
  simp only [cross2, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Pi.neg_apply]; push_cast; ring

theorem cross2_self {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) (v : Way) : cross2 F v v = 0 := by
  have e : cross2 F v v = -cross2 F v v := by
    conv_lhs => rw [cross2, Finset.sum_comm]
    simp only [cross2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hF b a]; ring
  linarith

/-- **The angles of a field that is the same everywhere.** -/
def evenLight (F : Matrix (Fin 4) (Fin 4) ℝ) (x v : Way) : ℝ := 1 / 2 * cross2 F x v

theorem evenLight_back {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) : Back here (evenLight F) := fun x v => by
  simp only [evenLight, AddMonoidHom.id_apply, cross2_add_left, cross2_neg_right, cross2_self hF]; ring

theorem round_even {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) (x u w : Way) : rnd here (evenLight F) x u w = cross2 F u w / 2 := by
  simp only [RH.OneLagrangian.round, evenLight, AddMonoidHom.id_apply, cross2_add_left, cross2_sub_right, cross2_self hF]; ring

/-- The square of the field. -/
def size2 (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ μ, ∑ ν, F μ ν ^ 2

/-- **The stress tensor of light**, `F Fᵀ − ¼ |F|²`. -/
def lightStress (F : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : ℝ := ∑ α, F μ α * F ν α - if μ = ν then size2 F / 4 else 0

theorem stress_symm (F : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : lightStress F μ ν = lightStress F ν μ := by
  simp only [lightStress, eq_comm (a := μ) (b := ν)]; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- It has no trace. -/
theorem stress_trace (F : Matrix (Fin 4) (Fin 4) ℝ) : ∑ μ, lightStress F μ μ = 0 := by
  simp only [lightStress, if_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, size2]
  rw [show ∑ μ, ∑ α, F μ α * F μ α = ∑ μ, ∑ ν, F μ ν ^ 2 from Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]; push_cast; ring

theorem beside_gram : ∀ v ∈ ways, ∀ i j : Fin 4, ∑ w ∈ ways.filter (fun w => w - v ∈ ways), w i * w j = if i = j then 4 else 0 := by decide +kernel

/-- The squares round the eight triangles of a way. -/
theorem beside_even {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) (x : Way) {v : Way} (hv : v ∈ ways) : beside here (evenLight F) x v = ∑ α, (∑ μ, F μ α * v μ) ^ 2 := by
  have g : ∀ i j : Fin 4, ∑ w ∈ ways.filter (fun w => w - v ∈ ways), ((w i : ℝ) * w j) = if i = j then 4 else 0 := fun i j => by exact_mod_cast beside_gram v hv i j
  have c : ∀ w : Way, cross2 F v w = ∑ α, (∑ μ, F μ α * v μ) * w α := fun w => by
    rw [cross2, Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
  have sq : ∀ w : Way, rnd here (evenLight F) x v w ^ 2 = ∑ i, ∑ j, (∑ μ, F μ i * v μ) * (∑ μ, F μ j * v μ) / 4 * ((w i : ℝ) * w j) := fun w => by
    rw [round_even hF, c, div_pow, sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [beside, Finset.sum_congr rfl fun w _ => sq w, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, g], Finset.sum_eq_single i (fun j _ h => by rw [if_neg (Ne.symm h), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]; ring

theorem about_even {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) (x : Way) : about here (evenLight F) x = 12 * size2 F := by
  rw [about, size2, ← triangles_are_maxwell F]; exact Finset.sum_congr rfl fun p _ => by rw [round_even hF]; rfl

/-- **On each of the 24 ways the squares round its eight triangles, less the mean at its two ends, are the stress of light along it.** -/
theorem light_is_stress {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) (x : Way) {v : Way} (hv : v ∈ ways) :
    beside here (evenLight F) x v - (about here (evenLight F) x + about here (evenLight F) (x + v)) / 48 = quad (lightStress F) v := by
  have n : ∑ i, (v i : ℝ) * v i = 2 := by
    have h : ∀ v ∈ ways, ∑ i, v i * v i = 2 := by decide +kernel
    exact_mod_cast h v hv
  have q : quad (lightStress F) v = ∑ α, (∑ μ, F μ α * v μ) ^ 2 - size2 F / 4 * ∑ i, (v i : ℝ) * v i := by
    have a : ∑ α, (∑ μ, F μ α * v μ) ^ 2 = ∑ μ, ∑ ν, (∑ α, F μ α * F ν α) * ((v μ : ℝ) * v ν) := by
      have e : ∀ α, (∑ μ, F μ α * v μ) ^ 2 = ∑ μ, ∑ ν, F μ α * F ν α * ((v μ : ℝ) * v ν) := fun α => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
      rw [Finset.sum_congr rfl fun α _ => e α, Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ => by rw [Finset.sum_mul]
    have u : quad (lightStress F) v = ∑ μ, ∑ ν, lightStress F μ ν * ((v μ : ℝ) * v ν) := rfl
    rw [a, u, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [lightStress, sub_mul, Finset.sum_sub_distrib]
    congr 1; simp [ite_mul]
  rw [beside_even hF x hv, about_even hF, about_even hF, q, n]; ring

/-- **What light presses on a way**, met from both ends, is `−3` times its stress along it. -/
theorem light_presses {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) (x : Way) {v : Way} (hv : v ∈ ways) : lightLoad here (evenLight F) x v = -3 * quad (lightStress F) v := by
  rw [← light_is_stress hF x hv, lightLoad, pressed, pressed, beside_back here (evenLight_back hF)]; simp only [AddMonoidHom.id_apply]; ring

/-- **Light and matter bend the ways by their stress, and that is Einstein's equation.** On every way the integral of `h(w, w)`, for a metric `1 + h` with `h` a quadratic field; on it the even field of light `F`; and beside it a matter that presses on a way by `M(v, v) − ⅓ tr M`. The curvature of each of the 24 ways is what the two press on it exactly if `Ric − ½ R = M + c T`, with `T` the stress of light. -/
theorem light_and_matter {q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hq : ∀ a b c d, q a b c d = q b a c d) {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : ∀ μ ν, M μ ν = M ν μ) {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) (c : ℝ) :
    (∀ v ∈ ways, bend here (fun y w => ∫ s in (0 : ℝ)..1, quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) 0 v = (quad M v - (∑ μ, M μ μ) / 3) - c / 3 * lightLoad here (evenLight F) 0 v) ↔
      ∀ μ ν, RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) μ ν 0 - (if μ = ν then 1 / 2 * ∑ α, RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) α α 0 else 0) = M μ ν + c * lightStress F μ ν := by
  have w := ways_weak_einstein hq (T := Matrix.of fun μ ν => M μ ν + c * lightStress F μ ν) (fun μ ν => by simp only [Matrix.of_apply]; rw [hM μ ν, stress_symm F μ ν]) 1
  simp only [Matrix.of_apply, one_mul] at w
  rw [← w]
  refine forall₂_congr fun v hv => ?_
  rw [bend_is_wayCurv, light_presses hF 0 hv]
  have a : quad (Matrix.of fun μ ν => M μ ν + c * lightStress F μ ν) v = quad M v + c * quad (lightStress F) v := by
    simp only [quad, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have t : ∑ μ, (M μ μ + c * lightStress F μ μ) = ∑ μ, M μ μ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, stress_trace, mul_zero, add_zero]
  rw [a, t]
  constructor <;> intro h <;> linarith

/-- **Light bends the ways.** The equation of the lengths of `lengths_of_whole`, with the even field of light and without the electron, holds on the 24 ways of the site exactly if `Ric − ½ R = (3κ/2a) T`: Einstein's weak equation with the stress of light. The `κ` is the one of Maxwell's equation. -/
theorem light_curves {a κ : ℝ} (ha : a ≠ 0) {q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hq : ∀ a b c d, q a b c d = q b a c d) {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : ∀ μ ν, F μ ν = -F ν μ) :
    (∀ v ∈ ways, 2 * a * bend here (fun y w => ∫ s in (0 : ℝ)..1, quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) 0 v + κ * lightLoad here (evenLight F) 0 v = 0) ↔
      ∀ μ ν, RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) μ ν 0 - (if μ = ν then 1 / 2 * ∑ α, RH.GravityLaw.Linearised.linRicci 1 (bentMetric q) α α 0 else 0) = 3 * κ / (2 * a) * lightStress F μ ν := by
  have e := light_and_matter hq (M := 0) (fun _ _ => rfl) hF (3 * κ / (2 * a))
  simp only [Matrix.zero_apply, zero_add, Finset.sum_const_zero, zero_div, sub_zero] at e
  rw [← e]
  refine forall₂_congr fun v _ => ?_
  have z : quad (0 : Matrix (Fin 4) (Fin 4) ℝ) v = 0 := by simp [quad]
  rw [z]
  constructor
  · intro h; field_simp; linear_combination h
  · intro h; rw [h]; field_simp; ring

end RH.OneAction

#print axioms RH.OneAction.whole_flat
#print axioms RH.OneAction.sites_of_whole
#print axioms RH.OneAction.angles_of_whole
#print axioms RH.OneAction.lengths_of_whole
#print axioms RH.OneAction.charge_kept_in
#print axioms RH.OneAction.load_kept_in
#print axioms RH.OneAction.bend_pair
#print axioms RH.OneAction.light_is_stress
#print axioms RH.OneAction.light_curves
#print axioms RH.OneAction.light_and_matter
