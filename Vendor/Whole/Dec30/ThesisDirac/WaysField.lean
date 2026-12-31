import Vendor.Whole.Dec30.ThesisDirac.OpenWays

/-!
# The field on the ways: what flat space says to it, and how near it comes to Einstein's

Twenty-fifth file of the folder. The weights of `OpenWays.lean` under the action of `NearSites.lean`.

* **`ways_step`**: take all ways of the whole of space, closed on itself, as the roads of one network with one law. The action, the cost of a curvature, a load, the entropy to the old law and of it the share `K` to that law moved by each way, has one least, and it is a step of the heat equation for the field on every way.
* **`tensor_iff`**, **`tensor_rest`**: if the field on the ways is a tensor `H` and the load a tensor `T`, they rest exactly if each of the ten numbers obeys Poisson's equation, with a constant `Λ/2` on the diagonal, the place of Einstein's. **`closed_rest`**: in a closed space the loads must add up to a multiple of 1, so bodies at rest alone cannot rest there.
* **`flat_no_answer`**, `flat_no_answer'`: give the 24 ways any weights that are the same at all sites, times any factor for each site. Ollivier's curvature is then zero on every way.
* **`matter_and_light`**: weights that grow with the load of a body at rest change `1/E₀₀`, the pull on matter of small mass, by `M − q` and `E₁₁/E₀₀`, the speed of a wave without mass, by `2M/3`, where `q` is what is taken off all ways alike: `2/3` of the pull with one law for all of space, `4/3` with one law at every site (`einstein_factor`, `mean_load`). Einstein's theory, and what is measured at the sun, has `2`.
* **`cost_positive`**, **`light_share`**: a cost of a symmetric tensor that sets no direction apart is `2 h·h − c (tr h)²`, positive exactly for `c < 1/2`, and then light has less than `4/3` of the pull on matter. Einstein's action has `c = 1`, and exactly twice.

**What it teaches.** The tensor on the ways has the right source and moves all waves, and still it is not Einstein's field, whatever the positive cost: no cost that is positive and sets no direction apart can bend light as much as it is bent. (With the mass weighed with the volume of the site, and the load that goes with it, the bound is `4/3` as well: computed.) The `4/3` is the most, for one law at every site, where the trace has no part. Einstein's own cost is not positive, by the volume of the sites. It is the one that the freedom of coordinates leaves, and this action does not have that freedom. `FreeWays.lean` and `WaysEinstein.lean` take it from here: a curvature of the ways that has the freedom, whose cost is not positive, and with which light gets its 2.
**The curvature.** A field that is the same everywhere is only another way to measure flat space, and the curvature has nothing to say to it. In the network inside a site every field is pulled back (`NearSites.lean`, computed). That does not make the field on the ways long-ranged.

**Triviality check.** `ways_step` is `near_equation`, read for the whole of space. `flat_no_answer` is that all weight has to go one way on in the mean, and can do so exactly; for such lattices it is known (Chung and Yau, Ollivier). `matter_and_light` is `coframe_grows` for one tensor.
**Put in:** the share `K` and the strength of the load; in `ways_step` the curvature is any function. **The sign**: the one operator is the motion less the network, so the choice of `ψ̄` that makes the network's load an energy (`rest_sign`) makes the load of the ways count the other way, and their weights grow with it, which draws matter.
**Limits.** `1/E₀₀` is the energy only for a mass small against 1. The electron of this folder has the bare mass 5; for it the weights change how fast the phase turns and not how fast it falls off (`rest_weighed`, `rest_circle`).
**Computed, not in Lean:** on the slope of a wave the curvature of the ways answers in the first order of the slope, by `−0.67 k` and `−0.33 k` on two of the ways, and with the same sign for the wave and its negative; only at the crest does it go with `k²`. So it is no linear law. Whether a body has a long-ranged field at rest, once the curvature is counted, is open.

What is not here: Einstein's equation and the freedom of coordinates (`FreeWays.lean`, `WaysEinstein.lean`); the answer of the curvature to a slope as a theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.ChemicalPotential Filter Topology
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## The step of the whole of space -/

section Step

variable {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X]

/-- The law on all ways of a closed space on which they weigh alike. -/
def evenLaw (X : Type*) [Fintype X] (_ : X × ways) : ℝ := (Fintype.card (X × ways) : ℝ)⁻¹

theorem evenLaw_law : (∀ e, 0 ≤ evenLaw X e) ∧ ∑ e, evenLaw X e = 1 := by
  haveI : Nonempty ways := ⟨⟨![1, 1, 0, 0], by decide⟩⟩
  refine ⟨fun e => inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  simp only [evenLaw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- **The step of the ways of the whole space**, by the action that the network had: a cost of the curvature, the load of the matter, the entropy to the old law, and of it the share `K` to that law moved by each of the 24 ways. Its only least moves the field `ψ` on every way by a step of the heat equation, with the load and the curvature as sources. -/
theorem ways_step (d : (Fin 4 → ℤ) → X) {h : ℝ} (hh : 0 < h) (K : ℝ) {κ : X × ways → ℝ} (hk : ∀ e, 0 < 1 - h * κ e) (m : X × ways → ℝ) (ψ : X → ways → ℝ) :
    let new := bentLaw (evenLaw X) fun e => ψ e.1 e.2 + h * (K * spread d (fun y => ψ y e.2) e.1 + m e) - Real.log (1 - h * κ e)
    let A := nearAction h K κ m (bentLaw (evenLaw X) fun e => ψ e.1 e.2) ways fun w => bentLaw (evenLaw X) fun e => ψ (e.1 + d w) e.2
    IsLaw (evenLaw X) new ∧ ∀ x, IsLaw (evenLaw X) x → A new ≤ A x ∧ (A x = A new ↔ x = new) :=
  near_equation hh hk evenLaw_law.1 evenLaw_law.2 ways (fun e => ψ e.1 e.2) fun w e => ψ (e.1 + d w) e.2

end Step

/-- **A tensor on the ways, number by number.** If the field on every way is `v·H·v` and the load `v·T·v`, spread and load cancel on every way exactly if each of the ten numbers of `H` obeys Poisson's equation with the one of `T` as its source. -/
theorem tensor_iff {X : Type*} [AddCommGroup X] (d : (Fin 4 → ℤ) → X) (K c : ℝ) {H T : X → Matrix (Fin 4) (Fin 4) ℝ} (hH : ∀ x μ ν, H x μ ν = H x ν μ) (hT : ∀ x μ ν, T x μ ν = T x ν μ) (x : X) :
    (∀ v ∈ ways, K * spread d (fun y => quad (H y) v) x = -(c * quad (T x) v)) ↔ ∀ μ ν, K * spread d (fun y => H y μ ν) x = -(c * T x μ ν) := by
  have e : ∀ v, K * spread d (fun y => quad (H y) v) x + c * quad (T x) v = quad (Matrix.of fun μ ν => K * spread d (fun y => H y μ ν) x + c * T x μ ν) v := fun v => by
    simp only [quad, spread, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun w _ => by ring
    · exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  constructor
  · intro h μ ν
    have z := quad_inj (H := Matrix.of fun μ ν => K * spread d (fun y => H y μ ν) x + c * T x μ ν) (fun μ ν => by simp only [Matrix.of_apply, hT x μ ν]; congr 2; exact congrArg (fun f => spread d f x) (funext fun y => hH y μ ν)) fun v hv => by rw [← e, h v hv]; ring
    have := congrFun (congrFun z μ) ν
    simp only [Matrix.of_apply, Matrix.zero_apply] at this; linarith
  · intro h v _
    have := e v
    rw [show (Matrix.of fun μ ν => K * spread d (fun y => H y μ ν) x + c * T x μ ν) = 0 from by ext μ ν; simp only [Matrix.of_apply, Matrix.zero_apply, h μ ν]; ring] at this
    have z : quad (0 : Matrix (Fin 4) (Fin 4) ℝ) v = 0 := by simp [quad]
    linarith

theorem quad_add (A B : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℤ) : quad (A + B) v = quad A v + quad B v := by
  simp only [quad, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem quad_smul_one (c : ℝ) : ∀ v ∈ ways, quad (c • 1) v = 2 * c := by
  have h : ∀ v ∈ ways, ∑ i, v i * v i = 2 := by decide +kernel
  intro v hv
  have r : ∑ i, (v i : ℝ) * v i = 2 := by exact_mod_cast h v hv
  have e : quad (c • 1) v = c * ∑ i, (v i : ℝ) * v i := by
    simp only [quad, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  rw [e, r]; ring

/-- **At rest there is room for a constant.** The ways rest when spread and load add up to one number `Λ` on all of them (`near_rest`, with no cost of curvature). For a tensor that is Poisson's equation with `Λ/2` on the diagonal, the place of Einstein's constant. -/
theorem tensor_rest {X : Type*} [AddCommGroup X] (d : (Fin 4 → ℤ) → X) (K c Λ : ℝ) {H T : X → Matrix (Fin 4) (Fin 4) ℝ} (hH : ∀ x μ ν, H x μ ν = H x ν μ) (hT : ∀ x μ ν, T x μ ν = T x ν μ) (x : X) :
    (∀ v ∈ ways, K * spread d (fun y => quad (H y) v) x + c * quad (T x) v = Λ) ↔ ∀ μ ν, K * spread d (fun y => H y μ ν) x + c * T x μ ν = if μ = ν then Λ / 2 else 0 := by
  have t := tensor_iff d K 1 (H := H) (T := fun x => c • T x + (-(Λ / 2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) hH (fun x μ ν => by simp [hT x μ ν, Matrix.one_apply, eq_comm]) x
  have q : ∀ v ∈ ways, quad (c • T x + (-(Λ / 2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v = c * quad (T x) v - Λ := fun v hv => by
    rw [quad_add, quad_smul_one _ v hv]
    have : quad (c • T x) v = c * quad (T x) v := by simp only [quad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  constructor
  · intro h μ ν
    have := t.1 (fun v hv => by rw [q v hv]; linarith [h v hv]) μ ν
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    split_ifs at this ⊢ <;> linarith
  · intro h v hv
    have := t.2 (fun μ ν => by
      have := h μ ν
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs at this ⊢ <;> linarith) v hv
    rw [q v hv] at this; linarith

/-- **In a closed space only matter that presses alike in all directions can rest.** On a finite lattice closed on itself the loads, summed over space, have to be a multiple of 1. A body at rest, `diag(M, 0, 0, 0)`, does not do it. -/
theorem closed_rest {X : Type*} [AddCommGroup X] [Fintype X] {d : (Fin 4 → ℤ) → X} (hd : ∀ v, d (-v) = -d v) {K c Λ : ℝ} {H T : X → Matrix (Fin 4) (Fin 4) ℝ} (hH : ∀ x μ ν, H x μ ν = H x ν μ) (hT : ∀ x μ ν, T x μ ν = T x ν μ)
    (h : ∀ x, ∀ v ∈ ways, K * spread d (fun y => quad (H y) v) x + c * quad (T x) v = Λ) (μ ν : Fin 4) : c * ∑ x, T x μ ν = if μ = ν then Fintype.card X * (Λ / 2) else 0 := by
  have e : ∀ x, K * spread d (fun y => H y μ ν) x = -(c * T x μ ν - if μ = ν then Λ / 2 else 0) := fun x => by linarith [(tensor_rest d K c Λ hH hT x).1 (h x) μ ν]
  have := closed_space hd e
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  split_ifs at this ⊢ <;> linarith

/-! ## Flat space does not pull the field back -/

section Flat

/-- `v·w/2`, for a way `v`. -/
def onward (v w : Fin 4 → ℤ) : ℝ := (∑ i, (v i : ℝ) * w i) / 2

theorem onward_add (v a b : Fin 4 → ℤ) : onward v (a + b) = onward v a + onward v b := by
  simp only [onward, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]; ring

theorem onward_ways : ∀ v ∈ ways, ∀ w ∈ ways, onward v w ≤ 1 := by
  have h : ∀ v ∈ ways, ∀ w ∈ ways, ∑ i, v i * w i ≤ 2 := by decide +kernel
  intro v hv w hw
  have : (∑ i, (v i : ℝ) * w i) ≤ 2 := by exact_mod_cast h v hv w hw
  unfold onward; linarith

theorem onward_self : ∀ v ∈ ways, onward v v = 1 := by
  have h : ∀ v ∈ ways, ∑ i, v i * v i = 2 := by decide +kernel
  intro v hv
  have : (∑ i, (v i : ℝ) * v i) = 2 := by exact_mod_cast h v hv
  unfold onward; linarith

/-- In `n` hops no more than `n` is gained toward a way. So the number of hops is a length as `flat_no_answer` asks for. -/
theorem hops_len {v : Fin 4 → ℤ} (hv : v ∈ ways) (l : List (Fin 4 → ℤ)) (hl : ∀ w ∈ l, w ∈ ways) : onward v l.sum ≤ l.length := by
  induction l with
  | nil => simp [onward]
  | cons w l ih =>
    rw [List.sum_cons, onward_add, List.length_cons]; push_cast
    linarith [onward_ways v hv w (hl w (by simp)), ih fun u hu => hl u (by simp [hu])]

/-- The greatest gain toward any way: a length on the lattice, at most the number of hops (`hops_len`). -/
def waysLen (w : Fin 4 → ℤ) : ℝ := ways.sup' ⟨![1, 1, 0, 0], by decide⟩ fun v => onward v w

theorem waysLen_way : ∀ w ∈ ways, waysLen w = 1 := fun w hw =>
  le_antisymm (Finset.sup'_le _ _ fun v hv => onward_ways v hv w hw) (by rw [← onward_self w hw]; exact Finset.le_sup' (fun v => onward v w) hw)

theorem onward_le_len {v : Fin 4 → ℤ} (hv : v ∈ ways) (w : Fin 4 → ℤ) : onward v w ≤ waysLen w := Finset.le_sup' (fun v => onward v w) hv

/-- The chances to go from site to site over the ways, with the same weights `ω` everywhere, on a finite piece `B` of the lattice. A factor `f` for the site as a whole falls out of them (`flatStep_site`). -/
def flatStep (B : Finset (Fin 4 → ℤ)) (ω : (Fin 4 → ℤ) → ℝ) (i j : B) : ℝ := if j.1 - i.1 ∈ ways then ω (j.1 - i.1) / ∑ w ∈ ways, ω w else 0

theorem flatStep_site (B : Finset (Fin 4 → ℤ)) (ω : (Fin 4 → ℤ) → ℝ) {f : (Fin 4 → ℤ) → ℝ} (hf : ∀ x, 0 < f x) (i j : B) : (if j.1 - i.1 ∈ ways then f i.1 * ω (j.1 - i.1) / ∑ w ∈ ways, f i.1 * ω w else 0) = flatStep B ω i j := by
  rw [flatStep]; congr 1; rw [← Finset.mul_sum, mul_div_mul_left _ _ (hf _).ne']

theorem flat_row {B : Finset (Fin 4 → ℤ)} (ω : (Fin 4 → ℤ) → ℝ) (i : B) (hB : ∀ w ∈ ways, i.1 + w ∈ B) (g : (Fin 4 → ℤ) → ℝ) : ∑ j : B, flatStep B ω i j * g j.1 = (∑ w ∈ ways, ω w * g (i.1 + w)) / ∑ w ∈ ways, ω w := by
  have a : ∑ j : B, flatStep B ω i j * g j.1 = ∑ j ∈ B, if j - i.1 ∈ ways then ω (j - i.1) / (∑ w ∈ ways, ω w) * g j else 0 := by
    rw [← Finset.sum_coe_sort B]; exact Finset.sum_congr rfl fun j _ => by rw [flatStep, ite_mul, zero_mul]
  rw [a, ← Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_nbij' (fun j => j - i.1) (fun w => i.1 + w) (fun j hj => (Finset.mem_filter.1 hj).2) (fun w hw => Finset.mem_filter.2 ⟨hB w hw, by rwa [add_sub_cancel_left]⟩) (fun j _ => add_sub_cancel _ _) (fun w _ => add_sub_cancel_left _ _) fun j _ => ?_
  rw [add_sub_cancel]; ring

/-- **Flat space does not answer.** Let the 24 ways have any weights that are the same at all sites, times any factor for each site (`flatStep_site`). Then Ollivier's curvature is zero on every way, for every distance that is 1 on the ways and at least the gain toward them, as `waysLen` and the number of hops are. So a field that is the same everywhere costs no curvature. (For lattices like this it is known: Chung and Yau's Ricci-flat graphs, Ollivier.) -/
theorem flat_no_answer {B : Finset (Fin 4 → ℤ)} {ω : (Fin 4 → ℤ) → ℝ} (hω : ∀ w ∈ ways, 0 ≤ ω w) (hΩ : 0 < ∑ w ∈ ways, ω w) {D : (Fin 4 → ℤ) → ℝ} (D1 : ∀ w ∈ ways, D w = 1) {x v : Fin 4 → ℤ} (hv : v ∈ ways) (DL : ∀ i ∈ B, ∀ j ∈ B, onward v (j - i) ≤ D (j - i))
    (hx : x ∈ B) (hy : x + v ∈ B) (hB : ∀ w ∈ ways, x + w ∈ B) (hB' : ∀ w ∈ ways, x + v + w ∈ B) :
    ollivier (fun i j : B => D (j.1 - i.1)) (flatStep B ω) ⟨x, hx⟩ ⟨x + v, hy⟩ = 0 := by
  set a : B := ⟨x, hx⟩ with ha
  set b : B := ⟨x + v, hy⟩ with hb
  have v0 : v ≠ 0 := fun h => by have : ∀ w ∈ ways, w ≠ 0 := by decide +kernel
                                 exact this v hv h
  have ne : a ≠ b := fun h => v0 (by have := congrArg Subtype.val h; simpa [ha, hb] using this)
  have dv : D (b.1 - a.1) = 1 := by show D (x + v - x) = 1; rw [add_sub_cancel_left, D1 v hv]
  have rowa := flat_row ω a hB; have rowb := flat_row ω b hB'
  have nn : ∀ i j, 0 ≤ flatStep B ω i j := fun i j => by unfold flatStep; split_ifs with h; exacts [div_nonneg (hω _ h) hΩ.le, le_rfl]
  have one : ∑ i : B, flatStep B ω a i = 1 := by have := rowa fun _ => 1; simp only [mul_one] at this; rw [this, div_self hΩ.ne']
  -- carry everything one way on: it costs 1
  have into : ∀ i : B, flatStep B ω a i ≠ 0 → i.1 + v ∈ B := fun i hi => by
    have h : i.1 - x ∈ ways := by by_contra h; exact hi (by rw [flatStep, if_neg h])
    have := hB' _ h; rwa [show x + v + (i.1 - x) = i.1 + v by abel] at this
  have mem : (1 : ℝ) ∈ {c | ∃ T, IsPlan T (flatStep B ω a) (flatStep B ω b) ∧ ∑ i, ∑ j, T i j * D (j.1 - i.1) = c} := by
    refine ⟨fun i j => if j.1 = i.1 + v then flatStep B ω a i else 0, ⟨fun i j => by split_ifs; exacts [nn _ _, le_rfl], fun i => ?_, fun j => ?_⟩, ?_⟩
    · by_cases h0 : flatStep B ω a i = 0
      · simp [h0]
      · rw [Finset.sum_eq_single (⟨i.1 + v, into i h0⟩ : B) (fun j _ hj => if_neg fun h => hj (Subtype.ext h)) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    · by_cases hj : j.1 - v ∈ B
      · rw [Finset.sum_eq_single (⟨j.1 - v, hj⟩ : B) (fun i _ hi => if_neg fun h => hi (Subtype.ext (show i.1 = j.1 - v by rw [h, add_sub_cancel_right]))) (fun h => absurd (Finset.mem_univ _) h), if_pos (show j.1 = j.1 - v + v by rw [sub_add_cancel])]
        simp only [flatStep, ha, hb]; rw [show j.1 - v - x = j.1 - (x + v) by abel]
      · rw [Finset.sum_eq_zero fun i _ => if_neg fun h => hj (by rw [h, add_sub_cancel_right]; exact i.2)]
        refine (if_neg fun h => hj ?_).symm
        have := hB _ h; rwa [show x + (j.1 - b.1) = j.1 - v by simp only [hb]; abel] at this
    · have : ∀ i : B, ∑ j : B, (if j.1 = i.1 + v then flatStep B ω a i else 0) * D (j.1 - i.1) = flatStep B ω a i := fun i => by
        by_cases h0 : flatStep B ω a i = 0
        · simp [h0]
        · rw [Finset.sum_eq_single (⟨i.1 + v, into i h0⟩ : B) (fun j _ hj => by rw [if_neg fun h => hj (Subtype.ext h), zero_mul]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          rw [add_sub_cancel_left, D1 v hv, mul_one]
      rw [Finset.sum_congr rfl fun i _ => this i, one]
  -- and nothing is cheaper, since all has to go one way on in the mean
  have low : ∀ c ∈ {c | ∃ T, IsPlan T (flatStep B ω a) (flatStep B ω b) ∧ ∑ i, ∑ j, T i j * D (j.1 - i.1) = c}, (1 : ℝ) ≤ c := by
    rintro c ⟨T, hT, rfl⟩
    have g1 : ∑ i, ∑ j, T i j * onward v (j.1 - i.1) ≤ ∑ i, ∑ j, T i j * D (j.1 - i.1) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (DL i.1 i.2 j.1 j.2) (hT.nonneg i j)
    have t : ∀ i j : B, onward v (j.1 - i.1) = onward v j.1 - onward v i.1 := fun i j => by have := onward_add v (j.1 - i.1) i.1; rw [sub_add_cancel] at this; linarith
    have g2 : ∑ i, ∑ j, T i j * onward v (j.1 - i.1) = ∑ j, flatStep B ω b j * onward v j.1 - ∑ i, flatStep B ω a i * onward v i.1 := by
      simp only [t, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hT.snd]
      · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hT.fst]
    have g3 : ∑ w ∈ ways, ω w * onward v (x + v + w) - ∑ w ∈ ways, ω w * onward v (x + w) = ∑ w ∈ ways, ω w := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by rw [onward_add, onward_add, onward_add, onward_self v hv]; ring
    rw [g2, rowb, rowa, ← sub_div] at g1
    show 1 ≤ _
    have g3' : (∑ w ∈ ways, ω w * onward v (b.1 + w)) - ∑ w ∈ ways, ω w * onward v (a.1 + w) = ∑ w ∈ ways, ω w := g3
    rw [g3', div_self hΩ.ne'] at g1; exact g1
  have W : W1 (fun i j : B => D (j.1 - i.1)) (flatStep B ω a) (flatStep B ω b) = 1 := le_antisymm (csInf_le ⟨1, low⟩ mem) (le_csInf ⟨1, mem⟩ low)
  rw [ollivier, if_neg ne, W, dv]; norm_num

/-- The same with the length `waysLen`: there is nothing to ask of the distance. -/
theorem flat_no_answer' {B : Finset (Fin 4 → ℤ)} {ω : (Fin 4 → ℤ) → ℝ} (hω : ∀ w ∈ ways, 0 ≤ ω w) (hΩ : 0 < ∑ w ∈ ways, ω w) {x v : Fin 4 → ℤ} (hv : v ∈ ways) (hx : x ∈ B) (hy : x + v ∈ B) (hB : ∀ w ∈ ways, x + w ∈ B) (hB' : ∀ w ∈ ways, x + v + w ∈ B) :
    ollivier (fun i j : B => waysLen (j.1 - i.1)) (flatStep B ω) ⟨x, hx⟩ ⟨x + v, hy⟩ = 0 :=
  flat_no_answer hω hΩ waysLen_way hv (fun _ _ _ _ => onward_le_len hv _) hx hy hB hB'

end Flat

/-! ## Light and matter near a heavy body -/

section Bend

/-- Weights that grow with the load, with `q` taken off all of them: `δE = (tr T + T + Tᵀ)/3 − q`. -/
theorem coframe_grows (T : Matrix (Fin 4) (Fin 4) ℝ) (q : ℝ) (μ ν : Fin 4) : HasDerivAt (fun t : ℝ => coframe (fun v => Real.exp (t * (quad T v - q))) μ ν) (((if μ = ν then ∑ α, T α α else 0) + T μ ν + T ν μ) / 3 - if μ = ν then q else 0) 0 := by
  have d : ∀ v ∈ ways, HasDerivAt (fun t : ℝ => Real.exp (t * (quad T v - q)) * ((v μ : ℝ) * v ν)) (quad T v * ((v μ : ℝ) * v ν) - q * ((v μ : ℝ) * v ν)) 0 := fun v _ => by
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const (quad T v - q)).exp).mul_const _).congr_deriv ?_; simp; ring
  refine ((HasDerivAt.fun_sum d).const_mul (1 / 12)).congr_deriv ?_
  have p : ∑ v ∈ ways, ((v μ : ℝ) * v ν) = if μ = ν then 12 else 0 := by exact_mod_cast ways_pair μ ν
  rw [Finset.sum_sub_distrib, quad_moment, ← Finset.mul_sum, p]; split_ifs <;> ring

/-- The stress tensor of a body at rest. -/
def bodyT (M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![M, 0, 0, 0]

/-- **What a body at rest does to the coframe.** Let the weights of the ways grow with its load, and let `q` be taken off all ways alike. `1/E₀₀`, by which the mass of a wave at rest is multiplied (`rest_weighed`) and with it its energy if the mass is small, falls by `M − q`; `E₁₁/E₀₀`, the speed of a wave without mass (`cone_is_coframe`), falls by `2M/3`, whatever `q` is. -/
theorem matter_and_light (M q : ℝ) : HasDerivAt (fun t : ℝ => (coframe (fun v => Real.exp (t * (quad (bodyT M) v - q))) 0 0)⁻¹) (-(M - q)) 0 ∧
    HasDerivAt (fun t : ℝ => coframe (fun v => Real.exp (t * (quad (bodyT M) v - q))) 1 1 / coframe (fun v => Real.exp (t * (quad (bodyT M) v - q))) 0 0) (-(2 * M / 3)) 0 := by
  have a := coframe_grows (bodyT M) q 0 0; have b := coframe_grows (bodyT M) q 1 1
  have tr : ∑ α, bodyT M α α = M := by simp [bodyT, Fin.sum_univ_four]
  have t0 : bodyT M 0 0 = M := by simp [bodyT]
  have t1 : bodyT M 1 1 = 0 := by simp [bodyT]
  rw [if_pos rfl, if_pos rfl, tr, t0] at a; rw [if_pos rfl, if_pos rfl, tr, t1] at b
  have z : ∀ μ, coframe (fun v => Real.exp (0 * (quad (bodyT M) v - q))) μ μ = 1 := fun μ => by
    have := coframe_one μ μ; rw [if_pos rfl] at this; simpa using this
  constructor
  · refine (a.fun_inv (by rw [z]; norm_num)).congr_deriv ?_; rw [z]; ring
  · refine (b.fun_div a (by rw [z]; norm_num)).congr_deriv ?_; rw [z, z]; ring

/-- Waves without mass are slowed twice as much as matter is drawn, as in Einstein's theory, exactly if `2M/3` is taken off all ways. One law for the whole of space takes off nothing, and gives `2/3`; one law at every site takes off the mean, `M/2`, and gives `4/3`. -/
theorem einstein_factor {M q : ℝ} : 2 * M / 3 = 2 * (M - q) ↔ q = 2 * M / 3 := by constructor <;> intro h <;> linarith

/-- The tensor `h` that rests under the cost `h·h − (c/2)(tr h)²` with the load `T`. -/
def costField (c : ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • (T + (c * T.trace / (2 - 4 * c)) • 1)

/-- It does: `2h − c (tr h) 1 = T`. -/
theorem costField_rests {c : ℝ} (hc : c ≠ 1 / 2) (T : Matrix (Fin 4) (Fin 4) ℝ) : (2 : ℝ) • costField c T - (c * (costField c T).trace) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = T := by
  have n : 2 - 4 * c ≠ 0 := fun h => hc (by linarith)
  have tr : (costField c T).trace = T.trace / (2 - 4 * c) := by
    simp only [costField, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hr : (2 - 4 * c) * (2 - 4 * c)⁻¹ = 1 := mul_inv_cancel₀ n
    simp only [div_eq_mul_inv]; push_cast; linear_combination (-(T.trace / 2)) * hr
  rw [tr, costField, smul_smul]; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]; ring

/-- **Which costs are positive.** A cost of a symmetric tensor that sets no direction apart is `2 h·h − c (tr h)²`, up to a factor. It is positive exactly for `c < 1/2`. Einstein's action, in the gauge in which it has this form, has `c = 1`. -/
theorem cost_positive {c : ℝ} : (∀ h : Matrix (Fin 4) (Fin 4) ℝ, h ≠ 0 → 0 < 2 * ∑ μ, ∑ ν, h μ ν ^ 2 - c * (∑ μ, h μ μ) ^ 2) ↔ c < 1 / 2 := by
  constructor
  · intro H
    have := H 1 one_ne_zero
    simp [Matrix.one_apply, Fin.sum_univ_four] at this; linarith
  · intro hc h hne
    have pos : 0 < ∑ μ, ∑ ν, h μ ν ^ 2 := by
      obtain ⟨i, j, hij⟩ : ∃ i j, h i j ≠ 0 := by by_contra hn; exact hne (by ext i j; exact not_not.1 fun h => hn ⟨i, j, h⟩)
      exact Finset.sum_pos' (fun μ _ => Finset.sum_nonneg fun ν _ => sq_nonneg _) ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun ν _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩⟩
    have diag : ∑ μ, h μ μ ^ 2 ≤ ∑ μ, ∑ ν, h μ ν ^ 2 := Finset.sum_le_sum fun μ _ => Finset.single_le_sum (f := fun ν => h μ ν ^ 2) (fun ν _ => sq_nonneg _) (Finset.mem_univ μ)
    have cs : (∑ μ, h μ μ) ^ 2 ≤ 4 * ∑ μ, h μ μ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ)) fun μ => h μ μ
      simpa using this
    have t0 := sq_nonneg (∑ μ, h μ μ)
    rcases le_or_gt c 0 with c0 | c0
    · nlinarith
    · nlinarith

/-- **No positive cost gives light more than `4/3` of the pull on matter.** Let a body at rest, `M > 0`, make the tensor that rests under the cost with `c`. If the cost is positive, `c < 1/2`, then `h₀₀ > 0`, so other matter is drawn, and light is slowed, by `h₀₀ − h₁₁`, less than `4/3` as much. With Einstein's `c = 1` it is exactly twice. -/
theorem light_share {M : ℝ} (hM : 0 < M) : (∀ c : ℝ, c < 1 / 2 → 0 < costField c (bodyT M) 0 0 ∧ costField c (bodyT M) 0 0 - costField c (bodyT M) 1 1 < 4 / 3 * costField c (bodyT M) 0 0) ∧
    costField 1 (bodyT M) 0 0 - costField 1 (bodyT M) 1 1 = 2 * costField 1 (bodyT M) 0 0 := by
  have tr : (bodyT M).trace = M := by simp [bodyT, Matrix.trace, Fin.sum_univ_four]
  have h0 : ∀ c, costField c (bodyT M) 0 0 = 1 / 2 * (M + c * M / (2 - 4 * c)) := fun c => by rw [costField, tr]; simp [bodyT]
  have h1 : ∀ c, costField c (bodyT M) 1 1 = 1 / 2 * (c * M / (2 - 4 * c)) := fun c => by rw [costField, tr]; simp [bodyT]
  refine ⟨fun c hc => ?_, by rw [h0, h1]; norm_num; ring⟩
  have n : 0 < 1 - 2 * c := by linarith
  have e : c * M / (2 - 4 * c) = M / 4 * (1 / (1 - 2 * c)) - M / 4 := by
    rw [show 2 - 4 * c = 2 * (1 - 2 * c) by ring]
    have hr : (1 - 2 * c) * (1 - 2 * c)⁻¹ = 1 := mul_inv_cancel₀ n.ne'
    rw [one_div, div_eq_mul_inv, mul_inv]; linear_combination (-(M / 4)) * hr
  have p : 0 < M * (1 / (1 - 2 * c)) := mul_pos hM (one_div_pos.2 n)
  rw [h0, h1, e]
  constructor <;> linarith

theorem mean_load (M : ℝ) : (∑ v ∈ ways, quad (bodyT M) v) / 24 = M / 2 := by
  have e : ∀ v, quad (bodyT M) v = M * ((v 0 : ℝ) * v 0) := fun v => by simp [quad, bodyT, Fin.sum_univ_four, Matrix.diagonal]
  have p : ∑ v ∈ ways, ((v 0 : ℝ) * v 0) = 12 := by have := ways_pair 0 0; rw [if_pos rfl] at this; exact_mod_cast this
  rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.mul_sum, p]; ring

end Bend

end RH.ThesisDirac
