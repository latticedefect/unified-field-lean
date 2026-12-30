import Vendor.Whole.Dec30.ThesisDirac.OpenWays

/-!
# The field on the ways: nothing pulls it back, and how near it comes to Einstein's

Twenty-fifth file of the folder. The weights of `OpenWays.lean` under the action of `NearSites.lean`.

* **`ways_step`**: take all ways of the whole of space, closed on itself, as the roads of one network with one law. The action of the network, the cost of curvature, the load, the entropy to the old law and of it the share `K` to that law moved by each way, has one least, and it is a step of the heat equation for the field on every way.
* **`tensor_iff`**: if the field on the ways is a tensor `H` and the load a tensor `T`, it rests exactly if each of the ten numbers of `H` obeys Poisson's equation with that of `T` as its source.
* **`flat_no_answer`**: give the 24 ways any weights that are the same at all sites. Ollivier's curvature is then zero on every way, for the number of hops as the distance (`hops_len`). So the curvature does not answer a field that is the same everywhere.
* **`matter_and_light`**: near a body at rest of mass `M`, with weights that grow with its load, other matter has less energy, by `M − q`, and light is slower, by `2M/3`, where `q` is what is taken off all ways alike. **`einstein_factor`**: light is slowed twice as much as matter is drawn, as in Einstein's theory, exactly if `q = 2M/3`. `mean_load`: the mean of the load is `M/2`.

**What it teaches.** Inside the network the curvature pulls every field back and gives it a range (`NearSites.lean`, computed). On the ways a field that is the same everywhere is only another way to measure flat space, and the curvature has nothing to say to it. So the field on the ways has no pull back, and it is long-ranged. That is the difference between the two, and it is the one that gravity needs: it is made by all energy, felt by all, light too, and has no range.
**And it is not Einstein's equation.** The tensor is right but for its trace. One law for the whole of space gives light `2/3` of the pull on matter, one law at every site `4/3`; Einstein's theory and what is measured at the sun have `2`. The place of the fault is `quad_norm`: the entropy, being positive, counts the trace with `+(tr H)²`, and Einstein's action has `−(tr h)²` against the same `2 h·h`. No positive cost can give that sign.

**Triviality check.** `ways_step` is `near_equation`, read for the whole of space. `flat_no_answer` is that all weight has to go one way on in the mean, and can do so exactly. `matter_and_light` is `coframe_grows` for one tensor.
**Put in:** the share `K` and the strength of the load. **The sign**: the one operator is the motion less the network, so the sign that makes the network's load count as an energy (`rest_sign`) makes the load of the ways count the other way, and their weights grow with it; for matter at rest it draws other matter. That is said for the electron at rest that shrinks in time, as before.
**Computed, not in Lean:** for long waves on the ways the answer of the curvature goes with the square of the momentum, `−0.25 k²` and `−0.08 k²` on two of the ways, so it spreads the field further and pulls nothing back.

What is not here: Einstein's equation; the trace; the answer of the curvature to waves as a theorem; two bodies that move.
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

/-- **A tensor on the ways obeys Poisson's equation exactly if its load does.** If the field on every way is `v·H·v` and the load `v·T·v`, the ways rest exactly if each of the ten numbers of `H` has the one of `T` as its source. -/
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

/-- The chances to go from site to site over the ways, with the same weights `ω` everywhere, on a finite piece `B` of the lattice. -/
def flatStep (B : Finset (Fin 4 → ℤ)) (ω : (Fin 4 → ℤ) → ℝ) (i j : B) : ℝ := if j.1 - i.1 ∈ ways then ω (j.1 - i.1) / ∑ w ∈ ways, ω w else 0

theorem flat_row {B : Finset (Fin 4 → ℤ)} (ω : (Fin 4 → ℤ) → ℝ) (i : B) (hB : ∀ w ∈ ways, i.1 + w ∈ B) (g : (Fin 4 → ℤ) → ℝ) : ∑ j : B, flatStep B ω i j * g j.1 = (∑ w ∈ ways, ω w * g (i.1 + w)) / ∑ w ∈ ways, ω w := by
  have a : ∑ j : B, flatStep B ω i j * g j.1 = ∑ j ∈ B, if j - i.1 ∈ ways then ω (j - i.1) / (∑ w ∈ ways, ω w) * g j else 0 := by
    rw [← Finset.sum_coe_sort B]; exact Finset.sum_congr rfl fun j _ => by rw [flatStep, ite_mul, zero_mul]
  rw [a, ← Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_nbij' (fun j => j - i.1) (fun w => i.1 + w) (fun j hj => (Finset.mem_filter.1 hj).2) (fun w hw => Finset.mem_filter.2 ⟨hB w hw, by rwa [add_sub_cancel_left]⟩) (fun j _ => add_sub_cancel _ _) (fun w _ => add_sub_cancel_left _ _) fun j _ => ?_
  rw [add_sub_cancel]; ring

/-- **Flat space does not answer.** Let the 24 ways have any weights that are the same at all sites. Then Ollivier's curvature is zero on every way, for the number of hops as the distance. So a field on the ways that is the same everywhere costs no curvature and is not pulled back, whatever it is: in the network inside a cell every field is. -/
theorem flat_no_answer {B : Finset (Fin 4 → ℤ)} {ω : (Fin 4 → ℤ) → ℝ} (hω : ∀ w ∈ ways, 0 ≤ ω w) (hΩ : 0 < ∑ w ∈ ways, ω w) {D : (Fin 4 → ℤ) → ℝ} (D1 : ∀ w ∈ ways, D w = 1) (DL : ∀ v ∈ ways, ∀ w, onward v w ≤ D w)
    {x v : Fin 4 → ℤ} (hv : v ∈ ways) (hx : x ∈ B) (hy : x + v ∈ B) (hB : ∀ w ∈ ways, x + w ∈ B) (hB' : ∀ w ∈ ways, x + v + w ∈ B) :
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
    have g1 : ∑ i, ∑ j, T i j * onward v (j.1 - i.1) ≤ ∑ i, ∑ j, T i j * D (j.1 - i.1) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (DL v hv _) (hT.nonneg i j)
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

/-- **What a body at rest does to matter and to light.** Let the weights of the ways grow with its load, and let `q` be taken off all ways alike. The energy `1/E₀₀` of other matter at rest falls by `M − q`; the speed of light, `E₁₁/E₀₀`, falls by `2M/3`, whatever `q` is. -/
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

/-- **Einstein's factor.** Light is slowed twice as much as matter is drawn, as in Einstein's theory, exactly if `2M/3` is taken off all ways. One law for the whole of space takes off nothing, and light has `2/3` of the pull on matter; one law at every site takes off the mean, `M/2`, and it has `4/3`. -/
theorem einstein_factor {M q : ℝ} : 2 * M / 3 = 2 * (M - q) ↔ q = 2 * M / 3 := by constructor <;> intro h <;> linarith

theorem mean_load (M : ℝ) : (∑ v ∈ ways, quad (bodyT M) v) / 24 = M / 2 := by
  have e : ∀ v, quad (bodyT M) v = M * ((v 0 : ℝ) * v 0) := fun v => by simp [quad, bodyT, Fin.sum_univ_four, Matrix.diagonal]
  have p : ∑ v ∈ ways, ((v 0 : ℝ) * v 0) = 12 := by have := ways_pair 0 0; rw [if_pos rfl] at this; exact_mod_cast this
  rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.mul_sum, p]; ring

end Bend

end RH.ThesisDirac
