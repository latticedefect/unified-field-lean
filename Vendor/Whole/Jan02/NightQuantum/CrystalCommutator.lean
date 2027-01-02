import Vendor.Whole.Jan01.SchrodingerJoin.Free

/-!
# Heisenberg's rule on the crystal: exact for light, and for no other plane wave

**Tom's sentence** (derivation chain, T.9c.7): "On lattice: `[x̂, p̂] = ia × (ℏ/a) = iℏ` (exact!). The commutator is BUILT INTO the lattice structure. No additional postulate needed."

**Corrected.** The crystal does build a commutator, from its twelve neighbours, and no postulate is needed for it. But it is `iħ` times the mean of the wave over the neighbours, each pair of directions with its own weights, and not `iħ` times the wave. It is exactly `iħ` on a plane wave **only** if the wave is the same at every place of the crystal. Light is that wave, and among the plane waves it is the only one.

* `mom`: the momentum of the crystal along the axis `j`: the difference of the wave across the twelve neighbours `nb v` of `RH.ThesisCh10.Continuum`, over `8a`.
* **`crystal_commutator`**: `[xᵢ, pⱼ] f (x) = (iħ/8) Σ_v vᵢ vⱼ f(x + a v)`, for every function `f`. The left side has `a` in it twice and the right side only in the places of the neighbours.
* `moment`: `Σ_v vᵢ vⱼ = 8 δᵢⱼ`, read off `RH.SchrodingerJoin.twelve`, the crystal's second derivatives, at the function `xᵢ xⱼ`.
* **`light_has_heisenberg`**: if `f` is the same at `x` and at its twelve neighbours, `[xᵢ, pⱼ] f (x) = iħ δᵢⱼ f(x)`.
* **`heisenberg_iff_light`**: for the plane wave `e^{ik·x}` the rule holds for all axes exactly if all twelve phases `e^{iak·v}` are 1, that is, exactly if the wave is the same at every place (`same_iff`).
* `slope_has_heisenberg`: among all functions it is not the only one: on a function that grows evenly, `f(x) = x_l`, the rule is exact too, because the neighbours come in opposite pairs. So the word "plane" cannot be left out.
* **`no_finite_heisenberg`**: and on a finite number of states no two matrices have `XP − PX = c` with `c ≠ 0`. So in a finite box the rule holds for no choice of the two.

**What it teaches.** The rule of the quantum is a statement about long waves. What falls short of `iħ` is the same thing that makes a wave cost energy on the crystal, the phase from one place to the next; light has neither.

**What it is not.** `mom` is one choice of momentum on the crystal, the symmetric one, and it is put in. That the wave goes over into Schrödinger's as `a → 0` is `RH.SchrodingerJoin.hop_to_schrodinger`.

**Triviality check.** `crystal_commutator` is one line for each neighbour. The content is the exact form and the converse in `heisenberg_iff_light`: twelve phases whose sum is 12 are all 1. `no_finite_heisenberg` is the trace (Mathlib: `Matrix.trace_mul_comm`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.CrystalCommutator

open Finset Matrix Complex RH.SchrodingerJoin RH.ThesisCh10.Continuum

/-- The place along the axis `i`, as an operator. -/
def place (i : Fin 3) (f : K → ℂ) (x : K) : ℂ := (x i : ℂ) * f x

/-- **The momentum of the crystal** along the axis `j`, at the spacing `a`: the difference across the twelve neighbours. -/
def mom (ħ a : ℝ) (j : Fin 3) (f : K → ℂ) (x : K) : ℂ := (ħ : ℂ) / (8 * a * I) * ∑ v, (nb v j : ℂ) * f (x + a • nb v)

/-- **The commutator of the crystal**: `iħ` times the wave at the neighbours, with the weights `vᵢ vⱼ / 8`. -/
theorem crystal_commutator (ħ : ℝ) {a : ℝ} (ha : a ≠ 0) (i j : Fin 3) (f : K → ℂ) (x : K) :
    place i (mom ħ a j f) x - mom ħ a j (place i f) x = I * ħ / 8 * ∑ v, (nb v i : ℂ) * nb v j * f (x + a • nb v) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have e : ∑ v, (nb v j : ℂ) * place i f (x + a • nb v) = (x i : ℂ) * ∑ v, (nb v j : ℂ) * f (x + a • nb v) + a * ∑ v, (nb v i : ℂ) * nb v j * f (x + a • nb v) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [place, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [place, mom, mom, e]
  generalize ∑ v, (nb v j : ℂ) * f (x + a • nb v) = S
  generalize ∑ v, (nb v i : ℂ) * nb v j * f (x + a • nb v) = T
  have hI : I * I = -1 := I_mul_I
  field_simp
  linear_combination (-(ħ : ℂ) * a * T) * hI

/-! ## The second moment of the twelve neighbours -/

/-- The function `xᵢ xⱼ` of the place. -/
def quad (i j : Fin 3) (p : Event) : ℂ := ((p.2 i * p.2 j : ℝ) : ℂ)

theorem along_lin (i : Fin 3) (w : Event) (c : ℝ) (p : Event) : along w (fun p => ((c * p.2 i : ℝ) : ℂ)) p = ((c * w.2 i : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun p : Event => ((c * p.2 i : ℝ) : ℂ)) (ofRealCLM.comp (c • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))))) p :=
    (ofRealCLM.comp (c • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))))).hasFDerivAt
  rw [along, h.fderiv]; rfl

theorem along_quad (i j : Fin 3) (w : Event) : along w (quad i j) = fun p => ((w.2 i * p.2 j : ℝ) : ℂ) + ((w.2 j * p.2 i : ℝ) : ℂ) := by
  funext p
  let P : Fin 3 → (Event →L[ℝ] ℝ) := fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  have h : HasFDerivAt (quad i j) (ofRealCLM.comp (P i p • P j + P j p • P i)) p := ofRealCLM.hasFDerivAt.comp p ((P i).hasFDerivAt.mul (P j).hasFDerivAt)
  rw [along, h.fderiv]
  show ((p.2 i * w.2 j + p.2 j * w.2 i : ℝ) : ℂ) = _
  push_cast; ring

theorem along_along_quad (i j : Fin 3) (w p : Event) : along w (along w (quad i j)) p = ((2 * (w.2 i * w.2 j) : ℝ) : ℂ) := by
  have d : ∀ (k : Fin 3) (c : ℝ), DifferentiableAt ℝ (fun p : Event => ((c * p.2 k : ℝ) : ℂ)) p := fun k c => by fun_prop
  rw [along_quad]
  have h : along w (fun p => ((w.2 i * p.2 j : ℝ) : ℂ) + ((w.2 j * p.2 i : ℝ) : ℂ)) p = along w (fun p => ((w.2 i * p.2 j : ℝ) : ℂ)) p + along w (fun p => ((w.2 j * p.2 i : ℝ) : ℂ)) p := by
    unfold along; rw [fderiv_fun_add (d _ _) (d _ _)]; rfl
  rw [h, along_lin, along_lin]; push_cast; ring

theorem quad_smooth (i j : Fin 3) : ContDiff ℝ 2 (quad i j) :=
  ofRealCLM.contDiff.comp (show ContDiff ℝ 2 fun p : Event => p.2 i * p.2 j by fun_prop)

/-- **The twelve neighbours weigh all directions alike**: `Σ_v vᵢ vⱼ = 8 δᵢⱼ`, from `RH.SchrodingerJoin.twelve` at the function `xᵢ xⱼ`. -/
theorem moment (i j : Fin 3) : ∑ v, (nb v i : ℂ) * nb v j = if i = j then 8 else 0 := by
  have h := twelve (quad_smooth i j) 0
  simp only [lap, along_along_quad] at h
  have l : ∀ v, ((2 * ((st v).2 i * (st v).2 j) : ℝ) : ℂ) = 2 * ((nb v i : ℂ) * nb v j) := fun v => by simp only [st]; push_cast; ring
  simp only [l, ← mul_sum] at h
  have r : ∑ k : Fin 3, ((2 * ((ax k).2 i * (ax k).2 j) : ℝ) : ℂ) = if i = j then 2 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [ax, Fin.sum_univ_three]
  rw [r] at h
  split_ifs at h ⊢ with hij
  · linear_combination h / 2
  · linear_combination h / 2

/-! ## Light -/

/-- **On a wave that is the same at a place and at its twelve neighbours Heisenberg's rule is exact there.** -/
theorem light_has_heisenberg (ħ : ℝ) {a : ℝ} (ha : a ≠ 0) (i j : Fin 3) {f : K → ℂ} {x : K} (h : ∀ v, f (x + a • nb v) = f x) :
    place i (mom ħ a j f) x - mom ħ a j (place i f) x = I * ħ * (if i = j then 1 else 0) * f x := by
  rw [crystal_commutator ħ ha]
  simp only [h, ← sum_mul, moment]
  split_ifs <;> ring

/-- The plane wave `e^{ik·x}`. -/
def plane (k x : K) : ℂ := exp (I * ((k ⬝ᵥ x : ℝ) : ℂ))

/-- The phase of the plane wave from a place to its neighbour `v`. -/
def phase (a : ℝ) (k : K) (v : Fin 12) : ℂ := exp (I * ((a * (k ⬝ᵥ nb v) : ℝ) : ℂ))

theorem plane_step (a : ℝ) (k x : K) (v : Fin 12) : plane k (x + a • nb v) = phase a k v * plane k x := by
  rw [plane, plane, phase, ← exp_add, dotProduct_add, dotProduct_smul, smul_eq_mul]; congr 1; push_cast; ring

theorem plane_ne (k x : K) : plane k x ≠ 0 := exp_ne_zero _

/-- **All twelve phases are 1 exactly if the wave is the same at every place and its neighbours.** -/
theorem same_iff (a : ℝ) (k : K) : (∀ v, phase a k v = 1) ↔ ∀ v x, plane k (x + a • nb v) = plane k x := by
  constructor
  · intro h v x; rw [plane_step, h, one_mul]
  · intro h v
    have := h v 0
    rw [plane_step] at this
    exact mul_right_cancel₀ (plane_ne k 0) (by rw [this, one_mul])

/-- Twelve phases whose sum is 12 are all 1. -/
theorem all_one {a : ℝ} {k : K} (h : ∑ v, phase a k v = 12) (v : Fin 12) : phase a k v = 1 := by
  have n : ∀ v, ‖phase a k v‖ = 1 := fun v => by rw [phase, mul_comm]; exact norm_exp_ofReal_mul_I _
  have le : ∀ v, (phase a k v).re ≤ 1 := fun v => (re_le_norm _).trans (n v).le
  have s : ∑ v, (1 - (phase a k v).re) = 0 := by
    have := congrArg Complex.re h
    rw [re_sum] at this
    rw [sum_sub_distrib, this]; norm_num
  have r : (phase a k v).re = 1 := by
    have := (sum_eq_zero_iff_of_nonneg fun v _ => sub_nonneg.2 (le v)).1 s v (mem_univ v)
    linarith
  have q := n v
  rw [← abs_re_eq_norm.2 (by
    have h2 := Complex.sq_norm (phase a k v)
    rw [n v, normSq_apply, r] at h2
    nlinarith : (phase a k v).im = 0)] at q
  refine Complex.ext (by rw [r, one_re]) ?_
  have h2 := Complex.sq_norm (phase a k v)
  rw [n v, normSq_apply, r] at h2
  rw [one_im]; nlinarith

/-- **Heisenberg's rule holds on a plane wave of the crystal exactly if the wave is light**: the same at every place. -/
theorem heisenberg_iff_light {ħ a : ℝ} (hħ : ħ ≠ 0) (ha : a ≠ 0) (k : K) :
    (∀ i j x, place i (mom ħ a j (plane k)) x - mom ħ a j (place i (plane k)) x = I * ħ * (if i = j then 1 else 0) * plane k x) ↔
      ∀ v x, plane k (x + a • nb v) = plane k x := by
  constructor
  · intro h
    rw [← same_iff]
    have hc : I * (ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hħ)
    have diag : ∀ i, ∑ v, (nb v i : ℂ) * nb v i * phase a k v = 8 := fun i => by
      have h1 := h i i 0
      rw [crystal_commutator ħ ha, if_pos rfl] at h1
      simp only [plane_step, ← mul_assoc, ← sum_mul] at h1
      have h2 := mul_right_cancel₀ (plane_ne k 0) h1
      have h3 : I * (ħ : ℂ) * (∑ v, (nb v i : ℂ) * nb v i * phase a k v) = I * ħ * 8 := by linear_combination 8 * h2
      exact mul_left_cancel₀ hc h3
    have two : ∀ v, (nb v 0 : ℂ) * nb v 0 + nb v 1 * nb v 1 + nb v 2 * nb v 2 = 2 := fun v => by fin_cases v <;> simp [nb] <;> norm_num
    refine all_one ?_
    have s : ∑ v, 2 * phase a k v = 24 := by
      have e : ∑ v, 2 * phase a k v = ∑ v, (nb v 0 : ℂ) * nb v 0 * phase a k v + ∑ v, (nb v 1 : ℂ) * nb v 1 * phase a k v + ∑ v, (nb v 2 : ℂ) * nb v 2 * phase a k v := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => by rw [← two v]; ring
      rw [e, diag, diag, diag]; norm_num
    rw [← mul_sum] at s
    linear_combination s / 2
  · intro h i j x
    exact light_has_heisenberg ħ ha i j fun v => h v x

/-- **The rule is exact too on a function that grows evenly**, which is not the same everywhere: so `heisenberg_iff_light` is about plane waves and not about all functions. -/
theorem slope_has_heisenberg (ħ : ℝ) {a : ℝ} (ha : a ≠ 0) (i j l : Fin 3) (x : K) :
    place i (mom ħ a j fun x => (x l : ℂ)) x - mom ħ a j (place i fun x => (x l : ℂ)) x = I * ħ * (if i = j then 1 else 0) * (x l : ℂ) := by
  have odd : ∑ v, (nb v i : ℂ) * nb v j * nb v l = 0 := by
    have h := sum_opp fun v => (nb v i : ℂ) * nb v j * nb v l
    simp only [nb_opp, Pi.neg_apply, ofReal_neg, neg_mul, mul_neg, neg_neg, sum_neg_distrib] at h
    linear_combination -h / 2
  have e : ∑ v, (nb v i : ℂ) * nb v j * ((x + a • nb v) l : ℂ) = (∑ v, (nb v i : ℂ) * nb v j) * x l + a * ∑ v, (nb v i : ℂ) * nb v j * nb v l := by
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [crystal_commutator ħ ha, e, odd, moment]
  split_ifs <;> ring

/-! ## Finitely many states -/

/-- **On finitely many states there is no Heisenberg rule at all**: `XP − PX = c` only for `c = 0`. -/
theorem no_finite_heisenberg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (X P : Matrix n n ℂ) {c : ℂ} (h : X * P - P * X = c • 1) : c = 0 := by
  have t := congrArg Matrix.trace h
  rw [trace_sub, trace_mul_comm, sub_self, trace_smul, trace_one, smul_eq_mul] at t
  exact (mul_eq_zero.1 t.symm).resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end RH.NightQuantum.CrystalCommutator

#print axioms RH.NightQuantum.CrystalCommutator.crystal_commutator
#print axioms RH.NightQuantum.CrystalCommutator.moment
#print axioms RH.NightQuantum.CrystalCommutator.light_has_heisenberg
#print axioms RH.NightQuantum.CrystalCommutator.heisenberg_iff_light
#print axioms RH.NightQuantum.CrystalCommutator.slope_has_heisenberg
#print axioms RH.NightQuantum.CrystalCommutator.no_finite_heisenberg
