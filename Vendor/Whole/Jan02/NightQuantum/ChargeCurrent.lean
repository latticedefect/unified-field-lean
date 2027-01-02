import Vendor.Whole.Jan02.NightQuantum.NetworkCurrent

/-!
# The charge is a current along the ways, with light in the links, and light pulls on that current

**Tom's idea** (thesis, chapter 10, §10.4.4): an electron that hops on a lattice meets light as a phase on each link.

Let `H` be a complex matrix on the places, with weights `m`, such that `m_i H_ij` is the conjugate of `m_j H_ji` (`Symm`). The phase of `H_ij` is light in the link from `i` to `j`. Let a wave move by `ψ' = −i H ψ`.

* `flux`: what goes from `i` to `j`: `−2 m_i Im(ψ̄_i H_ij ψ_j)`. `flux_back`: from `j` to `i` it is the opposite.
* **`charge_current`**: `m_i |ψ_i|²` changes at each place by what flows in less what flows out. `charge_balanced`: over each joined piece the changes add up to zero.
* **`frame_free`**: turn the wave at every place by a phase of its own, and the links with it: the current is the same number on every way. `framed_symm`: the turned links are again such a matrix.
* **`light_pulls`**: turn one link, `H_ij` by `e^{iθ}` and `H_ji` by `e^{−iθ}`, so that the matrix stays symmetric in the weights (`turned_symm`). The energy `Σ m_i ψ̄_i H_ij ψ_j` changes at `θ = 0` with the slope `flux (i, j)`: the current itself, with the factor 1 and the sign `+`.
* **`real_case`**, `network_current_again`: without light, for a real `H`, it is `RH.NightQuantum.NetworkCurrent.network_current`.

**Beside it in the tree.** `RH.NightSpace.HopCurrent.hop_current` (the crystal without light). `RH.ThesisDirac.linkHop_gauge`, `linkHop_symm` (Dirac's hop on the crystal with links: it turns with the places, and its energies are real); that its four components are a case of the theorem here is not put in Lean. `RH.ThesisDirac.phase_load` (the slope of another energy, on the 24 ways of four dimensions, as a complex number).

**What it teaches.** What light pulls on is the same thing that carries the charge from place to place. The two are one because the phase of a link can be turned, and the energy knows by how much.

**What it is not.** Light has no law of its own here: the links are given. The energy's slope is the source that it would have.

**Triviality check.** `∂_t |ψ|² = 2 Im(ψ̄ Hψ)` at each place, and the derivative of `e^{iθ}`. All of it is in the books on lattice fields; here it holds for every network.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.ChargeCurrent

open Matrix Finset RH.ClosedSums
open scoped ComplexConjugate

variable {ι : Type*} (m : ι → ℝ) (H : Matrix ι ι ℂ)

/-- The links are symmetric in the weights: what goes there and back are conjugate. -/
def Symm : Prop := ∀ i j, (m i : ℂ) * H i j = conj ((m j : ℂ) * H j i)

/-- **The current of the charge from `i` to `j`.** -/
def flux (ψ : ι → ℂ) (e : ι × ι) : ℝ := -(2 * m e.1 * (conj (ψ e.1) * H e.1 e.2 * ψ e.2).im)

variable {m H}

theorem there_back (hs : Symm m H) (ψ : ι → ℂ) (i j : ι) : (m j : ℂ) * (conj (ψ j) * H j i * ψ i) = conj ((m i : ℂ) * (conj (ψ i) * H i j * ψ j)) := by
  have h := hs j i
  have e : conj ((m i : ℂ) * (conj (ψ i) * H i j * ψ j)) = conj (ψ j) * ψ i * conj ((m i : ℂ) * H i j) := by
    simp only [map_mul, Complex.conj_conj]; ring
  rw [e, ← h]; ring

/-- The current, as the imaginary part of one number. -/
theorem flux_im (ψ : ι → ℂ) (i j : ι) : flux m H ψ (i, j) = -2 * ((m i : ℂ) * (conj (ψ i) * H i j * ψ j)).im := by
  rw [flux, Complex.im_ofReal_mul]; ring

/-- From the other end it is the opposite. -/
theorem flux_back (hs : Symm m H) (ψ : ι → ℂ) (i j : ι) : flux m H ψ (j, i) = -flux m H ψ (i, j) := by
  rw [flux_im, flux_im, there_back hs, Complex.conj_im]; ring

/-- **The current does not see a turn of the places.** -/
theorem frame_free {g : ι → ℂ} (hg : ∀ i, conj (g i) * g i = 1) (ψ : ι → ℂ) (e : ι × ι) :
    flux m (fun i j => g i * H i j * conj (g j)) (fun i => g i * ψ i) e = flux m H ψ e := by
  have h : conj (g e.1 * ψ e.1) * (g e.1 * H e.1 e.2 * conj (g e.2)) * (g e.2 * ψ e.2) = conj (ψ e.1) * H e.1 e.2 * ψ e.2 := by
    rw [map_mul]
    linear_combination (conj (ψ e.1) * H e.1 e.2 * ψ e.2 * (conj (g e.2) * g e.2)) * hg e.1 + (conj (ψ e.1) * H e.1 e.2 * ψ e.2) * hg e.2
  simp only [flux, h]

theorem framed_symm (hs : Symm m H) (g : ι → ℂ) : Symm m (fun i j => g i * H i j * conj (g j)) := fun i j => by
  have h := hs i j
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at h ⊢
  linear_combination (g i * conj (g j)) * h

section Finite

variable [Fintype ι]

/-- What flows out less what flows in, for anything that is the opposite from the other end. -/
theorem div_half {J : ι × ι → ℝ} (hJ : ∀ i j, J (j, i) = -J (i, j)) (i : ι) : div Prod.fst Prod.snd (fun e => J e / 2) i = ∑ j, J (i, j) := by
  classical
  simp only [div, Fintype.sum_prod_type, sum_sub_distrib]
  have a : ∑ x, ∑ y, (if x = i then J (x, y) / 2 else 0) = ∑ y, J (i, y) / 2 := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [sum_ite_eq' univ i, if_pos (mem_univ i)]
  have b : ∑ x, ∑ y, (if y = i then J (x, y) / 2 else 0) = -∑ y, J (i, y) / 2 := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by rw [sum_ite_eq' univ i, if_pos (mem_univ i), hJ i x]; ring
  calc _ = ∑ y, J (i, y) / 2 - -∑ y, J (i, y) / 2 := by
        have k := congrArg₂ (fun x y : ℝ => x - y) a b
        convert k
    _ = _ := by rw [sub_neg_eq_add, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring

/-- **The charge at each place changes by what flows in less what flows out**, whatever light is in the links. -/
theorem charge_current (hs : Symm m H) {ψ : ℝ → ι → ℂ} {t : ℝ} (hψ : ∀ i, HasDerivAt (fun s => ψ s i) (-Complex.I * ∑ j, H i j * ψ t j) t) (i : ι) :
    HasDerivAt (fun s => m i * ‖ψ s i‖ ^ 2) (-div Prod.fst Prod.snd (fun e => flux m H (ψ t) e / 2) i) t := by
  refine ((hψ i).norm_sq.const_mul (m i)).congr_deriv ?_
  rw [div_half (flux_back hs (ψ t)), Complex.inner]
  have e : conj (ψ t i) * (-Complex.I * ∑ j, H i j * ψ t j) = -Complex.I * ∑ j, conj (ψ t i) * H i j * ψ t j := by
    rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have r : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by simp
  rw [mul_comm (-Complex.I * ∑ j, H i j * ψ t j), e, r, Complex.im_sum]
  simp only [flux, sum_neg_distrib, neg_neg]
  rw [← mul_assoc, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- **Over each joined piece the changes add up to zero.** -/
theorem charge_balanced (ψ : ι → ℂ) : Balanced Prod.fst Prod.snd {e : ι × ι | H e.1 e.2 ≠ 0} (div Prod.fst Prod.snd fun e => flux m H ψ e / 2) :=
  balanced_div fun e he => by
    have h : H e.1 e.2 = 0 := not_not.1 he
    rw [flux, h]; simp

/-! ## The slope of the energy -/

/-- The energy of a wave. -/
def energy (m : ι → ℝ) (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ := ∑ e : ι × ι, (m e.1 : ℂ) * (conj (ψ e.1) * H e.1 e.2 * ψ e.2)

variable [DecidableEq ι]

/-- The links with the one between `i` and `j` turned by `θ`: `H_ij` by `e^{iθ}` and `H_ji` by `e^{−iθ}`. -/
def turned (H : Matrix ι ι ℂ) (i j : ι) (θ : ℝ) : Matrix ι ι ℂ := fun a b =>
  (if (a, b) = (i, j) then Complex.exp (Complex.I * θ) else if (a, b) = (j, i) then Complex.exp (-(Complex.I * θ)) else 1) * H a b

omit [Fintype ι] in
/-- The turned links are still symmetric in the weights. -/
theorem turned_symm (hs : Symm m H) {i j : ι} (hij : i ≠ j) (θ : ℝ) : Symm m (turned H i j θ) := fun a b => by
  have c : conj (Complex.exp (Complex.I * θ)) = Complex.exp (-(Complex.I * θ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have c' : conj (Complex.exp (-(Complex.I * θ))) = Complex.exp (Complex.I * θ) := by rw [← c, Complex.conj_conj]
  have h := hs a b
  rw [map_mul, Complex.conj_ofReal] at h
  have k : conj (if (b, a) = (i, j) then Complex.exp (Complex.I * θ) else if (b, a) = (j, i) then Complex.exp (-(Complex.I * θ)) else 1) =
      if (a, b) = (i, j) then Complex.exp (Complex.I * θ) else if (a, b) = (j, i) then Complex.exp (-(Complex.I * θ)) else 1 := by
    by_cases h1 : (a, b) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      have n : ¬((b, a) = (a, b)) := fun e => hij (Prod.ext_iff.1 e).2
      rw [if_neg n, if_pos rfl, if_pos rfl, c']
    · by_cases h2 : (a, b) = (j, i)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
        rw [if_pos rfl, if_neg h1, if_pos rfl, c]
      · have n1 : ¬((b, a) = (i, j)) := fun e => h2 (Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1)
        have n2 : ¬((b, a) = (j, i)) := fun e => h1 (Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1)
        rw [if_neg n1, if_neg n2, if_neg h1, if_neg h2, map_one]
  simp only [turned]
  rw [map_mul, map_mul, k, Complex.conj_ofReal, mul_left_comm, h]; ring

/-- **Light pulls on the current**: the slope of the energy, when the link between `i` and `j` is turned, is the current from `i` to `j`. -/
theorem light_pulls (hs : Symm m H) {i j : ι} (hij : i ≠ j) (ψ : ι → ℂ) :
    HasDerivAt (fun θ : ℝ => energy m (turned H i j θ) ψ) ((flux m H ψ (i, j) : ℝ) : ℂ) 0 := by
  set z : ℂ := (m i : ℂ) * (conj (ψ i) * H i j * ψ j) with hz
  have hw : (m j : ℂ) * (conj (ψ j) * H j i * ψ i) = conj z := there_back hs ψ i j
  have d1 : HasDerivAt (fun θ : ℝ => Complex.exp (Complex.I * θ)) Complex.I 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).cexp).congr_deriv ?_
    simp
  have d2 : HasDerivAt (fun θ : ℝ => Complex.exp (-(Complex.I * θ))) (-Complex.I) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).fun_neg).cexp).congr_deriv ?_
    simp
  have n : (i, j) ≠ (j, i) := fun e => hij (Prod.ext_iff.1 e).1
  have t : ∀ e : ι × ι, HasDerivAt (fun θ : ℝ => (m e.1 : ℂ) * (conj (ψ e.1) * turned H i j θ e.1 e.2 * ψ e.2))
      ((if e = (i, j) then Complex.I * z else 0) + if e = (j, i) then -Complex.I * conj z else 0) 0 := fun e => by
    by_cases h1 : e = (i, j)
    · subst h1
      refine (d1.mul_const z).congr_deriv (by rw [if_pos rfl, if_neg n, add_zero]) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
      simp only [turned, if_true, hz]; ring
    · by_cases h2 : e = (j, i)
      · subst h2
        refine (d2.mul_const (conj z)).congr_deriv (by rw [if_neg h1, if_pos rfl, zero_add]) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
        simp only [turned, if_neg h1, if_true, ← hw]; ring
      · refine (hasDerivAt_const (0 : ℝ) ((m e.1 : ℂ) * (conj (ψ e.1) * H e.1 e.2 * ψ e.2))).congr_deriv (by rw [if_neg h1, if_neg h2, add_zero]) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
        have q1 : ¬((e.1, e.2) = (i, j)) := h1
        have q2 : ¬((e.1, e.2) = (j, i)) := h2
        simp only [turned, if_neg q1, if_neg q2, one_mul]
  refine (HasDerivAt.fun_sum fun e (_ : e ∈ univ) => t e).congr_deriv ?_
  rw [sum_add_distrib, sum_ite_eq' univ (i, j), sum_ite_eq' univ (j, i), if_pos (mem_univ _), if_pos (mem_univ _), flux_im, ← hz]
  apply Complex.ext <;> simp <;> ring

end Finite

/-! ## Without light -/

/-- **Without light it is the network's current.** -/
theorem real_case (m : ι → ℝ) (H : Matrix ι ι ℝ) (ψ : ι → ℂ) : flux m (fun i j => (H i j : ℂ)) ψ = NetworkCurrent.flux m H ψ := funext fun e => by
  have h : conj (ψ e.1) * (H e.1 e.2 : ℂ) * ψ e.2 = (H e.1 e.2 : ℂ) * (conj (ψ e.1) * ψ e.2) := by ring
  show -(2 * m e.1 * (conj (ψ e.1) * (H e.1 e.2 : ℂ) * ψ e.2).im) = -(2 * m e.1 * H e.1 e.2 * (conj (ψ e.1) * ψ e.2).im)
  rw [h, Complex.im_ofReal_mul]; ring

/-- `NetworkCurrent.network_current`, from the theorem with light. -/
theorem network_current_again [Fintype ι] {m : ι → ℝ} {H : Matrix ι ι ℝ} (hb : ∀ i j, m i * H i j = m j * H j i) {ψ : ℝ → ι → ℂ} {t : ℝ}
    (hψ : ∀ i, HasDerivAt (fun s => ψ s i) (-Complex.I * ∑ j, (H i j : ℂ) * ψ t j) t) (i : ι) :
    HasDerivAt (fun s => m i * ‖ψ s i‖ ^ 2) (-div Prod.fst Prod.snd (fun e => NetworkCurrent.flux m H (ψ t) e / 2) i) t := by
  rw [← real_case]
  exact charge_current (H := fun i j => (H i j : ℂ)) (fun i j => by simp only [map_mul, Complex.conj_ofReal]; exact_mod_cast hb i j) hψ i

end RH.NightQuantum.ChargeCurrent

#print axioms RH.NightQuantum.ChargeCurrent.charge_current
#print axioms RH.NightQuantum.ChargeCurrent.charge_balanced
#print axioms RH.NightQuantum.ChargeCurrent.frame_free
#print axioms RH.NightQuantum.ChargeCurrent.turned_symm
#print axioms RH.NightQuantum.ChargeCurrent.light_pulls
#print axioms RH.NightQuantum.ChargeCurrent.network_current_again
