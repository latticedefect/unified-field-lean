import Vendor.Whole.Dec24.GravityLaw.Linearised.Variation

/-!
# The Ricci tensor to the second order

`GravityLaw/Linearised/Variation.lean` has the first order of the Ricci tensor about a constant metric. Einstein's equations for slow bodies need the next: the field of two bodies acts on itself at the order at which they first differ from Newton's.

* `quadRicci E h`: the second-order Ricci tensor of `E + s h`, in `h` and its first two changes. `lin_mid`: the first-order part is the tree's `linRicci`.
* **`ricci_second`**: for a family `E + ε² h_ε` at places `p_ε`, where `h_ε` and its first two changes tend to those of a field `h₀`, what the Ricci tensor has beyond its first order is `ε⁴` times `quadRicci` of `h₀`. The field may itself change with `ε`, which is what a slow body's does: its changes in time are smaller than those in space.

**Triviality check.** It is the next term of an expansion, in any dimension, with the limit proved. The inverse metric is never expanded: `inv_step` takes one small factor out of it, exactly.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped Matrix

variable {n : ℕ}

/-- The second-order part of the change of a Christoffel symbol. -/
def quadSym (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (a k i j : Fin n) (p : Coord n) : ℝ :=
  -((1 / 2 : ℝ) * ∑ l, ((E⁻¹ * Covariance.dM a h p * E⁻¹) k l * lowered h l i j p + (E⁻¹ * h p * E⁻¹) k l * coordPartial a (lowered h l i j) p))

/-- **The second-order Ricci tensor** of `E + s h`. -/
def quadRicci (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (k j : Fin n) (p : Coord n) : ℝ :=
  ∑ l, (quadSym E h l l j k p - quadSym E h j l l k p) + ∑ l, ∑ m, (linChristoffel E h m j k p * linChristoffel E h l l m p - linChristoffel E h m l k p * linChristoffel E h l j m p)

section fixed
variable {E : Matrix (Fin n) (Fin n) ℝ} {h : MetricField n} {p : Coord n}

/-- The change of a symbol with the inverse metric `M` in it. -/
def midSym (M : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (s : ℝ) (a k i j : Fin n) (p : Coord n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, ((-(M * (s • Covariance.dM a h p) * M)) k l * lowered h l i j p + M k l * coordPartial a (lowered h l i j) p)

theorem ricci_mid (hh : Covariance.SmoothM 2 h p) {s : ℝ} (hd : (perturb E h s p).det ≠ 0) (k j : Fin n) :
    ricci (perturb E h s) k j p = s * (∑ l, (midSym (perturb E h s p)⁻¹ h s l l j k p - midSym (perturb E h s p)⁻¹ h s j l l k p) +
      s * ∑ l, ∑ m, (symC E h s m j k p * symC E h s l l m p - symC E h s m l k p * symC E h s l j m p)) := by
  rw [ricci_perturb]; simp only [coordPartial_symC hh hd]; rfl

/-- **The first-order part is the tree's.** -/
theorem lin_mid (hE : E.det ≠ 0) (hEs : E.IsSymm) (hs : ∀ q, (h q).IsSymm) (hh : Covariance.SmoothM 2 h p) (k j : Fin n) :
    ∑ l, (midSym E⁻¹ h 0 l l j k p - midSym E⁻¹ h 0 j l l k p) = linRicci E h k j p := by
  have c : ContinuousAt (fun s : ℝ => ∑ l, (midSym (perturb E h s p)⁻¹ h s l l j k p - midSym (perturb E h s p)⁻¹ h s j l l k p) +
      s * ∑ l, ∑ m, (symC E h s m j k p * symC E h s l l m p - symC E h s m l k p * symC E h s l j m p)) 0 := by
    have hG := continuousAt_inv_perturb hE h p
    have mid : ∀ a k i j, ContinuousAt (fun s : ℝ => midSym (perturb E h s p)⁻¹ h s a k i j p) 0 := fun a k i j => by
      have hM : ContinuousAt (fun s : ℝ => -((perturb E h s p)⁻¹ * (s • Covariance.dM a h p) * (perturb E h s p)⁻¹)) 0 := ((hG.mul (continuousAt_id.smul continuousAt_const)).mul hG).neg
      refine continuousAt_const.mul (tendsto_finsetSum _ fun l _ => ?_)
      exact (((continuous_id.matrix_elem k l).continuousAt.comp hM).mul continuousAt_const).add ((continuousAt_inv_apply hE h p k l).mul continuousAt_const)
    refine ContinuousAt.add (tendsto_finsetSum _ fun l _ => (mid _ _ _ _).sub (mid _ _ _ _)) ?_
    refine continuousAt_id.mul (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun m _ => ?_)
    exact ((continuousAt_symC hE _ _ _ _).mul (continuousAt_symC hE _ _ _ _)).sub ((continuousAt_symC hE _ _ _ _).mul (continuousAt_symC hE _ _ _ _))
  have d := (hasDerivAt_id_mul c).congr_of_eventuallyEq ((eventually_det_ne hE h p).mono fun s hd => ricci_mid hh hd k j)
  have u := d.unique (hasDerivAt_ricci hE hEs hs hh k j)
  rwa [inv_perturb_zero, zero_mul, add_zero] at u

/-- The inverse metric, with the small part once taken out. -/
theorem inv_step (hE : E.det ≠ 0) {s : ℝ} (hd : (perturb E h s p).det ≠ 0) : (perturb E h s p)⁻¹ = E⁻¹ - s • (E⁻¹ * h p * (perturb E h s p)⁻¹) := by
  have e1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)
  have e2 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hE)
  have : E⁻¹ * (perturb E h s p * (perturb E h s p)⁻¹) = (perturb E h s p)⁻¹ + s • (E⁻¹ * h p * (perturb E h s p)⁻¹) := by
    nth_rewrite 1 [perturb]
    rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, e2, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [e1, Matrix.mul_one] at this
  exact eq_sub_of_add_eq this.symm

/-- So a symbol's change is its first-order part and a part with one more small factor. -/
theorem mid_step (hE : E.det ≠ 0) {s : ℝ} (hd : (perturb E h s p).det ≠ 0) (a k i j : Fin n) : midSym (perturb E h s p)⁻¹ h s a k i j p = midSym E⁻¹ h 0 a k i j p +
    s * -((1 / 2 : ℝ) * ∑ l, (((perturb E h s p)⁻¹ * Covariance.dM a h p * (perturb E h s p)⁻¹) k l * lowered h l i j p + (E⁻¹ * h p * (perturb E h s p)⁻¹) k l * coordPartial a (lowered h l i j) p)) := by
  have e := fun l => congrFun (congrFun (inv_step (E := E) (h := h) (p := p) hE hd) k) l
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e
  have key : ∑ l, ((-((perturb E h s p)⁻¹ * (s • Covariance.dM a h p) * (perturb E h s p)⁻¹)) k l * lowered h l i j p + (perturb E h s p)⁻¹ k l * coordPartial a (lowered h l i j) p) =
      ∑ l, ((-(E⁻¹ * ((0 : ℝ) • Covariance.dM a h p) * E⁻¹)) k l * lowered h l i j p + E⁻¹ k l * coordPartial a (lowered h l i j) p) -
        s * ∑ l, (((perturb E h s p)⁻¹ * Covariance.dM a h p * (perturb E h s p)⁻¹) k l * lowered h l i j p + (E⁻¹ * h p * (perturb E h s p)⁻¹) k l * coordPartial a (lowered h l i j) p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [zero_smul, Matrix.mul_zero, neg_zero, Matrix.zero_apply, zero_mul, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (coordPartial a (lowered h l i j) p) * e l
  simp only [midSym]; rw [key]; ring
end fixed

section family
variable {E : Matrix (Fin n) (Fin n) ℝ} {h : ℝ → MetricField n} {h₀ : MetricField n} {p : ℝ → Coord n} {p₀ : Coord n}

/-- **The Ricci tensor to the second order, along a family.** The metrics `E + ε² h_ε` at the places `p_ε`, where `h_ε` and its first two changes tend to those of `h₀` at `p₀`: what the Ricci tensor has beyond its first order is `ε⁴` times the second-order one of `h₀`. -/
theorem ricci_second (hE : E.det ≠ 0) (hEs : E.IsSymm) (hs : ∀ ε q, (h ε q).IsSymm) (hh : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Covariance.SmoothM 2 (h ε) (p ε)) (hh₀ : Covariance.SmoothM 2 h₀ p₀)
    (c0 : ∀ a b, Tendsto (fun ε => h ε (p ε) a b) (𝓝[≠] 0) (𝓝 (h₀ p₀ a b)))
    (c1 : ∀ i a b, Tendsto (fun ε => coordPartial i (fun q => h ε q a b) (p ε)) (𝓝[≠] 0) (𝓝 (coordPartial i (fun q => h₀ q a b) p₀)))
    (c2 : ∀ i j a b, Tendsto (fun ε => coordPartial i (coordPartial j fun q => h ε q a b) (p ε)) (𝓝[≠] 0) (𝓝 (coordPartial i (coordPartial j fun q => h₀ q a b) p₀))) (k j : Fin n) :
    Tendsto (fun ε => (ricci (perturb E (h ε) (ε ^ 2)) k j (p ε) / ε ^ 2 - linRicci E (h ε) k j (p ε)) / ε ^ 2) (𝓝[≠] 0) (𝓝 (quadRicci E h₀ k j p₀)) := by
  have sq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : ContinuousAt (fun ε : ℝ => ε ^ 2) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  -- the metric and its inverse
  have H : Tendsto (fun ε => h ε (p ε)) (𝓝[≠] 0) (𝓝 (h₀ p₀)) := tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => c0 a b
  have G : Tendsto (fun ε => perturb E (h ε) (ε ^ 2) (p ε)) (𝓝[≠] 0) (𝓝 E) := by
    have := (tendsto_const_nhds (x := E)).add (sq.smul H); simpa [perturb] using this
  have dt : Tendsto (fun ε => (perturb E (h ε) (ε ^ 2) (p ε)).det) (𝓝[≠] 0) (𝓝 E.det) := ((continuous_id.matrix_det).tendsto E).comp G
  have ne : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (perturb E (h ε) (ε ^ 2) (p ε)).det ≠ 0 := dt.eventually_ne hE
  have I : Tendsto (fun ε => (perturb E (h ε) (ε ^ 2) (p ε))⁻¹) (𝓝[≠] 0) (𝓝 E⁻¹) := by
    have := (dt.inv₀ hE).smul (((continuous_id.matrix_adjugate).tendsto E).comp G)
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Function.comp_def, id] using this
  have el : ∀ {F : ℝ → Matrix (Fin n) (Fin n) ℝ} {F₀ : Matrix (Fin n) (Fin n) ℝ}, Tendsto F (𝓝[≠] 0) (𝓝 F₀) → ∀ a b, Tendsto (fun ε => F ε a b) (𝓝[≠] 0) (𝓝 (F₀ a b)) := fun hF a b =>
    ((continuous_id.matrix_elem a b).tendsto _).comp hF
  have dH : ∀ a, Tendsto (fun ε => Covariance.dM a (h ε) (p ε)) (𝓝[≠] 0) (𝓝 (Covariance.dM a h₀ p₀)) := fun a => tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun c => c1 a b c
  have lo : ∀ l i j, Tendsto (fun ε => lowered (h ε) l i j (p ε)) (𝓝[≠] 0) (𝓝 (lowered h₀ l i j p₀)) := fun l i j => ((c1 i j l).add (c1 j i l)).sub (c1 l i j)
  have dlo : ∀ a l i j, Tendsto (fun ε => coordPartial a (lowered (h ε) l i j) (p ε)) (𝓝[≠] 0) (𝓝 (coordPartial a (lowered h₀ l i j) p₀)) := fun a l i j => by
    rw [coordPartial_lowered hh₀]
    exact (((c2 a i j l).add (c2 a j i l)).sub (c2 a l i j)).congr' (hh.mono fun ε hε => (coordPartial_lowered hε a l i j).symm)
  have sy : ∀ k i j, Tendsto (fun ε => symC E (h ε) (ε ^ 2) k i j (p ε)) (𝓝[≠] 0) (𝓝 (linChristoffel E h₀ k i j p₀)) := fun k i j =>
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _ => (el I k l).mul (lo l i j))
  have qu : ∀ a k i j, Tendsto (fun ε => -((1 / 2 : ℝ) * ∑ l, (((perturb E (h ε) (ε ^ 2) (p ε))⁻¹ * Covariance.dM a (h ε) (p ε) * (perturb E (h ε) (ε ^ 2) (p ε))⁻¹) k l * lowered (h ε) l i j (p ε) +
      (E⁻¹ * h ε (p ε) * (perturb E (h ε) (ε ^ 2) (p ε))⁻¹) k l * coordPartial a (lowered (h ε) l i j) (p ε)))) (𝓝[≠] 0) (𝓝 (quadSym E h₀ a k i j p₀)) := fun a k i j => by
    refine (tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _ => ?_)).neg
    exact ((el ((I.mul (dH a)).mul I) k l).mul (lo l i j)).add ((el ((tendsto_const_nhds.mul H).mul I) k l).mul (dlo a l i j))
  refine ((tendsto_finsetSum _ fun l _ => (qu l l j k).sub (qu j l l k)).add (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun m _ => ((sy m j k).mul (sy l l m)).sub ((sy m l k).mul (sy l j m)))).congr' ?_
  filter_upwards [hh, ne, self_mem_nhdsWithin] with ε h1 h2 h3
  have h3' : ε ^ 2 ≠ 0 := pow_ne_zero 2 h3
  rw [ricci_mid h1 h2, mul_div_cancel_left₀ _ h3', ← lin_mid hE hEs (hs ε) h1, eq_div_iff h3']
  simp only [mid_step hE h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end family

end RH.PairWaves

end

#print axioms RH.PairWaves.lin_mid
#print axioms RH.PairWaves.ricci_second
