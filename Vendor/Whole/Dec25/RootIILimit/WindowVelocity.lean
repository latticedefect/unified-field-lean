import Vendor.Whole.Dec25.RootIILimit.WindowStill
import Vendor.Whole.Dec25.RootIILimit.SeedRun

/-!
# If the velocity of the insertions is bounded, no renormalisation gives a field

The one route in the tree to the field `times` of `CoreInputs'` is a bound, uniform in the number of points, of the velocity `[H, e^{iΦ}]` of an insertion. `UniformSpeed` (`TimesEnergy.lean`) asks it of one matrix
element. `BoundedVelocity` asks it as a vector: the commutator applied to a state made by insertions is a vector of bounded norm. In the free analogue the mean square of the velocity of a smeared linear field
in the evolved lowest state was computed to stay bounded (`TimesEnergy.lean`). It is a named proposition here, not proved for the table.

* `overlap_eq`: the overlap of two solutions through a unitary operator is the integral of the matrix element of its commutator with the Hamiltonian. `overlap_le` (`TimesForm.lean`) is the bound that follows.
* `made_energy`: a state made at the time `t` from the lowest state of the time `t` has at that time an energy above the lowest one of the size `1/n`, before the rate, at every coupling. `made_speed`: so where `Z ħ n → 0` the matrix element of the
  velocity between two such states vanishes: `ħ Z` is the commutator of the field with its velocity.
* `approx_made`: `EvolutionClause` says that at every time every state is near such states, uniformly along the lattices.
* **`velocity_zero`**: so with `BoundedVelocity` the matrix elements of the velocity between any two states of the field tend to `0`, at every time. **`no_field_of_velocity`**: a limit field with `EvolutionClause`, dense states, `Z ħ n → 0`
  along the lattices and `BoundedVelocity` stands still, so `Clauses` fails.
* **`core_no_velocity`**: `CoreInputs'` forces `Z ħ n → 0` (`core_Z_zero`), so it is incompatible with `BoundedVelocity`, for insertions of a slope bounded in the number of points, **at every renormalisation**, in the window or not. Nothing is assumed of
  the heat or of the gap. No theorem here says that `CoreInputs'` is false: `times` without a bounded velocity is not excluded.

Where each hypothesis enters: with `Z` bounded below the matrix element between the states made at one time does not vanish, and the free field moves; without `EvolutionClause` the states made at one time need not be dense.
The argument uses of the table only that an insertion raises the energy by at most `slope²/(n + 1)`: it holds for any chain with that property.

Used by name: the proof of `overlap_le` with the last step changed, `hop`, `inner_hop` (`TimesForm.lean`), `speed_le` (`SpeedEnergy.lean`), `insertion_energy`, `enN_vac` (`TimesEnergy.lean`), `latMade`, `EvolutionClause` (`Statement.lean`),
`core_Z_zero` (`SeedRun.lean`), `not_clauses_of_const` (`WindowStill.lean`), `exists_field_all` (`Existence.lean`), `latSys`, `weakAt_of_flow` (`FlowUnique.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys

open scoped Topology InnerProductSpace NNReal

/-! ## 1. The overlap as an integral -/

section overlap

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H) (C : Q →L[ℂ] H) (hC : ∀ v q, ⟪v, Y.B q⟫_ℂ = ⟪Y.j.emb v, C q⟫_ℂ)

include hC in
/-- **The overlap of two solutions through a unitary operator is the integral of the matrix element of its commutator with the Hamiltonian.** -/
theorem overlap_eq {W : H ≃ₗᵢ[ℂ] H} {m m' : Q →L[ℂ] Q} (hm : ∀ q, Y.j.emb (m q) = W (Y.j.emb q)) (hm' : ∀ q, Y.j.emb (m' q) = W.symm (Y.j.emb q))
    {u v : ℝ → H} (cu : Continuous u) (cv : Continuous v) (hu : Y.WeakAt C u) (hv : Y.WeakAt C v) {s t D : ℝ}
    (hDu : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = u r ∧ ‖q‖ ≤ D) (hDv : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = v r ∧ ‖q‖ ≤ D) :
    ∃ G : ℝ → ℂ, AEStronglyMeasurable G (volume.restrict (uIoc s t)) ∧ (∀ r ∈ uIcc s t, ∀ p q, Y.j.emb p = u r → Y.j.emb q = v r →
      G r = -Complex.I * (Y.r r : ℂ) * (⟪m' p, hop Y r q⟫_ℂ - ⟪p, hop Y r (m q)⟫_ℂ)) ∧ ⟪u t, W (v t)⟫_ℂ - ⟪u s, W (v s)⟫_ℂ = ∫ r in s..t, G r := by
  let Wc : H →L[ℂ] H := W.toContinuousLinearEquiv.toContinuousLinearMap
  have hWc : ∀ x, Wc x = W x := fun _ => rfl
  have hadj : ∀ x y, ⟪x, W y⟫_ℂ = ⟪W.symm x, y⟫_ℂ := fun x y => by
    rw [← W.inner_map_map (W.symm x), LinearIsometryEquiv.apply_symm_apply]
  have dP : ∀ {u : ℝ → H}, Y.WeakAt C u → ∀ N r, HasDerivAt (fun r => Y.P N (u r)) (velP Y C u N r) r := fun {u} hu N r => by
    have e : (fun r => Y.P N (u r)) = fun r => ∑ k ∈ Finset.range N, ⟪Y.S.e k, u r⟫_ℂ • Y.S.e k := funext fun r => Y.P_apply N _
    rw [e]
    exact HasDerivAt.fun_sum fun k _ => (hu k r).smul_const (Y.S.e k)
  have cP : ∀ {u : ℝ → H}, Continuous u → ∀ N, Continuous (velP Y C u N) := fun {u} cu N =>
    continuous_finsetSum _ fun k _ => (continuous_velC Y C cu k).smul continuous_const
  set F : ℕ → ℝ → ℂ := fun N r => ⟪Y.P N (u r), Wc (Y.P N (v r))⟫_ℂ with hF
  set F' : ℕ → ℝ → ℂ := fun N r => ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ + ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ with hF'
  have hder : ∀ N r, HasDerivAt (F N) (F' N r) r := fun N r => by
    have h1 : HasDerivAt (fun r => Wc (Y.P N (v r))) (Wc (velP Y C v N r)) r :=
      (Wc.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (dP hv N r)
    exact (dP hu N r).inner ℂ h1
  have cF' : ∀ N, Continuous (F' N) := fun N =>
    (((Y.P N).continuous.comp cu).inner (Wc.continuous.comp (cP cv N))).add ((cP cu N).inner (Wc.continuous.comp ((Y.P N).continuous.comp cv)))
  have hint : ∀ N, ∫ r in s..t, F' N r = F N t - F N s := fun N =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder N r) ((cF' N).intervalIntegrable _ _)
  -- the velocity through the form
  have hval : ∀ N r p q, Y.j.emb p = u r → Y.j.emb q = v r → F' N r = -Complex.I * (Y.r r : ℂ) *
      (⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb p)))), hop Y r q⟫_ℂ - ⟪p, hop Y r (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb q)))))⟫_ℂ) := fun N r p q hp hq => by
    have a1 : ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ = -Complex.I * (Y.r r : ℂ) * ⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb p)))), hop Y r q⟫_ℂ := by
      rw [hWc, hadj, inner_velP Y C hC hq, hm', hp]; rfl
    have a2 : ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ = Complex.I * (Y.r r : ℂ) * ⟪p, hop Y r (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb q)))))⟫_ℂ := by
      rw [← inner_conj_symm, inner_velP Y C hC hp, map_mul, inner_conj_symm, hop_symm, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, hm, hq,
        neg_neg]
      rfl
    show ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ + ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ = _
    rw [a1, a2]; ring
  choose! p hp hpD using hDu
  choose! q hq hqD using hDv
  set G : ℝ → ℂ := fun r => -Complex.I * (Y.r r : ℂ) * (⟪m' (p r), hop Y r (q r)⟫_ℂ - ⟪p r, hop Y r (m (q r))⟫_ℂ) with hG
  obtain ⟨b, hb⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn (f := fun r => (Y.r r : ℂ) • hop Y r)
    ((Complex.continuous_ofReal.comp Y.cr).smul (continuous_hop Y)).continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hpD s left_mem_uIcc)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb s left_mem_uIcc)
  have hpt : ∀ r ∈ uIcc s t, Tendsto (fun N => F' N r) atTop (𝓝 (G r)) := fun r hr => by
    have k1 := J_emb_tendsto' Y ((m'.continuous.tendsto _).comp (Y.J_emb_tendsto (p r)))
    have k2 := J_emb_tendsto' Y ((m.continuous.tendsto _).comp (Y.J_emb_tendsto (q r)))
    have k3 := ((k1.inner (𝕜 := ℂ) (tendsto_const_nhds (x := hop Y r (q r)))).sub
      ((tendsto_const_nhds (x := p r)).inner (𝕜 := ℂ) (((hop Y r).continuous.tendsto _).comp k2))).const_mul (-Complex.I * (Y.r r : ℂ))
    exact k3.congr fun N => (hval N r _ _ (hp r hr) (hq r hr)).symm
  have hlim : Tendsto (fun N => ∫ r in s..t, F' N r) atTop (𝓝 (∫ r in s..t, G r)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => b * (‖m'‖ * D * D + D * (‖m‖ * D)))
      (Eventually.of_forall fun N => (cF' N).aestronglyMeasurable) (Eventually.of_forall fun N => ae_of_all _ fun r hr => ?_)
      intervalIntegrable_const (ae_of_all _ fun r hr => ?_)
    · have hr := uIoc_subset_uIcc hr
      have e : F' N r = -Complex.I * (⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb (p r))))), ((Y.r r : ℂ) • hop Y r) (q r)⟫_ℂ -
          ⟪p r, ((Y.r r : ℂ) • hop Y r) (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb (q r))))))⟫_ℂ) := by
        rw [hval N r _ _ (hp r hr) (hq r hr), smul_apply, smul_apply, inner_smul_right, inner_smul_right]
        ring
      have n1 : ∀ (M : Q →L[ℂ] Q) (x : Q), ‖x‖ ≤ D → ‖Y.J N (Y.j.emb (M (Y.J N (Y.j.emb x))))‖ ≤ ‖M‖ * D := fun M x hx =>
        (Y.norm_J_emb N _).trans ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Y.norm_J_emb N x).trans hx) (norm_nonneg _)))
      have n2 : ∀ x y : Q, ‖⟪x, ((Y.r r : ℂ) • hop Y r) y⟫_ℂ‖ ≤ b * (‖x‖ * ‖y‖) := fun x y => by
        refine (norm_inner_le_norm _ _).trans ?_
        have := ((((Y.r r : ℂ) • hop Y r).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _)))
        calc ‖x‖ * ‖((Y.r r : ℂ) • hop Y r) y‖ ≤ ‖x‖ * (b * ‖y‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ = _ := by ring
      rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_add]
      refine (norm_sub_le _ _).trans (add_le_add ((n2 _ _).trans ?_) ((n2 _ _).trans ?_))
      · exact mul_le_mul_of_nonneg_left (mul_le_mul (n1 m' _ (hpD r hr)) (hqD r hr) (norm_nonneg _) (by positivity)) hb0
      · exact mul_le_mul_of_nonneg_left (mul_le_mul (hpD r hr) (n1 m _ (hqD r hr)) (norm_nonneg _) hD0) hb0
    · exact hpt r (uIoc_subset_uIcc hr)
  have hend : ∀ r, Tendsto (fun N => F N r) atTop (𝓝 ⟪u r, W (v r)⟫_ℂ) := fun r =>
    (Y.P_tendsto (u r)).inner ((Wc.continuous.tendsto _).comp (Y.P_tendsto (v r)))
  have h1 := tendsto_nhds_unique (((hend t).sub (hend s)).congr fun N => (hint N).symm) hlim
  refine ⟨G, ?_, fun r hr p₁ q₁ h2 h3 => ?_, h1⟩
  · refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => (cF' N).aestronglyMeasurable) ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun r hr => hpt r (uIoc_subset_uIcc hr))
  · obtain rfl : p r = p₁ := Y.j.inj ((hp r hr).trans h2.symm)
    obtain rfl : q r = q₁ := Y.j.inj ((hq r hr).trans h3.symm)
    rfl

end overlap

section forms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem phase_form_eq (F : E →L[ℂ] E) {c : ℂ} (hc : ‖c‖ = 1) (q : E) : ⟪c • q, F (c • q)⟫_ℂ = ⟪q, F q⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hc]; simp

theorem comm_sum_left {ι : Type*} (F m m' : E →L[ℂ] E) (P : ι →₀ ℂ) (e : ι → E) (z : E) :
    ⟪m' (P.sum fun u c => c • e u), F z⟫_ℂ - ⟪P.sum fun u c => c • e u, F (m z)⟫_ℂ =
      P.sum fun u c => (starRingEnd ℂ) c * (⟪m' (e u), F z⟫_ℂ - ⟪e u, F (m z)⟫_ℂ) := by
  simp only [Finsupp.sum, map_sum, map_smul, sum_inner, inner_smul_left, mul_sub, Finset.sum_sub_distrib]

theorem comm_sum_right {ι : Type*} (F m m' : E →L[ℂ] E) (P : ι →₀ ℂ) (e : ι → E) (x : E) :
    ⟪m' x, F (P.sum fun u c => c • e u)⟫_ℂ - ⟪x, F (m (P.sum fun u c => c • e u))⟫_ℂ =
      P.sum fun u c => c * (⟪m' x, F (e u)⟫_ℂ - ⟪x, F (m (e u))⟫_ℂ) := by
  simp only [Finsupp.sum, map_sum, map_smul, inner_sum, inner_smul_right, mul_sub, Finset.sum_sub_distrib]

theorem comm_adj (F m m' : E →L[ℂ] E) (hF : ∀ x y, ⟪F x, y⟫_ℂ = ⟪x, F y⟫_ℂ) (u z : E) :
    ‖⟪m' u, F z⟫_ℂ - ⟪u, F (m z)⟫_ℂ‖ = ‖⟪m z, F u⟫_ℂ - ⟪z, F (m' u)⟫_ℂ‖ := by
  rw [← hF, ← hF u, ← inner_conj_symm, ← inner_conj_symm (F u), ← map_sub, RCLike.norm_conj, norm_sub_rev]

/-- **A commutator form with vector bounds is small off near vectors between which it is small.** -/
theorem comm_split {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ι : Type*} (F m m' : E →L[ℂ] E) (j : E →L[ℂ] K) {ρ Cx ζ η₁ η₂ : ℝ} (hρ : 0 ≤ ρ)
    {Cu : ι → ℝ} {Kc : ι → ι → ℝ} (P' P : ι →₀ ℂ) (e : ι → E) (p q : E) (h1 : ∀ z, ρ * ‖⟪m' z, F q⟫_ℂ - ⟪z, F (m q)⟫_ℂ‖ ≤ Cx * ‖j z‖)
    (h2 : ∀ u ∈ P'.support, ∀ z, ρ * ‖⟪m' (e u), F z⟫_ℂ - ⟪e u, F (m z)⟫_ℂ‖ ≤ Cu u * ‖j z‖) (hζ : 0 ≤ ζ)
    (h3 : ∀ u u', ρ * ‖⟪m' (e u), F (e u')⟫_ℂ - ⟪e u, F (m (e u'))⟫_ℂ‖ ≤ Kc u u' * ζ)
    (a1 : ‖j p - P'.sum fun u c => c • j (e u)‖ ≤ η₁) (a2 : ‖j q - P.sum fun u c => c • j (e u)‖ ≤ η₂) :
    ρ * ‖⟪m' p, F q⟫_ℂ - ⟪p, F (m q)⟫_ℂ‖ ≤
      |Cx| * η₁ + (P'.sum fun u c => ‖c‖ * |Cu u|) * η₂ + (P'.sum fun u c => P.sum fun u' c' => ‖c‖ * (‖c'‖ * |Kc u u'|)) * ζ := by
  set D : E → E → ℂ := fun p q => ⟪m' p, F q⟫_ℂ - ⟪p, F (m q)⟫_ℂ with hD
  set p' : E := P'.sum fun u c => c • e u with hp'
  set q' : E := P.sum fun u c => c • e u with hq'
  have ep' : j p' = P'.sum fun u c => c • j (e u) := by simp only [hp', Finsupp.sum, map_sum, map_smul]
  have eq' : j q' = P.sum fun u c => c • j (e u) := by simp only [hq', Finsupp.sum, map_sum, map_smul]
  have dl : ∀ x y z, D (x - y) z = D x z - D y z := fun x y z => by simp only [hD, map_sub, inner_sub_left]; ring
  have dr : ∀ x y z, D x (y - z) = D x y - D x z := fun x y z => by simp only [hD, map_sub, inner_sub_right]; ring
  have dsl : ∀ z, D p' z = P'.sum fun u c => (starRingEnd ℂ) c * D (e u) z := fun z => comm_sum_left F m m' P' e z
  have dsr : ∀ x, D x q' = P.sum fun u c => c * D x (e u) := fun x => comm_sum_right F m m' P e x
  have b1 : ρ * ‖D (p - p') q‖ ≤ |Cx| * η₁ := by
    refine (h1 (p - p')).trans (mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _))
    rw [map_sub, ep']; exact a1
  have b2 : ρ * ‖D p' (q - q')‖ ≤ (P'.sum fun u c => ‖c‖ * |Cu u|) * η₂ := by
    have c5 : ‖j (q - q')‖ ≤ η₂ := by rw [map_sub, eq']; exact a2
    calc ρ * ‖D p' (q - q')‖ ≤ ρ * ∑ u ∈ P'.support, ‖P' u‖ * ‖D (e u) (q - q')‖ := by
          rw [dsl]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hρ
          exact Finset.sum_congr rfl fun u _ => by rw [norm_mul, RCLike.norm_conj]
      _ = ∑ u ∈ P'.support, ‖P' u‖ * (ρ * ‖D (e u) (q - q')‖) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ∑ u ∈ P'.support, ‖P' u‖ * (|Cu u| * η₂) := Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          ((h2 u hu (q - q')).trans (mul_le_mul (le_abs_self _) c5 (norm_nonneg _) (abs_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [Finsupp.sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
  have b3 : ρ * ‖D p' q'‖ ≤ (P'.sum fun u c => P.sum fun u' c' => ‖c‖ * (‖c'‖ * |Kc u u'|)) * ζ := by
    calc ρ * ‖D p' q'‖ ≤ ρ * ∑ u ∈ P'.support, ‖P' u‖ * ∑ u' ∈ P.support, ‖P u'‖ * ‖D (e u) (e u')‖ := by
          rw [dsl]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)) hρ
          rw [norm_mul, RCLike.norm_conj, dsr]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun u' _ => norm_mul _ _))) (norm_nonneg _)
      _ = ∑ u ∈ P'.support, ∑ u' ∈ P.support, ‖P' u‖ * (‖P u'‖ * (ρ * ‖D (e u) (e u')‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u' _ => by ring
      _ ≤ ∑ u ∈ P'.support, ∑ u' ∈ P.support, ‖P' u‖ * (‖P u'‖ * (|Kc u u'| * ζ)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((h3 u u').trans (mul_le_mul_of_nonneg_right (le_abs_self _) hζ)) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by
          simp only [Finsupp.sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
  have hsplit : D p q = D (p - p') q + D p' (q - q') + D p' q' := by rw [dl, dr]; ring
  show ρ * ‖D p q‖ ≤ _
  rw [hsplit]
  have c1 := mul_le_mul_of_nonneg_left ((norm_add_le (D (p - p') q + D p' (q - q')) (D p' q')).trans (add_le_add_left (norm_add_le _ _) _)) hρ
  rw [mul_add, mul_add] at c1
  linarith

end forms

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 2. One number of points -/

section one

variable {g c : ℕ → ℝ → ℝ} {n : ℕ} {B : ℕ → ℕ → Obs}

/-- The matrix element of an insertion between two times as an integral of its velocity. -/
theorem latU_inner_eq {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n))
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g c n V) {v : ℕ} {h : Test L} {m m' : QN (n + 1) →L[ℂ] QN (n + 1)}
    (hm : ∀ q, embN (n + 1) (m q) = phaseU (smear L B n v h) (embN (n + 1) q)) (hm' : ∀ q, embN (n + 1) (m' q) = (phaseU (smear L B n v h)).symm (embN (n + 1) q))
    {x y : HN (n + 1)} (τ τ' : ℝ) (hx : ∃ q, embN (n + 1) q = V τ 0 x) (hy : ∃ q, embN (n + 1) q = V τ 0 y) :
    ∃ G : ℝ → ℂ, AEStronglyMeasurable G (volume.restrict (uIoc τ τ')) ∧ (∀ t ∈ uIcc τ τ', ∀ p q, embN (n + 1) p = V t 0 y → embN (n + 1) q = V t 0 x →
      G t = -Complex.I * (rate L g c n t : ℂ) * (⟪m' p, formM (n + 1) (eps g n t) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n t) (m q)⟫_ℂ)) ∧
      ⟪y, latU n (fun _ => B) V (τ', v, h) x⟫_ℂ - ⟪y, latU n (fun _ => B) V (τ, v, h) x⟫_ℂ = ∫ t in τ..τ', G t := by
  set Y := latSys T L g c n hd hc hr with hY
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  have hVY : ∀ t s, V t s = Y.V t s := fun t s => Y.eq_V Cc hCc hV.refl hV.continuous (fun σ x => weakAt_of_flow T hd hc hr hV Cc hCc σ x) t s
  set U := phaseU (smear L B n v h) with hU
  have comp : ∀ r y, V r τ (V τ 0 y) = V r 0 y := fun r y => congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.comp 0 τ r)
  have inv0 : ∀ r y, V r 0 (V 0 r y) = y := fun r y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.comp r 0 r)
    rw [hV.refl] at this
    exact this
  have hD : ∀ y : HN (n + 1), (∃ q, embN (n + 1) q = V τ 0 y) → ∃ D, ∀ r ∈ uIcc τ τ', ∃ q, Y.j.emb q = V r 0 y ∧ ‖q‖ ≤ D := by
    rintro y ⟨q, hq⟩
    obtain ⟨D, -, hD⟩ := Y.exists_form (max |τ| |τ'|)
    have ms : τ ∈ Icc (-(max |τ| |τ'|)) (max |τ| |τ'|) := abs_le.1 (le_max_left _ _)
    have mt : τ' ∈ Icc (-(max |τ| |τ'|)) (max |τ| |τ'|) := abs_le.1 (le_max_right _ _)
    refine ⟨D * ‖q‖, fun r hr => ?_⟩
    obtain ⟨q', k1, k2⟩ := hD τ ms r (uIcc_subset_Icc ms mt hr) q
    refine ⟨q', ?_, k2⟩
    rw [k1, ← hVY, ← comp]; exact congrArg _ hq
  obtain ⟨D₁, hD₁⟩ := hD x hx
  obtain ⟨D₂, hD₂⟩ := hD y hy
  obtain ⟨G, h1, h2, h3⟩ := overlap_eq Y Cc hCc (W := U) (m := m) (m' := m') hm hm' (hV.continuous 0 y) (hV.continuous 0 x)
    (weakAt_of_flow T hd hc hr hV Cc hCc 0 y) (weakAt_of_flow T hd hc hr hV Cc hCc 0 x) (s := τ) (t := τ') (D := max D₁ D₂)
    (fun r hr => by obtain ⟨q, k1, k2⟩ := hD₂ r hr; exact ⟨q, k1, k2.trans (le_max_right _ _)⟩)
    (fun r hr => by obtain ⟨q, k1, k2⟩ := hD₁ r hr; exact ⟨q, k1, k2.trans (le_max_left _ _)⟩)
  have hin : ∀ t, ⟪V t 0 y, U (V t 0 x)⟫_ℂ = ⟪y, latU n (fun _ => B) V (t, v, h) x⟫_ℂ := fun t => by
    rw [← LinearIsometryEquiv.inner_map_map (V t 0) y]
    congr 1
    exact (inv0 t _).symm
  refine ⟨G, h1, fun t ht p q hp hq => ?_, ?_⟩
  · refine (h2 t ht p q hp hq).trans ?_
    have k6 : ⟪Y.j.emb (m' p), Y.j.emb q⟫_ℂ = ⟪Y.j.emb p, Y.j.emb (m q)⟫_ℂ := by
      have j1 : Y.j.emb (m' p) = U.symm (Y.j.emb p) := hm' p
      have j2 : Y.j.emb (m q) = U (Y.j.emb q) := hm q
      rw [j1, j2, ← U.inner_map_map (U.symm _), LinearIsometryEquiv.apply_symm_apply]
    rw [inner_hop, inner_hop, k6, sub_sub_sub_cancel_right]
  · rw [hin, hin] at h3
    exact h3

variable (L g c B n) in
/-- **The velocity of the insertion `(v, h)` and its adjoint, at the time `t` and applied to the state `y`, are vectors of norm at most `C`**: the matrix elements of the commutator of the Hamiltonian with `e^{iΦ}` and with `e^{−iΦ}`, against any
vector `p` of the form domain, are at most `C ‖p‖`. -/
def VelocityAt (v : ℕ) (h : Test L) (t : ℝ) (y : HN (n + 1)) (C : ℝ) : Prop := ∃ q q₁ q₂ : QN (n + 1), embN (n + 1) q = y ∧
  embN (n + 1) q₁ = phaseU (smear L B n v h) y ∧ embN (n + 1) q₂ = (phaseU (smear L B n v h)).symm y ∧ ∀ p p₁ p₂ : QN (n + 1),
    embN (n + 1) p₁ = phaseU (smear L B n v h) (embN (n + 1) p) → embN (n + 1) p₂ = (phaseU (smear L B n v h)).symm (embN (n + 1) p) →
      |rate L g c n t| * ‖⟪p₂, formM (n + 1) (eps g n t) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n t) q₁⟫_ℂ‖ ≤ C * ‖embN (n + 1) p‖ ∧
      |rate L g c n t| * ‖⟪p₁, formM (n + 1) (eps g n t) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n t) q₂⟫_ℂ‖ ≤ C * ‖embN (n + 1) p‖

/-- **A state made at one time from the lowest state of that time has little energy above the lowest one**, at every coupling. -/
theorem made_energy (hL : 0 < L) (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v)) (θ : ℕ → ℝ → ℝ) (t : ℝ) (u : List (ℕ × Test L)) : ∃ E : ℝ, 0 ≤ E ∧ ∀ n, ∃ q : QN (n + 1),
    embN (n + 1) q = latMade T g θ (fun _ => B) n t u ∧ ((n : ℝ) + 1) * enN T n (eps g n t) q ≤ E := by
  induction u with
  | nil =>
    refine ⟨0, le_rfl, fun n => ?_⟩
    obtain ⟨q, h1, h2⟩ := enN_vac T n (eps_nonneg g n t)
    refine ⟨Complex.exp ((θ n t : ℂ) * Complex.I) • q, by rw [map_smul, h1]; rfl, le_of_eq ?_⟩
    have h3 : enN T n (eps g n t) (Complex.exp ((θ n t : ℂ) * Complex.I) • q) = enN T n (eps g n t) q := by
      have hp := norm_phase (θ n t)
      have h4 := phase_form_eq (formM (n + 1) (eps g n t)) hp q
      rw [enN_eq, enN_eq, h4, map_smul, norm_smul, hp, one_mul]
    rw [h3, h2, mul_zero]
  | cons a u ih =>
    obtain ⟨E, hE0, hE⟩ := ih
    obtain ⟨C, hC⟩ := hB a.1
    obtain ⟨b, hb0, hb⟩ := test_bound hL a.2
    refine ⟨2 * E + 2 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)), by positivity, fun n => ?_⟩
    obtain ⟨q, h1, h2⟩ := hE n
    obtain ⟨m, m', γ, hγ0, hγ, hm, hm', hW⟩ := insertion_energy T (hC n) a.2 hb
    refine ⟨m q, by rw [hm, h1]; rfl, ?_⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have k1 := hW (eps g n t) q
    have k2 := enN_nonneg T n (eps_nonneg g n t) (m' q)
    rw [h1, norm_latMade, one_pow, mul_one] at k1
    have k3 := mul_le_mul_of_nonneg_left (show enN T n (eps g n t) (m q) ≤ 2 * enN T n (eps g n t) q + 2 * γ by linarith) hn.le
    linarith

end one

/-! ## 3. States made at one time are dense at that time, along the lattices -/

/-- **At every time every state of the field is near states made at that time, along the lattices.** -/
theorem approx_made {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {θ : ℕ → ℝ → ℝ} {Q : GowdyField L} {Ω : ∀ τ, Q.H τ}
    (hV : Laws V) (hU : ∀ τ x, Q.U τ τ x = x) (hQ : Q.IsLimit T g A V r) (H : EvolutionClause T g A V r θ Q Ω) (t : ℝ) (w : List (Insertion L)) {η : ℝ} (hη : 0 < η) :
    ∃ P : List (ℕ × Test L) →₀ ℂ, ∀ᶠ k in atTop, ‖V (r k) t 0 (latState T L g (r k) A (V (r k)) w) - P.sum fun u c => c • latMade T g θ A (r k) t u‖ < η := by
  obtain ⟨z, hz, hz2⟩ := Metric.dense_iff.1 (H.cyclic t) (Q.U t 0 (Q.state w)) η hη
  obtain ⟨P, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz2
  refine ⟨P, ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
  set a : ∀ k, HN (r k + 1) := fun k => V (r k) t 0 (latState T L g (r k) A (V (r k)) w) with ha
  set s : ∀ k, HN (r k + 1) := fun k => P.sum fun u c => c • latMade T g θ A (r k) t u with hs
  set a' := Q.U t 0 (Q.state w) with ha'
  set s' := P.sum fun u c => c • made Q Ω t u with hs'
  have mat : ∀ u u' : List (ℕ × Test L), Tendsto (fun k => ⟪latMade T g θ A (r k) t u, latMade T g θ A (r k) t u'⟫_ℂ) atTop (𝓝 ⟪made Q Ω t u, made Q Ω t u'⟫_ℂ) := fun u u' => by
    have := H.matrix t t u u'
    rw [hU] at this
    exact this.congr fun k => by rw [hV.1]; rfl
  have l1 : Tendsto (fun k => ⟪a k, a k⟫_ℂ) atTop (𝓝 ⟪a', a'⟫_ℂ) := by
    rw [ha', LinearIsometryEquiv.inner_map_map]
    exact (hQ w w).congr fun k => by rw [ha]; exact (LinearIsometryEquiv.inner_map_map _ _ _).symm
  have l2 : Tendsto (fun k => ⟪s k, a k⟫_ℂ) atTop (𝓝 ⟪s', a'⟫_ℂ) := by
    simp only [hs, hs', Finsupp.sum, sum_inner, inner_smul_left]
    exact tendsto_finsetSum _ fun u _ => (H.mixed t u w).const_mul _
  have l3 : Tendsto (fun k => ⟪s k, s k⟫_ℂ) atTop (𝓝 ⟪s', s'⟫_ℂ) := by
    simp only [hs, hs', Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    exact tendsto_finsetSum _ fun u _ => (tendsto_finsetSum _ fun u' _ => (mat _ _).const_mul _).const_mul _
  have ex : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E), ‖x - y‖ ^ 2 = (⟪x, x⟫_ℂ).re - 2 * (⟪y, x⟫_ℂ).re + (⟪y, y⟫_ℂ).re := fun {E} _ _ x y => by
    have h1 := @norm_sub_sq ℂ _ _ _ _ y x
    have h2 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    have h3 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [norm_sub_rev, h1, h2, h3]
    show ‖y‖ ^ 2 - 2 * (⟪y, x⟫_ℂ).re + ‖x‖ ^ 2 = _
    ring
  have l4 : Tendsto (fun k => ‖a k - s k‖ ^ 2) atTop (𝓝 (‖a' - s'‖ ^ 2)) := by
    simp only [ex]
    exact (((Complex.continuous_re.tendsto _).comp l1).sub (((Complex.continuous_re.tendsto _).comp l2).const_mul 2)).add ((Complex.continuous_re.tendsto _).comp l3)
  filter_upwards [l4.eventually_lt_const (pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero)] with k hk
  exact lt_of_pow_lt_pow_left₀ 2 hη.le hk

/-! ## 4. The Gowdy couplings -/

/-- **The velocity of every insertion, applied to the states made by insertions, is bounded uniformly in the number of points**: to the states made from the lowest state of the time `0`, uniformly on bounded intervals of times, and at each time to the states made
at that time from the lowest state of that time. A named proposition, not proved. -/
def BoundedVelocity (L : ℝ) (g c : ℕ → ℝ → ℝ) (B : ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (θ : ℕ → ℝ → ℝ) : Prop := ∀ (v : ℕ) (h : Test L),
  (∀ (w : List (Insertion L)) (R : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-R) R, VelocityAt L g c n B v h t (V n t 0 (act n (fun _ => B) (V n) (vac0 T g n ()) w)) C) ∧
    ∀ (t : ℝ) (u : List (ℕ × Test L)), ∃ C : ℝ, ∀ᶠ n in atTop, VelocityAt L g c n B v h t (latMade T g θ (fun _ => B) n t u) C

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {θ : ℕ → ℝ → ℝ}
include hħ hZ hL hA

/-- **The matrix element of the velocity between two states made at one time is at most a multiple of `ħ Z`.** -/
theorem made_speed (v : ℕ) (h : Test L) (t : ℝ) (u u' : List (ℕ × Test L)) : ∃ K : ℝ, ∀ n, ∀ p q p₂ q₁ : QN (n + 1), embN (n + 1) p = latMade T (gRen Z ħ) θ (fun _ => A) n t u →
    embN (n + 1) q = latMade T (gRen Z ħ) θ (fun _ => A) n t u' → embN (n + 1) p₂ = (phaseU (smear L A n v h)).symm (embN (n + 1) p) → embN (n + 1) q₁ = phaseU (smear L A n v h) (embN (n + 1) q) →
      |rate L (gRen Z ħ) (cCl ħ) n t| * ‖⟪p₂, formM (n + 1) (eps (gRen Z ħ) n t) q⟫_ℂ - ⟪p, formM (n + 1) (eps (gRen Z ħ) n t) q₁⟫_ℂ‖ ≤ K * (ħ * Z ħ n) := by
  obtain ⟨E, hE0, hE⟩ := made_energy T (g := gRen Z ħ) hL hA θ t u
  obtain ⟨E', hE0', hE'⟩ := made_energy T (g := gRen Z ħ) hL hA θ t u'
  obtain ⟨C, hC⟩ := hA v
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  refine ⟨(2 * (E + E') + 8 * (2 * C ^ 2 * (L ^ 2 * b ^ 2))) / (2 * L), fun n p q p₂ q₁ hp hq hp₂ hq₁ => ?_⟩
  have h0 := mul_pos hħ (hZ n)
  have d := gRen_data n h0 hL
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set a := ħ * Z ħ n / (2 * L) with ha
  have ha0 : 0 < a := by positivity
  have e1 : |rate L (gRen Z ħ) (cCl ħ) n t| / ((n : ℝ) + 1) = a := by rw [gRen_rate n h0 hL, abs_of_nonneg (by positivity), ha]; field_simp
  have e2 : ∀ e : ℝ, rate L (gRen Z ħ) (cCl ħ) n t ^ 2 / ((n : ℝ) + 1) * e = a ^ 2 * (((n : ℝ) + 1) * e) := fun e => by rw [← e1, div_pow, sq_abs]; field_simp
  obtain ⟨p', k1, k2⟩ := hE n
  obtain rfl : p' = p := embN_injective (k1.trans hp.symm)
  obtain ⟨q', k3, k4⟩ := hE' n
  obtain rfl : q' = q := embN_injective (k3.trans hq.symm)
  refine (speed_le T d.1 d.2.1 d.2.2 (hC n) h hb ha0 (X := a ^ 2 * (E + E')) t (by rw [hp, norm_latMade]) (by rw [hq, norm_latMade]) hp₂ hq₁ ?_ ?_).trans (le_of_eq ?_)
  · rw [e2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [e2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [e1]
    have : 2 * (a ^ 2 * (E + E')) / a = 2 * a * (E + E') := by field_simp
    rw [this, ha]; field_simp; ring

variable {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hZ0 : Tendsto (fun k => Z ħ (r k)) atTop (𝓝 0)) (BV : BoundedVelocity T L (gRen Z ħ) (cCl ħ) A V θ)
  {Q : GowdyField L} {Ω : ∀ τ, Q.H τ} (hU : ∀ τ x, Q.U τ τ x = x) (hQ : Q.IsLimit T (gRen Z ħ) (fun _ => A) V r) (H : EvolutionClause T (gRen Z ħ) (fun _ => A) V r θ Q Ω)
include hV hr hZ0 BV hU hQ H

/-- **At every time the matrix elements of the velocity between two states of the field tend to `0`.** -/
theorem velocity_zero (v : ℕ) (h : Test L) (w w' : List (Insertion L)) (t : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, ∀ (m m' : QN (r k + 1) →L[ℂ] QN (r k + 1)) (p q : QN (r k + 1)),
    (∀ q, embN (r k + 1) (m q) = phaseU (smear L A (r k) v h) (embN (r k + 1) q)) → (∀ q, embN (r k + 1) (m' q) = (phaseU (smear L A (r k) v h)).symm (embN (r k + 1) q)) →
      embN (r k + 1) p = V (r k) t 0 (act (r k) (fun _ => A) (V (r k)) (vac0 T (gRen Z ħ) (r k) ()) w') →
        embN (r k + 1) q = V (r k) t 0 (act (r k) (fun _ => A) (V (r k)) (vac0 T (gRen Z ħ) (r k) ()) w) →
          |rate L (gRen Z ħ) (cCl ħ) (r k) t| * ‖⟪m' p, formM (r k + 1) (eps (gRen Z ħ) (r k) t) q⟫_ℂ - ⟪p, formM (r k + 1) (eps (gRen Z ħ) (r k) t) (m q)⟫_ℂ‖ ≤ η := by
  classical
  have hLaw := laws_of_flow hV
  obtain ⟨Cx, hCx⟩ := (BV v h).1 w |t|
  choose Cu hCu using (BV v h).2 t
  choose K hK using fun u u' => made_speed T hħ hZ hL hA (θ := θ) v h t u u'
  obtain ⟨P', hP'⟩ := approx_made T hLaw hU hQ H t w' (η := η / (3 * (|Cx| + 1))) (by positivity)
  set M := P'.sum fun u c => ‖c‖ * |Cu u| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun u _ => by positivity
  obtain ⟨P, hP⟩ := approx_made T hLaw hU hQ H t w (η := η / (3 * (M + 1))) (by positivity)
  set N := P'.sum fun u c => P.sum fun u' c' => ‖c‖ * (‖c'‖ * |K u u'|) with hN
  have hz : Tendsto (fun k => N * (ħ * Z ħ (r k))) atTop (𝓝 0) := by simpa using (hZ0.const_mul ħ).const_mul N
  filter_upwards [hP', hP, hr.eventually hCx, (P'.support.eventually_all).2 fun u _ => hr.eventually (hCu u), hz.eventually_le_const (show 0 < η / 3 by positivity)]
    with k a1 a2 a3 a4 a5 m m' p q hm hm' hp hq
  rw [latState_eq_act] at a1 a2
  have ex : ∀ u, ∃ q : QN (r k + 1), embN (r k + 1) q = latMade T (gRen Z ħ) θ (fun _ => A) (r k) t u := fun u => by
    obtain ⟨E, -, hE⟩ := made_energy T (g := gRen Z ħ) hL hA θ t u
    obtain ⟨q, h1, -⟩ := hE (r k)
    exact ⟨q, h1⟩
  choose e he using ex
  have hs := symm_of_one_le (one_le_formM (r k + 1) (eps_nonneg (gRen Z ħ) (r k) t))
  have key := comm_split (formM (r k + 1) (eps (gRen Z ħ) (r k) t)) m m' (embN (r k + 1)) (ρ := |rate L (gRen Z ħ) (cCl ħ) (r k) t|) (Cx := Cx) (ζ := ħ * Z ħ (r k))
    (η₁ := η / (3 * (|Cx| + 1))) (η₂ := η / (3 * (M + 1))) (abs_nonneg _) (Cu := Cu) (Kc := K) P' P e p q (fun z => ?_) (fun u hu z => ?_) (mul_pos hħ (hZ _)).le
    (fun u u' => hK u u' (r k) (e u) (e u') (m' (e u)) (m (e u')) (he u) (he u') (hm' _) (hm _)) (by simp only [he, hp]; exact a1.le) (by simp only [he, hq]; exact a2.le)
  · refine key.trans ?_
    have d1 : |Cx| * (η / (3 * (|Cx| + 1))) ≤ η / 3 :=
      (mul_le_mul_of_nonneg_right (show |Cx| ≤ |Cx| + 1 by linarith) (by positivity)).trans (le_of_eq (by field_simp))
    have d2 : M * (η / (3 * (M + 1))) ≤ η / 3 :=
      (mul_le_mul_of_nonneg_right (show M ≤ M + 1 by linarith) (by positivity)).trans (le_of_eq (by field_simp))
    linarith
  · obtain ⟨q₀, q₁, q₂, c1, c2, -, c4⟩ := a3 t (abs_le.1 le_rfl)
    obtain rfl : q₀ = q := embN_injective (c1.trans hq.symm)
    obtain rfl : q₁ = m q₀ := embN_injective (c2.trans (by rw [hm, hq]))
    exact (c4 z (m z) (m' z) (hm _) (hm' _)).1
  · obtain ⟨q₀, q₁, q₂, c1, -, c3, c4⟩ := a4 u hu
    obtain rfl : q₀ = e u := embN_injective (c1.trans (he u).symm)
    obtain rfl : q₂ = m' (e u) := embN_injective (c3.trans (by rw [hm', he]))
    refine le_trans (le_of_eq ?_) (c4 z (m z) (m' z) (hm _) (hm' _)).2
    exact congrArg (fun x : ℝ => |rate L (gRen Z ħ) (cCl ħ) (r k) t| * x) (comm_adj (formM (r k + 1) (eps (gRen Z ħ) (r k) t)) m m' hs (e u) z)

/-- **With `Z → 0` and a bounded velocity a field with the clause on the evolution stands still**, and has no light cones. Conditional on `BoundedVelocity`. -/
theorem no_field_of_velocity : ¬ Q.Clauses := fun hcl => by
  refine not_clauses_of_const T (laws_of_flow hV) hQ (fun v h τ σ => ?_) hcl
  refine ext_dense hcl.cyclic fun w => eq_of_inner hcl.cyclic fun w' => ?_
  set R := max |τ| |σ| with hR
  have ms : σ ∈ Icc (-R) R := abs_le.1 (le_max_right _ _)
  have mt : τ ∈ Icc (-R) R := abs_le.1 (le_max_left _ _)
  obtain ⟨Cx, hCx⟩ := (BV v h).1 w R
  obtain ⟨Cy, hCy⟩ := (BV v h).1 w' R
  obtain ⟨S, hS⟩ := hA v
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  -- the integrals, for all large numbers of points
  have key : ∀ k, ∃ G : ℝ → ℂ, (∀ t ∈ Icc (-R) R, VelocityAt L (gRen Z ħ) (cCl ħ) (r k) A v h t (V (r k) t 0 (act (r k) (fun _ => A) (V (r k)) (vac0 T (gRen Z ħ) (r k) ()) w)) Cx) →
      (∀ t ∈ Icc (-R) R, VelocityAt L (gRen Z ħ) (cCl ħ) (r k) A v h t (V (r k) t 0 (act (r k) (fun _ => A) (V (r k)) (vac0 T (gRen Z ħ) (r k) ()) w')) Cy) →
      AEStronglyMeasurable G (volume.restrict (uIoc σ τ)) ∧ (∀ t ∈ uIcc σ τ, ∃ (m m' : QN (r k + 1) →L[ℂ] QN (r k + 1)) (p q : QN (r k + 1)),
        (∀ q, embN (r k + 1) (m q) = phaseU (smear L A (r k) v h) (embN (r k + 1) q)) ∧ (∀ q, embN (r k + 1) (m' q) = (phaseU (smear L A (r k) v h)).symm (embN (r k + 1) q)) ∧
        embN (r k + 1) p = V (r k) t 0 (act (r k) (fun _ => A) (V (r k)) (vac0 T (gRen Z ħ) (r k) ()) w') ∧
        embN (r k + 1) q = V (r k) t 0 (act (r k) (fun _ => A) (V (r k)) (vac0 T (gRen Z ħ) (r k) ()) w) ∧
        ‖G t‖ = |rate L (gRen Z ħ) (cCl ħ) (r k) t| * ‖⟪m' p, formM (r k + 1) (eps (gRen Z ħ) (r k) t) q⟫_ℂ - ⟪p, formM (r k + 1) (eps (gRen Z ħ) (r k) t) (m q)⟫_ℂ‖) ∧
      ⟪latState T L (gRen Z ħ) (r k) (fun _ => A) (V (r k)) w', latState T L (gRen Z ħ) (r k) (fun _ => A) (V (r k)) ((τ, v, h) :: w)⟫_ℂ -
        ⟪latState T L (gRen Z ħ) (r k) (fun _ => A) (V (r k)) w', latState T L (gRen Z ħ) (r k) (fun _ => A) (V (r k)) ((σ, v, h) :: w)⟫_ℂ = ∫ t in σ..τ, G t := fun k => by
    by_cases hx : ∀ t ∈ Icc (-R) R, VelocityAt L (gRen Z ħ) (cCl ħ) (r k) A v h t (V (r k) t 0 (act (r k) (fun _ => A) (V (r k)) (vac0 T (gRen Z ħ) (r k) ()) w)) Cx
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    by_cases hy : ∀ t ∈ Icc (-R) R, VelocityAt L (gRen Z ħ) (cCl ħ) (r k) A v h t (V (r k) t 0 (act (r k) (fun _ => A) (V (r k)) (vac0 T (gRen Z ħ) (r k) ()) w')) Cy
    swap
    · exact ⟨0, fun _ h => absurd h hy⟩
    have d := gRen_data (r k) (mul_pos hħ (hZ (r k))) hL
    obtain ⟨m, m', -, -, -, hm, hm', -⟩ := insertion_energy T (hS (r k)) h hb
    obtain ⟨G, h1, h2, h3⟩ := latU_inner_eq T d.1 d.2.1 d.2.2 (hV (r k)) (B := A) hm hm' σ τ (by obtain ⟨q, _, _, a, -⟩ := hx σ ms; exact ⟨q, a⟩)
      (by obtain ⟨q, _, _, a, -⟩ := hy σ ms; exact ⟨q, a⟩)
    refine ⟨G, fun _ _ => ⟨h1, fun t ht => ?_, ?_⟩⟩
    · obtain ⟨q, _, _, a, -⟩ := hx t (uIcc_subset_Icc ms mt ht)
      obtain ⟨p, _, _, a', -⟩ := hy t (uIcc_subset_Icc ms mt ht)
      refine ⟨m, m', p, q, hm, hm', a', a, ?_⟩
      rw [h2 t ht p q a' a, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    · rw [← h3]
      simp only [latState_eq_act]
      rfl
  choose G hG using key
  have ev := (hr.eventually hCx).and (hr.eventually hCy)
  have hlim : Tendsto (fun k => ∫ t in σ..τ, G k t) atTop (𝓝 (∫ _ in σ..τ, (0 : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => |Cx|) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
    · filter_upwards [ev] with k hk using (hG k hk.1 hk.2).1
    · filter_upwards [ev] with k hk
      refine ae_of_all _ fun t ht => ?_
      have ht := uIoc_subset_uIcc ht
      obtain ⟨m, m', p, q, hm, hm', hp, hq, e⟩ := (hG k hk.1 hk.2).2.1 t ht
      obtain ⟨q₀, q₁, q₂, c1, c2, -, c4⟩ := hk.1 t (uIcc_subset_Icc ms mt ht)
      obtain rfl : q₀ = q := embN_injective (c1.trans hq.symm)
      obtain rfl : q₁ = m q₀ := embN_injective (c2.trans (by rw [hm, hq]))
      rw [e]
      refine ((c4 p (m p) (m' p) (hm _) (hm' _)).1).trans ?_
      rw [hp, LinearIsometryEquiv.norm_map, norm_act, vac0, norm_vac, mul_one]
      exact le_abs_self _
    · have ht := uIoc_subset_uIcc ht
      refine tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun η hη => ?_)
      filter_upwards [ev, velocity_zero T hħ hZ hL hV hA hr hZ0 BV hU hQ H v h w w' t (half_pos hη)] with k hk hs
      obtain ⟨m, m', p, q, hm, hm', hp, hq, e⟩ := (hG k hk.1 hk.2).2.1 t ht
      rw [dist_zero_right, norm_norm, e]
      exact (hs m m' p q hm hm' hp hq).trans_lt (half_lt_self hη)
  rw [intervalIntegral.integral_zero] at hlim
  have h2 := (hQ w' ((τ, v, h) :: w)).sub (hQ w' ((σ, v, h) :: w))
  refine sub_eq_zero.1 (tendsto_nhds_unique h2 (hlim.congr' ?_))
  filter_upwards [ev] with k hk using (hG k hk.1 hk.2).2.2.symm

end gowdy

/-- **`CoreInputs'` with insertions of a slope bounded in the number of points is incompatible with a bounded velocity, at every renormalisation.** -/
theorem core_no_velocity {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    (I : CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ) : ¬ BoundedVelocity T L (gRen Z ħ) (cCl ħ) A V θ := fun BV => by
  obtain ⟨q, hq, Q, h1, h2, ⟨Ω, h3⟩, -⟩ := exists_field_all hL (laws_of_flow hV) (fun n => by
    have d := gRen_data n (mul_pos hħ (hZ n)) hL
    exact flow_translation T d.1 d.2.1 d.2.2 (hV n)) I strictMono_id
  exact no_field_of_velocity T hħ hZ hL hV hA (strictMono_id.comp hq).tendsto_atTop ((core_Z_zero hħ hZ hL hV hA I).comp (strictMono_id.comp hq).tendsto_atTop) BV h2.evolution_refl h1 h3 h2

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.overlap_eq
#print axioms RH.GravityLaw.RootIILimit.made_energy
#print axioms RH.GravityLaw.RootIILimit.made_speed
#print axioms RH.GravityLaw.RootIILimit.approx_made
#print axioms RH.GravityLaw.RootIILimit.velocity_zero
#print axioms RH.GravityLaw.RootIILimit.no_field_of_velocity
#print axioms RH.GravityLaw.RootIILimit.core_no_velocity
