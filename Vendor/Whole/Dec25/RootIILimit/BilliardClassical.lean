import Vendor.Whole.Dec25.RootIILimit.Existence

/-!
# The classical limit is not forced by the clauses; what it is on the lattices

`Existence.ClassicalOfLimits` asks that **every** family of limits of the lattices with the clauses has the classical limit. `ClassicalLimit` ties the field number `v` to the observable `f v`, and
the only link between the two in the statement is the condition on the renormalisation. `Renormalised'` asks that link at each number of points, as `ħ → 0`; the limit field sees only `n → ∞` at a
fixed `ħ`.

* `lateScale c ħ n`: the factor that is `1` for `n < 1/ħ` and `c ħ` after. `Renormalised'.late`: insertions multiplied by it still satisfy `Renormalised'` with the same `f`.
* `scaled c Q`: the field `Q` with `h ↦ c h` in the test functions. **`Clauses.scaled`**: it has all the clauses of `Q`. `scaled_isLimit`: it is the limit of the lattices with the late factor.
  `scaled_evolution`, `scaled_decouples`: with the clause on the evolution and the decoupling.
* **`not_classicalLimit_of_small`**: a family of fields in which the exponentials of a field with `f v` not zero on the table tend to `1` uniformly as `ħ → 0` has no classical limit in the sense of `ClassicalLimit`.
* **`classical_not_forced`**: so from any lattices with `Renormalised'`, bounded insertions, and a family of limits with everything `GowdyExistenceWith` asks but the classical limit (`AllButClassical`), one gets lattices with the
  same `f, Z, V`, with `Renormalised'`, bounded insertions, such a family of limits, and **no** classical limit; so `ClassicalOfLimits` fails for them. `renormalised'_not_enough`: no proof of `ClassicalOfLimits` can use only these properties, unless
  they are never met together. The clause that has to change is `Renormalised'.A_classical`: the factors `ζ ħ n v` have to be fixed as `n → ∞` at a fixed `ħ`, before `ħ → 0`. `Renormalised`, uniform in `n`, does not allow
  the late factor (`late_not_renormalised`).
* **`classicalLimit_iff_lattice`**: for limits with dense states `ClassicalLimit` **is** `LatticeClassical`: for every solution, for each `ħ` one finite combination of products of insertions whose norm on the lattices tends to `1`,
  and in which the exponentials of the fields are near those of the solution, for small `ħ` and then for large `n`. `classicalOfLimits_of_lattice`: the form in which it is used.

`LatticeClassical` is a named proposition, not proved. What would prove it is a statement of Egorov's type for the lattices with a bound uniform in `n`; no semiclassical statement about `ham` is in the tree, at any number of points.

Used by name: `ClassicalOfLimits` (`Existence.lean`), `ClassicalLimit`, `GowdyField.Clauses`, `const_vacuum` (`Root/`), `latState_eq_act`, `latU_sub_le`, `act` (`Words.lean`), `Renormalised'`, `scaleObs`
(`Statement.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open RH.GravityLaw.Gowdy (pt late)

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ}

/-! ## 1. Combinations -/

section comb

variable {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {Q : GowdyField L}

variable (L T g A V) in
/-- A finite combination of products of insertions, on `n + 1` points. -/
def combN (n : ℕ) (P : List (Insertion L) →₀ ℂ) : HN (n + 1) := Finsupp.linearCombination ℂ (fun w => latState T L g n A (V n) w) P

/-- The same in the field. -/
def combQ (Q : GowdyField L) (P : List (Insertion L) →₀ ℂ) : Q.H 0 := Finsupp.linearCombination ℂ (fun w => Q.state w) P

/-- The insertion `a` put in front. -/
def front (a : Insertion L) (P : List (Insertion L) →₀ ℂ) : List (Insertion L) →₀ ℂ := P.mapDomain (List.cons a)

theorem combN_front (n : ℕ) (a : Insertion L) (P : List (Insertion L) →₀ ℂ) : combN L T g A V n (front a P) = latU n A (V n) a (combN L T g A V n P) := by
  rw [combN, front, Finsupp.linearCombination_mapDomain, combN, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_smul]; rfl

theorem combQ_front (a : Insertion L) (P : List (Insertion L) →₀ ℂ) : combQ Q (front a P) = Q.W a.1 a.2.1 a.2.2 (combQ Q P) := by
  rw [combQ, front, Finsupp.linearCombination_mapDomain, combQ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_smul]; rfl

theorem tendsto_comb (hQ : Q.IsLimit T g A V r) (P P' : List (Insertion L) →₀ ℂ) :
    Tendsto (fun n => ⟪combN L T g A V (r n) P, combN L T g A V (r n) P'⟫_ℂ) atTop (𝓝 ⟪combQ Q P, combQ Q P'⟫_ℂ) := by
  simp only [combN, combQ, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ => (hQ _ _).const_mul _).const_mul _

theorem tendsto_norm_comb (hQ : Q.IsLimit T g A V r) (P : List (Insertion L) →₀ ℂ) : Tendsto (fun n => ‖combN L T g A V (r n) P‖) atTop (𝓝 ‖combQ Q P‖) := by
  have h := (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp (tendsto_comb hQ P P))
  have e : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (y : E), √(⟪y, y⟫_ℂ).re = ‖y‖ := fun {E} _ _ y => by
    rw [@norm_eq_sqrt_re_inner ℂ]; rfl
  rw [e] at h
  exact h.congr fun n => by rw [Function.comp_apply, Function.comp_apply, @norm_eq_sqrt_re_inner ℂ]; rfl

theorem combQ_sub (P P' : List (Insertion L) →₀ ℂ) : combQ Q (P - P') = combQ Q P - combQ Q P' := map_sub _ _ _

theorem combN_sub (n : ℕ) (P P' : List (Insertion L) →₀ ℂ) : combN L T g A V n (P - P') = combN L T g A V n P - combN L T g A V n P' := map_sub _ _ _

theorem mem_span_state {x : Q.H 0} (hx : x ∈ Submodule.span ℂ (range Q.state)) : ∃ P, combQ Q P = x := by
  rw [← Finsupp.range_linearCombination] at hx
  exact hx

/-- **An insertion that is near the identity on the lattices is near it in the limit.** -/
theorem near_one (hQ : Q.IsLimit T g A V r) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))) {τ : ℝ} {v : ℕ} {h : Test L} {δ : ℝ}
    (H : ∀ᶠ n in atTop, ∀ x, ‖latU (r n) A (V (r n)) (τ, v, h) x - x‖ ≤ δ * ‖x‖) (x : Q.H 0) : ‖Q.W τ v h x - x‖ ≤ δ * ‖x‖ := by
  have hcl : IsClosed {x : Q.H 0 | ‖Q.W τ v h x - x‖ ≤ δ * ‖x‖} := isClosed_le (by fun_prop) (by fun_prop)
  refine hcl.closure_subset_iff.2 (fun y hy => ?_) (hc x)
  obtain ⟨P, rfl⟩ := mem_span_state hy
  have h1 := tendsto_norm_comb hQ (front (τ, v, h) P - P)
  rw [combQ_sub, combQ_front] at h1
  refine le_of_tendsto_of_tendsto h1 ((tendsto_norm_comb hQ P).const_mul δ) ?_
  filter_upwards [H] with n hn
  rw [combN_sub, combN_front]
  exact hn _

end comb

/-! ## 2. A field with the test functions multiplied by a number -/

/-- The insertion with its test function multiplied by `c`. -/
def mulIns (c : ℝ) (a : Insertion L) : Insertion L := (a.1, a.2.1, c • a.2.2)

theorem mulIns_inv {c : ℝ} (hc : c ≠ 0) (w : List (Insertion L)) : (w.map (mulIns c⁻¹)).map (mulIns c) = w := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun a _ => by simp [mulIns, smul_smul, hc]

/-- The field `Q` with `c h` in place of `h`. -/
def scaled (c : ℝ) (Q : GowdyField L) : GowdyField L where
  H := Q.H
  normed := Q.normed
  inner := Q.inner
  complete := Q.complete
  vacuum := Q.vacuum
  φ τ v h := Q.φ τ v (c • h)
  U := Q.U
  R := Q.R

theorem scaled_W (c : ℝ) (Q : GowdyField L) (τ : ℝ) (v : ℕ) (h : Test L) : (scaled c Q).W τ v h = Q.W τ v (c • h) := rfl

theorem scaled_state (c : ℝ) (Q : GowdyField L) (w : List (Insertion L)) : (scaled c Q).state w = Q.state (w.map (mulIns c)) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Q.W a.1 a.2.1 (c • a.2.2)) ih

theorem smul_ne {c : ℝ} (hc : c ≠ 0) (h : Test L) (x : ℝ) : (c • h).1 x ≠ 0 ↔ h.1 x ≠ 0 := by
  show c * h.1 x ≠ 0 ↔ _
  simp [hc]

/-- **It has all the clauses of `Q`.** -/
theorem _root_.RH.GravityLaw.Root.GowdyField.Clauses.scaled {Q : GowdyField L} (H : Q.Clauses) {c : ℝ} (hc : c ≠ 0) : (scaled c Q).Clauses where
  cyclic := by
    refine H.cyclic.mono (Submodule.span_mono ?_)
    rintro _ ⟨w, rfl⟩
    exact ⟨w.map (mulIns c⁻¹), by rw [scaled_state, mulIns_inv hc]⟩
  evolution_refl := H.evolution_refl
  evolution_comp := H.evolution_comp
  time_continuous v h x := H.time_continuous v (c • h) x
  field_continuous τ v x η hη := by
    obtain ⟨r, δ, h1, h2⟩ := H.field_continuous τ v x η hη
    have hc' : 0 < |c| := abs_pos.2 hc
    refine ⟨r, δ / |c|, by positivity, fun h hh => h2 (c • h) fun j hj x => ?_⟩
    have e : iteratedDeriv j (c • h).1 x = c * iteratedDeriv j h.1 x := by
      show iteratedDeriv j (c • h.1) x = _
      rw [iteratedDeriv_const_smul_field]; rfl
    rw [e, abs_mul]
    calc _ ≤ |c| * (δ / |c|) := mul_le_mul_of_nonneg_left (hh j hj x) hc'.le
      _ = δ := by field_simp
  time_slice σ δ hδ := by
    refine (H.time_slice σ δ hδ).mono (Submodule.span_mono ?_)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w.map (mulIns c⁻¹), fun a ha => ?_, by rw [scaled_state, mulIns_inv hc]⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hw b hb
  rotation_group := H.rotation_group
  rotation_continuous := H.rotation_continuous
  rotation_vacuum := H.rotation_vacuum
  rotation_field a τ v h := H.rotation_field a τ v (c • h)
  causal v u h k τ σ hA := H.causal v u (c • h) (c • k) τ σ fun x y h1 h2 => hA x y ((smul_ne hc h x).1 h1) ((smul_ne hc k y).1 h2)
  signal q h0 h1 := by
    obtain ⟨v, u, h, k, τ, σ, a, b⟩ := H.signal q h0 h1
    refine ⟨v, u, c⁻¹ • h, c⁻¹ • k, τ, σ, fun x y h1 h2 => a x y ((smul_ne (inv_ne_zero hc) h x).1 h1) ((smul_ne (inv_ne_zero hc) k y).1 h2), ?_⟩
    rw [scaled_W, scaled_W, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, one_smul]
    exact b
  decoupling d hd := by
    obtain ⟨T0, h0⟩ := H.decoupling d hd
    refine ⟨T0, fun τ σ h1 h2 v h δ hδ S hS => h0 τ σ h1 h2 v (c • h) δ hδ S fun ρ u k hρ hk x => ?_⟩
    have h3 := hS ρ u (c⁻¹ • k) hρ (fun y hy => by
      obtain ⟨x, a, b⟩ := hk y ((smul_ne (inv_ne_zero hc) k y).1 hy)
      exact ⟨x, (smul_ne hc h x).1 a, b⟩) x
    rw [scaled_W, smul_smul, mul_inv_cancel₀ hc, one_smul] at h3
    exact h3

theorem smear_scale (A : ℕ → ℕ → Obs) (c : ℝ) (n v : ℕ) (h : Test L) : smear L (fun n v => scaleObs c (A n v)) n v h = smear L A n v (c • h) := by
  ext z
  rw [smear_apply, smear_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaleObs_apply, show (c • h).1 (i * (L / (n + 1))) = c * h.1 (i * (L / (n + 1))) from rfl]
  ring

section scaledLimit

variable {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ → ℝ} {A A' : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {Q : GowdyField L}

theorem latState_scale {n : ℕ} {c : ℝ} (hA : ∀ v, A' n v = scaleObs c (A n v)) (w : List (Insertion L)) :
    latState T L g n (fun _ => A') (V n) w = latState T L g n (fun _ => A) (V n) (w.map (mulIns c)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show V n 0 a.1 (phaseOp (smear L A' n a.2.1 a.2.2) (V n a.1 0 _)) = V n 0 a.1 (phaseOp (smear L A n a.2.1 (c • a.2.2)) (V n a.1 0 _))
    have e : smear L A' n a.2.1 a.2.2 = smear L A n a.2.1 (c • a.2.2) := by
      rw [← smear_scale]
      ext z
      rw [smear_apply, smear_apply, hA]
    rw [ih, e]

/-- The limit of the lattices whose insertions have the factor `c` from some number of points on. -/
theorem scaled_isLimit (hQ : Q.IsLimit T g (fun _ => A) V r) {c : ℝ} (hA : ∀ᶠ n in atTop, ∀ v, A' (r n) v = scaleObs c (A (r n) v)) :
    (scaled c Q).IsLimit T g (fun _ => A') V r := fun w w' => by
  have h1 := hQ (w.map (mulIns c)) (w'.map (mulIns c))
  have e : ⟪(scaled c Q).state w, (scaled c Q).state w'⟫_ℂ = ⟪Q.state (w.map (mulIns c)), Q.state (w'.map (mulIns c))⟫_ℂ := by
    rw [scaled_state, scaled_state]; rfl
  rw [e]
  refine h1.congr' ?_
  filter_upwards [hA] with n hn
  rw [latState_scale hn, latState_scale hn]

/-- The clause on the evolution goes over. -/
theorem scaled_evolution {θ : ℕ → ℝ → ℝ} {Ω : ∀ τ, Q.H τ} (H : EvolutionClause T g (fun _ => A) V r θ Q Ω) {c : ℝ} (hc : c ≠ 0)
    (hA : ∀ᶠ n in atTop, ∀ v, A' (r n) v = scaleObs c (A (r n) v)) : EvolutionClause T g (fun _ => A') V r θ (scaled c Q) Ω := by
  have hs : ∀ {n : ℕ}, (∀ v, A' n v = scaleObs c (A n v)) → ∀ v h, smear L A' n v h = smear L A n v (c • h) := fun {n} hn v h => by
    rw [← smear_scale]
    ext z
    rw [smear_apply, smear_apply, hn]
  have e1 : ∀ τ u, made (scaled c Q) Ω τ u = made Q Ω τ (u.map fun a => (a.1, c • a.2)) := fun τ u => by
    induction u with
    | nil => rfl
    | cons a u ih => exact congrArg (Q.φ τ a.1 (c • a.2)) ih
  have e2 : ∀ {n : ℕ}, (∀ v, A' n v = scaleObs c (A n v)) → ∀ τ u, latMade T g θ (fun _ => A') n τ u = latMade T g θ (fun _ => A) n τ (u.map fun a : ℕ × Test L => (a.1, c • a.2)) :=
    fun {n} hn τ u => by
      induction u with
      | nil => rfl
      | cons a u ih =>
        rw [List.map_cons, latMade, latMade, ih, hs hn]
  refine ⟨H.phase_zero, H.reference, fun τ => ?_, fun τ σ u u' => ?_, fun τ u w => ?_⟩
  · refine (H.cyclic τ).mono (Submodule.span_mono ?_)
    rintro _ ⟨u, rfl⟩
    refine ⟨u.map fun a => (a.1, c⁻¹ • a.2), ?_⟩
    rw [e1, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id u]
    exact List.map_congr_left fun a _ => by simp [smul_smul, hc]
  · rw [e1, e1]
    refine (H.matrix τ σ _ _).congr' ?_
    filter_upwards [hA] with n hn
    rw [e2 hn, e2 hn]
  · rw [e1, scaled_state]
    refine (H.mixed τ _ _).congr' ?_
    filter_upwards [hA] with n hn
    rw [e2 hn, latState_scale hn]

/-- The decoupling goes over. -/
theorem scaled_decouples {ρ : ℕ → ℝ} (H : Decouples T g (fun _ => A) V r ρ Q) {c : ℝ} (hA : ∀ᶠ n in atTop, ∀ v, A' (r n) v = scaleObs c (A (r n) v)) :
    Decouples T g (fun _ => A') V r ρ (scaled c Q) := fun w w' v h η hη => by
  obtain ⟨T0, h0⟩ := H (w.map (mulIns c)) (w'.map (mulIns c)) v (c • h) η hη
  refine ⟨T0, fun τ s hτ hs => ?_⟩
  filter_upwards [h0 τ s hτ hs, hA] with n a b
  have e : smear L A' (r n) v h = smear L A (r n) v (c • h) := by
    rw [← smear_scale]
    ext z
    rw [smear_apply, smear_apply, b]
  rw [latState_scale b, latState_scale b, scaled_state, scaled_state, latFree, e]
  exact a

end scaledLimit

/-! ## 3. The factor that comes late -/

theorem tendsto_mul_zero (C : ℝ) : Tendsto (fun ħ : ℝ => C * ħ) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous fun ħ : ℝ => C * ħ := by fun_prop
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rwa [mul_zero] at h1

/-- `1` for `n < 1/ħ`, and `c ħ` after. -/
def lateScale (c : ℝ → ℝ) (ħ : ℝ) (n : ℕ) : ℝ := if (n : ℝ) * ħ < 1 then 1 else c ħ

/-- **Insertions with a late factor still satisfy `Renormalised'`**, with the same observables. -/
theorem Renormalised'.late {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (H : Renormalised' Z A f) {c : ℝ → ℝ} (hc : ∀ ħ, 0 < ħ → 0 < c ħ) :
    Renormalised' Z (fun ħ n v => scaleObs (lateScale c ħ n) (A ħ n v)) f where
  Z_pos := H.Z_pos
  Z_classical := H.Z_classical
  A_classical := by
    obtain ⟨ζ, b, B, h1, h2, h3, h4, h5⟩ := H.A_classical
    have hl : ∀ n : ℕ, Tendsto (fun ħ => lateScale c ħ n) (𝓝[>] 0) (𝓝 1) := fun n => by
      refine tendsto_const_nhds.congr' ?_
      have h6 := tendsto_mul_zero (n : ℝ)
      filter_upwards [h6.eventually_lt_const one_pos] with ħ hħ
      rw [lateScale, if_pos hħ]
    refine ⟨fun ħ n v => lateScale c ħ n * ζ ħ n v, fun ħ n v => lateScale c ħ n * b ħ n v, B, fun ħ hħ n v => ?_, fun n v => ?_, fun n v => ?_, fun ħ hħ n v z => ?_, h5⟩
    · refine mul_pos ?_ (h1 ħ hħ n v)
      unfold lateScale
      split_ifs
      · exact one_pos
      · exact hc ħ hħ
    · simpa using (hl n).mul (h2 n v)
    · simpa using (hl n).mul (h3 n v)
    · rw [scaleObs_apply, h4 ħ hħ]; ring

/-- `Renormalised`, uniform in the number of points, does not allow a late factor `½`, when some observable is not zero. -/
theorem late_not_renormalised {Z : ℝ → ℕ → ℝ} {f : ℕ → Obs} {v : ℕ} {z : ℍ} (hz : (f v).1 z ≠ 0) :
    ¬ Renormalised Z (fun ħ n v => scaleObs (lateScale (fun _ => 1 / 2) ħ n) (f v)) f := fun H => by
  have hp : 0 < |(f v).1 z| := abs_pos.2 hz
  obtain ⟨δ, h1, h2⟩ := H.A_classical (|(f v).1 z| / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ / 2))
  have h3 := h2 (δ / 2) (half_pos h1) (half_lt_self h1) n v z
  rw [div_lt_iff₀ (half_pos h1)] at hn
  rw [scaleObs_apply, lateScale, if_neg (not_lt.2 hn.le), show 1 / 2 * (f v).1 z - (f v).1 z = -((f v).1 z / 2) by ring, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  exact lt_irrefl _ h3

/-! ## 4. No classical limit -/

/-- The constant test function. -/
def flatTest (L c : ℝ) : Test L := ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

/-- The point `¼ + iy` of the table. -/
def tilePt (y : ℝ) (hy : 1 < y) : ℍ := ⟨⟨1 / 4, y⟩, show 0 < y by linarith⟩

theorem tilePt_mem (y : ℝ) (hy : 1 < y) : tilePt y hy ∈ tile := by
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) < 1 / 4; norm_num
  · show (1 / 4 : ℝ) < 1 / 2; norm_num
  · show 1 < Complex.normSq ⟨1 / 4, y⟩
    rw [Complex.normSq_mk]; nlinarith

/-- Observables that distinguish the points of the table are not all zero on it. -/
theorem _root_.RH.GravityLaw.Root.Separating.exists_ne_zero {f : ℕ → Obs} (hf : Separating f) : ∃ z ∈ tile, ∃ v, (f v).1 z ≠ 0 := by
  have hne : tilePt 2 (by norm_num) ≠ tilePt 3 (by norm_num) := fun h => by
    have h1 : (2 : ℝ) = 3 := congrArg UpperHalfPlane.im h
    norm_num at h1
  obtain ⟨v, hv⟩ := hf _ (tilePt_mem 2 (by norm_num)) _ (tilePt_mem 3 (by norm_num)) hne
  by_cases h0 : (f v).1 (tilePt 2 (by norm_num)) = 0
  · exact ⟨_, tilePt_mem 3 (by norm_num), v, fun h1 => hv (h0.trans h1.symm)⟩
  · exact ⟨_, tilePt_mem 2 (by norm_num), v, h0⟩

/-- **A family of fields in which the exponentials of one field, whose observable is not zero on the table, tend to `1` uniformly has no classical limit.** -/
theorem not_classicalLimit_of_small (hL : 0 < L) {f : ℕ → Obs} {z : ℍ} (hz : z ∈ tile) {v : ℕ} (hv : (f v).1 z ≠ 0) {Q : ℝ → GowdyField L}
    (H : ∀ h : Test L, ∃ C : ℝ, ∀ ħ, 0 < ħ → ∀ x, ‖(Q ħ).W 1 v h x - x‖ ≤ C * ħ * ‖x‖) : ¬ ClassicalLimit L f Q := fun hcl => by
  -- the constant solution at that point
  have hpt : ∀ r : Coord 2, gowdyPt (fun _ => -Real.log z.im) (fun _ => z.re) r = z := fun r => by
    refine UpperHalfPlane.ext (Complex.ext rfl ?_)
    show Real.exp (- -Real.log z.im) = z.im
    rw [neg_neg, Real.exp_log z.im_pos]
  obtain ⟨a1, a2, a3, a4⟩ := const_vacuum (-Real.log z.im) z.re 0 0 L
  obtain ⟨x, h1, h2⟩ := hcl (fun _ => -Real.log z.im) (fun _ => z.re) (fun _ => 0) 0 1 1 a1 (fun _ _ => contDiffAt_const) a2 a3 (fun _ _ _ => rfl) (fun _ _ _ => rfl) a4
    one_pos ⟨1, fun τ _ θ => by rw [one_smul, hpt]; exact hz⟩
  set b := (f v).1 z with hb
  have h3 := h2 1 ⟨le_rfl, le_rfl⟩ v (flatTest L (1 / (L * b)))
  have e : ∫ θ in (0 : ℝ)..L, (flatTest L (1 / (L * b))).1 θ * (f v).1 (gowdyPt (fun _ => -Real.log z.im) (fun _ => z.re) (pt 1 θ)) = 1 := by
    simp only [hpt]
    show ∫ θ in (0 : ℝ)..L, 1 / (L * b) * b = 1
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [e] at h3
  -- but the matrix elements tend to one
  obtain ⟨C, hC⟩ := H (flatTest L (1 / (L * b)))
  have h4 : Tendsto (fun ħ => ⟪x ħ, (Q ħ).W 1 v (flatTest L (1 / (L * b))) (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h5 := tendsto_mul_zero C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h5
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have h6 : ⟪x ħ, (Q ħ).W 1 v (flatTest L (1 / (L * b))) (x ħ)⟫_ℂ - 1 = ⟪x ħ, (Q ħ).W 1 v (flatTest L (1 / (L * b))) (x ħ) - x ħ⟫_ℂ := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, h1 ħ hħ]; simp
    rw [h6]
    refine (norm_inner_le_norm _ _).trans ?_
    have := hC ħ hħ (x ħ)
    rw [h1 ħ hħ, mul_one] at this
    rw [h1 ħ hħ, one_mul]
    exact this
  have h7 := congrArg Complex.im (tendsto_nhds_unique h3 h4)
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at h7
  exact absurd h7 (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'

/-! ## 5. The clauses do not force the classical limit -/

section notForced

variable {κ : Type*} (T : WaveSystem κ) {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

theorem norm_scaleObs (c : ℝ) (g : Obs) : ‖(scaleObs c g).1‖ = |c| * ‖g.1‖ := by
  show ‖c • g.1‖ = _
  rw [norm_smul, Real.norm_eq_abs]

variable (L Z A V) in
/-- A family of limits of the lattices with **everything that `GowdyExistenceWith` asks of the fields except the classical limit**: the clauses, the clause on the evolution, the decoupling. -/
def AllButClassical (Q : ℝ → GowdyField L) : Prop := ∀ ħ, 0 < ħ → ∃ r : ℕ → ℕ, StrictMono r ∧ (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) r ∧ (Q ħ).Clauses ∧
  (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) r θ (Q ħ) Ω) ∧ Decouples T (gRen Z ħ) (fun _ => A ħ) (V ħ) r (freeRate L Z ħ) (Q ħ)

/-- **From lattices with a family of limits with everything but the classical limit, lattices with such a family and no classical limit**: the same observables, coupling and evolutions, insertions
with a late factor. -/
theorem classical_not_forced (hL : 0 < L) (hf : Separating f) (hR : Renormalised' Z A f) (hV : ∀ ħ, 0 < ħ → Laws (V ħ))
    (hA : ∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, ‖(A ħ n v).1‖ ≤ C) {Q : ℝ → GowdyField L} (hQ : AllButClassical L T Z A V Q) :
    ∃ c : ℝ → ℝ, (∀ ħ, 0 < ħ → 0 < c ħ) ∧ Renormalised' Z (fun ħ n v => scaleObs (lateScale c ħ n) (A ħ n v)) f ∧
      (∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, ‖(scaleObs (lateScale c ħ n) (A ħ n v)).1‖ ≤ C) ∧
      AllButClassical L T Z (fun ħ n v => scaleObs (lateScale c ħ n) (A ħ n v)) V (fun ħ => scaled (c ħ) (Q ħ)) ∧ ¬ ClassicalLimit L f (fun ħ => scaled (c ħ) (Q ħ)) ∧
      ¬ ClassicalOfLimits T L f Z (fun ħ n v => scaleObs (lateScale c ħ n) (A ħ n v)) V := by
  obtain ⟨z, hz, v, hv⟩ := hf.exists_ne_zero
  have hB : ∀ ħ, ∃ C : ℝ, 0 ≤ C ∧ (0 < ħ → ∀ n, ‖(A ħ n v).1‖ ≤ C) := fun ħ => by
    by_cases hħ : 0 < ħ
    · obtain ⟨C, hC⟩ := hA ħ hħ v
      exact ⟨C, (norm_nonneg _).trans (hC 0), fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hħ⟩
  choose B hB0 hB using hB
  set c : ℝ → ℝ := fun ħ => ħ / (B ħ + 1) with hc
  have hc0 : ∀ ħ, 0 < ħ → 0 < c ħ := fun ħ hħ => by have := hB0 ħ; simp only [hc]; positivity
  -- from some number of points on, the factor is `c ħ`
  have hlate : ∀ ħ, 0 < ħ → ∀ᶠ n : ℕ in atTop, lateScale c ħ n = c ħ := fun ħ hħ => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / ħ)] with n hn
    rw [div_le_iff₀ hħ] at hn
    rw [lateScale, if_neg (not_lt.2 hn)]
  have hall : AllButClassical L T Z (fun ħ n v => scaleObs (lateScale c ħ n) (A ħ n v)) V (fun ħ => scaled (c ħ) (Q ħ)) := fun ħ hħ => by
    obtain ⟨r, hr, h1, h2, ⟨θ, Ω, h3⟩, h4⟩ := hQ ħ hħ
    have h5 : ∀ᶠ n in atTop, ∀ v, scaleObs (lateScale c ħ (r n)) (A ħ (r n) v) = scaleObs (c ħ) (A ħ (r n) v) := by
      filter_upwards [hr.tendsto_atTop.eventually (hlate ħ hħ)] with n hn v
      rw [hn]
    exact ⟨r, hr, scaled_isLimit h1 h5, h2.scaled (hc0 ħ hħ).ne', ⟨θ, Ω, scaled_evolution h3 (hc0 ħ hħ).ne' h5⟩, scaled_decouples h4 h5⟩
  have hno : ¬ ClassicalLimit L f (fun ħ => scaled (c ħ) (Q ħ)) := by
    refine not_classicalLimit_of_small hL hz hv fun h => ?_
    obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ x, |h.1 x| ≤ b := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn h.2.1.continuous.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
      obtain ⟨y, hy, e⟩ := h.2.2.exists_mem_Ico₀ hL x
      rw [e]
      exact (hM y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)
    refine ⟨L * b, fun ħ hħ x => ?_⟩
    obtain ⟨r, hr, h1, h2, -⟩ := hall ħ hħ
    refine near_one h1 h2.cyclic ?_ x
    filter_upwards [hr.tendsto_atTop.eventually (hlate ħ hħ)] with n hn y
    refine (latU_sub_le _ ((hV ħ hħ).1 _) ((hV ħ hħ).2 _) hL.le 1 v h hb y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_scaleObs, hn, abs_of_pos (hc0 ħ hħ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 := hB ħ hħ (r n)
    have h7 := hB0 ħ
    show ħ / (B ħ + 1) * _ ≤ ħ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  refine ⟨c, hc0, hR.late hc0, fun ħ hħ u => ?_, hall, hno, fun H => hno (H _ fun ħ hħ => ?_)⟩
  · obtain ⟨C, hC⟩ := hA ħ hħ u
    have hC0 := (norm_nonneg _).trans (hC 0)
    refine ⟨max 1 (c ħ) * C, fun n => ?_⟩
    rw [norm_scaleObs]
    refine mul_le_mul ?_ (hC n) (norm_nonneg _) (by positivity)
    unfold lateScale
    split_ifs
    · rw [abs_one]; exact le_max_left _ _
    · rw [abs_of_pos (hc0 ħ hħ)]; exact le_max_right _ _
  · obtain ⟨r, hr, h1, h2, -⟩ := hall ħ hħ
    exact ⟨r, hr, h1, h2⟩

/-- **No proof of `ClassicalOfLimits` can use only `Renormalised'`, bounded insertions, the evolutions and the existence of a family of limits with everything else**: such a rule would be false as soon as
it applied to anything. -/
theorem renormalised'_not_enough (hL : 0 < L) (hf : Separating f) (hV : ∀ ħ, 0 < ħ → Laws (V ħ))
    (H : ∀ A : ℝ → ℕ → ℕ → Obs, Renormalised' Z A f → (∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, ‖(A ħ n v).1‖ ≤ C) → (∃ Q, AllButClassical L T Z A V Q) → ClassicalOfLimits T L f Z A V) :
    ¬ ∃ A : ℝ → ℕ → ℕ → Obs, Renormalised' Z A f ∧ (∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, ‖(A ħ n v).1‖ ≤ C) ∧ ∃ Q, AllButClassical L T Z A V Q := by
  rintro ⟨A, h1, h2, Q, h3⟩
  obtain ⟨c, -, a, b, d, -, e⟩ := classical_not_forced T hL hf h1 hV h2 h3
  exact e (H _ a b ⟨_, d⟩)

end notForced

/-! ## 6. The classical limit on the lattices -/

/-- What `ClassicalLimit` asks of a solution. -/
structure SolvesFor (L : ℝ) (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ) : Prop where
  smP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r
  smP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r
  smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r
  perP : ∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x)
  perP' : ∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x)
  perL : ∀ t x, T0 < t → lam (pt t (x + L)) = lam (pt t x)
  vacuum : IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0)
  start : T0 < τ₀
  table : ∃ g : W, ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (pt τ θ) ∈ tile

/-- The value of the exponential of a field on the solution. -/
def classVal (L : ℝ) (f : ℕ → Obs) (P P' : Coord 2 → ℝ) (τ : ℝ) (v : ℕ) (h : Test L) : ℂ :=
  Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I)

theorem classicalLimit_def (f : ℕ → Obs) (Q : ℝ → GowdyField L) : ClassicalLimit L f Q ↔ ∀ P P' lam T0 τ₀ τ₁, SolvesFor L P P' lam T0 τ₀ τ₁ →
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (classVal L f P P' τ v h)) :=
  ⟨fun H P P' lam T0 τ₀ τ₁ S => H P P' lam T0 τ₀ τ₁ S.smP S.smP' S.smL S.perP S.perP' S.perL S.vacuum S.start S.table,
    fun H P P' lam T0 τ₀ τ₁ a b c d e f g h i => H P P' lam T0 τ₀ τ₁ ⟨a, b, c, d, e, f, g, h, i⟩⟩

section lattice

variable {κ : Type*} (T : WaveSystem κ) (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))

variable (L) in
/-- **The classical limit on the lattices** `r ħ 0, r ħ 1, …` (a named proposition): for every solution there is for each `ħ > 0` one finite combination of products of insertions, the same at all numbers of points, whose norm tends to `1`,
such that for every time, field, test function and `η`, for all small `ħ` and then for all large numbers of points, the expectation of the exponential of the field is within `η` of its value on the solution. -/
def LatticeClassical (r : ℝ → ℕ → ℕ) : Prop := ∀ P P' lam T0 τ₀ τ₁, SolvesFor L P P' lam T0 τ₀ τ₁ → ∃ c : ℝ → (List (Insertion L) →₀ ℂ),
  (∀ ħ, 0 < ħ → Tendsto (fun n => ‖combN L T (gRen Z ħ) (fun _ => A ħ) (V ħ) (r ħ n) (c ħ)‖) atTop (𝓝 1)) ∧
    ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L) (η : ℝ), 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      ‖⟪combN L T (gRen Z ħ) (fun _ => A ħ) (V ħ) (r ħ n) (c ħ), latU (r ħ n) (fun _ => A ħ) (V ħ (r ħ n)) (τ, v, h)
        (combN L T (gRen Z ħ) (fun _ => A ħ) (V ħ) (r ħ n) (c ħ))⟫_ℂ - classVal L f P P' τ v h‖ ≤ η

variable {T f Z A V}

theorem tendsto_expect {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {Q : GowdyField L}
    (hQ : Q.IsLimit T g A V r) (a : Insertion L) (P : List (Insertion L) →₀ ℂ) :
    Tendsto (fun n => ⟪combN L T g A V (r n) P, latU (r n) A (V (r n)) a (combN L T g A V (r n) P)⟫_ℂ) atTop (𝓝 ⟪combQ Q P, Q.W a.1 a.2.1 a.2.2 (combQ Q P)⟫_ℂ) := by
  have h := tendsto_comb hQ P (front a P)
  rw [combQ_front] at h
  exact h.congr fun n => by rw [combN_front]

/-- **For limits with dense states the classical limit is that of the lattices.** -/
theorem classicalLimit_iff_lattice {Q : ℝ → GowdyField L} {r : ℝ → ℕ → ℕ} (hQ : ∀ ħ, 0 < ħ → (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (r ħ))
    (hc : ∀ ħ, 0 < ħ → Dense (Submodule.span ℂ (range (Q ħ).state) : Set ((Q ħ).H 0))) : ClassicalLimit L f Q ↔ LatticeClassical L T f Z A V r := by
  rw [classicalLimit_def]
  constructor
  · intro H P P' lam T0 τ₀ τ₁ S
    obtain ⟨x, h1, h2⟩ := H P P' lam T0 τ₀ τ₁ S
    have key : ∀ ħ, ∃ c, 0 < ħ → ‖combQ (Q ħ) c‖ = 1 ∧ ‖x ħ - combQ (Q ħ) c‖ ≤ 2 * ħ := fun ħ => by
      by_cases hħ : 0 < ħ
      · have hm : 0 < min ħ (1 / 2) := by positivity
        obtain ⟨y, hy, hs⟩ := Metric.dense_iff.1 (hc ħ hħ) (x ħ) _ hm
        obtain ⟨c, rfl⟩ := mem_span_state hs
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
        set y := combQ (Q ħ) c with hy0
        have a1 := abs_norm_sub_norm_le (x ħ) y
        rw [h1 ħ hħ] at a1
        have a2 := abs_le.1 (a1.trans hy.le)
        have a3 : min ħ (1 / 2) ≤ 1 / 2 := min_le_right _ _
        have hp : 0 < ‖y‖ := by linarith [a2.2]
        have e : combQ (Q ħ) (((‖y‖⁻¹ : ℝ) : ℂ) • c) = ((‖y‖⁻¹ : ℝ) : ℂ) • y := map_smul _ _ _
        refine ⟨((‖y‖⁻¹ : ℝ) : ℂ) • c, fun _ => ⟨?_, ?_⟩⟩
        · rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
        · have a4 : ‖y - ((‖y‖⁻¹ : ℝ) : ℂ) • y‖ = |1 - ‖y‖| := by
            have : y - ((‖y‖⁻¹ : ℝ) : ℂ) • y = ((1 - ‖y‖⁻¹ : ℝ) : ℂ) • y := by push_cast; rw [sub_smul, one_smul]
            rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            conv_lhs => rw [← abs_of_pos hp, ← abs_mul]
            rw [abs_of_pos hp, sub_mul, one_mul, inv_mul_cancel₀ hp.ne', abs_sub_comm]
          rw [e]
          calc _ ≤ ‖x ħ - y‖ + ‖y - ((‖y‖⁻¹ : ℝ) : ℂ) • y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ min ħ (1 / 2) + min ħ (1 / 2) := by rw [a4]; exact add_le_add hy.le (a1.trans hy.le)
            _ ≤ _ := by have := min_le_left ħ (1 / 2); linarith
      · exact ⟨0, fun h => absurd h hħ⟩
    choose c hc1 using key
    refine ⟨c, fun ħ hħ => ?_, fun τ hτ v h η hη => ?_⟩
    · rw [← (hc1 ħ hħ).1]; exact tendsto_norm_comb (hQ ħ hħ) _
    · filter_upwards [Metric.tendsto_nhds.1 (h2 τ hτ v h) (η / 4) (by positivity), Ioo_mem_nhdsGT (show 0 < η / 16 by positivity)] with ħ a b
      have hħ : 0 < ħ := b.1
      obtain ⟨n1, n2⟩ := hc1 ħ hħ
      rw [dist_eq_norm] at a
      set y := combQ (Q ħ) (c ħ)
      have a5 : ‖⟪y, (Q ħ).W τ v h y⟫_ℂ - ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ‖ ≤ 4 * ħ := by
        have e : ⟪y, (Q ħ).W τ v h y⟫_ℂ - ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ = -⟪x ħ - y, (Q ħ).W τ v h y⟫_ℂ - ⟪x ħ, (Q ħ).W τ v h (x ħ - y)⟫_ℂ := by
          rw [map_sub, inner_sub_left, inner_sub_right]; ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
        have m1 := norm_inner_le_norm (𝕜 := ℂ) (x ħ - y) ((Q ħ).W τ v h y)
        have m2 := norm_inner_le_norm (𝕜 := ℂ) (x ħ) ((Q ħ).W τ v h (x ħ - y))
        rw [LinearIsometryEquiv.norm_map, n1, mul_one] at m1
        rw [LinearIsometryEquiv.norm_map, h1 ħ hħ, one_mul] at m2
        linarith
      have a6 := Metric.tendsto_nhds.1 (tendsto_expect (hQ ħ hħ) (τ, v, h) (c ħ)) (η / 4) (by positivity)
      filter_upwards [a6] with n hn
      rw [dist_eq_norm] at hn
      refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪y, (Q ħ).W τ v h y⟫_ℂ _).trans ?_
      have a7 := norm_sub_le_norm_sub_add_norm_sub ⟪y, (Q ħ).W τ v h y⟫_ℂ ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ (classVal L f P P' τ v h)
      have a8 := b.2
      linarith [hn.le]
  · intro H P P' lam T0 τ₀ τ₁ S
    obtain ⟨c, h1, h2⟩ := H P P' lam T0 τ₀ τ₁ S
    refine ⟨fun ħ => combQ (Q ħ) (c ħ), fun ħ hħ => tendsto_nhds_unique (tendsto_norm_comb (hQ ħ hħ) _) (h1 ħ hħ), fun τ hτ v h => ?_⟩
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [h2 τ hτ v h (η / 2) (half_pos hη), self_mem_nhdsWithin] with ħ a hħ
    rw [dist_eq_norm]
    exact (le_of_tendsto ((tendsto_expect (hQ ħ hħ) (τ, v, h) (c ħ)).sub_const _).norm a).trans_lt (half_lt_self hη)

/-- **`ClassicalOfLimits` from the classical limit of the lattices**, asked along every family of sequences of lattices. -/
theorem classicalOfLimits_of_lattice (H : ∀ r : ℝ → ℕ → ℕ, (∀ ħ, 0 < ħ → StrictMono (r ħ)) → LatticeClassical L T f Z A V r) : ClassicalOfLimits T L f Z A V := fun Q hQ => by
  choose! r h1 h2 h3 using hQ
  exact (classicalLimit_iff_lattice h2 fun ħ hħ => (h3 ħ hħ).cyclic).2 (H r h1)

/-- Along all the lattices it gives it along every sequence. -/
theorem LatticeClassical.along (H : LatticeClassical L T f Z A V fun _ n => n) {r : ℝ → ℕ → ℕ} (hr : ∀ ħ, 0 < ħ → StrictMono (r ħ)) : LatticeClassical L T f Z A V r :=
  fun P P' lam T0 τ₀ τ₁ S => by
    obtain ⟨c, h1, h2⟩ := H P P' lam T0 τ₀ τ₁ S
    refine ⟨c, fun ħ hħ => (h1 ħ hħ).comp (hr ħ hħ).tendsto_atTop, fun τ hτ v h η hη => ?_⟩
    filter_upwards [h2 τ hτ v h η hη, self_mem_nhdsWithin] with ħ a hħ
    exact (hr ħ hħ).tendsto_atTop.eventually a

end lattice

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.Root.GowdyField.Clauses.scaled
#print axioms RH.GravityLaw.RootIILimit.Renormalised'.late
#print axioms RH.GravityLaw.RootIILimit.late_not_renormalised
#print axioms RH.GravityLaw.RootIILimit.not_classicalLimit_of_small
#print axioms RH.GravityLaw.RootIILimit.classical_not_forced
#print axioms RH.GravityLaw.RootIILimit.renormalised'_not_enough
#print axioms RH.GravityLaw.RootIILimit.classicalLimit_iff_lattice
#print axioms RH.GravityLaw.RootIILimit.classicalOfLimits_of_lattice
