import Vendor.Whole.Dec25.WeakCoupling.DoubleGluing

/-!
# A row of `2ⁿ` plaquettes, glued by doubling, for SU(2): every doubling takes its drop off the twist cost

Plaquettes with Wilson's weight, glued in a row: two into one, two of those into one, and so on. `m = meanPlaq β` is the mean `½tr` of one plaquette, so the
loop around the row has mean `m^(2ⁿ)` (`row_piece`). `rowDrop β n` is the drop of doubling `n`.

* **`rowDrop_ge`**: `2 · 4ⁿ · m^(2ⁿ⁺¹) ≤ rowDrop β n`, at every `n` and every `β`. The factor `4ⁿ` is the square of the twist through each half; the last factor
  is the mean loop of the glued row.
* **`rowDrop_uniform`**: for any `σ < 2` and any number of doublings, at large enough `β` every one of them has a drop of at least `σ · 4ᵏ`.
* **`rowSeen_succ`**, `rowSeen_eq_cost`: `rowSeen β n` is the cost of the twist with the outer loop held, and one doubling sends it to twice itself less the drop.
  **`unit_cost_succ_le`**: the cost of a unit twist halves, as the area doubles, and falls by at least `½ m^(2ⁿ⁺¹)` more.
* `row_glue`: with Haar links, the plaquettes of a row are independent and Haar distributed, so the row may be written in its plaquettes.

This is the two-dimensional theory: a row has no closed surfaces, so its plaquettes are independent. In four dimensions they are not, and a unit twist does not
get its factor `½` from the area. For U(1) the same drops tend to zero (`RowDoublingU1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology
open YMCentre.Compactified (halfReTr)

/-! ### What is still seen after a gluing -/

/-- The variance of the current still seen in the glued plaquette. -/
def seen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → SUN 2) (X : Ω → ℝ) : ℝ :=
  Var[μ[X | MeasurableSpace.comap V inferInstance]; μ]

namespace Piece

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → SUN 2} {X : Ω → ℝ} {w r : ℝ} (hp : Piece μ V X w r)
include hp

lemma set_fst {F G : Ω → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    (h : ∀ B : Set (SUN 2), MeasurableSet B → ∫ ω in V ⁻¹' B, F ω ∂μ = ∫ ω in V ⁻¹' B, G ω ∂μ) {T : Set (SUN 2 × SUN 2)} (hT : MeasurableSet T) :
    ∫ p in (fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T, F p.1 ∂(μ.prod μ) = ∫ p in (fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T, G p.1 ∂(μ.prod μ) := by
  have := hp.prob
  have hS : MeasurableSet ((fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T) := ((hp.measV.comp measurable_fst).prodMk (hp.measV.comp measurable_snd)) hT
  rw [← integral_indicator hS, ← integral_indicator hS, integral_prod_symm _ ((hF.comp_fst μ).indicator hS),
    integral_prod_symm _ ((hG.comp_fst μ).indicator hS)]
  congr 1; ext y
  have hB : MeasurableSet {a : SUN 2 | (a, V y) ∈ T} := measurable_prodMk_right hT
  have e : ∀ K : Ω → ℝ, (∫ x, ((fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T).indicator (fun p : Ω × Ω => K p.1) (x, y) ∂μ) =
      ∫ ω in V ⁻¹' {a : SUN 2 | (a, V y) ∈ T}, K ω ∂μ := fun K => by
    rw [← integral_indicator (hp.measV hB)]; rfl
  rw [e, e, h _ hB]

lemma set_snd {F G : Ω → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    (h : ∀ B : Set (SUN 2), MeasurableSet B → ∫ ω in V ⁻¹' B, F ω ∂μ = ∫ ω in V ⁻¹' B, G ω ∂μ) {T : Set (SUN 2 × SUN 2)} (hT : MeasurableSet T) :
    ∫ p in (fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T, F p.2 ∂(μ.prod μ) = ∫ p in (fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T, G p.2 ∂(μ.prod μ) := by
  have := hp.prob
  have hS : MeasurableSet ((fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T) := ((hp.measV.comp measurable_fst).prodMk (hp.measV.comp measurable_snd)) hT
  rw [← integral_indicator hS, ← integral_indicator hS, integral_prod _ ((hF.comp_snd μ).indicator hS),
    integral_prod _ ((hG.comp_snd μ).indicator hS)]
  congr 1; ext x
  have hB : MeasurableSet {b : SUN 2 | (V x, b) ∈ T} := measurable_prodMk_left hT
  have e : ∀ K : Ω → ℝ, (∫ y, ((fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T).indicator (fun p : Ω × Ω => K p.2) (x, y) ∂μ) =
      ∫ ω in V ⁻¹' {b : SUN 2 | (V x, b) ∈ T}, K ω ∂μ := fun K => by
    rw [← integral_indicator (hp.measV hB)]; rfl
  rw [e, e, h _ hB]

/-- What the two halves see of the current is what each half sees of its own. -/
lemma condExp_halves : (μ.prod μ)[fun p : Ω × Ω => X p.1 + X p.2 | halves V] =ᵐ[μ.prod μ]
    fun p => (μ[X | MeasurableSpace.comap V inferInstance]) p.1 + (μ[X | MeasurableSpace.comap V inferInstance]) p.2 := by
  have := hp.prob
  set M : Ω → ℝ := μ[X | MeasurableSpace.comap V inferInstance] with hM
  have hXi : Integrable X μ := hp.memX.integrable one_le_two
  have hMi : Integrable M μ := integrable_condExp
  have hset : ∀ B : Set (SUN 2), MeasurableSet B → ∫ ω in V ⁻¹' B, M ω ∂μ = ∫ ω in V ⁻¹' B, X ω ∂μ := fun B hB =>
    setIntegral_condExp hp.measV.comap_le hXi ⟨B, hB, rfl⟩
  have hpair : Measurable[halves V] (fun p : Ω × Ω => (V p.1, V p.2)) := comap_measurable _
  have m1 : Measurable[halves V, MeasurableSpace.comap V inferInstance] (Prod.fst : Ω × Ω → Ω) := by
    rw [measurable_comap_iff]; exact measurable_fst.comp hpair
  have m2 : Measurable[halves V, MeasurableSpace.comap V inferInstance] (Prod.snd : Ω × Ω → Ω) := by
    rw [measurable_comap_iff]; exact measurable_snd.comp hpair
  have hMm : Measurable[MeasurableSpace.comap V inferInstance] M := stronglyMeasurable_condExp.measurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hp.halves_le ((hXi.comp_fst μ).add (hXi.comp_snd μ))
    (fun _ _ _ => ((hMi.comp_fst μ).add (hMi.comp_snd μ)).integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨T, hT, rfl⟩ := hs
    show ∫ x in (fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T, (M x.1 + M x.2) ∂(μ.prod μ) =
      ∫ x in (fun p : Ω × Ω => (V p.1, V p.2)) ⁻¹' T, (X x.1 + X x.2) ∂(μ.prod μ)
    rw [integral_add (hMi.comp_fst μ).integrableOn (hMi.comp_snd μ).integrableOn,
      integral_add (hXi.comp_fst μ).integrableOn (hXi.comp_snd μ).integrableOn, hp.set_fst hMi hXi hset hT, hp.set_snd hMi hXi hset hT]
  · exact ((hMm.comp m1).add (hMm.comp m2)).stronglyMeasurable.aestronglyMeasurable

/-- **One doubling:** the variance still seen doubles, less the drop. -/
theorem seen_double : seen (μ.prod μ) (fun p : Ω × Ω => V p.1 * V p.2) (fun p => X p.1 + X p.2) = 2 * seen μ V X - doubleDrop μ V X := by
  have := hp.prob
  have h1 := variance_step (whole_le_halves (V := V)) hp.halves_le hp.memSum
  have h2 : Var[(μ.prod μ)[fun p : Ω × Ω => X p.1 + X p.2 | halves V]; μ.prod μ] = 2 * seen μ V X := by
    rw [variance_congr hp.condExp_halves, variance_add_prod (hp.memX.condExp one_le_two) (hp.memX.condExp one_le_two), seen]; ring
  rw [h2] at h1
  have h3 : seen (μ.prod μ) (fun p : Ω × Ω => V p.1 * V p.2) (fun p => X p.1 + X p.2) =
      Var[(μ.prod μ)[fun p : Ω × Ω => X p.1 + X p.2 | whole V]; μ.prod μ] := rfl
  rw [h3, doubleDrop]
  linarith

end Piece

/-! ### The row -/

/-- The plaquettes of a row of length `2ⁿ`, paired up. -/
def Row : ℕ → Type
  | 0 => SUN 2
  | n + 1 => Row n × Row n

instance rowMeasurable : ∀ n, MeasurableSpace (Row n)
  | 0 => inferInstanceAs (MeasurableSpace (SUN 2))
  | n + 1 => @Prod.instMeasurableSpace _ _ (rowMeasurable n) (rowMeasurable n)

/-- One plaquette with Wilson's weight. -/
def plaqLaw (β : ℝ) : Measure (SUN 2) := (sunHaar 2).tilted fun U => β * halfReTr U

/-- Independent plaquettes with Wilson's weight. -/
def rowLaw (β : ℝ) : ∀ n, Measure (Row n)
  | 0 => plaqLaw β
  | n + 1 => (rowLaw β n).prod (rowLaw β n)

/-- The glued plaquette: the loop around the whole row. -/
def rowLoop : ∀ n, Row n → SUN 2
  | 0 => fun U => U
  | n + 1 => fun p => rowLoop n p.1 * rowLoop n p.2

/-- The twist current of the row: the sum of the currents of its plaquettes. -/
def rowCurrent (β : ℝ) : ∀ n, Row n → ℝ
  | 0 => fun U => β * tw U
  | n + 1 => fun p => rowCurrent β n p.1 + rowCurrent β n p.2

/-- The drop of doubling number `n`, from `2ⁿ` plaquettes to `2ⁿ⁺¹`. -/
def rowDrop (β : ℝ) (n : ℕ) : ℝ := doubleDrop (rowLaw β n) (rowLoop n) (rowCurrent β n)

/-- The variance of the row's current still seen in its outer loop. -/
def rowSeen (β : ℝ) (n : ℕ) : ℝ := seen (rowLaw β n) (rowLoop n) (rowCurrent β n)

lemma plaq_mean (β : ℝ) (f : C(SUN 2, ℝ)) : ∫ U, f U ∂(plaqLaw β) = I β f / Zβ β := by
  rw [plaqLaw, integral_tilted, I_apply, ← integral_div]
  congr 1; ext U; rw [smul_eq_mul, Zβ]; simp only [plaqWeight]; ring

lemma plaq_prob (β : ℝ) : IsProbabilityMeasure (plaqLaw β) := isProbabilityMeasure_tilted (integrable_sunHaar (continuous_plaqWeight β))

theorem plaq_piece (β : ℝ) : Piece (plaqLaw β) (fun U => U) (fun U => β * tw U) (meanPlaq β) (meanPlaq β) := by
  have := plaq_prob β
  have hc : ∀ g : C(SUN 2, ℝ), ∫ U, β * tw U * g U ∂(plaqLaw β) = β * (I β (C1 * g) / Zβ β) := fun g => by
    rw [← plaq_mean, ← integral_const_mul]
    congr 1; ext U; simp only [ContinuousMap.mul_apply, C1_apply]; ring
  refine ⟨this, measurable_id, ?_, ?_, plaq_mean β C0, ?_, ?_, ?_⟩
  · refine MemLp.of_bound (continuous_c1.measurable.const_mul β).aestronglyMeasurable |β| (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg β) ?_
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sum_sq U, sq_nonneg (c0 U), sq_nonneg (c2 U), sq_nonneg (c3 U)]
  · rw [show Measure.map (fun U : SUN 2 => U) (plaqLaw β) = plaqLaw β from Measure.map_id]
    intro g
    exact tilted_preserving ((measurePreserving_mul_right (sunHaar 2) g⁻¹).comp (measurePreserving_mul_left (sunHaar 2) g))
      (continuous_halfReTr.measurable.const_mul β) (fun U => by simp only [Function.comp, halfReTr_conj])
  · rw [show (fun U => β * tw U * c1 U) = fun U => β * tw U * C1 U from rfl, hc, show I β (C1 * C1) = N β from rfl, meanPlaq, ← beta_N]; ring
  · rw [show (fun U => β * tw U * c2 U) = fun U => β * tw U * C2 U from rfl, hc, I_12]; simp
  · rw [show (fun U => β * tw U * c3 U) = fun U => β * tw U * C3 U from rfl, hc, I_13]; simp

/-- A row of `2ⁿ` plaquettes is a piece: its loop has mean `m^(2ⁿ)`. -/
theorem row_piece (β : ℝ) : ∀ n, Piece (rowLaw β n) (rowLoop n) (rowCurrent β n) (meanPlaq β ^ 2 ^ n) (2 ^ n * meanPlaq β ^ 2 ^ n)
  | 0 => by
    have h := plaq_piece β
    have e1 : meanPlaq β ^ 2 ^ 0 = meanPlaq β := by simp
    have e2 : 2 ^ 0 * meanPlaq β = meanPlaq β := by simp
    rw [e1, e2]
    exact h
  | n + 1 => by
    have h := (row_piece β n).double
    have e1 : (meanPlaq β ^ 2 ^ n) ^ 2 = meanPlaq β ^ 2 ^ (n + 1) := by rw [← pow_mul, ← pow_succ]
    have e2 : 2 * meanPlaq β ^ 2 ^ n * (2 ^ n * meanPlaq β ^ 2 ^ n) = 2 ^ (n + 1) * meanPlaq β ^ 2 ^ (n + 1) := by rw [← e1]; ring
    rw [e1, e2] at h
    exact h

/-- **Every doubling has its drop:** at doubling `n` it is at least `2 · 4ⁿ · m^(2ⁿ⁺¹)`. -/
theorem rowDrop_ge (β : ℝ) (n : ℕ) : 2 * 4 ^ n * meanPlaq β ^ 2 ^ (n + 1) ≤ rowDrop β n := by
  have h := (row_piece β n).two_mul_sq_le_doubleDrop
  have e : 2 * (2 ^ n * meanPlaq β ^ 2 ^ n) ^ 2 = 2 * 4 ^ n * meanPlaq β ^ 2 ^ (n + 1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, mul_comm n 2, pow_mul]; norm_num; ring
  rwa [e] at h

/-- `rowSeen` doubles, less the drop. -/
theorem rowSeen_succ (β : ℝ) (n : ℕ) : rowSeen β (n + 1) = 2 * rowSeen β n - rowDrop β n := (row_piece β n).seen_double

/-- **The cost per unit twist.** The twist through a row of `2ⁿ` plaquettes is `2ⁿ`, so the cost of a unit twist is `rowSeen / 4ⁿ`. A doubling halves it, as
the area doubles, and takes off at least `½ m^(2ⁿ⁺¹)` more. -/
theorem unit_cost_succ_le (β : ℝ) (n : ℕ) :
    rowSeen β (n + 1) / 4 ^ (n + 1) ≤ (rowSeen β n / 4 ^ n) / 2 - 1 / 2 * meanPlaq β ^ 2 ^ (n + 1) := by
  have h := rowDrop_ge β n
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  rw [rowSeen_succ, pow_succ, div_le_iff₀ (by positivity)]
  have e : ((rowSeen β n / 4 ^ n) / 2 - 1 / 2 * meanPlaq β ^ 2 ^ (n + 1)) * (4 ^ n * 4) = 2 * rowSeen β n - 2 * 4 ^ n * meanPlaq β ^ 2 ^ (n + 1) := by
    field_simp; ring
  rw [e]; linarith

lemma row_variance (β : ℝ) : ∀ n, Var[rowCurrent β n; rowLaw β n] = 2 ^ n * (β * meanPlaq β)
  | 0 => by
    have := plaq_prob β
    have hp := plaq_piece β
    have e0 : ∫ U, β * tw U ∂(plaqLaw β) = 0 := by
      have h := hp.mean_lin 0 1 0 0
      simp only [zero_mul, one_mul, zero_add, add_zero] at h
      rw [integral_const_mul]
      exact mul_eq_zero_of_right β h
    have h : Var[fun U => β * tw U; plaqLaw β] = β * meanPlaq β := by
      rw [variance_eq_sub hp.memX, e0, ← hp.corr1, ← integral_const_mul]
      simp only [Pi.pow_apply]
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]
      congr 1; ext U; ring
    calc Var[rowCurrent β 0; rowLaw β 0] = β * meanPlaq β := h
      _ = _ := by simp
  | n + 1 => by
    have hp := row_piece β n
    have := hp.prob
    have h := variance_add_prod hp.memX hp.memX
    have ih := row_variance β n
    calc Var[rowCurrent β (n + 1); rowLaw β (n + 1)] = Var[rowCurrent β n; rowLaw β n] + Var[rowCurrent β n; rowLaw β n] := h
      _ = _ := by rw [ih, pow_succ]; ring

/-- **`rowSeen` is the cost of the twist with the outer loop held:** the mean second derivative of the energy, `2ⁿ β m`, less the variance of the current
with the loop held. -/
theorem rowSeen_eq_cost (β : ℝ) (n : ℕ) : rowSeen β n = 2 ^ n * (β * meanPlaq β) -
    ∫ x, (Var[rowCurrent β n; rowLaw β n | MeasurableSpace.comap (rowLoop n) inferInstance]) x ∂(rowLaw β n) := by
  have hp := row_piece β n
  have := hp.prob
  have h := integral_condVar_add_variance_condExp hp.measV.comap_le hp.memX
  rw [row_variance] at h
  rw [rowSeen, seen]; linarith

/-- **However many doublings are asked for, at weak enough coupling each of them has a drop as near `2 · 4ᵏ` as wished.** -/
theorem rowDrop_uniform {σ : ℝ} (hσ : σ < 2) (n : ℕ) : ∀ᶠ β in atTop, ∀ k ≤ n, σ * 4 ^ k ≤ rowDrop β k := by
  have hall : ∀ k ∈ Finset.range (n + 1), ∀ᶠ β in atTop, σ * 4 ^ k ≤ rowDrop β k := fun k _ => by
    have h : Tendsto (fun β => 2 * meanPlaq β ^ 2 ^ (k + 1)) atTop (𝓝 2) := by simpa using (tendsto_meanPlaq.pow (2 ^ (k + 1))).const_mul 2
    filter_upwards [h.eventually (lt_mem_nhds hσ)] with β hβ
    refine le_trans ?_ (rowDrop_ge β k)
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    nlinarith
  filter_upwards [(Filter.eventually_all_finset _).mpr hall] with β hβ k hk using hβ k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-! ### The links of a row -/

/-- Gluing for any group with a measure that left and right multiplication keep: `u` fixed, then integrated. -/
theorem glue_pi {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (N : ℕ) :
    MeasurePreserving (fun x : (Fin N → G) × (Fin (N + 1) → G) => fun i : Fin N => (x.2 i.castSucc)⁻¹ * x.1 i * x.2 i.succ)
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  have hm : Measurable (Function.uncurry fun (u : Fin (N + 1) → G) (A : Fin N → G) => fun i : Fin N => (u i.castSucc)⁻¹ * A i * u i.succ) := by
    refine measurable_pi_lambda _ fun i => ?_
    exact (((measurable_pi_apply i.castSucc).comp measurable_fst).inv.mul ((measurable_pi_apply i).comp measurable_snd)).mul
      ((measurable_pi_apply i.succ).comp measurable_fst)
  have hf : ∀ u : Fin (N + 1) → G, MeasurePreserving (fun A : Fin N → G => fun i : Fin N => (u i.castSucc)⁻¹ * A i * u i.succ)
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := fun u =>
    measurePreserving_pi (fun _ : Fin N => ν) (fun _ => ν) fun i =>
      (measurePreserving_mul_right ν (u i.succ)).comp (measurePreserving_mul_left ν (u i.castSucc)⁻¹)
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin (N + 1) => ν)).skew_product (μc := Measure.pi fun _ : Fin N => ν)
    (μd := Measure.pi fun _ : Fin N => ν) hm (Eventually.of_forall fun u => (hf u).map_eq)
  exact (measurePreserving_snd.comp h2).comp Measure.measurePreserving_swap

/-- **Gluing a row.** `A i` is the product of the outer links of plaquette `i` and `u i` the link between plaquettes `i - 1` and `i`. With Haar links the
plaquettes `(u i)⁻¹ A i u (i+1)` are independent and Haar distributed; their product along the row contains no inner link. -/
theorem row_glue (N : ℕ) : MeasurePreserving
    (fun x : (Fin N → SUN 2) × (Fin (N + 1) → SUN 2) => fun i : Fin N => (x.2 i.castSucc)⁻¹ * x.1 i * x.2 i.succ)
    ((Measure.pi fun _ => sunHaar 2).prod (Measure.pi fun _ => sunHaar 2)) (Measure.pi fun _ => sunHaar 2) := glue_pi (sunHaar 2) N

end RH.SharedLink

end
