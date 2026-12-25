import Vendor.Whole.Dec25.YmGapSupplied.ClassStep

/-!
# Nine class inputs of ym_gap are one statement, and it has no class in it

ym_gap asks, as separate open inputs, for a "class model of the descent" (`ClassClock.ClassBlockModel`,
`.lake/ym_gap/YMGap/ClassClock.lean:299`) on some half-step family: `ClassBlockInput`, `ClassBlockInput23`, `ClassBlockInput167`,
`ClassBlockInputOnLine`, `ClassBlockInputHeat`, `AreaClassInput`, `CoarseClassInput`, `CornerClassInput`. Each was offered as the
bridge from the lattice classes (Brandt matrices, Ramanujan) to the 4D Wilson theory.

**They are all equivalent to one statement about the Wilson theory alone**, `DescentDecay`: the projected and the conditional
terms of the descent decay exponentially at some rate (`ProjectedDecay ∧ ConditionalDecay`, `ReferenceLevel.lean:2410`, `:2482`).

The reason is in the shape of the model. It asks that a term at distance `r` be at most `K |⟨f, S^{J(r)} h⟩|` for *some* bounded
observables `f, h`, chosen after the configuration, and *some* clock `J` bounded below only. A power `S^{2k}` of the step on an
observable `u` of the classes is at least geometric (`ip_iterate_ge`, from Cauchy-Schwarz), so a clock slow enough makes the
right side larger than any given exponential. Hence `exists_classBlockModel_of_decay`: from a decay at any rate there is a model on
**every** family with one observable the walk does not kill (`Live`), at **every** coupling `β ≥ 0`. Neither the level, nor the
bound of Ramanujan, nor the coupling is seen by the input. In particular the "corner" `π/n` of `CornerClassInput` is met by
`β = 0`, whose link angle is `π/2`.

So the class block models are not a bridge: supplying the number theory (Ramanujan at every level, today's
`RH.IcosianEveryLevel`) cannot help with them. What is open is `DescentDecay`. This says nothing about reading A
(`ClassTimeModel`), whose field `time` is an equality.

**Setting.** The Yang-Mills objects these inputs speak of (`YM.Family`, `YM.Spec.Final`, the insertions) are OpenAI's and need
their whole submission, which is not at this pin. The inputs use them only through what `World` and `Descent` list: a type of
groups, the families, the property `Makes`, and for each family the two terms as functions of the insertions and the distance.
The definitions below are ym_gap's with those names in place of theirs (source lines cited), and the theorems hold for every
`World`, theirs among them. The half-step families, the gauge group, the Haar measure and the operator are the real ones.

Used by name: `abs_pair_iterate_le` (ym_gap's contraction, `ClassStep.lean`), `YangMills.Walk.ip_step_left`, `ip_sq_le`,
`YangMills.HalfStepFamily.ramanujan_iff_heat`, `onLine_of_ramanujan`, `ramanujan_of_onLine`, and the levels 23 and 167.
New: `ip_iterate_ge`, `exists_classBlockModel_of_decay`, `class_inputs_tfae`, `coarseClassInput_iff`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YmGapSupplied

open MeasureTheory YM Finset Filter YangMills
open YangMills.LatticeLetter

/-! ## 1. A power of a reversible walk is at least geometric -/

section walk

variable {ι : Type*} [Fintype ι]

/-- The powers of a reversible step are symmetric. -/
lemma ip_iterate (w : Walk ι) (k : ℕ) : ∀ u v : ι → ℝ, w.ip (w.step^[k] u) v = w.ip u (w.step^[k] v) := by
  induction k with
  | zero => intro u v; rfl
  | succ k ih =>
    intro u v
    rw [Function.iterate_succ_apply, ih, Walk.ip_step_left, Function.iterate_succ_apply']

/-- **A power of a reversible walk is at least geometric**: if the step does not kill `u`, then
`⟨u, P^{2k} u⟩ ≥ a ρᵏ` for some `a > 0` and `0 < ρ < 1`. The squares `‖Pᵏ u‖²` are log-convex by Cauchy-Schwarz. -/
theorem ip_iterate_ge (w : Walk ι) (u : ι → ℝ) (h1 : 0 < w.ip (w.step u) (w.step u)) :
    ∃ a ρ : ℝ, 0 < a ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, a * ρ ^ k ≤ w.ip u (w.step^[2 * k] u) := by
  set A : ℕ → ℝ := fun k => w.ip (w.step^[k] u) (w.step^[k] u) with hA
  have hself : ∀ v : ι → ℝ, 0 ≤ w.ip v v := fun v =>
    Finset.sum_nonneg fun i _ => mul_nonneg (w.π_pos i).le (mul_self_nonneg _)
  have hconv : ∀ k, A (k + 1) ^ 2 ≤ A k * A (k + 2) := by
    intro k
    have e : A (k + 1) = w.ip (w.step^[k] u) (w.step^[k + 2] u) := by
      simp only [hA]
      rw [Function.iterate_succ_apply' w.step k u, Walk.ip_step_left, ← Function.iterate_succ_apply' w.step k u,
        ← Function.iterate_succ_apply' w.step (k + 1) u]
    rw [e]
    exact Walk.ip_sq_le w _ _
  have hA1 : 0 < A 1 := h1
  have hA0 : 0 < A 0 := by
    rcases (hself u).eq_or_lt with h | h
    · have h2 := hconv 0
      have h0 : A 0 = 0 := h.symm
      rw [h0, zero_mul] at h2
      nlinarith [pow_pos hA1 2]
    · exact h
  have hind : ∀ k, 0 < A k ∧ A 1 / A 0 * A k ≤ A (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨hA0, le_of_eq (by field_simp)⟩
    | succ k ih =>
      obtain ⟨hk, hr⟩ := ih
      have hk1 : 0 < A (k + 1) := lt_of_lt_of_le (mul_pos (div_pos hA1 hA0) hk) hr
      refine ⟨hk1, ?_⟩
      have h2 := hconv k
      have h3 : A 1 / A 0 * A k * A (k + 1) ≤ A k * A (k + 2) := by
        calc A 1 / A 0 * A k * A (k + 1) ≤ A (k + 1) * A (k + 1) := mul_le_mul_of_nonneg_right hr hk1.le
          _ = A (k + 1) ^ 2 := (sq _).symm
          _ ≤ _ := h2
      have h4 : A k * (A 1 / A 0 * A (k + 1)) ≤ A k * A (k + 2) := by linarith
      exact le_of_mul_le_mul_left h4 hk
  refine ⟨A 0, min (A 1 / A 0) (1 / 2), hA0, lt_min (div_pos hA1 hA0) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun k => ?_⟩
  have hρ0 : 0 ≤ min (A 1 / A 0) (1 / 2) := (lt_min (div_pos hA1 hA0) (by norm_num)).le
  have hk : A 0 * min (A 1 / A 0) (1 / 2) ^ k ≤ A k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc A 0 * min (A 1 / A 0) (1 / 2) ^ (k + 1)
          = min (A 1 / A 0) (1 / 2) * (A 0 * min (A 1 / A 0) (1 / 2) ^ k) := by ring
        _ ≤ min (A 1 / A 0) (1 / 2) * A k := mul_le_mul_of_nonneg_left ih hρ0
        _ ≤ A 1 / A 0 * A k := mul_le_mul_of_nonneg_right (min_le_left _ _) (hind k).1.le
        _ ≤ A (k + 1) := (hind k).2
  have e : A k = w.ip u (w.step^[2 * k] u) := by
    simp only [hA]
    rw [ip_iterate, two_mul, Function.iterate_add_apply]
  rw [← e]
  exact hk

end walk

/-! ## 2. The families that are not killed -/

/-- **A live family**: some observable of the classes with weighted sum zero is not killed by one half-step. -/
def Live {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) : Prop :=
  ∃ u : ι → ℝ, F.walk.wsum u = 0 ∧ 0 < F.walk.ip (F.walk.step u) (F.walk.step u)

/-- A family is live as soon as some class `i` has a half-step to a class `a` and none to a class `b`. -/
theorem live_of_count {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (i a b : ι)
    (ha : F.count i a ≠ 0) (hb : F.count i b = 0) : Live F := by
  classical
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  set u : ι → ℝ := fun j => if j = a then F.mass b else if j = b then -F.mass a else 0 with hu
  have hsum : ∀ g : ι → ℝ, ∑ j, g j * u j = g a * F.mass b - g b * F.mass a := by
    intro g
    have e : ∀ j, g j * u j = (if j = a then g a * F.mass b else 0) + if j = b then -(g b * F.mass a) else 0 := by
      intro j
      simp only [hu]
      by_cases h1 : j = a
      · subst h1; simp [hab]
      · by_cases h2 : j = b
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  refine ⟨u, ?_, ?_⟩
  · show ∑ j, F.mass j * u j = 0
    rw [hsum]; ring
  · have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
    have hs : F.walk.step u i = (F.count i a : ℝ) / ((F.q : ℝ) + 1) * F.mass b := by
      show ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j = _
      rw [hsum, hb]; simp
    have hpos : 0 < F.walk.step u i := by
      rw [hs]
      have : (0 : ℝ) < F.count i a := by exact_mod_cast Nat.pos_of_ne_zero ha
      have := F.mass_pos b
      positivity
    show 0 < ∑ j, F.mass j * (F.walk.step u j * F.walk.step u j)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (F.mass_pos j).le (mul_self_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (F.mass_pos i) (mul_pos hpos hpos)⟩

/-! ## 3. Observables of the class alone, under the step with a holonomy -/

section cst

variable (G : Gauge) {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- An observable of the class, constant in the holonomy. -/
def cst (u : ι → ℝ) : ι → G.El → ℝ := fun j _ => u j

lemma holonomyStep_cst {β : ℝ} (hβ : 0 ≤ β) (u : ι → ℝ) :
    holonomyStep G F β (cst G u) = cst G (F.walk.step u) := by
  funext i g
  show linkStep G β (fun _ => F.walk.step u i) g / linkZ G β = F.walk.step u i
  rw [linkStep_const, mul_div_cancel_left₀ _ (linkZ_pos G hβ).ne']

lemma iterate_cst {β : ℝ} (hβ : 0 ≤ β) (u : ι → ℝ) (t : ℕ) :
    (holonomyStep G F β)^[t] (cst G u) = cst G (F.walk.step^[t] u) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, holonomyStep_cst G F hβ, Function.iterate_succ_apply']

lemma pair_cst (u v : ι → ℝ) : pair G F (cst G u) (cst G v) = F.walk.ip u v :=
  Finset.sum_congr rfl fun j _ => by
    show F.mass j * ∫ _g : G.El, u j * v j ∂G.probHaar = F.mass j * (u j * v j)
    rw [integral_const_prob]

lemma wmean_cst (u : ι → ℝ) : wmean G F (cst G u) = F.walk.wsum u :=
  Finset.sum_congr rfl fun j _ => by
    show F.mass j * ∫ _g : G.El, u j ∂G.probHaar = F.mass j * u j
    rw [integral_const_prob]

end cst

/-! ## 4. The two terms of the descent, and the class block model -/

/-- **What the decay statements of the descent read off a family.** `Pt N p` the sites of the lattice at cutoff `N` and volume `p`,
`dist` the physical distance `‖place o‖`, `Shaped` ym_gap's `WilsonFamily.Shaped`, and the two terms of the descent to level `j`
on two groups of insertions (`History.projectedTerm`, `History.conditionalTerm` at `groupObs`). -/
structure Descent where
  Token : Type
  Pt : ℕ → ℕ → Type
  zero : ∀ N p, Pt N p
  dist : ∀ N p, Pt N p → ℝ
  dist_nonneg : ∀ N p o, 0 ≤ dist N p o
  Shaped : ∀ (N p : ℕ) (_M _η : ℝ), Pt N p → ∀ {n : ℕ}, (Fin n → Pt N p) → Prop
  projTerm : ∀ (p j k : ℕ) {n m : ℕ}, (Fin n → Token) → (Fin m → Token) →
    (Fin n → Pt (j + k) p) → (Fin m → Pt (j + k) p) → ℂ
  condTerm : ∀ (p j k : ℕ) {n m : ℕ}, (Fin n → Token) → (Fin m → Token) →
    (Fin n → Pt (j + k) p) → (Fin m → Pt (j + k) p) → ℂ

/-- ym_gap's `ProjectedDecay` (`.lake/ym_gap/YMGap/ReferenceLevel.lean:2410`). -/
def ProjectedDecay (D : Descent) (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → D.Token) (w : Fin m → D.Token) (M η : ℝ), 0 ≤ M → 0 < η →
    ∃ (j : ℕ) (K : ℝ), ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → D.Pt (j + k) p) (y : Fin m → D.Pt (j + k) p) (o : D.Pt (j + k) p),
        D.Shaped (j + k) p M η (D.zero _ _) x → D.Shaped (j + k) p M η o y → 2 * M + η ≤ D.dist (j + k) p o →
        ‖D.projTerm p j k v w x y‖ ≤ K * Real.exp (-Δ * D.dist (j + k) p o)

/-- ym_gap's `ConditionalDecay` (`.lake/ym_gap/YMGap/ReferenceLevel.lean:2482`). -/
def ConditionalDecay (D : Descent) (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → D.Token) (w : Fin m → D.Token) (M η : ℝ), 0 ≤ M → 0 < η → ∀ j : ℕ,
    ∃ K : ℝ, ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → D.Pt (j + k) p) (y : Fin m → D.Pt (j + k) p) (o : D.Pt (j + k) p),
        D.Shaped (j + k) p M η (D.zero _ _) x → D.Shaped (j + k) p M η o y → 2 * M + η ≤ D.dist (j + k) p o →
        ‖D.condTerm p j k v w x y‖ ≤ K * Real.exp (-Δ * D.dist (j + k) p o)

/-- ym_gap's `ClassClock.ClassBlockModel` (`.lake/ym_gap/YMGap/ClassClock.lean:299`), field by field. -/
structure ClassBlockModel (D : Descent) (G : Gauge) {ι : Type} [Fintype ι] (F : HalfStepFamily ι) where
  β : ℝ
  hβ : 0 ≤ β
  B : ℝ
  hB : 0 ≤ B
  J : ℝ → ℕ
  c : ℝ
  c₀ : ℝ
  hc : 0 < c
  clock : ∀ r, c * r - c₀ ≤ J r
  proj : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → D.Token) (w : Fin m → D.Token) (M η : ℝ), 0 ≤ M → 0 < η →
    ∃ (j : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → D.Pt (j + k) p) (y : Fin m → D.Pt (j + k) p) (o : D.Pt (j + k) p),
        D.Shaped (j + k) p M η (D.zero _ _) x → D.Shaped (j + k) p M η o y → 2 * M + η ≤ D.dist (j + k) p o →
        ∃ f h : ι → G.El → ℝ, (∀ i, Continuous (f i)) ∧ (∀ i, Continuous (h i)) ∧ wmean G F h = 0 ∧
          sqNorm G F f ≤ B ^ 2 ∧ sqNorm G F h ≤ B ^ 2 ∧
          ‖D.projTerm p j k v w x y‖ ≤ K * |pair G F f ((holonomyStep G F β)^[J (D.dist (j + k) p o)] h)|
  cond : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → D.Token) (w : Fin m → D.Token) (M η : ℝ), 0 ≤ M → 0 < η → ∀ j : ℕ,
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → D.Pt (j + k) p) (y : Fin m → D.Pt (j + k) p) (o : D.Pt (j + k) p),
        D.Shaped (j + k) p M η (D.zero _ _) x → D.Shaped (j + k) p M η o y → 2 * M + η ≤ D.dist (j + k) p o →
        ∃ f h : ι → G.El → ℝ, (∀ i, Continuous (f i)) ∧ (∀ i, Continuous (h i)) ∧ wmean G F h = 0 ∧
          sqNorm G F f ≤ B ^ 2 ∧ sqNorm G F h ≤ B ^ 2 ∧
          ‖D.condTerm p j k v w x y‖ ≤ K * |pair G F f ((holonomyStep G F β)^[J (D.dist (j + k) p o)] h)|

/-! ## 5. Any decay is a class model, on every live family and at every coupling -/

/-- A slow clock on a live family beats a given exponential. -/
theorem exists_slow_clock (G : Gauge) {ι : Type} [Fintype ι] {F : HalfStepFamily ι} (hL : Live F) {β Δ : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 < Δ) :
    ∃ (h : ι → G.El → ℝ) (B : ℝ) (J : ℝ → ℕ) (c b : ℝ), 0 ≤ B ∧ 0 < c ∧ 0 < b ∧ (∀ i, Continuous (h i)) ∧
      wmean G F h = 0 ∧ sqNorm G F h ≤ B ^ 2 ∧ (∀ r, c * r - 0 ≤ J r) ∧
      ∀ r, 0 ≤ r → b * Real.exp (-Δ * r) ≤ |pair G F h ((holonomyStep G F β)^[J r] h)| := by
  obtain ⟨u, hu0, hu1⟩ := hL
  obtain ⟨a, ρ, ha, hρ, hρ1, hge⟩ := ip_iterate_ge F.walk u hu1
  have hlog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  set L : ℝ := -Real.log ρ with hLdef
  have hc : 0 < Δ / L := div_pos hΔ hlog
  refine ⟨cst G u, Real.sqrt (sqNorm G F (cst G u)), fun r => 2 * ⌈Δ / L * r⌉₊, Δ / L, a * ρ, Real.sqrt_nonneg _, hc,
    mul_pos ha hρ, fun i => continuous_const, by rw [wmean_cst]; exact hu0,
    by rw [Real.sq_sqrt (sqNorm_nonneg G F _)], fun r => ?_, fun r hr => ?_⟩
  · have h1 := Nat.le_ceil (Δ / L * r)
    have h2 : (0 : ℝ) ≤ (⌈Δ / L * r⌉₊ : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith
  · rw [iterate_cst G F hβ, pair_cst]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ (hge ⌈Δ / L * r⌉₊)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    have hn : (⌈Δ / L * r⌉₊ : ℝ) ≤ Δ / L * r + 1 := (Nat.ceil_lt_add_one (mul_nonneg hc.le hr)).le
    have e1 : ρ = Real.exp (-L) := by rw [hLdef, neg_neg, Real.exp_log hρ]
    have e2 : ρ ^ ⌈Δ / L * r⌉₊ = Real.exp (-L * ⌈Δ / L * r⌉₊) := by
      conv_lhs => rw [e1]
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e2]
    conv_lhs => rw [e1]
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 : L * (Δ / L * r + 1) = Δ * r + L := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hn hlog.le]

/-- **Any exponential decay of the two terms is a class block model, on every live family and at every coupling.** -/
theorem exists_classBlockModel_of_decay {D : Descent} {Δ : ℝ} (hΔ : 0 < Δ) (hp : ProjectedDecay D Δ)
    (hc : ConditionalDecay D Δ) (G : Gauge) {ι : Type} [Fintype ι] {F : HalfStepFamily ι} (hL : Live F) {β : ℝ}
    (hβ : 0 ≤ β) : ∃ M : ClassBlockModel D G F, M.β = β := by
  obtain ⟨h, B, J, c, b, hB, hc0, hb, hh, hm, hs, hJ, hge⟩ := exists_slow_clock G hL hβ hΔ
  have key : ∀ (T K r : ℝ), 0 ≤ r → T ≤ K * Real.exp (-Δ * r) →
      T ≤ |K| / b * |pair G F h ((holonomyStep G F β)^[J r] h)| := by
    intro T K r hr hT
    calc T ≤ K * Real.exp (-Δ * r) := hT
      _ ≤ |K| * Real.exp (-Δ * r) := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
      _ = |K| / b * (b * Real.exp (-Δ * r)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hge r hr) (by positivity)
  refine ⟨{ β := β, hβ := hβ, B := B, hB := hB, J := J, c := c, c₀ := 0, hc := hc0, clock := hJ, proj := ?_, cond := ?_ }, rfl⟩
  · intro n m hn hm' v w M η hM hη
    obtain ⟨j, K, hK⟩ := hp n m hn hm' v w M η hM hη
    refine ⟨j, |K| / b, by positivity, ?_⟩
    filter_upwards [hK] with p hp'
    filter_upwards [hp'] with k hk x y o h1 h2 h3
    exact ⟨h, h, hh, hh, hm, hs, hs, key _ K _ (D.dist_nonneg _ _ _) (hk x y o h1 h2 h3)⟩
  · intro n m hn hm' v w M η hM hη j
    obtain ⟨K, hK⟩ := hc n m hn hm' v w M η hM hη j
    refine ⟨|K| / b, by positivity, ?_⟩
    filter_upwards [hK] with p hp'
    filter_upwards [hp'] with k hk x y o h1 h2 h3
    exact ⟨h, h, hh, hh, hm, hs, hs, key _ K _ (D.dist_nonneg _ _ _) (hk x y o h1 h2 h3)⟩

/-- The bound of one term from a model (ym_gap's `ClassBlockModel.term_le`). -/
lemma ClassBlockModel.term_le {D : Descent} {G : Gauge} {ι : Type} [Fintype ι] {F : HalfStepFamily ι}
    (M : ClassBlockModel D G F) (hR : F.Ramanujan) {K r T : ℝ} (hK : 0 ≤ K) (hκ : F.kappa < 1)
    {f h : ι → G.El → ℝ} (hf : ∀ i, Continuous (f i)) (hh : ∀ i, Continuous (h i)) (h0 : wmean G F h = 0)
    (hfB : sqNorm G F f ≤ M.B ^ 2) (hhB : sqNorm G F h ≤ M.B ^ 2)
    (hT : T ≤ K * |pair G F f ((holonomyStep G F M.β)^[M.J r] h)|) :
    T ≤ K * (M.B * M.B) * Real.exp (decayRate G F M.β * M.c₀) * Real.exp (-(decayRate G F M.β * M.c) * r) := by
  have hd := decayRate_pos G F M.hβ hκ
  have h1 := abs_pair_iterate_le G F M.hβ hR hf hh h0 (M.J r) M.hB M.hB hfB hhB
  have h2 : Real.exp (-decayRate G F M.β * M.J r)
      ≤ Real.exp (decayRate G F M.β * M.c₀) * Real.exp (-(decayRate G F M.β * M.c) * r) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (M.clock r) hd.le]
  have hBB : 0 ≤ M.B * M.B := mul_nonneg M.hB M.hB
  calc T ≤ K * |pair G F f ((holonomyStep G F M.β)^[M.J r] h)| := hT
    _ ≤ K * (M.B * M.B * Real.exp (-decayRate G F M.β * M.J r)) := mul_le_mul_of_nonneg_left h1 hK
    _ ≤ K * (M.B * M.B * (Real.exp (decayRate G F M.β * M.c₀) * Real.exp (-(decayRate G F M.β * M.c) * r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hBB) hK
    _ = _ := by ring

/-- **A class block model on a family with the bound gives the decay of both terms** (ym_gap's `projectedDecay_of_classBlock`
and `conditionalDecay_of_classBlock`). -/
theorem decay_of_classBlockModel {D : Descent} {G : Gauge} {ι : Type} [Fintype ι] {F : HalfStepFamily ι}
    (M : ClassBlockModel D G F) (hR : F.Ramanujan) (hκ : F.kappa < 1) :
    ∃ Δ : ℝ, 0 < Δ ∧ ProjectedDecay D Δ ∧ ConditionalDecay D Δ := by
  refine ⟨decayRate G F M.β * M.c, mul_pos (decayRate_pos G F M.hβ hκ) M.hc, ?_, ?_⟩
  · intro n m hn hm v w M' η hM hη
    obtain ⟨j, K, hK0, hK⟩ := M.proj n m hn hm v w M' η hM hη
    refine ⟨j, K * (M.B * M.B) * Real.exp (decayRate G F M.β * M.c₀), ?_⟩
    filter_upwards [hK] with p hp
    filter_upwards [hp] with k hk x y o h1 h2 h3
    obtain ⟨f, h, hf, hh, h0, hfB, hhB, hT⟩ := hk x y o h1 h2 h3
    exact M.term_le hR hK0 hκ hf hh h0 hfB hhB hT
  · intro n m hn hm v w M' η hM hη j
    obtain ⟨K, hK0, hK⟩ := M.cond n m hn hm v w M' η hM hη j
    refine ⟨K * (M.B * M.B) * Real.exp (decayRate G F M.β * M.c₀), ?_⟩
    filter_upwards [hK] with p hp
    filter_upwards [hp] with k hk x y o h1 h2 h3
    obtain ⟨f, h, hf, hh, h0, hfB, hhB, hT⟩ := hk x y o h1 h2 h3
    exact M.term_le hR hK0 hκ hf hh h0 hfB hhB hT

/-! ## 6. ym_gap's inputs -/

/-- **What the inputs read of the construction**: the groups with `IsSimple`, the gauge group `core` of each, the families, their
history `Makes`, the clustering `ReferenceClusters` of the reference level, the descent, and ym_gap's `CoarseSmall`. -/
structure World where
  Group : Type*
  IsSimple : Group → Prop
  core : Group → Gauge
  Fam : Group → Type*
  Makes : ∀ {g : Group}, Fam g → Prop
  ReferenceClusters : ∀ {g : Group}, Fam g → ℝ → Prop
  descent : ∀ {g : Group}, Fam g → Descent
  Order : Type*
  Act : Type*
  CoarseSmall : ∀ {g : Group}, Fam g → Order → Act → ℝ → Prop

/-- The link term `1 − e^{−2β}/linkZ β` (`PlaquetteAngle.lean:422`). -/
def linkTerm (G : Gauge) (β : ℝ) : ℝ := 1 - Real.exp (-(2 * β)) / linkZ G β

/-- The link angle of a step (`ProofPath.lean:1356`). -/
def linkAngle (G : Gauge) (β : ℝ) : ℝ := Real.arccos (linkTerm G β)

lemma linkTerm_zero (G : Gauge) : linkTerm G 0 = 0 := by simp [linkTerm]

/-- **The coupling zero is a corner**: its link angle is `π/2`. -/
theorem linkAngle_zero (G : Gauge) : linkAngle G 0 = Real.pi / (2 : ℕ) := by
  rw [linkAngle, linkTerm_zero, Real.arccos_zero]; norm_num

variable (W : World)

/-- **The one statement**: along every family both terms of the descent decay, at some rate. -/
def DescentDecay : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    ∃ Δ : ℝ, 0 < Δ ∧ ProjectedDecay (W.descent C) Δ ∧ ConditionalDecay (W.descent C) Δ

/-- `ClassBlockInput` (`ClassClock.lean:383`). -/
def ClassBlockInput : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ F.kappa < 1 ∧
      Nonempty (ClassBlockModel (W.descent C) (W.core g) F)

/-- `ClassBlockInput23` (`Level23.lean:398`). -/
def ClassBlockInput23 : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    Nonempty (ClassBlockModel (W.descent C) (W.core g) Level23.level23_two)

/-- `ClassBlockInput167` (`Level167Curves.lean:192`). -/
def ClassBlockInput167 : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    Nonempty (ClassBlockModel (W.descent C) (W.core g) level167_two)

/-- `ClassBlockInputOnLine` (`ZeroPair.lean:790`). -/
def ClassBlockInputOnLine : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), 1 < F.q ∧ F.OnLine ∧
      Nonempty (ClassBlockModel (W.descent C) (W.core g) F)

/-- `ClassBlockInputHeat` (`ZeroPair.lean:826`). -/
def ClassBlockInputHeat : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), 1 < F.q ∧ F.HeatPerFlip ∧
      Nonempty (ClassBlockModel (W.descent C) (W.core g) F)

/-- `AreaClassInput` (`PlaquetteAngle.lean:460`). -/
def AreaClassInput : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ F.kappa < 1 ∧
      ∃ M : ClassBlockModel (W.descent C) (W.core g) F, linkTerm (W.core g) M.β ^ 2 ≤ F.kappa

/-- `CornerClassInput` (`ProofPath.lean:1503`). -/
def CornerClassInput : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.q = 3 ∧ F.Ramanujan ∧
      ∃ (M : ClassBlockModel (W.descent C) (W.core g) F) (n : ℕ), 2 ≤ n ∧ n ≤ 6 ∧
        linkAngle (W.core g) M.β = Real.pi / n

/-- `CoarseClassInput` (`PlaquetteAngle.lean:701`). -/
def CoarseClassInput : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ 0 < F.kappa ∧ F.kappa < 1 ∧
      ∀ (o : W.Order) (α : W.Act) (ε : ℝ), 0 < ε → W.CoarseSmall C o α ε →
        ∃ M : ClassBlockModel (W.descent C) (W.core g) F, linkTerm (W.core g) M.β ^ 2 ≤ ε

/-- `ConditionalInput` (`ReferenceLevel.lean:2563`). -/
def ConditionalInput : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C → ∃ Δ : ℝ, 0 < Δ ∧ ConditionalDecay (W.descent C) Δ

/-- `ReferenceGap` (`ReferenceLevel.lean:2303`). -/
def ReferenceGap : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C → ∃ Δ : ℝ, 0 < Δ ∧ W.ReferenceClusters C Δ

/-- `ProjectedInputRef` (`ReferenceLevel.lean:2558`). -/
def ProjectedInputRef : Prop :=
  ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C →
    ∀ Δ : ℝ, 0 < Δ → W.ReferenceClusters C Δ → ∃ Δ' : ℝ, 0 < Δ' ∧ ProjectedDecay (W.descent C) Δ'

/-! ## 7. They are one statement -/

lemma kappa_lt_one {ι : Type*} [Fintype ι] {F : HalfStepFamily ι} (hq : 1 < F.q) : F.kappa < 1 := by
  have h : (1 : ℝ) < F.q := by exact_mod_cast hq
  rw [HalfStepFamily.kappa, div_lt_one (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h)]

lemma kappa_pos {ι : Type*} [Fintype ι] {F : HalfStepFamily ι} (hq : 1 < F.q) : 0 < F.kappa := by
  have h : (1 : ℝ) < F.q := by exact_mod_cast hq
  rw [HalfStepFamily.kappa]; positivity

theorem live_level23 : Live Level23.level23_two := by
  have h : ∃ i a b, Level23.level23_two.count i a ≠ 0 ∧ Level23.level23_two.count i b = 0 := by decide
  obtain ⟨i, a, b, ha, hb⟩ := h
  exact live_of_count _ i a b ha hb

theorem live_level167_two : Live level167_two := live_of_count _ 0 0 2 (by decide) (by decide)

theorem live_level167_three : Live level167_three := by
  have h : ∃ a b, level167_three.count 0 a ≠ 0 ∧ level167_three.count 0 b = 0 := by decide
  obtain ⟨a, b, ha, hb⟩ := h
  exact live_of_count _ 0 a b ha hb

/-- **Eight of ym_gap's open inputs are one statement**: the decay of the two terms of the descent, `ClassBlockInput`, the same
at level 23, at level 167, on the line, on the heat of a flip, at the area coupling, and at a corner. -/
theorem class_inputs_tfae : List.TFAE [DescentDecay W, ClassBlockInput W, ClassBlockInput23 W, ClassBlockInput167 W,
    ClassBlockInputOnLine W, ClassBlockInputHeat W, AreaClassInput W, CornerClassInput W] := by
  tfae_have 2 → 1 := fun h g hg C hm => by
    obtain ⟨ι, _, F, hR, hκ, ⟨M⟩⟩ := h g hg C hm
    exact decay_of_classBlockModel M hR hκ
  tfae_have 1 → 3 := fun h g hg C hm => by
    obtain ⟨Δ, hΔ, hp, hc⟩ := h g hg C hm
    exact ⟨(exists_classBlockModel_of_decay hΔ hp hc _ live_level23 le_rfl).choose⟩
  tfae_have 1 → 4 := fun h g hg C hm => by
    obtain ⟨Δ, hΔ, hp, hc⟩ := h g hg C hm
    exact ⟨(exists_classBlockModel_of_decay hΔ hp hc _ live_level167_two le_rfl).choose⟩
  tfae_have 3 → 2 := fun h g hg C hm =>
    ⟨_, _, _, Level23.level23_two_ramanujan, Level23.level23_two_kappa_lt, h g hg C hm⟩
  tfae_have 4 → 5 := fun h g hg C hm => ⟨_, _, _, by decide, ZeroPair.level167_two_onLine, h g hg C hm⟩
  tfae_have 5 → 6 := fun h g hg C hm => by
    obtain ⟨ι, _, F, hq, hL, M⟩ := h g hg C hm
    exact ⟨ι, _, F, hq, F.heat_per_flip (F.ramanujan_of_onLine hq hL), M⟩
  tfae_have 6 → 2 := fun h g hg C hm => by
    obtain ⟨ι, _, F, hq, hH, M⟩ := h g hg C hm
    exact ⟨ι, _, F, F.ramanujan_iff_heat.mpr hH, kappa_lt_one hq, M⟩
  tfae_have 1 → 7 := fun h g hg C hm => by
    obtain ⟨Δ, hΔ, hp, hc⟩ := h g hg C hm
    obtain ⟨M, hM⟩ := exists_classBlockModel_of_decay hΔ hp hc (W.core g) live_level167_two le_rfl
    refine ⟨_, _, _, level167_two_ramanujan, kappa_lt_one (by decide), M, ?_⟩
    rw [hM, linkTerm_zero]
    simpa using HalfStepFamily.kappa_nonneg level167_two
  tfae_have 7 → 2 := fun h g hg C hm => by
    obtain ⟨ι, _, F, hR, hκ, M, -⟩ := h g hg C hm
    exact ⟨ι, _, F, hR, hκ, ⟨M⟩⟩
  tfae_have 1 → 8 := fun h g hg C hm => by
    obtain ⟨Δ, hΔ, hp, hc⟩ := h g hg C hm
    obtain ⟨M, hM⟩ := exists_classBlockModel_of_decay hΔ hp hc (W.core g) live_level167_three le_rfl
    exact ⟨_, _, _, rfl, level167_three_ramanujan, M, 2, le_rfl, by norm_num, by rw [hM, linkAngle_zero]⟩
  tfae_have 8 → 2 := fun h g hg C hm => by
    obtain ⟨ι, _, F, hq, hR, M, -⟩ := h g hg C hm
    exact ⟨ι, _, F, hR, kappa_lt_one (by omega), ⟨M⟩⟩
  tfae_finish

/-- **The class model at the coarse coupling is the same statement**, as soon as some coarse loops of each family are small
(`hs`, which ym_gap proves for theirs: `CentrelessGroup.familyCoarseAreaAll_holds`). The coupling is not read from the loops: `0`
serves for every `ε`. -/
theorem coarseClassInput_iff
    (hs : ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C → ∃ o α ε, 0 < ε ∧ W.CoarseSmall C o α ε) :
    CoarseClassInput W ↔ DescentDecay W := by
  constructor
  · intro h g hg C hm
    obtain ⟨ι, _, F, hR, -, hκ, hM⟩ := h g hg C hm
    obtain ⟨o, α, ε, hε, hsm⟩ := hs g hg C hm
    obtain ⟨M, -⟩ := hM o α ε hε hsm
    exact decay_of_classBlockModel M hR hκ
  · intro h g hg C hm
    obtain ⟨Δ, hΔ, hp, hc⟩ := h g hg C hm
    refine ⟨_, _, _, level167_two_ramanujan, kappa_pos (by decide), kappa_lt_one (by decide), fun o α ε hε _ => ?_⟩
    obtain ⟨M, hM⟩ := exists_classBlockModel_of_decay hΔ hp hc (W.core g) live_level167_two le_rfl
    exact ⟨M, by rw [hM, linkTerm_zero]; simpa using hε.le⟩

/-- A slower rate is weaker. -/
lemma ConditionalDecay.mono {D : Descent} {Δ Δ' : ℝ} (h : Δ' ≤ Δ) (hd : ConditionalDecay D Δ) : ConditionalDecay D Δ' := by
  intro n m hn hm v w M η hM hη j
  obtain ⟨K, hK⟩ := hd n m hn hm v w M η hM hη j
  refine ⟨|K|, ?_⟩
  filter_upwards [hK] with p hp
  filter_upwards [hp] with k hk x y o h1 h2 h3
  refine (hk x y o h1 h2 h3).trans (mul_le_mul (le_abs_self K) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg K))
  nlinarith [mul_le_mul_of_nonneg_right h (D.dist_nonneg (j + k) p o)]

lemma ProjectedDecay.mono {D : Descent} {Δ Δ' : ℝ} (h : Δ' ≤ Δ) (hd : ProjectedDecay D Δ) : ProjectedDecay D Δ' := by
  intro n m hn hm v w M η hM hη
  obtain ⟨j, K, hK⟩ := hd n m hn hm v w M η hM hη
  refine ⟨j, |K|, ?_⟩
  filter_upwards [hK] with p hp
  filter_upwards [hp] with k hk x y o h1 h2 h3
  refine (hk x y o h1 h2 h3).trans (mul_le_mul (le_abs_self K) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg K))
  nlinarith [mul_le_mul_of_nonneg_right h (D.dist_nonneg (j + k) p o)]

/-- **The one statement splits**: it is ym_gap's most used input, `ConditionalInput`, with the decay of the projected term. -/
theorem descentDecay_iff : DescentDecay W ↔ ConditionalInput W ∧
    ∀ g : W.Group, W.IsSimple g → ∀ C : W.Fam g, W.Makes C → ∃ Δ : ℝ, 0 < Δ ∧ ProjectedDecay (W.descent C) Δ := by
  constructor
  · intro h
    refine ⟨fun g hg C hm => ?_, fun g hg C hm => ?_⟩ <;> obtain ⟨Δ, hΔ, hp, hc⟩ := h g hg C hm
    · exact ⟨Δ, hΔ, hc⟩
    · exact ⟨Δ, hΔ, hp⟩
  · rintro ⟨h1, h2⟩ g hg C hm
    obtain ⟨Δ₁, hΔ₁, hc⟩ := h1 g hg C hm
    obtain ⟨Δ₂, hΔ₂, hp⟩ := h2 g hg C hm
    exact ⟨min Δ₁ Δ₂, lt_min hΔ₁ hΔ₂, hp.mono (min_le_right _ _), hc.mono (min_le_left _ _)⟩

/-- **`ClassBlockInput` implies `ConditionalInput`**, and `ProjectedInputRef`. -/
theorem conditionalInput_of_classBlock (h : ClassBlockInput W) : ConditionalInput W ∧ ProjectedInputRef W := by
  have hd := (descentDecay_iff W).mp (((class_inputs_tfae W).out 1 0).mp h)
  exact ⟨hd.1, fun g hg C hm _ _ _ => hd.2 g hg C hm⟩

/-- **The three inputs of the reference route give every class block input**: the gap of the reference level, `ProjectedInputRef` and
`ConditionalInput` are at least as strong as `ClassBlockInput`, on any level one likes. -/
theorem classBlock_of_reference (h1 : ReferenceGap W) (h2 : ProjectedInputRef W) (h3 : ConditionalInput W) :
    ClassBlockInput W :=
  ((class_inputs_tfae W).out 0 1).mp ((descentDecay_iff W).mpr ⟨h3, fun g hg C hm => by
    obtain ⟨Δ, hΔ, hr⟩ := h1 g hg C hm
    exact h2 g hg C hm Δ hΔ hr⟩)

end RH.YmGapSupplied

#print axioms RH.YmGapSupplied.exists_classBlockModel_of_decay
#print axioms RH.YmGapSupplied.class_inputs_tfae
#print axioms RH.YmGapSupplied.coarseClassInput_iff
#print axioms RH.YmGapSupplied.classBlock_of_reference
