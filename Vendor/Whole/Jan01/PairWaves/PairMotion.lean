import Vendor.Whole.Jan01.PairWaves.PairLaw

/-!
# From the law to the motion of the two bodies

`PairLaw.lean` fixes the first correction to the action of two bodies. Here it becomes their energy, the energy their motion, and the motion is the one of `PairLap.lean` and `PairFall.lean`.

* `action_to_energy`: a small correction to the action goes into the energy with its sign turned round, up to the second order. `pairE`: the energy of the two, in places and momenta.
* **`pairE_rest`**: with no momentum left over the two are one body of the reduced mass, and the masses are left in its law only through their share `ν = m₀m₁/(m₀ + m₁)²`. `lineE_numbers`: it is the energy of `AnyLap.lean` with `pairU ν`.
* `line_drives`: Hamilton's equations of that energy are the law of `PairFall.lean`. **`bodies_line`**, **`line_bodies`**: every motion of the two bodies moves its line by that law, and every motion of the line is that of two bodies.
* **`two_bodies_spiral`**: two bodies with the first correction in their law, in the tide of their own field: there are such motions for the part `1 − δ` of `lifetime m r₀`, and every one keeps within a fixed length `C` of `r₀ (1 − t/S)^(1/4)`, for every `r₀ ≥ R`.
* **`bodies_drift`**: without the tide, in their plane, the closest point moves on by `6πη/ℓ²` in each lap up to `C η²`, for every share of the mass.

**Put in.** The tide is that of `Spiral.lean`, taken at the places of the two about the centre of their masses, with the momentum per reduced mass for the velocity; what the correction changes in the tide itself is of a higher order and is allowed for in `AnyFall.lean` (`a`, `b`), not worked out.
**Triviality check.** The steps are those of every textbook on the motion of two bodies. Theorems here are that the two are one body exactly for this energy, that the motions exist, and the two bounds, which hold over the whole time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology RH.ShrinkingPair RH.ColeyProblems
open scoped InnerProductSpace

/-! ## 1. The energy of the pair -/

/-- **From the action to the energy.** For a small correction `η l` to the action, with the slopes `g₀`, `g₁` in the two velocities, the energy in the momenta `p = m v + η g` is Newton's with `−η l`, and a rest of the order `η²`. -/
theorem action_to_energy {m₀ m₁ : ℝ} (h0 : m₀ ≠ 0) (h1 : m₁ ≠ 0) (η W l : ℝ) (v₀ v₁ g₀ g₁ : E3) :
    ⟪m₀ • v₀ + η • g₀, v₀⟫_ℝ + ⟪m₁ • v₁ + η • g₁, v₁⟫_ℝ - (m₀ * ‖v₀‖ ^ 2 / 2 + m₁ * ‖v₁‖ ^ 2 / 2 + W + η * l) =
      ‖m₀ • v₀ + η • g₀‖ ^ 2 / (2 * m₀) + ‖m₁ • v₁ + η • g₁‖ ^ 2 / (2 * m₁) - W - η * l - η ^ 2 * (‖g₀‖ ^ 2 / (2 * m₀) + ‖g₁‖ ^ 2 / (2 * m₁)) := by
  have s : ∀ v g : E3, ∀ c : ℝ, ‖c • v + η • g‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 + 2 * (c * η * ⟪g, v⟫_ℝ) + η ^ 2 * ‖g‖ ^ 2 := fun v g c => by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, real_inner_comm v g, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; simp; ring
  rw [s, s]
  simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  field_simp; ring

/-- **The energy of two bodies to the first correction**, in the places and the momenta; the five numbers are those of `forced`. -/
def pairE (m₀ m₁ η : ℝ) (x p₀ p₁ : E3) : ℝ :=
  ‖p₀‖ ^ 2 / (2 * m₀) + ‖p₁‖ ^ 2 / (2 * m₁) - m₀ * m₁ * ‖x‖⁻¹ - η * firstL (3 / 2) (-(7 / 2)) (-(1 / 2)) 0 (1 / 2) m₀ m₁ ‖x‖⁻¹ (‖x‖⁻¹ • x) (m₀⁻¹ • p₀) (m₁⁻¹ • p₁)

/-- The energy of the line between them, per reduced mass. -/
def lineE (M ν η : ℝ) (x P : E3) : ℝ :=
  ‖P‖ ^ 2 / 2 - M * ‖x‖⁻¹ + η * (-((1 - 3 * ν) / 8 * (‖P‖ ^ 2) ^ 2) - M * ‖x‖⁻¹ / 2 * ((3 + ν) * ‖P‖ ^ 2 + ν * (⟪x, P⟫_ℝ * ‖x‖⁻¹) ^ 2) + (M * ‖x‖⁻¹) ^ 2 / 2)

/-- **With no momentum left over the pair is one body**, of the reduced mass, with the energy `lineE`; the masses stay in it only through their share `ν`. -/
theorem pairE_rest {m₀ m₁ : ℝ} (h0 : 0 < m₀) (h1 : 0 < m₁) (η : ℝ) (x P : E3) :
    pairE m₀ m₁ η x ((m₀ * m₁ / (m₀ + m₁)) • P) (-((m₀ * m₁ / (m₀ + m₁)) • P)) = m₀ * m₁ / (m₀ + m₁) * lineE (m₀ + m₁) (m₀ * m₁ / (m₀ + m₁) ^ 2) η x P := by
  have n : ∀ c : ℝ, ‖c • P‖ ^ 2 = c ^ 2 * ‖P‖ ^ 2 := fun c => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have a : m₀⁻¹ • (m₀ * m₁ / (m₀ + m₁)) • P = (m₁ / (m₀ + m₁)) • P := by rw [smul_smul]; congr 1; field_simp
  have b : m₁⁻¹ • -((m₀ * m₁ / (m₀ + m₁)) • P) = (-(m₀ / (m₀ + m₁))) • P := by rw [smul_neg, smul_smul, neg_smul]; congr 2; field_simp
  rw [pairE, lineE, firstL, a, b, norm_neg]
  generalize ‖x‖⁻¹ = k
  simp only [n, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp
  generalize ⟪x, P⟫_ℝ = s
  field_simp
  ring

/-- It is the energy of `AnyLap.lean` and `AnySpiral.lean`, with the correction `pairU ν`. -/
theorem lineE_numbers (ν η : ℝ) {x : E3} (hx : x ≠ 0) (P : E3) :
    lineE 1 ν η x P = (⟪x, P⟫_ℝ * ‖x‖⁻¹) ^ 2 / 2 + turn2 x P * ‖x‖⁻¹ ^ 2 / 2 - ‖x‖⁻¹ + η * pairU ν (η, ‖x‖⁻¹, ⟪x, P⟫_ℝ * ‖x‖⁻¹, √(turn2 x P)) := by
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have P2 : (⟪x, P⟫_ℝ * ‖x‖⁻¹) ^ 2 + √(turn2 x P) ^ 2 * ‖x‖⁻¹ ^ 2 = ‖P‖ ^ 2 := by
    rw [Real.sq_sqrt (turn2_nonneg _ _), turn2]; field_simp; ring
  have P3 : (⟪x, P⟫_ℝ * ‖x‖⁻¹) ^ 2 + turn2 x P * ‖x‖⁻¹ ^ 2 = ‖P‖ ^ 2 := by rw [turn2]; field_simp; ring
  simp only [pairU, lineE]
  rw [P2, ← P3]; ring

/-! ## 2. Hamilton's equations -/

/-- `v` and `−f` are the slopes of the energy `H` in the momentum and in the place. -/
def Drives (H : E3 → E3 → ℝ) (x P v f : E3) : Prop := ∀ w u : E3, HasDerivAt (fun s : ℝ => H (x + s • w) (P + s • u)) (⟪v, u⟫_ℝ - ⟪f, w⟫_ℝ) 0

theorem drives_unique {H : E3 → E3 → ℝ} {x P v f v' f' : E3} (h : Drives H x P v f) (h' : Drives H x P v' f') : v = v' ∧ f = f' := by
  constructor
  · refine ext_inner_right ℝ fun u => ?_
    have := (h 0 u).unique (h' 0 u); simpa using this
  · refine ext_inner_right ℝ fun w => ?_
    have := (h w 0).unique (h' w 0); simpa using this

/-- **The law of `PairFall.lean` is that of the energy of the line.** -/
theorem line_drives (M ν η : ℝ) {x : E3} (hx : x ≠ 0) (P : E3) : Drives (lineE M ν η) x P (pairV M ν η x P) (pairF M ν η x P) := by
  intro w u
  have k : HasDerivAt (fun s : ℝ => ‖x + s • w‖⁻¹) (-(‖x‖⁻¹ ^ 3 * ⟪x, w⟫_ℝ)) 0 := by
    have := (hasDeriv_inv_norm (w := fun s : ℝ => x + s • w) (line_deriv x w).hasDerivWithinAt (s := univ) (by simpa using hx)).hasDerivAt univ_mem
    simpa using this
  have a := sq_push P u
  have i := (line_deriv x w).inner ℝ (line_deriv P u)
  simp only [zero_smul, add_zero] at i
  refine ((((a.div_const 2).fun_sub (k.const_mul M)).fun_add ((((((a.fun_pow 2).const_mul ((1 - 3 * ν) / 8)).fun_neg).fun_sub
    (((k.const_mul M).div_const 2).fun_mul ((a.const_mul (3 + ν)).fun_add (((i.fun_mul k).fun_pow 2).const_mul ν)))).fun_add (((k.const_mul M).fun_pow 2).div_const 2)).const_mul η))).congr_deriv ?_
  simp only [pairV, pairF, zero_smul, add_zero, inner_add_left, inner_smul_left, real_inner_comm w P]
  simp
  generalize ⟪x, w⟫_ℝ = xw
  generalize ⟪x, u⟫_ℝ = xu
  generalize ⟪x, P⟫_ℝ = xP
  generalize ⟪w, P⟫_ℝ = wP
  generalize ⟪P, u⟫_ℝ = Pu
  ring

/-! ## 3. The two bodies -/

variable {m : Fin 2 → ℝ}

/-- **Two bodies under the energy `pairE` and the tide of their own field**, with no momentum left over, up to the time `T`. The tide is that of `Spiral.lean`, `(2/5)` of the fifth change of their second moment, on each body at its place about the centre of the masses. -/
structure TwoBodies (m : Fin 2 → ℝ) (η T : ℝ) (q p : ℝ → Fin 2 → E3) : Prop where
  apart : ∀ t ∈ Ico 0 T, q t 0 ≠ q t 1
  rest : p 0 0 + p 0 1 = 0
  law : ∀ t ∈ Ico 0 T, ∃ v₀ v₁ f : E3,
    (∀ w u₀ u₁ : E3, HasDerivAt (fun s : ℝ => pairE (m 0) (m 1) η (q t 0 - q t 1 + s • w) (p t 0 + s • u₀) (p t 1 + s • u₁)) (⟪v₀, u₀⟫_ℝ + ⟪v₁, u₁⟫_ℝ - ⟪f, w⟫_ℝ) 0) ∧
      HasDerivWithinAt (fun t => q t 0) v₀ (Ici 0) t ∧ HasDerivWithinAt (fun t => q t 1) v₁ (Ici 0) t ∧
      HasDerivWithinAt (fun t => p t 0) (f + m 0 • tidePull (fun i j => tideOf' m * fifth (massOf m) (q t 0 - q t 1) ((tideOf' m)⁻¹ • p t 0) i j) (arm m 1 0 • (q t 0 - q t 1))) (Ici 0) t ∧
      HasDerivWithinAt (fun t => p t 1) (-f + m 1 • tidePull (fun i j => tideOf' m * fifth (massOf m) (q t 0 - q t 1) ((tideOf' m)⁻¹ • p t 0) i j) (arm m 1 1 • (q t 0 - q t 1))) (Ici 0) t

theorem arms (hm : ∀ i, 0 < m i) : m 0 * arm m 1 0 = tideOf' m ∧ m 1 * arm m 1 1 = -tideOf' m := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have a0 : arm m 1 0 = m 1 / (m 0 + m 1) := by simp [arm]
  have a1 : arm m 1 1 = -(m 0 / (m 0 + m 1)) := by simp [arm]
  rw [a0, a1, tideOf']; constructor <;> field_simp

/-- **The slopes of the pair's energy with no momentum left over are those of the line.** -/
theorem rest_slopes (hm : ∀ i, 0 < m i) {η : ℝ} {x P v₀ v₁ f : E3} (hx : x ≠ 0)
    (H : ∀ w u₀ u₁ : E3, HasDerivAt (fun s : ℝ => pairE (m 0) (m 1) η (x + s • w) (tideOf' m • P + s • u₀) (-(tideOf' m • P) + s • u₁)) (⟪v₀, u₀⟫_ℝ + ⟪v₁, u₁⟫_ℝ - ⟪f, w⟫_ℝ) 0) :
    v₀ - v₁ = pairV (massOf m) (shareOf m) η x P ∧ (tideOf' m)⁻¹ • f = pairF (massOf m) (shareOf m) η x P := by
  have m0 := hm 0; have m1 := hm 1
  have μ0 : 0 < tideOf' m := by unfold tideOf'; positivity
  refine drives_unique (H := lineE (massOf m) (shareOf m) η) (x := x) (P := P) (fun w u => ?_) (line_drives _ _ _ hx _)
  have := (H w (tideOf' m • u) (-(tideOf' m • u))).const_mul (tideOf' m)⁻¹
  refine (this.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · have p0 : tideOf' m • P + s • tideOf' m • u = tideOf' m • (P + s • u) := by rw [smul_add, smul_comm]
    have p1 : -(tideOf' m • P) + s • -(tideOf' m • u) = -(tideOf' m • (P + s • u)) := by rw [← p0, neg_add, smul_neg]
    show _ = (tideOf' m)⁻¹ * pairE (m 0) (m 1) η (x + s • w) (tideOf' m • P + s • tideOf' m • u) (-(tideOf' m • P) + s • -(tideOf' m • u))
    rw [p0, p1]
    have r := pairE_rest m0 m1 η (x + s • w) (P + s • u)
    rw [show m 0 * m 1 / (m 0 + m 1) = tideOf' m from rfl] at r
    rw [r, inv_mul_cancel_left₀ μ0.ne']; rfl
  · simp only [inner_sub_left, inner_smul_left, inner_smul_right, inner_neg_right]; simp; field_simp; ring

/-- **The line between the two moves by the law of `PairFall.lean`**, so that `pair_spirals` holds for the two bodies. -/
theorem bodies_line (hm : ∀ i, 0 < m i) {η T : ℝ} {q p : ℝ → Fin 2 → E3} (h : TwoBodies m η T q p) :
    PairFalls (massOf m) (shareOf m) η (tideOf' m) T (fun t => q t 0 - q t 1) fun t => (tideOf' m)⁻¹ • p t 0 := by
  have m0 := hm 0; have m1 := hm 1
  have μ0 : 0 < tideOf' m := by unfold tideOf'; positivity
  obtain ⟨A0, A1⟩ := arms hm
  -- no momentum is left over at any time
  have sum : ∀ t ∈ Ico 0 T, p t 0 + p t 1 = 0 := fun t ht => by
    have d : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun t => p t 0 + p t 1) 0 (Ici 0) s := fun s hs => by
      obtain ⟨v₀, v₁, f, -, -, -, a, b⟩ := h.law s hs
      refine (a.fun_add b).congr_deriv ?_
      rw [tidePull_smul, tidePull_smul, smul_smul, smul_smul, A0, A1, neg_smul]; abel
    have c := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun t => p t 0 + p t 1) (f' := fun _ => 0) (C := 0) (a := 0) (b := t) (fun s hs => ((d s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt).mono fun u hu => hu.1)
      (fun s hs => (d s ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hs.1)) (fun s _ => by simp) t (right_mem_Icc.2 ht.1)
    rw [h.rest, sub_zero, zero_mul] at c
    exact norm_le_zero_iff.1 c
  have key : ∀ t ∈ Ico 0 T, ∀ v₀ v₁ f : E3, (∀ w u₀ u₁ : E3, HasDerivAt (fun s : ℝ => pairE (m 0) (m 1) η (q t 0 - q t 1 + s • w) (p t 0 + s • u₀) (p t 1 + s • u₁)) (⟪v₀, u₀⟫_ℝ + ⟪v₁, u₁⟫_ℝ - ⟪f, w⟫_ℝ) 0) →
      v₀ - v₁ = pairV (massOf m) (shareOf m) η (q t 0 - q t 1) ((tideOf' m)⁻¹ • p t 0) ∧ (tideOf' m)⁻¹ • f = pairF (massOf m) (shareOf m) η (q t 0 - q t 1) ((tideOf' m)⁻¹ • p t 0) := fun t ht v₀ v₁ f H => by
    refine rest_slopes hm (sub_ne_zero.2 (h.apart t ht)) ?_
    rw [smul_inv_smul₀ μ0.ne', ← eq_neg_of_add_eq_zero_right (sum t ht)]; exact H
  refine ⟨fun t ht => sub_ne_zero.2 (h.apart t ht), fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨v₀, v₁, f, H, a, b, -, -⟩ := h.law t ht
    exact (a.fun_sub b).congr_deriv (key t ht v₀ v₁ f H).1
  · obtain ⟨v₀, v₁, f, H, -, -, a, -⟩ := h.law t ht
    refine (a.fun_const_smul (tideOf' m)⁻¹).congr_deriv ?_
    rw [smul_add, (key t ht v₀ v₁ f H).2, ← tide_drag (sub_ne_zero.2 (h.apart t ht)), tidePull_smul, smul_smul (m 0), A0, smul_smul, inv_mul_cancel₀ μ0.ne', one_smul]

/-- A velocity that is steady for a time has a path. -/
theorem path_of {g : ℝ → E3} {T : ℝ} (hg : ContinuousOn g (Ico 0 T)) : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) (Ici 0) t := by
  intro t ht
  obtain ⟨τ, h1, h2⟩ := exists_between ht.2
  have τ0 : 0 ≤ τ := ht.1.trans h1.le
  have c : Continuous fun s => g (max 0 (min τ s)) := hg.comp_continuous (by fun_prop) fun s => ⟨le_max_left _ _, (max_le τ0 (min_le_left _ _)).trans_lt h2⟩
  have eq : ∀ u ∈ Icc 0 τ, g (max 0 (min τ u)) = g u := fun u hu => by rw [min_eq_right hu.2, max_eq_right hu.1]
  have d := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).hasDerivWithinAt (s := Ici 0)
  rw [eq t ⟨ht.1, h1.le⟩] at d
  have same : ∀ u ∈ Icc 0 τ, ∫ s in (0 : ℝ)..u, g s = ∫ s in (0 : ℝ)..u, g (max 0 (min τ s)) := fun u hu => intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le hu.1] at hs; exact (eq s ⟨hs.1, hs.2.trans hu.2⟩).symm
  refine d.congr_of_eventuallyEq ?_ (same t ⟨ht.1, h1.le⟩)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with u hu hu' using same u ⟨hu, (show u < τ from hu').le⟩

theorem pairE_smooth (m₀ m₁ η : ℝ) {z : E3 × E3 × E3} (hz : z.1 ≠ 0) : ContDiffAt ℝ 2 (fun z : E3 × E3 × E3 => pairE m₀ m₁ η z.1 z.2.1 z.2.2) z := by
  have n : ContDiffAt ℝ 2 (fun z : E3 × E3 × E3 => ‖z.1‖⁻¹) z := (contDiffAt_fst.norm ℝ hz).inv (norm_ne_zero_iff.2 hz)
  have a : ContDiffAt ℝ 2 (fun z : E3 × E3 × E3 => z.2.1) z := by fun_prop
  have b : ContDiffAt ℝ 2 (fun z : E3 × E3 × E3 => z.2.2) z := by fun_prop
  have a' : ContDiffAt ℝ 2 (fun z : E3 × E3 × E3 => m₀⁻¹ • z.2.1) z := by fun_prop
  have b' : ContDiffAt ℝ 2 (fun z : E3 × E3 × E3 => m₁⁻¹ • z.2.2) z := by fun_prop
  have k : ContDiffAt ℝ 2 (fun z : E3 × E3 × E3 => ‖z.1‖⁻¹ • z.1) z := n.smul contDiffAt_fst
  have s1 := a.norm_sq ℝ; have s2 := b.norm_sq ℝ; have s3 := a'.norm_sq ℝ; have s4 := b'.norm_sq ℝ
  have i1 := a'.inner ℝ b'; have i2 := k.inner ℝ a'; have i3 := k.inner ℝ b'
  unfold pairE firstL
  fun_prop

/-- **From the line to the two bodies.** Every motion of the line is that of two bodies with no momentum left over. -/
theorem line_bodies (hm : ∀ i, 0 < m i) {η T : ℝ} {x P : ℝ → E3} (h : PairFalls (massOf m) (shareOf m) η (tideOf' m) T x P) :
    ∃ q p : ℝ → Fin 2 → E3, TwoBodies m η T q p ∧ (∀ t, q t 0 - q t 1 = x t) ∧ ∀ t, (tideOf' m)⁻¹ • p t 0 = P t := by
  have m0 := hm 0; have m1 := hm 1
  have μ0 : 0 < tideOf' m := by unfold tideOf'; positivity
  obtain ⟨A0, A1⟩ := arms hm
  obtain ⟨F, hF⟩ : ∃ F : E3 × E3 × E3 → ℝ, F = fun z => pairE (m 0) (m 1) η z.1 z.2.1 z.2.2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → E3 × E3 × E3, Z = fun t => (x t, tideOf' m • P t, -(tideOf' m • P t)) := ⟨_, rfl⟩
  have sF : ∀ t ∈ Ico 0 T, ContDiffAt ℝ 2 F (Z t) := fun t ht => by rw [hF]; exact pairE_smooth _ _ _ (by rw [hZ]; exact h.ne t ht)
  -- the slopes, as vectors
  have grad : ∀ (A : E3 →L[ℝ] ℝ) (u : E3), ⟪(InnerProductSpace.toDual ℝ E3).symm A, u⟫_ℝ = A u := fun A u => InnerProductSpace.toDual_symm_apply
  obtain ⟨g, hg⟩ : ∃ g : ℝ → E3, g = fun t => (InnerProductSpace.toDual ℝ E3).symm ((fderiv ℝ F (Z t)).comp ((ContinuousLinearMap.inr ℝ E3 (E3 × E3)).comp (ContinuousLinearMap.inl ℝ E3 E3))) := ⟨_, rfl⟩
  have slopes : ∀ t ∈ Ico 0 T, ∃ v₁ f : E3, ∀ w u₀ u₁ : E3, HasDerivAt (fun s : ℝ => pairE (m 0) (m 1) η (x t + s • w) (tideOf' m • P t + s • u₀) (-(tideOf' m • P t) + s • u₁)) (⟪g t, u₀⟫_ℝ + ⟪v₁, u₁⟫_ℝ - ⟪f, w⟫_ℝ) 0 := fun t ht => by
    refine ⟨(InnerProductSpace.toDual ℝ E3).symm ((fderiv ℝ F (Z t)).comp ((ContinuousLinearMap.inr ℝ E3 (E3 × E3)).comp (ContinuousLinearMap.inr ℝ E3 E3))), -(InnerProductSpace.toDual ℝ E3).symm ((fderiv ℝ F (Z t)).comp (ContinuousLinearMap.inl ℝ E3 (E3 × E3))), fun w u₀ u₁ => ?_⟩
    have l : HasDerivAt (fun s : ℝ => (x t + s • w, tideOf' m • P t + s • u₀, -(tideOf' m • P t) + s • u₁)) (w, u₀, u₁) 0 := (line_deriv _ w).prodMk ((line_deriv _ u₀).prodMk (line_deriv _ u₁))
    have d := ((sF t ht).differentiableAt (by norm_num)).hasFDerivAt
    have z0 : Z t = (x t + (0 : ℝ) • w, tideOf' m • P t + (0 : ℝ) • u₀, -(tideOf' m • P t) + (0 : ℝ) • u₁) := by rw [hZ]; simp
    have c := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (z0 ▸ d) l
    rw [← z0] at c
    refine (c.congr_of_eventuallyEq (.of_forall fun s => by rw [hF]; rfl)).congr_deriv ?_
    rw [hg, inner_neg_left, grad, grad, grad]
    have e : ((w, u₀, u₁) : E3 × E3 × E3) = (w, 0, 0) + (0, u₀, 0) + (0, 0, u₁) := by simp
    rw [e, map_add, map_add]; simp
    rw [show ((w, 0) : E3 × (E3 × E3)) = (w, 0, 0) from rfl]; ring
  have gc : ContinuousOn g (Ico 0 T) := fun t ht => by
    have cx : ContinuousWithinAt x (Ico 0 T) t := ((h.dx t ht).continuousWithinAt).mono fun u hu => hu.1
    have cP : ContinuousWithinAt P (Ico 0 T) t := ((h.dP t ht).continuousWithinAt).mono fun u hu => hu.1
    have cZ : ContinuousWithinAt Z (Ico 0 T) t := by
      have a : ContinuousWithinAt (fun t => tideOf' m • P t) (Ico 0 T) t :=
        ContinuousAt.comp_continuousWithinAt (g := fun y : E3 => tideOf' m • y) (continuous_const_smul (tideOf' m)).continuousAt cP
      rw [hZ]; exact cx.prodMk (a.prodMk a.neg)
    have cD : ContinuousAt (fderiv ℝ F) (Z t) := ((sF t ht).fderiv_right (m := 1) (by norm_num)).continuousAt
    rw [hg]
    exact (InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp_continuousWithinAt ((cD.comp_continuousWithinAt cZ).clm_comp continuousWithinAt_const)
  have path := path_of gc
  have μμ : ∀ y : E3, (tideOf' m)⁻¹ • tideOf' m • y = y := fun y => inv_smul_smul₀ μ0.ne' y
  refine ⟨fun t => ![∫ s in (0 : ℝ)..t, g s, (∫ s in (0 : ℝ)..t, g s) - x t], fun t => ![tideOf' m • P t, -(tideOf' m • P t)], ⟨fun t ht => ?_, by simp, fun t ht => ?_⟩, fun t => by simp, fun t => by simp [μμ]⟩
  · intro e; refine h.ne t ht ?_; simpa using sub_eq_zero.2 e
  · obtain ⟨v₁, f, H⟩ := slopes t ht
    obtain ⟨r1, r2⟩ := rest_slopes hm (h.ne t ht) H
    have fe : f = tideOf' m • pairF (massOf m) (shareOf m) η (x t) (P t) := by rw [← r2, smul_inv_smul₀ μ0.ne']
    have xe : (∫ s in (0 : ℝ)..t, g s) - ((∫ s in (0 : ℝ)..t, g s) - x t) = x t := sub_sub_cancel _ _
    have dP := ((h.dP t ht).const_smul (tideOf' m)).congr_deriv (g' := f + tideOf' m • tidePull (fun i j => tideOf' m * fifth (massOf m) (x t) (P t) i j) (x t)) (by rw [smul_add, fe, tide_drag (h.ne t ht)])
    refine ⟨g t, v₁, f, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, xe]; exact H
    · simpa using path t ht
    · have := (path t ht).fun_sub (h.dx t ht)
      rw [← r1, sub_sub_cancel] at this; simpa using this
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, xe, μμ]
      rw [tidePull_smul, smul_smul, A0]; exact dP
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, xe, μμ]
      rw [tidePull_smul, smul_smul, A1, neg_smul, ← neg_add]; exact dP.fun_neg

/-- **Two bodies spiral together at the rate of their wave, with the first correction in their law.** `pair_spirals`, for the two bodies themselves: there are such motions, for the part `1 − δ` of `lifetime m r₀`, and every one of them keeps within a fixed length `C` of the distance
`r₀ (1 − t/S)^(1/4)`, however wide the two started. -/
theorem two_bodies_spiral (hm : ∀ i, 0 < m i) {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (c0 : 0 ≤ c) : ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ r₀ Ω : ℝ, R ≤ r₀ → 0 < Ω → Ω ^ 2 * r₀ ^ 3 = massOf m →
    (∃ q p, StartsAt m c r₀ Ω (fun t => q t 0 - q t 1) (fun t => (tideOf' m)⁻¹ • p t 0) ∧ TwoBodies m 1 ((1 - δ) * lifetime m r₀) q p) ∧
    ∀ T, T ≤ (1 - δ) * lifetime m r₀ → ∀ q p, StartsAt m c r₀ Ω (fun t => q t 0 - q t 1) (fun t => (tideOf' m)⁻¹ • p t 0) → TwoBodies m 1 T q p → ∀ t ∈ Ico 0 T,
      |‖q t 0 - q t 1‖ - r₀ * (1 - t / lifetime m r₀) ^ (1 / 4 : ℝ)| ≤ C := by
  obtain ⟨C, R, C0, R1, H⟩ := pair_spirals hm hδ hδ1 c0
  refine ⟨C, R, C0, R1, fun r₀ Ω hR hΩ hk => ⟨?_, fun T hT q p st h t ht => ((H r₀ Ω hR hΩ hk).2 T hT _ _ st (bodies_line hm h) t ht).1⟩⟩
  obtain ⟨x, P, st, h⟩ := (H r₀ Ω hR hΩ hk).1
  obtain ⟨q, p, hb, e1, e2⟩ := line_bodies hm h
  exact ⟨q, p, by simp only [e1, e2]; exact st, hb⟩

/-! ## 4. The drift, drawn in the plane -/

section plane
variable {a b : E3}

/-- The direction at the angle `φ` in the plane of `a` and `b`, and the one across it. -/
def along' (a b : E3) (φ : ℝ) : E3 := Real.cos φ • a + Real.sin φ • b
def across (a b : E3) (φ : ℝ) : E3 := -(Real.sin φ) • a + Real.cos φ • b

theorem plane_inner (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ) : ⟪along' a b φ, along' a b φ⟫_ℝ = 1 ∧ ⟪across a b φ, across a b φ⟫_ℝ = 1 ∧ ⟪along' a b φ, across a b φ⟫_ℝ = 0 := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have sc := Real.sin_sq_add_cos_sq φ
  simp only [along', across, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right, neg_smul, real_inner_self_eq_norm_sq, ha, hb, hab, hba]
  simp
  refine ⟨by linear_combination sc, by linear_combination sc, by ring⟩

/-- **A motion of the three numbers is a motion of the line in a plane.** -/
theorem plane_falls (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) {ν η ℓ T : ℝ} {k p φ : ℝ → ℝ} (h : LapMoves (pairU ν) η ℓ T k p φ) (k0 : ∀ t ∈ Ico 0 T, 0 < k t) :
    PairFalls 1 ν η 0 T (fun t => (k t)⁻¹ • along' a b (φ t)) fun t => p t • along' a b (φ t) + (ℓ * k t) • across a b (φ t) := by
  have n1 : ∀ x, ‖along' a b x‖ = 1 := fun x => by
    have := (plane_inner ha hb hab x).1; rw [real_inner_self_eq_norm_sq] at this; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have nx : ∀ t ∈ Ico 0 T, ‖(k t)⁻¹ • along' a b (φ t)‖⁻¹ = k t := fun t ht => by
    rw [norm_smul, n1, mul_one, Real.norm_of_nonneg (inv_nonneg.2 (k0 t ht).le), inv_inv]
  have xP : ∀ t ∈ Ico 0 T, ⟪(k t)⁻¹ • along' a b (φ t), p t • along' a b (φ t) + (ℓ * k t) • across a b (φ t)⟫_ℝ = p t * (k t)⁻¹ := fun t ht => by
    obtain ⟨i1, -, i3⟩ := plane_inner ha hb hab (φ t)
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right, i1, i3]; simp; ring
  have nP : ∀ t ∈ Ico 0 T, ‖p t • along' a b (φ t) + (ℓ * k t) • across a b (φ t)‖ ^ 2 = p t ^ 2 + ℓ ^ 2 * k t ^ 2 := fun t ht => by
    obtain ⟨i1, i2, i3⟩ := plane_inner ha hb hab (φ t)
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, i1, i2, i3, real_inner_comm (along' a b (φ t)) (across a b (φ t))]; simp; ring
  have dn : ∀ t ∈ Ico 0 T, ∀ φ', HasDerivWithinAt φ φ' (Ici 0) t → HasDerivWithinAt (fun t => along' a b (φ t)) (φ' • across a b (φ t)) (Ici 0) t ∧ HasDerivWithinAt (fun t => across a b (φ t)) (-(φ' • along' a b (φ t))) (Ici 0) t := fun t ht φ' hφ => by
    constructor
    · refine ((hφ.cos.smul_const a).fun_add (hφ.sin.smul_const b)).congr_deriv ?_; rw [across]; module
    · refine ((hφ.sin.fun_neg.smul_const a).fun_add (hφ.cos.smul_const b)).congr_deriv ?_; rw [along']; module
  refine ⟨fun t ht => smul_ne_zero (inv_ne_zero (k0 t ht).ne') (norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)), fun t ht => ?_, fun t ht => ?_⟩
  · have kn := (k0 t ht).ne'
    obtain ⟨d1, d2⟩ := dn t ht _ (h.dφ t ht)
    refine (((h.dk t ht).fun_inv kn).fun_smul d1).congr_deriv ?_
    rw [pairV, nx t ht, xP t ht, nP t ht, (pair_slopes ν η _ _ _).2.1, (pair_slopes ν η _ _ _).2.2]
    match_scalars
    · field_simp; ring
    · field_simp; ring
  · have kn := (k0 t ht).ne'
    obtain ⟨d1, d2⟩ := dn t ht _ (h.dφ t ht)
    refine (((h.dp t ht).fun_smul d1).fun_add (((h.dk t ht).const_mul ℓ).fun_smul d2)).congr_deriv ?_
    rw [zero_smul, add_zero, pairF, nx t ht, xP t ht, nP t ht, (pair_slopes ν η _ _ _).1, (pair_slopes ν η _ _ _).2.1, (pair_slopes ν η _ _ _).2.2]
    match_scalars
    · field_simp; ring
    · field_simp; ring
end plane

/-- One over the distance never comes to nought. -/
theorem lap_k_pos {U : Four → ℝ} (hU : ContDiff ℝ 2 U) {η ℓ T : ℝ} {k p φ : ℝ → ℝ} (h : LapMoves U η ℓ T k p φ) (k0 : 0 < k 0) : ∀ t ∈ Ico 0 T, 0 < k t := by
  intro t ht
  have c : ∀ {g g' : ℝ → ℝ}, (∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici 0) s) → ContinuousOn g (Icc 0 t) := fun hg s hs => ((hg s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt).mono fun u hu => hu.1
  have ck := c h.dk; have cp := c h.dp
  have cs : ContinuousOn (fun u => slopeP U (η, k u, p u, ℓ)) (Icc 0 t) := (slopes_smooth hU).2.1.continuous.comp_continuousOn (by fun_prop)
  have sq : ∀ s ∈ Icc 0 t, 0 < k s ^ 2 := fun s hs => by
    refine never_up (f := fun t => k t ^ 2) (B := fun u => -(k u * (p u + η * slopeP U (η, k u, p u, ℓ)))) hs.1 (by positivity) (fun _ => sq_nonneg _) ?_ fun u hu => ?_
    · exact (ck.mul (cp.add (continuousOn_const.mul cs))).neg.mono (Icc_subset_Icc_right hs.2)
    · refine ((h.dk u ⟨hu.1, (hu.2.trans hs.2).trans_lt ht.2⟩).fun_pow 2).congr_deriv ?_; push_cast; ring
  by_contra n; push Not at n
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' ht.1 ck (show (0 : ℝ) ∈ Icc (k t) (k 0) from ⟨n, k0.le⟩)
  have := sq s hs; rw [e] at this; norm_num at this

/-- **The drift of two bodies, in the plane that they move in.** For every share `ν` of the mass, every `ℓ` and `e < 1`, and every small `η`: there is a motion of the line between the two bodies that starts at its closest, `ℓ²/(1 + e)`, and is next at right angles to its momentum,
at a closest point, at the angle `2π + 6πη/ℓ²` up to `C η²`; and there it is as close as before, up to `C η`. -/
theorem bodies_drift (ν : ℝ) {ℓ e : ℝ} (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) : ∃ T C η₀ : ℝ, 0 < T ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ (x P : ℝ → E3) (k φ : ℝ → ℝ), PairFalls 1 ν η 0 T x P ∧ (∀ t ∈ Ico 0 T, 0 < k t ∧ x t = (k t)⁻¹ • along' a b (φ t)) ∧ x 0 = (ℓ ^ 2 / (1 + e)) • a ∧ φ 0 = 0 ∧
      ∃ t ∈ Ico 0 T, ⟪x t, P t⟫_ℝ = 0 ∧ |φ t - 2 * Real.pi - η * (6 * Real.pi / ℓ ^ 2)| ≤ C * η ^ 2 ∧ |k t - (1 + e) / ℓ ^ 2| ≤ C * η := by
  obtain ⟨T, C, η₀, T0, h0, H⟩ := pair_lap ν hℓ e0 e1
  refine ⟨T, C, η₀, T0, h0, fun η η0 hη => ?_⟩
  obtain ⟨⟨k, p, φ, h, st⟩, N⟩ := H η η0 hη
  have kp := lap_k_pos (pairU_smooth ν (n := 2)) h (by rw [st.k0]; positivity)
  obtain ⟨⟨t, ht, hφ, pt⟩, S⟩ := N k p φ h st
  obtain ⟨s1, s2⟩ := S t ht hφ pt
  refine ⟨_, _, k, φ, plane_falls ha hb hab h kp, fun t ht => ⟨kp t ht, rfl⟩, ?_, st.φ0, t, ht, ?_, s1, s2⟩
  · simp only [st.k0, st.φ0, along', Real.cos_zero, Real.sin_zero, zero_smul, one_smul, add_zero, inv_div]
  · obtain ⟨i1, -, i3⟩ := plane_inner ha hb hab (φ t)
    simp only [pt, zero_smul, zero_add, inner_smul_left, inner_smul_right, i3, mul_zero]

end RH.PairWaves

end

#print axioms RH.PairWaves.action_to_energy
#print axioms RH.PairWaves.pairE_rest
#print axioms RH.PairWaves.lineE_numbers
#print axioms RH.PairWaves.line_drives
#print axioms RH.PairWaves.bodies_line
#print axioms RH.PairWaves.path_of
#print axioms RH.PairWaves.pairE_smooth
#print axioms RH.PairWaves.line_bodies
#print axioms RH.PairWaves.two_bodies_spiral
#print axioms RH.PairWaves.plane_falls
#print axioms RH.PairWaves.bodies_drift
