import Vendor.Whole.Dec25.WeakCoupling.SpaceDecimation
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A self-similar lattice of flips, on which one doubling is exact

Tom, 2026-12-29: "its a lattice of tiny flipping blackholes.. the flip and the rate is all you have"; "its fractally invariant".

The lattice is built from its links. A side of size `2ⁿ` is `2ⁿ` links, each an element of SU(2) (`side`). A cell of size `1` is one plaquette. A cell of size `2ⁿ⁺¹` is a square of two by two tiles, with four sides inside it that meet in the middle, and each tile is **four cells of size `2ⁿ` side by side on one edge** (`cell`, `tile`). So a doubling multiplies the plaquettes by sixteen, as in four dimensions, and the lattice is the same at every size. Every link inside is free, with Haar measure; the edge is held.

* `weigh ω n e x`: the product of the weights of all the plaquettes of the cell, as a function of its edge `e` and its inner links `x`.
* **`cell_exact`**: the integral over every inner link is `(mkStep^[n] ω)` at the holonomy of the edge. On this lattice Migdal and Kadanoff's step is not an approximation: it is what the flips do.

The lattice `ℤ⁴` is another one: there two plaquettes also meet along the faces of a cube, and the step only bounds it from one side (`partW_le_mkStep`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FractalFabric

open MeasureTheory StatementsV3 Function RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling

/-! ## The links -/

/-- A space of link fields with its law. -/
structure Flds where
  X : Type
  [ms : MeasurableSpace X]
  μ : Measure X
  [pr : IsProbabilityMeasure μ]

attribute [instance] Flds.ms Flds.pr

/-- **A side of size `2ⁿ`**: `2ⁿ` links. -/
def side : ℕ → Flds
  | 0 => ⟨SUN 2, sunHaar 2⟩
  | n + 1 => ⟨(side n).X × (side n).X, (side n).μ.prod (side n).μ⟩

/-- The turn along a side: the product of its links. -/
def turn : ∀ n, (side n).X → SUN 2
  | 0, g => g
  | n + 1, p => turn n p.1 * turn n p.2

/-- The first and the second half of a side. -/
def fstS {n : ℕ} (s : (side (n + 1)).X) : (side n).X := Prod.fst s
def sndS {n : ℕ} (s : (side (n + 1)).X) : (side n).X := Prod.snd s

theorem turn_halves {n : ℕ} (s : (side (n + 1)).X) : turn (n + 1) s = turn n (fstS s) * turn n (sndS s) := rfl

theorem meas_fstS (n : ℕ) : Measurable (fstS (n := n)) := measurable_fst
theorem meas_sndS (n : ℕ) : Measurable (sndS (n := n)) := measurable_snd

theorem meas_turn : ∀ n, Measurable (turn n)
  | 0 => measurable_id
  | n + 1 => ((meas_turn n).comp (meas_fstS n)).mul ((meas_turn n).comp (meas_sndS n))

/-- **The turn along a side of free links is itself a free link.** -/
theorem turn_free : ∀ n, MeasurePreserving (turn n) (side n).μ (sunHaar 2)
  | 0 => MeasurePreserving.id _
  | n + 1 => by
    have h := turn_free n
    have h1 : MeasurePreserving (fun p : (side n).X × (side n).X => (turn n p.1, turn n p.2)) ((side n).μ.prod (side n).μ) ((sunHaar 2).prod (sunHaar 2)) := h.prod h
    have h2 : MeasurePreserving (fun z : SUN 2 × SUN 2 => (z.1, z.1 * z.2)) ((sunHaar 2).prod (sunHaar 2)) ((sunHaar 2).prod (sunHaar 2)) := measurePreserving_prod_mul (sunHaar 2) (sunHaar 2)
    have h3 : MeasurePreserving (Prod.snd : SUN 2 × SUN 2 → SUN 2) ((sunHaar 2).prod (sunHaar 2)) (sunHaar 2) := measurePreserving_snd
    exact h3.comp (h2.comp h1)

/-- **The inner links of a cell**: four sides that meet in the middle, and in each of the four tiles four cells of the size below. -/
def cell : ℕ → Flds
  | 0 => ⟨Unit, Measure.dirac ()⟩
  | n + 1 => ⟨(Fin 4 → (side n).X) × (Fin 4 → Fin 4 → (cell n).X), (Measure.pi fun _ => (side n).μ).prod (Measure.pi fun _ => Measure.pi fun _ => (cell n).μ)⟩

/-- The inner sides, and the smaller cells. -/
def inner {n : ℕ} (x : (cell (n + 1)).X) : Fin 4 → (side n).X := Prod.fst x
def small {n : ℕ} (x : (cell (n + 1)).X) : Fin 4 → Fin 4 → (cell n).X := Prod.snd x

/-- The edge of a cell: bottom, right, top, left. -/
abbrev Edge (n : ℕ) : Type := Fin 4 → (side n).X

/-- **The turn round the edge.** -/
def round (n : ℕ) (e : Edge n) : SUN 2 := turn n (e 0) * turn n (e 1) * (turn n (e 2))⁻¹ * (turn n (e 3))⁻¹

/-- The edges of the four tiles, from the edge of the cell and its inner sides (down, right, up, left of the middle). -/
def tile {n : ℕ} (e : Edge (n + 1)) (c : Fin 4 → (side n).X) : Fin 4 → Edge n :=
  ![![fstS (e 0), c 0, c 3, fstS (e 3)], ![sndS (e 0), fstS (e 1), c 1, c 0], ![c 3, c 2, fstS (e 2), sndS (e 3)], ![c 1, sndS (e 1), sndS (e 2), c 2]]

variable (ω : PlaqWeight 2)

/-- **The weight of a cell**: the product over its `16ⁿ` plaquettes. -/
def weigh : ∀ n, Edge n → (cell n).X → ℝ
  | 0, e, _ => ω.w (round 0 e)
  | n + 1, e, x => ∏ i, ∏ j, weigh n (tile e (inner x) i) (small x i j)

/-- **The partition function of a cell** with its edge held: every inner link flips freely. -/
def Zc (n : ℕ) (e : Edge n) : ℝ := ∫ x, weigh ω n e x ∂(cell n).μ

/-! ## Measurability -/

theorem meas_tile (n : ℕ) : Measurable fun p : Edge (n + 1) × (Fin 4 → (side n).X) => tile p.1 p.2 := by
  have he : ∀ k, Measurable fun p : Edge (n + 1) × (Fin 4 → (side n).X) => p.1 k := fun k => (measurable_pi_apply k).comp measurable_fst
  have hc : ∀ k, Measurable fun p : Edge (n + 1) × (Fin 4 → (side n).X) => p.2 k := fun k => (measurable_pi_apply k).comp measurable_snd
  have f1 := meas_fstS n
  have f2 := meas_sndS n
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
  fin_cases i <;> fin_cases k
  · exact f1.comp (he 0)
  · exact hc 0
  · exact hc 3
  · exact f1.comp (he 3)
  · exact f2.comp (he 0)
  · exact f1.comp (he 1)
  · exact hc 1
  · exact hc 0
  · exact hc 3
  · exact hc 2
  · exact f1.comp (he 2)
  · exact f2.comp (he 3)
  · exact hc 1
  · exact f2.comp (he 1)
  · exact f2.comp (he 2)
  · exact hc 2

theorem meas_round (n : ℕ) : Measurable (round n) := by
  have h : ∀ k, Measurable fun e : Edge n => turn n (e k) := fun k => (meas_turn n).comp (measurable_pi_apply k)
  exact (((h 0).mul (h 1)).mul (h 2).inv).mul (h 3).inv

theorem meas_weigh : ∀ n, Measurable fun p : Edge n × (cell n).X => weigh ω n p.1 p.2
  | 0 => (ω.cont.measurable.comp (meas_round 0)).comp measurable_fst
  | n + 1 => by
    have h := meas_weigh n
    refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
    have m1 : Measurable fun p : Edge (n + 1) × (cell (n + 1)).X => tile p.1 (inner p.2) i :=
      (measurable_pi_apply i).comp ((meas_tile n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have m2 : Measurable fun p : Edge (n + 1) × (cell (n + 1)).X => small p.2 i j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact h.comp (m1.prodMk m2)

theorem weigh_bounds : ∀ n (e : Edge n) (x : (cell n).X), 0 < weigh ω n e x ∧ weigh ω n e x ≤ 1
  | 0, e, _ => ⟨ω.w_pos _, ω.hi _⟩
  | n + 1, e, x => ⟨Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (weigh_bounds n _ _).1,
      Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (weigh_bounds n _ _).1.le) fun i _ => Finset.prod_le_one (fun j _ => (weigh_bounds n _ _).1.le) fun j _ => (weigh_bounds n _ _).2⟩

theorem int_weigh (n : ℕ) (e : Edge n) : Integrable (weigh ω n e) (cell n).μ := by
  refine Integrable.of_bound ((meas_weigh ω n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (weigh_bounds ω n e x).1.le]; exact (weigh_bounds ω n e x).2

/-! ## The middle of a cell -/

section middle

/-- One of four free links integrated first. -/
theorem one_first {F : (Fin 4 → SUN 2) → ℝ} (hF : Continuous F) (i : Fin 4) : ∫ c, F c ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) = ∫ c, ∫ v, F (update c i v) ∂sunHaar 2 ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) :=
  YMIRBasin.ConcreteLink.integral_pi_update (fun _ : Fin 4 => sunHaar 2) F (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) i

theorem first2 (φ : SUN 2 → SUN 2 → SUN 2 → SUN 2 → ℝ) (h : Continuous fun c : Fin 4 → SUN 2 => φ (c 0) (c 1) (c 2) (c 3)) :
    ∫ c, φ (c 0) (c 1) (c 2) (c 3) ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) = ∫ c, ∫ v, φ (c 0) (c 1) v (c 3) ∂sunHaar 2 ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) := by
  rw [one_first h 2]
  have e : ∀ (c : Fin 4 → SUN 2) (v : SUN 2), φ (update c 2 v 0) (update c 2 v 1) (update c 2 v 2) (update c 2 v 3) = φ (c 0) (c 1) v (c 3) := fun c v => by simp [update]
  simp only [e]

theorem first0 (φ : SUN 2 → SUN 2 → SUN 2 → ℝ) (h : Continuous fun c : Fin 4 → SUN 2 => φ (c 0) (c 1) (c 3)) :
    ∫ c, φ (c 0) (c 1) (c 3) ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) = ∫ c, ∫ v, φ v (c 1) (c 3) ∂sunHaar 2 ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) := by
  rw [one_first h 0]
  have e : ∀ (c : Fin 4 → SUN 2) (v : SUN 2), φ (update c 0 v 0) (update c 0 v 1) (update c 0 v 3) = φ v (c 1) (c 3) := fun c v => by simp [update]
  simp only [e]

theorem first1 (φ : SUN 2 → SUN 2 → ℝ) (h : Continuous fun c : Fin 4 → SUN 2 => φ (c 1) (c 3)) :
    ∫ c, φ (c 1) (c 3) ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) = ∫ c, ∫ v, φ v (c 3) ∂sunHaar 2 ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) := by
  rw [one_first h 1]
  have e : ∀ (c : Fin 4 → SUN 2) (v : SUN 2), φ (update c 1 v 1) (update c 1 v 3) = φ v (c 3) := fun c v => by simp [update]
  simp only [e]

/-- Two tiles that share one free side, whatever else each of them has. -/
theorem share_side (τ : PlaqWeight 2) (l s a : SUN 2) : ∫ v, τ.w (l * v * s) * τ.w (a * v⁻¹) ∂sunHaar 2 = (convW τ).w (a * (s * l)) := by
  rw [← conv_glue τ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  show τ.w (l * v * s) * τ.w (a * v⁻¹) = τ.w (a * v⁻¹) * τ.w (v * (s * l))
  rw [mul_assoc l, w_comm τ l, mul_assoc v, mul_comm]

theorem grp_end {K : Type*} [Group K] (b₁ b₂ r₁ r₂ t₁ t₂ l₁ l₂ m : K) :
    b₂ * r₁ * (r₂ * t₂⁻¹ * (t₁⁻¹ * l₂⁻¹ * m) * (m⁻¹ * l₁⁻¹ * b₁)) = b₁⁻¹ * (b₁ * b₂ * (r₁ * r₂) * (t₁ * t₂)⁻¹ * (l₁ * l₂)⁻¹) * b₁⁻¹⁻¹ := by group

/-- The tile above the middle and the one to its right, glued along the side between them. -/
theorem above (τ M : PlaqWeight 2) (hs : ∀ l s a : SUN 2, ∫ v, τ.w (l * v * s) * τ.w (a * v⁻¹) ∂sunHaar 2 = M.w (a * (s * l))) (X : ℝ) (t₁ l₂ a m : SUN 2) :
    ∫ v, X * τ.w (m * v * t₁⁻¹ * l₂⁻¹) * τ.w (a * v⁻¹) ∂sunHaar 2 = X * M.w (a * (t₁⁻¹ * l₂⁻¹ * m)) := by
  rw [← hs m (t₁⁻¹ * l₂⁻¹) a, ← integral_const_mul]
  congr 1; funext v
  rw [mul_assoc (m * v) t₁⁻¹, mul_assoc X]

/-- The two tiles below. -/
theorem below (τ M : PlaqWeight 2) (hs : ∀ l s a : SUN 2, ∫ v, τ.w (l * v * s) * τ.w (a * v⁻¹) ∂sunHaar 2 = M.w (a * (s * l))) (X : ℝ) (b₁ l₁ a m : SUN 2) :
    ∫ x, τ.w (b₁ * x * m⁻¹ * l₁⁻¹) * τ.w (a * x⁻¹) * X ∂sunHaar 2 = M.w (a * (m⁻¹ * l₁⁻¹ * b₁)) * X := by
  rw [integral_mul_const, ← hs b₁ (m⁻¹ * l₁⁻¹) a]
  congr 2; funext x
  rw [mul_assoc (b₁ * x) m⁻¹]

/-- The two halves, glued along the side to the right. -/
theorem halves (M : PlaqWeight 2) (b₁ b₂ r₁ r₂ t₁ t₂ l₁ l₂ m : SUN 2) : ∫ y, M.w (b₂ * r₁ * y⁻¹ * (m⁻¹ * l₁⁻¹ * b₁)) * M.w (y * r₂ * t₂⁻¹ * (t₁⁻¹ * l₂⁻¹ * m)) ∂sunHaar 2 =
    (convW M).w (b₁ * b₂ * (r₁ * r₂) * (t₁ * t₂)⁻¹ * (l₁ * l₂)⁻¹) := by
  have h := conv_glue M (m⁻¹ * l₁⁻¹ * b₁ * (b₂ * r₁)) (r₂ * t₂⁻¹ * (t₁⁻¹ * l₂⁻¹ * m))
  have h4 : (convW M).w (m⁻¹ * l₁⁻¹ * b₁ * (b₂ * r₁) * (r₂ * t₂⁻¹ * (t₁⁻¹ * l₂⁻¹ * m))) = (convW M).w (b₁ * b₂ * (r₁ * r₂) * (t₁ * t₂)⁻¹ * (l₁ * l₂)⁻¹) := by
    rw [mul_assoc (m⁻¹ * l₁⁻¹ * b₁), w_comm (convW M) (m⁻¹ * l₁⁻¹ * b₁), mul_assoc (b₂ * r₁), grp_end, (convW M).conj]
  rw [← h4, ← h]
  congr 1; funext y
  rw [w_comm M (b₂ * r₁ * y⁻¹), ← mul_assoc (m⁻¹ * l₁⁻¹ * b₁) (b₂ * r₁), mul_assoc y, mul_assoc y]

set_option maxHeartbeats 2000000 in
-- the four group words are long, and the budget is for the whole statement
/-- **Four tiles round one point**: with the four inner sides free the cell sees only the turn round its edge, through two gluings. -/
theorem four_tiles (τ : PlaqWeight 2) (b₁ b₂ r₁ r₂ t₁ t₂ l₁ l₂ : SUN 2) :
    ∫ c : Fin 4 → SUN 2, τ.w (b₁ * c 0 * (c 3)⁻¹ * l₁⁻¹) * τ.w (b₂ * r₁ * (c 1)⁻¹ * (c 0)⁻¹) * τ.w (c 3 * c 2 * t₁⁻¹ * l₂⁻¹) * τ.w (c 1 * r₂ * t₂⁻¹ * (c 2)⁻¹) ∂(Measure.pi fun _ : Fin 4 => sunHaar 2) =
      (convW (convW τ)).w (b₁ * b₂ * (r₁ * r₂) * (t₁ * t₂)⁻¹ * (l₁ * l₂)⁻¹) := by
  obtain ⟨M, hM⟩ : ∃ M, M = convW τ := ⟨_, rfl⟩
  have ct := τ.cont
  have cM := M.cont
  have hs : ∀ l s a : SUN 2, ∫ v, τ.w (l * v * s) * τ.w (a * v⁻¹) ∂sunHaar 2 = M.w (a * (s * l)) := fun l s a => by rw [hM]; exact share_side τ l s a
  rw [← hM]
  have p1 : Continuous fun c : Fin 4 → SUN 2 => b₁ * c 0 * (c 3)⁻¹ * l₁⁻¹ := by fun_prop
  have p2 : Continuous fun c : Fin 4 → SUN 2 => b₂ * r₁ * (c 1)⁻¹ * (c 0)⁻¹ := by fun_prop
  have p3 : Continuous fun c : Fin 4 → SUN 2 => c 3 * c 2 * t₁⁻¹ * l₂⁻¹ := by fun_prop
  have p4 : Continuous fun c : Fin 4 → SUN 2 => c 1 * r₂ * t₂⁻¹ * (c 2)⁻¹ := by fun_prop
  have p5 : Continuous fun c : Fin 4 → SUN 2 => c 1 * r₂ * t₂⁻¹ * (t₁⁻¹ * l₂⁻¹ * c 3) := by fun_prop
  have p6 : Continuous fun c : Fin 4 → SUN 2 => b₂ * r₁ * (c 1)⁻¹ * ((c 3)⁻¹ * l₁⁻¹ * b₁) := by fun_prop
  have k1 := (((ct.comp p1).mul (ct.comp p2)).mul (ct.comp p3)).mul (ct.comp p4)
  have k2 := ((ct.comp p1).mul (ct.comp p2)).mul (cM.comp p5)
  have k3 := (cM.comp p6).mul (cM.comp p5)
  have h1 := first2 (fun x y v m => τ.w (b₁ * x * m⁻¹ * l₁⁻¹) * τ.w (b₂ * r₁ * y⁻¹ * x⁻¹) * τ.w (m * v * t₁⁻¹ * l₂⁻¹) * τ.w (y * r₂ * t₂⁻¹ * v⁻¹)) k1
  simp only [above τ M hs] at h1
  have h2 := first0 (fun x y m => τ.w (b₁ * x * m⁻¹ * l₁⁻¹) * τ.w (b₂ * r₁ * y⁻¹ * x⁻¹) * M.w (y * r₂ * t₂⁻¹ * (t₁⁻¹ * l₂⁻¹ * m))) k2
  simp only [below τ M hs] at h2
  have h3 := first1 (fun y m => M.w (b₂ * r₁ * y⁻¹ * (m⁻¹ * l₁⁻¹ * b₁)) * M.w (y * r₂ * t₂⁻¹ * (t₁⁻¹ * l₂⁻¹ * m))) k3
  simp only [halves M b₁ b₂ r₁ r₂ t₁ t₂ l₁ l₂, integral_const, probReal_univ, one_smul] at h3
  exact h1.trans (h2.trans h3)

end middle

/-! ## The doubling -/

/-- The fourth power of a tile is the weight of its four cells. -/
theorem copies (n : ℕ) (e : Edge (n + 1)) (c : Fin 4 → (side n).X) :
    ∫ y : Fin 4 → Fin 4 → (cell n).X, ∏ i, ∏ j, weigh ω n (tile e c i) (y i j) ∂(Measure.pi fun _ => Measure.pi fun _ => (cell n).μ) = ∏ i, Zc ω n (tile e c i) ^ 4 := by
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin 4 => Measure.pi fun _ : Fin 4 => (cell n).μ) (fun i (z : Fin 4 → (cell n).X) => ∏ j, weigh ω n (tile e c i) (z j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_fintype_prod_eq_pow (ι := Fin 4) (weigh ω n (tile e c i)), Fintype.card_fin]
  rfl

theorem Zc_succ (n : ℕ) (e : Edge (n + 1)) : Zc ω (n + 1) e = ∫ c, ∏ i, Zc ω n (tile e c i) ^ 4 ∂(Measure.pi fun _ : Fin 4 => (side n).μ) := by
  have h := integral_prod (μ := Measure.pi fun _ : Fin 4 => (side n).μ) (ν := Measure.pi fun _ : Fin 4 => Measure.pi fun _ : Fin 4 => (cell n).μ) (weigh ω (n + 1) e) (int_weigh ω (n + 1) e)
  refine Eq.trans h (integral_congr_ae (Filter.Eventually.of_forall fun c => ?_))
  exact copies ω n e c

/-- **On the self-similar lattice the doubling is exact**: with its edge held and every inner link free, a cell of size `2ⁿ` is one plaquette whose weight is Migdal and Kadanoff's after `n` steps. -/
theorem cell_exact : ∀ n (e : Edge n), Zc ω n e = (mkStep^[n] ω).w (round n e)
  | 0, e => by
    show ∫ _x : Unit, ω.w (round 0 e) ∂Measure.dirac () = _
    simp
  | n + 1, e => by
    rw [Zc_succ]
    set τ := powW (mkStep^[n] ω) with hτ
    have e1 : ∀ c : Fin 4 → (side n).X, ∏ i, Zc ω n (tile e c i) ^ 4 = (fun g : Fin 4 → SUN 2 => τ.w (turn n (fstS (e 0)) * g 0 * (g 3)⁻¹ * (turn n (fstS (e 3)))⁻¹) * τ.w (turn n (sndS (e 0)) * turn n (fstS (e 1)) * (g 1)⁻¹ * (g 0)⁻¹) *
        τ.w (g 3 * g 2 * (turn n (fstS (e 2)))⁻¹ * (turn n (sndS (e 3)))⁻¹) * τ.w (g 1 * turn n (sndS (e 1)) * (turn n (sndS (e 2)))⁻¹ * (g 2)⁻¹)) fun k => turn n (c k) := fun c => by
      rw [Fin.prod_univ_four, cell_exact n, cell_exact n, cell_exact n, cell_exact n]
      rfl
    simp only [e1]
    have hp : MeasurePreserving (fun (c : Fin 4 → (side n).X) k => turn n (c k)) (Measure.pi fun _ : Fin 4 => (side n).μ) (Measure.pi fun _ : Fin 4 => sunHaar 2) :=
      measurePreserving_pi (fun _ : Fin 4 => (side n).μ) (fun _ : Fin 4 => sunHaar 2) fun _ => turn_free n
    have ct := τ.cont
    have cF : Continuous fun g : Fin 4 → SUN 2 => τ.w (turn n (fstS (e 0)) * g 0 * (g 3)⁻¹ * (turn n (fstS (e 3)))⁻¹) * τ.w (turn n (sndS (e 0)) * turn n (fstS (e 1)) * (g 1)⁻¹ * (g 0)⁻¹) *
        τ.w (g 3 * g 2 * (turn n (fstS (e 2)))⁻¹ * (turn n (sndS (e 3)))⁻¹) * τ.w (g 1 * turn n (sndS (e 1)) * (turn n (sndS (e 2)))⁻¹ * (g 2)⁻¹) := by fun_prop
    have h1 := integral_map (μ := Measure.pi fun _ : Fin 4 => (side n).μ) hp.measurable.aemeasurable (by rw [hp.map_eq]; exact cF.aestronglyMeasurable)
    rw [hp.map_eq] at h1
    rw [← h1, four_tiles τ, iterate_succ_apply']
    rfl

end RH.FractalFabric

end

#print axioms RH.FractalFabric.cell_exact
