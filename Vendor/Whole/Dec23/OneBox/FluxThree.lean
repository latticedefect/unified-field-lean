import Vendor.Whole.Dec23.OneBox.BoxFlux

/-!
# The flux split in three directions

Three commuting involutions `κ₁, κ₂, κ₃`, each a symmetry of the kernel, split the space of a slice into eight sectors, one
for each choice of signs `(s₁, s₂, s₃)` (`leaf`). With `T(g) = ∫ iter(x, g x)` the trace of `T^n` composed with `g`,
`leaf s = (1/8) ∑_k s^k T(κ^k)` (`leaf_eq`), each `T(κ^k) > 0`, so the sector with all signs `+` (no flux in any direction)
is the largest, and the doubling of the period is bounded by it (`double_le_three`).

On the box (`noFlux3Z`): the flips through the three planes `x_d = 0` give, with `Φ` the weight of all the states with
electric flux in some direction and `u₀` the defect of the states with none,

  `fluxFrac ≤ Φ ≤ boxDefect N β L₀ ≤ u₀ + 2Φ`  (`fluxFrac_le_fluxFrac3`, `fluxFrac3_le_boxDefect`, `boxDefect_le_three`).

Why it is here: the one-direction split (`RH.OneBox.boxDefect_le`) left the flux along the other two directions inside the
sector "with no flux". This removes it: `SmallBox` needs `Φ < 1/80`, and `Φ < 1/320` with `u₀ < 1/160` gives it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.OneBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator

section abstract

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

/-- The trace of `T^n` composed with `g`: `∫ iter_{n-1}(x, g x)`. -/
noncomputable def twAt (μ : Measure X) [IsProbabilityMeasure μ] (K : C(X × X, ℝ)) (g : X → X) (n : ℕ) : ℝ := ∫ x, iter μ K (n - 1) (x, g x) ∂μ

theorem trZ_eq_twAt (n : ℕ) : trZ μ K n = twAt μ K id n := rfl

theorem iter_pos (hKpos : ∀ p, 0 < K p) (m : ℕ) (p : X × X) : 0 < iter μ K m p := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  induction m generalizing p with
  | zero => exact hKpos p
  | succ m ih =>
    show 0 < ∫ z, K (p.1, z) * iter μ K m (z, p.2) ∂μ
    have hc : Continuous fun z => K (p.1, z) * iter μ K m (z, p.2) :=
      (K.continuous.comp (Continuous.prodMk_right p.1)).mul ((iter μ K m).continuous.comp (Continuous.prodMk_left p.2))
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X)) hc.continuousOn
    have h := integral_mono (integrable_const (K (p.1, z₀) * iter μ K m (z₀, p.2))) (cint μ hc)
      fun z => hz₀ (Set.mem_univ z)
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith [mul_pos (hKpos (p.1, z₀)) (ih (z₀, p.2))]

theorem twAt_pos (hKpos : ∀ p, 0 < K p) {g : X → X} (hg : Continuous g) (n : ℕ) : 0 < twAt μ K g n := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hc : Continuous fun x => iter μ K (n - 1) (x, g x) := (iter μ K (n - 1)).continuous.comp (continuous_id.prodMk hg)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X)) hc.continuousOn
  have h := integral_mono (integrable_const (iter μ K (n - 1) (x₀, g x₀))) (cint μ hc) fun x => hx₀ (Set.mem_univ x)
  simp only [integral_const, probReal_univ, one_smul] at h
  unfold twAt
  linarith [iter_pos (μ := μ) hKpos (n - 1) (x₀, g x₀)]

namespace Twist

theorem tw_eq_twAt (τ : Twist μ K) (n : ℕ) : τ.tw n = twAt μ K τ.κ n := rfl

theorem twAt_ker (τ : Twist μ K) {s : ℝ} (hs : s * s = 1) {g : X → X} (hg : Continuous g) (n : ℕ) :
    twAt μ (τ.ker s) g n = (twAt μ K g n + s * twAt μ K (τ.κ ∘ g) n) / 2 := by
  unfold twAt
  simp only [τ.iter_ker hs, Function.comp_apply]
  have h1 : Continuous fun x => iter μ K (n - 1) (x, g x) := (iter μ K (n - 1)).continuous.comp (continuous_id.prodMk hg)
  have h2 : Continuous fun x => iter μ K (n - 1) (x, τ.κ (g x)) :=
    (iter μ K (n - 1)).continuous.comp (continuous_id.prodMk (τ.cont.comp hg))
  rw [integral_div, integral_add (cint μ h1) ((cint μ h2).const_mul s), integral_const_mul]

/-- A twist commuting with `τ` is a twist of each sector kernel of `τ`. -/
noncomputable def under (σ τ : Twist μ K) (hc : ∀ x, τ.κ (σ.κ x) = σ.κ (τ.κ x)) (s : ℝ) : Twist μ (τ.ker s) where
  κ := σ.κ
  cont := σ.cont
  invol := σ.invol
  mp := σ.mp
  inv x y := by rw [ker_apply, ker_apply, hc y, σ.inv, σ.inv]

theorem under_κ (σ τ : Twist μ K) (hc : ∀ x, τ.κ (σ.κ x) = σ.κ (τ.κ x)) (s : ℝ) : (σ.under τ hc s).κ = σ.κ := rfl

end Twist

/-! ## Three commuting twists -/

/-- Three twists of `K` that commute. -/
structure Twist3 (μ : Measure X) (K : C(X × X, ℝ)) where
  t₁ : Twist μ K
  t₂ : Twist μ K
  t₃ : Twist μ K
  c₁₂ : ∀ x, t₁.κ (t₂.κ x) = t₂.κ (t₁.κ x)
  c₁₃ : ∀ x, t₁.κ (t₃.κ x) = t₃.κ (t₁.κ x)
  c₂₃ : ∀ x, t₂.κ (t₃.κ x) = t₃.κ (t₂.κ x)

namespace Twist3

variable (θ : Twist3 μ K)

/-- The second twist on a sector of the first. -/
noncomputable def a₂ (s₁ : ℝ) : Twist μ (θ.t₁.ker s₁) := θ.t₂.under θ.t₁ θ.c₁₂ s₁

/-- The third twist on a sector of the first two. -/
noncomputable def a₃ (s₁ s₂ : ℝ) : Twist μ ((θ.a₂ s₁).ker s₂) :=
  (θ.t₃.under θ.t₁ θ.c₁₃ s₁).under (θ.a₂ s₁) θ.c₂₃ s₂

/-- **The sector with signs `(s₁, s₂, s₃)`.** -/
noncomputable def leaf (s₁ s₂ s₃ : ℝ) (n : ℕ) : ℝ := (θ.a₃ s₁ s₂).sec s₃ n

/-- **The eight-term formula.** -/
theorem leaf_eq {s₁ s₂ s₃ : ℝ} (h₁ : s₁ * s₁ = 1) (h₂ : s₂ * s₂ = 1) (h₃ : s₃ * s₃ = 1) (n : ℕ) :
    θ.leaf s₁ s₂ s₃ n = (twAt μ K id n + s₁ * twAt μ K θ.t₁.κ n + s₂ * twAt μ K θ.t₂.κ n +
      s₁ * s₂ * twAt μ K (θ.t₁.κ ∘ θ.t₂.κ) n + s₃ * twAt μ K θ.t₃.κ n + s₁ * s₃ * twAt μ K (θ.t₁.κ ∘ θ.t₃.κ) n +
      s₂ * s₃ * twAt μ K (θ.t₂.κ ∘ θ.t₃.κ) n + s₁ * s₂ * s₃ * twAt μ K (θ.t₁.κ ∘ (θ.t₂.κ ∘ θ.t₃.κ)) n) / 8 := by
  unfold leaf
  rw [Twist.sec_eq _ h₃, trZ_eq_twAt, Twist.tw_eq_twAt]
  have e3 : (θ.a₃ s₁ s₂).κ = θ.t₃.κ := rfl
  have e2 : (θ.a₂ s₁).κ = θ.t₂.κ := rfl
  rw [e3, (θ.a₂ s₁).twAt_ker h₂ continuous_id, (θ.a₂ s₁).twAt_ker h₂ θ.t₃.cont, e2,
    θ.t₁.twAt_ker h₁ continuous_id, θ.t₁.twAt_ker h₁ (θ.t₂.cont.comp continuous_id),
    θ.t₁.twAt_ker h₁ θ.t₃.cont, θ.t₁.twAt_ker h₁ (θ.t₂.cont.comp θ.t₃.cont)]
  simp only [Function.comp_id]
  ring

theorem symm₂ (hK : ∀ x y, K (x, y) = K (y, x)) (s₁ s₂ : ℝ) (x y : X) :
    (θ.a₂ s₁).ker s₂ (x, y) = (θ.a₂ s₁).ker s₂ (y, x) :=
  (θ.a₂ s₁).ker_symm (θ.t₁.ker_symm hK s₁) s₂ x y

theorem pos₂ (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {s₁ s₂ : ℝ} (h₁ : s₁ * s₁ = 1) (h₂ : s₂ * s₂ = 1)
    (f : L2 μ) : 0 ≤ inner ℝ f (kerOp μ ((θ.a₂ s₁).ker s₂) f) :=
  (θ.a₂ s₁).kerOp_ker_nonneg (θ.t₁.kerOp_ker_nonneg hpos h₁) h₂ f

/-- **Each sector is a sum of powers of eigenvalues `≥ 0`.** -/
theorem spectral_leaf (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {s₁ s₂ s₃ : ℝ}
    (h₁ : s₁ * s₁ = 1) (h₂ : s₂ * s₂ = 1) (h₃ : s₃ * s₃ = 1) : Spectral (θ.leaf s₁ s₂ s₃) :=
  (θ.a₃ s₁ s₂).spectral_sec (θ.symm₂ hK s₁ s₂) (θ.pos₂ hpos h₁ h₂) h₃

/-- `+1` or `-1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

/-- The sector of a triple of signs. -/
noncomputable def leafB (b : Bool × Bool × Bool) (n : ℕ) : ℝ := θ.leaf (sgn b.1) (sgn b.2.1) (sgn b.2.2) n

/-- **The eight sectors add up to the trace.** -/
theorem sum_leafB (n : ℕ) : ∑ b, θ.leafB b n = trZ μ K n := by
  simp only [leafB, Fintype.sum_prod_type, Fintype.sum_bool, θ.leaf_eq (sgn_sq _) (sgn_sq _) (sgn_sq _)]
  simp only [sgn, if_true, Bool.false_eq_true, if_false, trZ_eq_twAt]
  ring

/-- **The sector with no flux in any direction is the largest.** -/
theorem leafB_le (hKpos : ∀ p, 0 < K p) (b : Bool × Bool × Bool) (n : ℕ) :
    θ.leafB b n ≤ θ.leafB (true, true, true) n := by
  have p1 := twAt_pos (μ := μ) hKpos θ.t₁.cont n
  have p2 := twAt_pos (μ := μ) hKpos θ.t₂.cont n
  have p3 := twAt_pos (μ := μ) hKpos θ.t₃.cont n
  have p12 := twAt_pos (μ := μ) hKpos (θ.t₁.cont.comp θ.t₂.cont) n
  have p13 := twAt_pos (μ := μ) hKpos (θ.t₁.cont.comp θ.t₃.cont) n
  have p23 := twAt_pos (μ := μ) hKpos (θ.t₂.cont.comp θ.t₃.cont) n
  have p123 := twAt_pos (μ := μ) hKpos (θ.t₁.cont.comp (θ.t₂.cont.comp θ.t₃.cont)) n
  obtain ⟨b₁, b₂, b₃⟩ := b
  simp only [leafB, θ.leaf_eq (sgn_sq _) (sgn_sq _) (sgn_sq _)]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [sgn, if_true, Bool.false_eq_true, if_false] <;> linarith

theorem leafB_nonneg (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f))
    (b : Bool × Bool × Bool) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ θ.leafB b n :=
  (θ.spectral_leaf hK hpos (sgn_sq _) (sgn_sq _) (sgn_sq _)).nonneg hn

/-- **Doubling the period is bounded by the sector with no flux in any direction.** -/
theorem double_le_three (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f))
    (hKpos : ∀ p, 0 < K p) {n : ℕ} (hn : 2 ≤ n) :
    trZ μ K (2 * n) ≤ θ.leafB (true, true, true) n * trZ μ K n := by
  rw [← θ.sum_leafB, ← θ.sum_leafB, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 := (θ.spectral_leaf hK hpos (sgn_sq b.1) (sgn_sq b.2.1) (sgn_sq b.2.2)).sq_le hn
  have h0 := θ.leafB_nonneg hK hpos b hn
  have h2 := θ.leafB_le hKpos b n
  calc θ.leafB b (2 * n) ≤ θ.leafB b n ^ 2 := h1
    _ ≤ θ.leafB (true, true, true) n * θ.leafB b n := by nlinarith

theorem leafB_le_trZ (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f))
    (b : Bool × Bool × Bool) {n : ℕ} (hn : 2 ≤ n) : θ.leafB b n ≤ trZ μ K n := by
  rw [← θ.sum_leafB]
  exact Finset.single_le_sum (fun c _ => θ.leafB_nonneg hK hpos c hn) (Finset.mem_univ b)

/-- The four sectors with `s₁ = +1` add up to the sector of the first twist alone. -/
theorem sum_leafB_first (n : ℕ) :
    ∑ b : Bool × Bool, θ.leafB (true, b) n = θ.t₁.sec 1 n := by
  simp only [leafB, Fintype.sum_prod_type, Fintype.sum_bool, θ.leaf_eq (sgn_sq _) (sgn_sq _) (sgn_sq _)]
  simp only [sgn, if_true, Bool.false_eq_true, if_false, θ.t₁.sec_eq (s := 1) (by norm_num), trZ_eq_twAt,
    Twist.tw_eq_twAt]
  ring

end Twist3

end abstract

/-- The defect of a box between two sector bounds: from `Z₂ ≤ P Z` and `P₂ ≤ Z₂`, `P₂ ≤ P²`. -/
theorem defect_between {Z Z₂ P P₂ : ℝ} (hZ : 0 < Z) (hP : 0 < P) (hPZ : P ≤ Z) (hP₂0 : 0 ≤ P₂) (hP₂ : P₂ ≤ Z₂)
    (hP₂sq : P₂ ≤ P ^ 2) (hZ₂ : Z₂ ≤ P * Z) :
    1 - P / Z ≤ 1 - Z₂ / Z ^ 2 ∧ 1 - Z₂ / Z ^ 2 ≤ (1 - P₂ / P ^ 2) + 2 * (1 - P / Z) := by
  constructor
  · have : Z₂ / Z ^ 2 ≤ P / Z := by
      rw [div_le_div_iff₀ (by positivity) hZ]; nlinarith
    linarith
  · have e1 : P₂ / Z ^ 2 ≤ Z₂ / Z ^ 2 := div_le_div_of_nonneg_right hP₂ (by positivity)
    have e2 : P₂ / Z ^ 2 = P₂ / P ^ 2 * (P / Z) ^ 2 := by field_simp
    have hq0 : 0 ≤ P₂ / P ^ 2 := div_nonneg hP₂0 (by positivity)
    have hq1 : P₂ / P ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hP₂sq
    have hr0 : 0 ≤ P / Z := div_nonneg hP.le hZ.le
    have hr1 : P / Z ≤ 1 := (div_le_one hZ).2 hPZ
    rw [e2] at e1
    nlinarith [mul_nonneg hq0 (mul_nonneg hr0 (sub_nonneg.2 hr1)), mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hr1)]

/-! ## The three flips of a box -/

/-- The coordinate `d` of a site of the slice `a × b × c`. -/
def coord {a b c : ℕ} (d : Fin 3) (q : Fin a × Fin b × Fin c) : ℕ := ![(q.1 : ℕ), (q.2.1 : ℕ), (q.2.2 : ℕ)] d

theorem coord_sliceSh (a b c : ℕ) {d j : Fin 3} (hjd : j ≠ d) (p : Fin a × Fin b × Fin c) :
    coord d (sliceSh a b c j p) = coord d p := by
  fin_cases d <;> fin_cases j <;> first | exact absurd rfl hjd | rfl

/-- Multiply by `z` the links in the direction `d` that start on the plane `x_d = 0`. -/
def flipAt {N : ℕ} (z : SUN N) (a b c : ℕ) (d : Fin 3) : Fin a × Fin b × Fin c → Fin 3 → SUN N :=
  fun q k => if k = d ∧ coord d q = 0 then z else 1

theorem centreTwist_flipAt {N : ℕ} {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (a b c : ℕ) (d : Fin 3) :
    CentreTwist (sliceSh a b c) (flipAt z a b c d) where
  central q k g := by unfold flipAt; split_ifs <;> simp [hz]
  sq q k := by unfold flipAt; split_ifs <;> simp [hz2]
  shift p i j hji := by
    unfold flipAt
    by_cases hi : i = d
    · subst hi
      rw [coord_sliceSh a b c hji]
    · simp [hi]

/-- Two central twists commute. -/
theorem twistLinks_comm {N : ℕ} {S : Type} {c₁ c₂ : S → Fin 3 → SUN N} (h₁ : ∀ q k g, c₁ q k * g = g * c₁ q k)
    (U : Links N S) : twistLinks c₁ (twistLinks c₂ U) = twistLinks c₂ (twistLinks c₁ U) := by
  funext q k
  show c₁ q k * (c₂ q k * U q k) = c₂ q k * (c₁ q k * U q k)
  rw [← mul_assoc, ← mul_assoc, h₁ q k (c₂ q k)]

section box

variable (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ)

/-- The flips through the planes `x₁ = 0`, `x₂ = 0`, `x₃ = 0` of the slice `a × b × c`. -/
noncomputable def boxTwist3 (a b c : ℕ) : Twist3 (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) where
  t₁ := boxTwist N hz hz2 β a b c
  t₂ := kernelTwist (centreTwist_flipAt hz hz2 a b c 1) β
  t₃ := kernelTwist (centreTwist_flipAt hz hz2 a b c 2) β
  c₁₂ := twistLinks_comm (centreTwist_flip hz hz2 a b c).central
  c₁₃ := twistLinks_comm (centreTwist_flip hz hz2 a b c).central
  c₂₃ := twistLinks_comm (centreTwist_flipAt hz hz2 a b c 1).central

/-- The partition function of the box `n × a × b × c` restricted to the states with no electric flux in any direction. -/
noncomputable def noFlux3Z (n a b c : ℕ) : ℝ := (boxTwist3 N hz hz2 β a b c).leafB (true, true, true) n

variable {N hz hz2 β}

theorem boxZ_double_le_three (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    boxZ N β (2 * n) a b c ≤ noFlux3Z N hz hz2 β n a b c * boxZ N β n a b c := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [boxZ_eq_trZ, boxZ_eq_trZ]
  exact (boxTwist3 N hz hz2 β a b c).double_le_three (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (siteKernel_pos β) hn

theorem noFlux3Z_le_boxZ (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    noFlux3Z N hz hz2 β n a b c ≤ boxZ N β n a b c := by
  have : NeZero n := ⟨by omega⟩
  rw [boxZ_eq_trZ]
  exact (boxTwist3 N hz hz2 β a b c).leafB_le_trZ (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) _ hn

/-- **No flux in any direction is less than no flux through one plane.** -/
theorem noFlux3Z_le_noFluxZ (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    noFlux3Z N hz hz2 β n a b c ≤ noFluxZ N hz hz2 β n a b c := by
  have h := (boxTwist3 N hz hz2 β a b c).sum_leafB_first n
  have h0 : ∀ e : Bool × Bool, 0 ≤ (boxTwist3 N hz hz2 β a b c).leafB (true, e) n := fun e =>
    (boxTwist3 N hz hz2 β a b c).leafB_nonneg (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) _ hn
  have h1 := Finset.single_le_sum (fun e _ => h0 e) (Finset.mem_univ ((true, true) : Bool × Bool))
  unfold noFlux3Z noFluxZ
  exact h1.trans h.le

theorem noFlux3Z_pos {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) : 0 < noFlux3Z N hz hz2 β n a b c := by
  have : NeZero n := ⟨by omega⟩
  have hs := (boxTwist3 N hz hz2 β a b c).sum_leafB n
  have hle : ∑ e, (boxTwist3 N hz hz2 β a b c).leafB e n ≤ ∑ _e : Bool × Bool × Bool, noFlux3Z N hz hz2 β n a b c :=
    Finset.sum_le_sum fun e _ => (boxTwist3 N hz hz2 β a b c).leafB_le (siteKernel_pos β) e n
  have hZ : 0 < boxZ N β n a b c := siteZ_pos _ β
  rw [boxZ_eq_trZ, ← hs] at hZ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have : (0 : ℝ) < Fintype.card (Bool × Bool × Bool) := by positivity
  nlinarith

theorem spectral_noFlux3 (hβ : 0 ≤ β) (a b c : ℕ) : Spectral fun n => noFlux3Z N hz hz2 β n a b c :=
  (boxTwist3 N hz hz2 β a b c).spectral_leaf (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (Twist3.sgn_sq _)
    (Twist3.sgn_sq _) (Twist3.sgn_sq _)

/-! ## The box defect -/

/-- The weight of the states with electric flux in some direction, at the period `L₀` on `(2L₀)³`. -/
noncomputable def fluxFrac3 (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (L₀ : ℕ) : ℝ :=
  1 - noFlux3Z N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀)

/-- The defect of the states with no flux in any direction, on the same box. -/
noncomputable def noFlux3Defect (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (L₀ : ℕ) : ℝ :=
  1 - noFlux3Z N hz hz2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / noFlux3Z N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2

/-- **The flux through one plane is part of the flux in some direction.** -/
theorem fluxFrac_le_fluxFrac3 (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : fluxFrac N hz hz2 β L₀ ≤ fluxFrac3 N hz hz2 β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have h1 := noFlux3Z_le_noFluxZ (hz := hz) (hz2 := hz2) hβ hL₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h2 := boxZ_eq_sec N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h3 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold fluxFrac fluxFrac3
  rw [div_le_iff₀ h3, sub_mul, div_mul_cancel₀ _ h3.ne']
  linarith

theorem box_between (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    fluxFrac3 N hz hz2 β L₀ ≤ boxDefect N β L₀ ∧
      boxDefect N β L₀ ≤ noFlux3Defect N hz hz2 β L₀ + 2 * fluxFrac3 N hz hz2 β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have h := defect_between (Z := boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀))
    (Z₂ := boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)) (P := noFlux3Z N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀))
    (P₂ := noFlux3Z N hz hz2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)) (siteZ_pos _ β) (noFlux3Z_pos hL₀ _ _ _)
    (noFlux3Z_le_boxZ hβ hL₀ _ _ _) ((spectral_noFlux3 hβ _ _ _).nonneg (by omega)) (noFlux3Z_le_boxZ hβ (by omega) _ _ _)
    ((spectral_noFlux3 hβ _ _ _).sq_le hL₀) (boxZ_double_le_three hβ hL₀ _ _ _)
  exact h

/-- **The box defect is at least the weight of the electric flux in all directions.** -/
theorem fluxFrac3_le_boxDefect (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : fluxFrac3 N hz hz2 β L₀ ≤ boxDefect N β L₀ :=
  (box_between hβ hL₀).1

/-- **The box defect is at most the defect with no flux plus twice the weight of the flux.** -/
theorem boxDefect_le_three (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    boxDefect N β L₀ ≤ noFlux3Defect N hz hz2 β L₀ + 2 * fluxFrac3 N hz hz2 β L₀ :=
  (box_between hβ hL₀).2

theorem fluxFrac3_lt_of_box (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect N β L₀ < 1 / 80) :
    fluxFrac3 N hz hz2 β L₀ < 1 / 80 :=
  (fluxFrac3_le_boxDefect hβ hL₀).trans_lt h

theorem smallBox_of_sectors3 (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hφ : fluxFrac3 N hz hz2 β L₀ < 1 / 320)
    (hu : noFlux3Defect N hz hz2 β L₀ < 1 / 160) : SmallBox N β :=
  ⟨L₀, hL₀, by linarith [boxDefect_le_three (hz := hz) (hz2 := hz2) hβ hL₀]⟩

end box

/-- **For `SU(2)`**: `φ₁ ≤ Φ ≤ boxDefect 2 β L₀ ≤ u₀ + 2Φ`. -/
theorem boxDefect_two_three {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    fluxFrac 2 negOne_central negOne_sq β L₀ ≤ fluxFrac3 2 negOne_central negOne_sq β L₀ ∧
      fluxFrac3 2 negOne_central negOne_sq β L₀ ≤ boxDefect 2 β L₀ ∧
      boxDefect 2 β L₀ ≤ noFlux3Defect 2 negOne_central negOne_sq β L₀ + 2 * fluxFrac3 2 negOne_central negOne_sq β L₀ :=
  ⟨fluxFrac_le_fluxFrac3 hβ hL₀, fluxFrac3_le_boxDefect hβ hL₀, boxDefect_le_three hβ hL₀⟩

end RH.OneBox
