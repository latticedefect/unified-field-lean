import Vendor.Whole.Dec25.HurwitzGauge.ClassStep
import Vendor.Whole.Dec23.CubeGlue.FluxSum

/-!
# The strong-coupling expansion of a loop one step wide, link by link

The analytic half of the four-dimensional Wilson loop (`ObsLoop.lean`). `f` is a continuous class function on `SU(2)`, invariant
under inversion, with `|f - 1| ≤ ε`; `cf f n = ∫ f χ_n/(n + 1)` is its coefficient at spin `n/2`.

A `Strip` is a row of `T` plaquettes: links `b_j`, `t_j` on its two long sides, rungs `e_j`, and for each `j` the product `β_j` of the
weights of the other faces at `b_j` and `τ_j` of the other faces at `t_j`. The weight of all faces at `b_j` or `t_j` is
`G_j = f(sq_j) β_j τ_j`, and
`G_j = τ_j + (β_j - 1) + (f(sq_j) - 1) + K_j`, `K_j = (β_j - 1)(τ_j - 1) + (f(sq_j) - 1)(β_j τ_j - 1)`.
Against the loop the first term integrates to zero over the link `b_j`, the second over `t_j`, and the third glues the plaquette:
it gives `cf f n` times the loop that is one plaquette shorter (`strip_step`). The fourth is of second order in `ε`. So

* **`strip_bound`**: a loop along the strip is at most `(|cf f n| + K)^T` times the integral of the rest;
* **`strip_exact`**: the loop round the strip is `cf f n ^ T` times the integral of the rest, up to
  `(|cf f n| + K)^T - |cf f n|^T` times it.

There is no sum over surfaces, and nothing depends on the size of the lattice.

Used by name: `link_average`, `Free`, `setLink`, `continuous_link` (`Dec23/CubeGlue/CubeFlux.lean`), `conv_chiK`, `abs_chiK_le_dim`,
`chiK_at_one` (`ClassStep.lean`), `char_orthonormal`, `chiK_mul_comm`, `chiK_inv` (Seth Schultz's `YMCentre.Toy2D`). New: the rest.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.CubeGlue

/-- The coefficient of a class function at spin `n/2`: `∫ f χ_n/(n + 1)`. -/
def cf (f : SUN 2 → ℝ) (n : ℕ) : ℝ := (∫ Z, f Z * chiK n Z ∂sunHaar 2) / ((n : ℝ) + 1)

/-! ## One link -/

theorem integral_chiK_zero {n : ℕ} (hn : 1 ≤ n) (P Q : SUN 2) : ∫ g, chiK n (P * g * Q) ∂sunHaar 2 = 0 := by
  have h := char_orthonormal openSU2CharacterStatements n 0
  simp only [chiK_zero, mul_one] at h
  rw [if_neg (by omega)] at h
  have e : ∀ g, chiK n (P * g * Q) = chiK n (g * (Q * P)) := fun g => by rw [mul_assoc, chiK_mul_comm, mul_assoc]
  simp only [e]
  rw [integral_mul_right_eq_self (μ := sunHaar 2) (fun g => chiK n g) (Q * P), h]

theorem integral_chiK_inv_zero {n : ℕ} (hn : 1 ≤ n) (P Q : SUN 2) : ∫ g, chiK n (P * g⁻¹ * Q) ∂sunHaar 2 = 0 := by
  have e : ∀ g, chiK n (P * g⁻¹ * Q) = chiK n (Q⁻¹ * g * P⁻¹) := fun g => by rw [← chiK_inv]; congr 1; group
  simp only [e]
  exact integral_chiK_zero hn _ _

/-- **A plaquette glued on one link**: `∫ χ_n(P g Q) f(g R) dg = cf f n · χ_n(P R⁻¹ Q)`. -/
theorem integral_chiK_glue {f : SUN 2 → ℝ} (hf : Continuous f) (hc : ∀ g U, f (g * U * g⁻¹) = f U) (n : ℕ) (P Q R : SUN 2) :
    ∫ g, chiK n (P * g * Q) * f (g * R) ∂sunHaar 2 = cf f n * chiK n (P * R⁻¹ * Q) := by
  have h := conv_chiK hf hc n (R⁻¹ * (Q * P))
  rw [← integral_mul_right_eq_self (μ := sunHaar 2) (fun Z => f Z * chiK n (Z * (R⁻¹ * (Q * P)))) R] at h
  have e : ∀ g, chiK n (P * g * Q) * f (g * R) = f (g * R) * chiK n (g * R * (R⁻¹ * (Q * P))) := fun g => by
    rw [mul_comm]; congr 1
    rw [mul_assoc P g Q, chiK_mul_comm]; congr 1; group
  simp only [e]
  rw [h, cf]
  congr 1
  rw [← mul_assoc, chiK_mul_comm, ← mul_assoc]

section link

variable {L : ℕ} [NeZero L]

theorem intble {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) : Integrable F (latticeHaar 2 L) :=
  integrable_of_continuous_of_compact _ hF

/-- The variable of a link. -/
def lk (l : Link L) (U : LatticeConfig 2 L) : SUN 2 := U l.1 l.2

theorem continuous_lk (l : Link L) : Continuous (lk l) := continuous_link l.1 l.2

theorem lk_set (l : Link L) (U : LatticeConfig 2 L) (g : SUN 2) : lk l (setLink U l g) = g := setLink_self U l g

theorem free_lk {l m : Link L} (h : m ≠ l) : Free l (lk m) := Free.link h

theorem link_zero {n : ℕ} (hn : 1 ≤ n) (l : Link L) {P Q : LatticeConfig 2 L → SUN 2} {R : LatticeConfig 2 L → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (hR : Continuous R) (fP : Free l P) (fQ : Free l Q) (fR : Free l R) :
    ∫ U, chiK n (P U * lk l U * Q U) * R U ∂latticeHaar 2 L = 0 := by
  rw [link_average l (F := fun U => chiK n (P U * lk l U * Q U) * R U)
    (((continuous_chiK n).comp ((hP.mul (continuous_lk l)).mul hQ)).mul hR)]
  simp only [lk_set, fP _ _, fQ _ _, fR _ _, integral_mul_const, integral_chiK_zero hn, zero_mul, integral_zero]

theorem link_inv_zero {n : ℕ} (hn : 1 ≤ n) (l : Link L) {P Q : LatticeConfig 2 L → SUN 2} {R : LatticeConfig 2 L → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (hR : Continuous R) (fP : Free l P) (fQ : Free l Q) (fR : Free l R) :
    ∫ U, chiK n (P U * (lk l U)⁻¹ * Q U) * R U ∂latticeHaar 2 L = 0 := by
  rw [link_average l (F := fun U => chiK n (P U * (lk l U)⁻¹ * Q U) * R U)
    (((continuous_chiK n).comp ((hP.mul (continuous_lk l).inv).mul hQ)).mul hR)]
  simp only [lk_set, fP _ _, fQ _ _, fR _ _, integral_mul_const, integral_chiK_inv_zero hn, zero_mul, integral_zero]

theorem link_glue {f : SUN 2 → ℝ} (hf : Continuous f) (hc : ∀ g U, f (g * U * g⁻¹) = f U) {n : ℕ} (hn : 1 ≤ n) (l : Link L)
    {P Q S : LatticeConfig 2 L → SUN 2} {R : LatticeConfig 2 L → ℝ} (hP : Continuous P) (hQ : Continuous Q) (hS : Continuous S)
    (hR : Continuous R) (fP : Free l P) (fQ : Free l Q) (fS : Free l S) (fR : Free l R) :
    ∫ U, chiK n (P U * lk l U * Q U) * ((f (lk l U * S U) - 1) * R U) ∂latticeHaar 2 L =
      cf f n * ∫ U, chiK n (P U * (S U)⁻¹ * Q U) * R U ∂latticeHaar 2 L := by
  have hl := continuous_lk (L := L) l
  rw [link_average l (F := fun U => chiK n (P U * lk l U * Q U) * ((f (lk l U * S U) - 1) * R U))
    (((continuous_chiK n).comp ((hP.mul hl).mul hQ)).mul (((hf.comp (hl.mul hS)).sub continuous_const).mul hR)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [lk_set, fP _ _, fQ _ _, fS _ _, fR _ _]
  have e : ∀ g, chiK n (P U * g * Q U) * ((f (g * S U) - 1) * R U) =
      (chiK n (P U * g * Q U) * f (g * S U) - chiK n (P U * g * Q U)) * R U := fun g => by ring
  have h1 : Continuous fun g : SUN 2 => chiK n (P U * g * Q U) :=
    (continuous_chiK n).comp ((continuous_const.mul continuous_id).mul continuous_const)
  simp only [e]
  have h2 : Continuous fun g : SUN 2 => chiK n (P U * g * Q U) * f (g * S U) :=
    h1.mul (hf.comp (continuous_id.mul continuous_const))
  rw [integral_mul_const, integral_sub (integrable_sunHaar h2) (integrable_sunHaar h1), integral_chiK_glue hf hc, integral_chiK_zero hn]
  ring

theorem integral_add_four {F₁ F₂ F₃ F₄ : LatticeConfig 2 L → ℝ} (h1 : Integrable F₁ (latticeHaar 2 L))
    (h2 : Integrable F₂ (latticeHaar 2 L)) (h3 : Integrable F₃ (latticeHaar 2 L)) (h4 : Integrable F₄ (latticeHaar 2 L)) :
    ∫ U, (F₁ U + F₂ U + F₃ U + F₄ U) ∂latticeHaar 2 L = ∫ U, F₁ U ∂latticeHaar 2 L + ∫ U, F₂ U ∂latticeHaar 2 L +
      ∫ U, F₃ U ∂latticeHaar 2 L + ∫ U, F₄ U ∂latticeHaar 2 L := by
  have e1 := integral_add h1 h2
  have e2 := integral_add (h1.add h2) h3
  have e3 := integral_add ((h1.add h2).add h3) h4
  simp only [Pi.add_apply] at e1 e2 e3
  rw [e3, e2, e1]

end link

/-! ## The strip -/

/-- **A strip of `T` plaquettes in a lattice**: its links, and the weights of the other faces at its long sides. -/
structure Strip (L T : ℕ) [NeZero L] where
  /-- The links of one long side. -/
  b : ℕ → Link L
  /-- The links of the other long side. -/
  t : ℕ → Link L
  /-- The rungs. -/
  e : ℕ → Link L
  /-- The weight of the other faces at `b j`. -/
  β : ℕ → LatticeConfig 2 L → ℝ
  /-- The weight of the other faces at `t j`. -/
  τ : ℕ → LatticeConfig 2 L → ℝ
  cβ : ∀ j, Continuous (β j)
  cτ : ∀ j, Continuous (τ j)
  bb : ∀ i j, i < T → j < T → i ≠ j → b i ≠ b j
  tt : ∀ i j, i < T → j < T → i ≠ j → t i ≠ t j
  bt : ∀ i j, i < T → j < T → b i ≠ t j
  eb : ∀ i j, e i ≠ b j
  et : ∀ i j, e i ≠ t j
  fβ : ∀ j, j < T → Free (t j) (β j)
  fτ : ∀ j, j < T → Free (b j) (τ j)
  fβ' : ∀ i j, i < T → j < T → i ≠ j → Free (b i) (β j) ∧ Free (t i) (β j)
  fτ' : ∀ i j, i < T → j < T → i ≠ j → Free (b i) (τ j) ∧ Free (t i) (τ j)

namespace Strip

variable {L T : ℕ} [NeZero L] (d : Strip L T) (f : SUN 2 → ℝ)

/-- The holonomy of the plaquette `j`. -/
def sq (j : ℕ) (U : LatticeConfig 2 L) : SUN 2 := lk (d.b j) U * (lk (d.e (j + 1)) U * (lk (d.t j) U)⁻¹ * (lk (d.e j) U)⁻¹)

/-- The weight of all the faces at the links `b j`, `t j`. -/
def G (j : ℕ) (U : LatticeConfig 2 L) : ℝ := f (d.sq j U) * d.β j U * d.τ j U

/-- The part of second order. -/
def K (j : ℕ) (U : LatticeConfig 2 L) : ℝ :=
  (d.β j U - 1) * (d.τ j U - 1) + (f (d.sq j U) - 1) * (d.β j U * d.τ j U - 1)

/-- The product of the first `j` links of a side. -/
def row (l : ℕ → Link L) : ℕ → LatticeConfig 2 L → SUN 2
  | 0, _ => 1
  | j + 1, U => row l j U * lk (l j) U

/-- The normalised character of the loop that runs along the two sides of the first `j` plaquettes and through `A` and `D`. -/
def V (n j : ℕ) (D A : LatticeConfig 2 L → SUN 2) (U : LatticeConfig 2 L) : ℝ :=
  chiK n (D U * row d.b j U * A U * (row d.t j U)⁻¹) / ((n : ℝ) + 1)

/-- `F` is continuous and does not depend on the long sides of the first `j` plaquettes. -/
def Low {α : Type*} [TopologicalSpace α] (j : ℕ) (F : LatticeConfig 2 L → α) : Prop :=
  Continuous F ∧ ∀ i, i < j → Free (d.b i) F ∧ Free (d.t i) F

variable {d f}

theorem Low.mono {α : Type*} [TopologicalSpace α] {i j : ℕ} (h : i ≤ j) {F : LatticeConfig 2 L → α} (hF : d.Low j F) : d.Low i F :=
  ⟨hF.1, fun k hk => hF.2 k (hk.trans_le h)⟩

theorem Low.mul {α : Type*} [TopologicalSpace α] [Mul α] [ContinuousMul α] {j : ℕ} {F H : LatticeConfig 2 L → α} (hF : d.Low j F)
    (hH : d.Low j H) : d.Low j fun U => F U * H U :=
  ⟨hF.1.mul hH.1, fun k hk => ⟨(hF.2 k hk).1.mul (hH.2 k hk).1, (hF.2 k hk).2.mul (hH.2 k hk).2⟩⟩

theorem Low.inv {j : ℕ} {F : LatticeConfig 2 L → SUN 2} (hF : d.Low j F) : d.Low j fun U => (F U)⁻¹ :=
  ⟨hF.1.inv, fun k hk => ⟨(hF.2 k hk).1.inv, (hF.2 k hk).2.inv⟩⟩

theorem Low.comp {α γ : Type*} [TopologicalSpace α] [TopologicalSpace γ] {j : ℕ} {F : LatticeConfig 2 L → α} (hF : d.Low j F)
    {h : α → γ} (hh : Continuous h) : d.Low j fun U => h (F U) :=
  ⟨hh.comp hF.1, fun k hk => ⟨(hF.2 k hk).1.comp h, (hF.2 k hk).2.comp h⟩⟩

theorem Low.sub_one {j : ℕ} {F : LatticeConfig 2 L → ℝ} (hF : d.Low j F) : d.Low j fun U => F U - 1 :=
  hF.comp (h := fun x : ℝ => x - 1) (by fun_prop)

theorem Low.add {j : ℕ} {F H : LatticeConfig 2 L → ℝ} (hF : d.Low j F) (hH : d.Low j H) : d.Low j fun U => F U + H U :=
  ⟨hF.1.add hH.1, fun k hk => ⟨fun U g => by simp only [(hF.2 k hk).1 U g, (hH.2 k hk).1 U g],
    fun U g => by simp only [(hF.2 k hk).2 U g, (hH.2 k hk).2 U g]⟩⟩

theorem low_e (i j : ℕ) : d.Low j (lk (d.e i)) := ⟨continuous_lk _, fun k _ => ⟨free_lk (d.eb i k), free_lk (d.et i k)⟩⟩

theorem low_b {j : ℕ} (hj : j < T) : d.Low j (lk (d.b j)) :=
  ⟨continuous_lk _, fun k hk => ⟨free_lk (d.bb j k hj (hk.trans hj) hk.ne'), free_lk (d.bt j k hj (hk.trans hj))⟩⟩

theorem low_t {j : ℕ} (hj : j < T) : d.Low j (lk (d.t j)) :=
  ⟨continuous_lk _, fun k hk => ⟨free_lk (d.bt k j (hk.trans hj) hj).symm, free_lk (d.tt j k hj (hk.trans hj) hk.ne')⟩⟩

theorem low_β {j : ℕ} (hj : j < T) : d.Low j (d.β j) := ⟨d.cβ j, fun k hk => d.fβ' k j (hk.trans hj) hj hk.ne⟩

theorem low_τ {j : ℕ} (hj : j < T) : d.Low j (d.τ j) := ⟨d.cτ j, fun k hk => d.fτ' k j (hk.trans hj) hj hk.ne⟩

theorem low_sq {j : ℕ} (hj : j < T) : d.Low j (d.sq j) :=
  (low_b hj).mul (((low_e (j + 1) j).mul (low_t hj).inv).mul (low_e j j).inv)

theorem low_K (hf : Continuous f) {j : ℕ} (hj : j < T) : d.Low j (d.K f j) :=
  ((low_β hj).sub_one.mul (low_τ hj).sub_one).add (((low_sq hj).comp hf).sub_one.mul ((low_β hj).mul (low_τ hj)).sub_one)

/-- What is free of the long sides of the plaquette `j`, among the pieces of the others. -/
theorem free_row {l : ℕ → Link L} {m : Link L} : ∀ {j : ℕ}, (∀ i, i < j → l i ≠ m) → Free m (row l j)
  | 0, _ => fun _ _ => rfl
  | _ + 1, h => (free_row fun i hi => h i (hi.trans (Nat.lt_succ_self _))).mul (free_lk (h _ (Nat.lt_succ_self _)))

theorem continuous_row (l : ℕ → Link L) : ∀ j, Continuous (row l j)
  | 0 => continuous_const
  | j + 1 => (continuous_row l j).mul (continuous_lk _)

theorem continuous_sq (j : ℕ) : Continuous (d.sq j) :=
  (continuous_lk _).mul (((continuous_lk _).mul (continuous_lk _).inv).mul (continuous_lk _).inv)

theorem continuous_G (hf : Continuous f) (j : ℕ) : Continuous (d.G f j) := ((hf.comp (continuous_sq j)).mul (d.cβ j)).mul (d.cτ j)

theorem free_G {i j : ℕ} (hi : i < T) (hj : j < T) (h : i ≠ j) : Free (d.b j) (d.G f i) ∧ Free (d.t j) (d.G f i) := by
  constructor
  · exact ((((free_lk (d.bb i j hi hj h)).mul (((free_lk (d.eb _ j)).mul (free_lk (d.bt j i hj hi).symm).inv).mul
      (free_lk (d.eb _ j)).inv)).comp f).mul (d.fβ' j i hj hi h.symm).1).mul (d.fτ' j i hj hi h.symm).1
  · exact ((((free_lk (d.bt i j hi hj)).mul (((free_lk (d.et _ j)).mul (free_lk (d.tt i j hi hj h)).inv).mul
      (free_lk (d.et _ j)).inv)).comp f).mul (d.fβ' j i hj hi h.symm).2).mul (d.fτ' j i hj hi h.symm).2

/-- The weight of the first `j` plaquettes and the faces at their sides. -/
def M (d : Strip L T) (f : SUN 2 → ℝ) (j : ℕ) (U : LatticeConfig 2 L) : ℝ := ∏ i ∈ Finset.range j, d.G f i U

theorem continuous_M (hf : Continuous f) (j : ℕ) : Continuous (d.M f j) := continuous_finsetProd _ fun i _ => continuous_G hf i

theorem free_M {j : ℕ} (hj : j < T) : Free (d.b j) (d.M f j) ∧ Free (d.t j) (d.M f j) := by
  constructor <;> intro U g <;> refine Finset.prod_congr rfl fun i hi => ?_
  · exact (free_G ((Finset.mem_range.1 hi).trans hj) hj (Finset.mem_range.1 hi).ne).1 U g
  · exact (free_G ((Finset.mem_range.1 hi).trans hj) hj (Finset.mem_range.1 hi).ne).2 U g

theorem continuous_V (n j : ℕ) {D A : LatticeConfig 2 L → SUN 2} (hD : Continuous D) (hA : Continuous A) : Continuous (d.V n j D A) :=
  ((continuous_chiK n).comp (((hD.mul (continuous_row _ _)).mul hA).mul (continuous_row _ _).inv)).div_const _

theorem abs_V_le (n j : ℕ) (D A : LatticeConfig 2 L → SUN 2) (U : LatticeConfig 2 L) : |d.V n j D A U| ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [V, abs_div, abs_of_pos hn, div_le_one hn]
  exact abs_chiK_le_dim n _

set_option maxHeartbeats 1600000 in
/-- **One plaquette of the strip.** Integrating its two long sides either glues it, with the coefficient of the weight, or
leaves a factor `K` of second order. -/
theorem strip_step (hf : Continuous f) (hc : ∀ g U, f (g * U * g⁻¹) = f U) {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j < T)
    {D A : LatticeConfig 2 L → SUN 2} {Φ : LatticeConfig 2 L → ℝ} (hD : d.Low (j + 1) D) (hA : d.Low (j + 1) A)
    (hΦ : d.Low (j + 1) Φ) :
    ∫ U, d.V n (j + 1) D A U * d.M f (j + 1) U * Φ U ∂latticeHaar 2 L =
      cf f n * ∫ U, d.V n j D (fun U => lk (d.e j) U * lk (d.t j) U * (lk (d.e (j + 1)) U)⁻¹ * A U * (lk (d.t j) U)⁻¹) U *
          d.M f j U * Φ U ∂latticeHaar 2 L +
        ∫ U, d.V n j D (fun U => lk (d.b j) U * A U * (lk (d.t j) U)⁻¹) U * d.M f j U * (d.K f j U * Φ U) ∂latticeHaar 2 L := by
  obtain ⟨fDb, fDt⟩ := hD.2 j (Nat.lt_succ_self j)
  obtain ⟨fAb, fAt⟩ := hA.2 j (Nat.lt_succ_self j)
  obtain ⟨fΦb, fΦt⟩ := hΦ.2 j (Nat.lt_succ_self j)
  obtain ⟨fMb, fMt⟩ := free_M (d := d) (f := f) hj
  have rbb : Free (d.b j) (row d.b j) := free_row fun i hi => d.bb i j (hi.trans hj) hj hi.ne
  have rbt : Free (d.t j) (row d.b j) := free_row fun i hi => d.bt i j (hi.trans hj) hj
  have rtb : Free (d.b j) (row d.t j) := free_row fun i hi => (d.bt j i hj (hi.trans hj)).symm
  have rtt : Free (d.t j) (row d.t j) := free_row fun i hi => d.tt i j (hi.trans hj) hj hi.ne
  have tb : Free (d.b j) (lk (d.t j)) := free_lk (d.bt j j hj hj).symm
  have bt : Free (d.t j) (lk (d.b j)) := free_lk (d.bt j j hj hj)
  have cb := continuous_lk (d.b j)
  have ct := continuous_lk (d.t j)
  have cR := continuous_row (L := L) d.b j
  have cS := continuous_row (L := L) d.t j
  have cM := continuous_M (d := d) hf j
  set c₀ : ℝ := ((n : ℝ) + 1)⁻¹ with hc₀
  -- the loop as a function of the link `b j`
  let P : LatticeConfig 2 L → SUN 2 := fun U => D U * row d.b j U
  let Q : LatticeConfig 2 L → SUN 2 := fun U => A U * (lk (d.t j) U)⁻¹ * (row d.t j U)⁻¹
  let S : LatticeConfig 2 L → SUN 2 := fun U => lk (d.e (j + 1)) U * (lk (d.t j) U)⁻¹ * (lk (d.e j) U)⁻¹
  have hP : Continuous P := hD.1.mul cR
  have hQ : Continuous Q := (hA.1.mul ct.inv).mul cS.inv
  have hS : Continuous S := ((continuous_lk _).mul ct.inv).mul (continuous_lk _).inv
  have fP : Free (d.b j) P := fDb.mul rbb
  have fQ : Free (d.b j) Q := (fAb.mul tb.inv).mul rtb.inv
  have fS : Free (d.b j) S := ((free_lk (d.eb _ _)).mul tb.inv).mul (free_lk (d.eb _ _)).inv
  have eV : ∀ U, d.V n (j + 1) D A U = c₀ * chiK n (P U * lk (d.b j) U * Q U) := fun U => by
    rw [V, div_eq_inv_mul]; congr 2
    simp only [P, Q, row, mul_inv_rev, mul_assoc]
  have eV' : ∀ U, d.V n (j + 1) D A U =
      c₀ * chiK n (D U * row d.b j U * lk (d.b j) U * A U * (lk (d.t j) U)⁻¹ * (row d.t j U)⁻¹) := fun U => by
    rw [V, div_eq_inv_mul]; congr 2
    simp only [row, mul_inv_rev, mul_assoc]
  -- the three terms
  have z1 : ∫ U, chiK n (P U * lk (d.b j) U * Q U) * (d.τ j U * (c₀ * d.M f j U * Φ U)) ∂latticeHaar 2 L = 0 :=
    link_zero hn (d.b j) hP hQ ((d.cτ j).mul ((continuous_const.mul cM).mul hΦ.1)) fP fQ
      ((d.fτ j hj).mul ((fMb.comp fun x => c₀ * x).mul fΦb))
  have z2 : ∫ U, chiK n (D U * row d.b j U * lk (d.b j) U * A U * (lk (d.t j) U)⁻¹ * (row d.t j U)⁻¹) *
      ((d.β j U - 1) * (c₀ * d.M f j U * Φ U)) ∂latticeHaar 2 L = 0 :=
    link_inv_zero hn (d.t j) (P := fun U => D U * row d.b j U * lk (d.b j) U * A U) (Q := fun U => (row d.t j U)⁻¹)
      (((hD.1.mul cR).mul cb).mul hA.1) cS.inv (((d.cβ j).sub continuous_const).mul ((continuous_const.mul cM).mul hΦ.1))
      (((fDt.mul rbt).mul bt).mul fAt) rtt.inv
      (((d.fβ j hj).comp fun x => x - 1).mul ((fMt.comp fun x => c₀ * x).mul fΦt))
  have z3 := link_glue hf hc hn (d.b j) hP hQ hS (R := fun U => c₀ * d.M f j U * Φ U) ((continuous_const.mul cM).mul hΦ.1)
    fP fQ fS ((fMb.comp fun x => c₀ * x).mul fΦb)
  have i1 : Integrable (fun U => chiK n (P U * lk (d.b j) U * Q U) * (d.τ j U * (c₀ * d.M f j U * Φ U))) (latticeHaar 2 L) :=
    intble (((continuous_chiK n).comp ((hP.mul cb).mul hQ)).mul ((d.cτ j).mul ((continuous_const.mul cM).mul hΦ.1)))
  have i2 : Integrable (fun U => chiK n (D U * row d.b j U * lk (d.b j) U * A U * (lk (d.t j) U)⁻¹ * (row d.t j U)⁻¹) *
      ((d.β j U - 1) * (c₀ * d.M f j U * Φ U))) (latticeHaar 2 L) :=
    intble (((continuous_chiK n).comp ((((((hD.1.mul cR).mul cb).mul hA.1).mul ct.inv).mul cS.inv))).mul
      (((d.cβ j).sub continuous_const).mul ((continuous_const.mul cM).mul hΦ.1)))
  have i3 : Integrable (fun U => chiK n (P U * lk (d.b j) U * Q U) * ((f (lk (d.b j) U * S U) - 1) *
      (c₀ * d.M f j U * Φ U))) (latticeHaar 2 L) :=
    intble (((continuous_chiK n).comp ((hP.mul cb).mul hQ)).mul (((hf.comp (cb.mul hS)).sub continuous_const).mul
      ((continuous_const.mul cM).mul hΦ.1)))
  have i4 : Integrable (fun U => d.V n j D (fun U => lk (d.b j) U * A U * (lk (d.t j) U)⁻¹) U * d.M f j U *
      (d.K f j U * Φ U)) (latticeHaar 2 L) :=
    intble (((continuous_V n j hD.1 ((cb.mul hA.1).mul ct.inv)).mul cM).mul ((low_K hf hj).1.mul hΦ.1))
  have e : ∀ U, d.V n (j + 1) D A U * d.M f (j + 1) U * Φ U =
      chiK n (P U * lk (d.b j) U * Q U) * (d.τ j U * (c₀ * d.M f j U * Φ U)) +
      chiK n (D U * row d.b j U * lk (d.b j) U * A U * (lk (d.t j) U)⁻¹ * (row d.t j U)⁻¹) *
        ((d.β j U - 1) * (c₀ * d.M f j U * Φ U)) +
      chiK n (P U * lk (d.b j) U * Q U) * ((f (lk (d.b j) U * S U) - 1) * (c₀ * d.M f j U * Φ U)) +
      d.V n j D (fun U => lk (d.b j) U * A U * (lk (d.t j) U)⁻¹) U * d.M f j U * (d.K f j U * Φ U) := fun U => by
    have e1 : c₀ * chiK n (P U * lk (d.b j) U * Q U) = d.V n (j + 1) D A U := (eV U).symm
    have e2 : c₀ * chiK n (D U * row d.b j U * lk (d.b j) U * A U * (lk (d.t j) U)⁻¹ * (row d.t j U)⁻¹) = d.V n (j + 1) D A U :=
      (eV' U).symm
    have e3 : d.V n j D (fun U => lk (d.b j) U * A U * (lk (d.t j) U)⁻¹) U = d.V n (j + 1) D A U := by
      rw [V, V]; congr 2
      simp only [row, mul_inv_rev, mul_assoc]
    have e4 : f (lk (d.b j) U * S U) = f (d.sq j U) := rfl
    have e5 : d.M f (j + 1) U = d.M f j U * (f (d.sq j U) * d.β j U * d.τ j U) := Finset.prod_range_succ _ _
    rw [e3, e4, e5, K]
    linear_combination (-(d.τ j U * d.M f j U * Φ U) - (f (d.sq j U) - 1) * d.M f j U * Φ U) * e1 -
      (d.β j U - 1) * d.M f j U * Φ U * e2
  simp only [e]
  refine (integral_add_four i1 i2 i3 i4).trans ?_
  rw [z1, z2, z3, zero_add, zero_add]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only
  have : d.V n j D (fun U => lk (d.e j) U * lk (d.t j) U * (lk (d.e (j + 1)) U)⁻¹ * A U * (lk (d.t j) U)⁻¹) U =
      c₀ * chiK n (P U * (S U)⁻¹ * Q U) := by
    rw [V, div_eq_inv_mul]; congr 2
    simp only [P, Q, S, mul_inv_rev, inv_inv, mul_assoc]
  rw [this]; ring

theorem low_next₁ {j : ℕ} (hj : j < T) {A : LatticeConfig 2 L → SUN 2} (hA : d.Low (j + 1) A) :
    d.Low j fun U => lk (d.e j) U * lk (d.t j) U * (lk (d.e (j + 1)) U)⁻¹ * A U * (lk (d.t j) U)⁻¹ :=
  ((((low_e j j).mul (low_t hj)).mul (low_e (j + 1) j).inv).mul (hA.mono (Nat.le_succ j))).mul (low_t hj).inv

theorem low_next₂ {j : ℕ} (hj : j < T) {A : LatticeConfig 2 L → SUN 2} (hA : d.Low (j + 1) A) :
    d.Low j fun U => lk (d.b j) U * A U * (lk (d.t j) U)⁻¹ :=
  ((low_b hj).mul (hA.mono (Nat.le_succ j))).mul (low_t hj).inv

theorem integral_abs_K_le {κ : ℝ} {j : ℕ} (hf : Continuous f) (hj : j < T) (hK : ∀ U, |d.K f j U| ≤ κ) {Φ : LatticeConfig 2 L → ℝ}
    (hΦ : Continuous Φ) : ∫ U, |d.K f j U * Φ U| ∂latticeHaar 2 L ≤ κ * ∫ U, |Φ U| ∂latticeHaar 2 L := by
  rw [← integral_const_mul]
  refine integral_mono (intble ((low_K hf hj).1.mul hΦ).abs) (intble (continuous_const.mul hΦ.abs)) fun U => ?_
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (hK U) (abs_nonneg _)

/-- **Every loop along the first `j` plaquettes is at most `(|cf f n| + κ)^j`** times the integral of the rest. -/
theorem strip_bound (hf : Continuous f) (hc : ∀ g U, f (g * U * g⁻¹) = f U) {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ j, j < T → ∀ U, |d.K f j U| ≤ κ) : ∀ (j : ℕ), j ≤ T → ∀ {D A : LatticeConfig 2 L → SUN 2} {Φ : LatticeConfig 2 L → ℝ},
      d.Low j D → d.Low j A → d.Low j Φ →
      |∫ U, d.V n j D A U * d.M f j U * Φ U ∂latticeHaar 2 L| ≤ (|cf f n| + κ) ^ j * ∫ U, |Φ U| ∂latticeHaar 2 L
  | 0, _, D, A, Φ, hD, hA, hΦ => by
    rw [pow_zero, one_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (intble (((continuous_V n 0 hD.1 hA.1).mul (continuous_M hf 0)).mul hΦ.1).abs) (intble hΦ.1.abs) fun U => ?_)
    simp only [M, Finset.range_zero, Finset.prod_empty, mul_one, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_V_le n 0 D A U)
  | j + 1, hj, D, A, Φ, hD, hA, hΦ => by
    have hj' : j < T := hj
    have hle := Nat.le_succ j
    rw [strip_step hf hc hn hj' hD hA hΦ]
    have h1 := strip_bound hf hc hn hκ hK j hj'.le (hD.mono hle) (low_next₁ hj' hA) (hΦ.mono hle)
    have h2 := strip_bound hf hc hn hκ hK j hj'.le (hD.mono hle) (low_next₂ hj' hA) ((low_K hf hj').mul (hΦ.mono hle))
    have h3 := integral_abs_K_le hf hj' (hK j hj') hΦ.1
    have h0 : 0 ≤ (|cf f n| + κ) ^ j := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ |cf f n| * ((|cf f n| + κ) ^ j * ∫ U, |Φ U| ∂latticeHaar 2 L) +
          (|cf f n| + κ) ^ j * (κ * ∫ U, |Φ U| ∂latticeHaar 2 L) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (h2.trans (mul_le_mul_of_nonneg_left h3 h0))
      _ = _ := by ring

/-- **The loop round the first `j` plaquettes is `cf f n ^ j`** times the integral of the rest, up to `(|cf f n| + κ)^j - |cf f n|^j`
times it. -/
theorem strip_exact (hf : Continuous f) (hc : ∀ g U, f (g * U * g⁻¹) = f U) {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ j, j < T → ∀ U, |d.K f j U| ≤ κ) : ∀ (j : ℕ), j ≤ T → ∀ {Φ : LatticeConfig 2 L → ℝ}, d.Low j Φ →
      |∫ U, d.V n j (fun U => (lk (d.e 0) U)⁻¹) (lk (d.e j)) U * d.M f j U * Φ U ∂latticeHaar 2 L -
          cf f n ^ j * ∫ U, Φ U ∂latticeHaar 2 L| ≤
        ((|cf f n| + κ) ^ j - |cf f n| ^ j) * ∫ U, |Φ U| ∂latticeHaar 2 L
  | 0, _, Φ, _ => by
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    have e : ∀ U, d.V n 0 (fun U => (lk (d.e 0) U)⁻¹) (lk (d.e 0)) U * d.M f 0 U * Φ U = Φ U := fun U => by
      simp only [V, M, row, Finset.range_zero, Finset.prod_empty, mul_one, inv_mul_cancel, inv_one, chiK_at_one, div_self hn',
        one_mul]
    simp only [e]; simp
  | j + 1, hj, Φ, hΦ => by
    have hj' : j < T := hj
    have hle := Nat.le_succ j
    rw [strip_step hf hc hn hj' (low_e 0 (j + 1)).inv (low_e (j + 1) (j + 1)) hΦ]
    have e : (fun U => lk (d.e j) U * lk (d.t j) U * (lk (d.e (j + 1)) U)⁻¹ * lk (d.e (j + 1)) U * (lk (d.t j) U)⁻¹) =
        lk (d.e j) := by funext U; group
    rw [e]
    have h1 := strip_exact hf hc hn hκ hK j hj'.le (hΦ.mono hle)
    have h2 := strip_bound hf hc hn hκ hK j hj'.le (low_e 0 j).inv (low_next₂ hj' (low_e (j + 1) (j + 1)))
      ((low_K hf hj').mul (hΦ.mono hle))
    have h3 := integral_abs_K_le hf hj' (hK j hj') hΦ.1
    have h0 : 0 ≤ (|cf f n| + κ) ^ j := by positivity
    set I₁ := ∫ U, d.V n j (fun U => (lk (d.e 0) U)⁻¹) (lk (d.e j)) U * d.M f j U * Φ U ∂latticeHaar 2 L
    set I₂ := ∫ U, d.V n j (fun U => (lk (d.e 0) U)⁻¹) (fun U => lk (d.b j) U * lk (d.e (j + 1)) U * (lk (d.t j) U)⁻¹) U *
      d.M f j U * (d.K f j U * Φ U) ∂latticeHaar 2 L
    set I := ∫ U, Φ U ∂latticeHaar 2 L
    set N := ∫ U, |Φ U| ∂latticeHaar 2 L
    have e2 : cf f n * I₁ + I₂ - cf f n ^ (j + 1) * I = cf f n * (I₁ - cf f n ^ j * I) + I₂ := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ |cf f n| * (((|cf f n| + κ) ^ j - |cf f n| ^ j) * N) + (|cf f n| + κ) ^ j * (κ * N) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (h2.trans (mul_le_mul_of_nonneg_left h3 h0))
      _ = _ := by ring

end Strip

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.Strip.strip_step
#print axioms RH.HurwitzGauge.Strip.strip_bound
#print axioms RH.HurwitzGauge.Strip.strip_exact
