import Vendor.Whole.Dec25.FixedBox.SmallBall
import Vendor.Whole.Dec23.OneBox.BoxTorus

/-!
# The volume of the nearly flat configurations

`X` is a finite set of sites with four commuting shifts and a seam in each direction (`Geo`): off the seams every site is
reached from the origin `o` in at most `M` steps. A gauge transformation `g` with `g(o) = 1` and four holonomies `a μ`, one on
each seam, act on the configurations (`pull` is the inverse action).

* `act_of_pull`: if `pull (g, a) W` has every link in the ball `ε` and `sz (a μ) ≤ δ`, `δ² ≤ ε`, then `W` has action at most
  `150 |X| ε²`. The holonomies are free up to `δ`, not `ε`, because a commutator is quadratically small.
* `fibre_close`: two `(g, a)` with this property for the same `W` differ by at most `(4M + 2) ε`.
* **`flat_volume`**: so, by Fubini, `v(δ)⁴ v(ε)^(4|X|) ≤ v((4M + 2) ε)^(|X| + 3) · μ{act4 ≤ 150 |X| ε²}`, `v(r)` the measure of
  the ball `r` in `SU(2)`.

Used by name: `act4`, `plaq4` (`Vendor/Whole/Dec23/OneBox/BoxTorus.lean`), `sz_comm_le` (`SmallBall`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox
open scoped Classical

/-- Four commuting shifts with a seam in each direction. -/
structure Geo {X : Type} (sh : Fin 4 → X → X) where
  o : X
  wrap : Fin 4 → X → Prop
  d : X → ℕ
  M : ℕ
  comm : ∀ μ ν x, sh μ (sh ν x) = sh ν (sh μ x)
  wrap_shift : ∀ μ ν x, ν ≠ μ → (wrap μ (sh ν x) ↔ wrap μ x)
  d_le : ∀ x, d x ≤ M
  step : ∀ x, x ≠ o → ∃ μ y, ¬ wrap μ y ∧ sh μ y = x ∧ d y + 1 = d x
  base : ∀ μ, ∃ x, wrap μ x

section geo

variable {X : Type} {sh : Fin 4 → X → X} (G : Geo sh)

/-- The gauge transformations that are `1` at the origin, and the four holonomies. -/
abbrev Moves : Type := ({x : X // x ≠ G.o} → SUN 2) × (Fin 4 → SUN 2)

/-- The gauge transformation, with its value `1` at the origin. -/
noncomputable def ext (g : {x : X // x ≠ G.o} → SUN 2) (x : X) : SUN 2 := if h : x = G.o then 1 else g ⟨x, h⟩

/-- The holonomy on the seam. -/
noncomputable def seam (a : Fin 4 → SUN 2) (μ : Fin 4) (x : X) : SUN 2 := if G.wrap μ x then a μ else 1

/-- The inverse action of `(g, a)` on a configuration. -/
noncomputable def pull (h : Moves G) (W : X → Fin 4 → SUN 2) (x : X) (μ : Fin 4) : SUN 2 :=
  (seam G h.2 μ x)⁻¹ * (ext G h.1 x)⁻¹ * W x μ * ext G h.1 (sh μ x)

theorem pull_inv (h : Moves G) (W : X → Fin 4 → SUN 2) (x : X) (μ : Fin 4) :
    W x μ = ext G h.1 x * seam G h.2 μ x * pull G h W x μ * (ext G h.1 (sh μ x))⁻¹ := by
  unfold pull; group

theorem continuous_ext (x : X) : Continuous fun g : {x : X // x ≠ G.o} → SUN 2 => ext G g x := by
  unfold ext
  split_ifs with h
  · exact continuous_const
  · exact continuous_apply _

theorem continuous_seam (μ : Fin 4) (x : X) : Continuous fun a : Fin 4 → SUN 2 => seam G a μ x := by
  unfold seam
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_pull (x : X) (μ : Fin 4) :
    Continuous fun p : Moves G × (X → Fin 4 → SUN 2) => pull G p.1 p.2 x μ := by
  have h1 : Continuous fun p : Moves G × (X → Fin 4 → SUN 2) => seam G p.1.2 μ x :=
    (continuous_seam G μ x).comp (continuous_snd.comp continuous_fst)
  have h2 : ∀ y, Continuous fun p : Moves G × (X → Fin 4 → SUN 2) => ext G p.1.1 y := fun y =>
    (continuous_ext G y).comp (continuous_fst.comp continuous_fst)
  have h3 : Continuous fun p : Moves G × (X → Fin 4 → SUN 2) => p.2 x μ :=
    (continuous_apply μ).comp ((continuous_apply x).comp continuous_snd)
  exact ((h1.inv.mul (h2 x).inv).mul h3).mul (h2 _)

/-! ## A pulled configuration in a small ball is nearly flat -/

theorem four_links {A B U₁ U₂ U₃ U₄ : SUN 2} {ε δ : ℝ} (h1 : sz U₁ ≤ ε) (h2 : sz U₂ ≤ ε) (h3 : sz U₃ ≤ ε) (h4 : sz U₄ ≤ ε)
    (hA : sz A ≤ δ) (hB : sz B ≤ δ) (hδ : 0 ≤ δ) (hδε : δ ^ 2 ≤ ε) :
    sz (A * U₁ * (B * U₂) * (A * U₃)⁻¹ * (B * U₄)⁻¹) ≤ 7 * ε := by
  have s1 := sz_mid_le A U₁ (B * U₂ * U₃⁻¹ * A⁻¹ * U₄⁻¹ * B⁻¹)
  have s2 := sz_mid_le (A * B) U₂ (U₃⁻¹ * A⁻¹ * U₄⁻¹ * B⁻¹)
  have s3 := sz_mid_le (A * B) U₃⁻¹ (A⁻¹ * U₄⁻¹ * B⁻¹)
  have s4 := sz_mid_le (A * B * A⁻¹) U₄⁻¹ B⁻¹
  have s5 := sz_comm_le A B
  rw [sz_inv] at s3 s4
  have s6 : sz A * sz B ≤ δ ^ 2 := by
    rw [sq]; exact mul_le_mul hA hB (sz_nonneg B) hδ
  simp only [mul_inv_rev, mul_assoc] at s1 s2 s3 s4 s5 ⊢
  linarith

theorem plaq_of_pull {h : Moves G} {W : X → Fin 4 → SUN 2} {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ^ 2 ≤ ε)
    (ha : ∀ μ, sz (h.2 μ) ≤ δ) (hW : ∀ x μ, sz (pull G h W x μ) ≤ ε) (x : X) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    plaq 2 (plaq4 sh W x μ ν) ≤ 25 * ε ^ 2 := by
  have hs : ∀ μ x, sz (seam G h.2 μ x) ≤ δ := fun μ x => by
    unfold seam; split_ifs
    · exact ha μ
    · rw [sz_one]; exact hδ
  have e1 : seam G h.2 ν (sh μ x) = seam G h.2 ν x := by
    unfold seam; simp only [G.wrap_shift ν μ x hμν]
  have e2 : seam G h.2 μ (sh ν x) = seam G h.2 μ x := by
    unfold seam; simp only [G.wrap_shift μ ν x hμν.symm]
  have e : plaq4 sh W x μ ν = ext G h.1 x * (seam G h.2 μ x * pull G h W x μ * (seam G h.2 ν x * pull G h W (sh μ x) ν) *
      (seam G h.2 μ x * pull G h W (sh ν x) μ)⁻¹ * (seam G h.2 ν x * pull G h W x ν)⁻¹) * (ext G h.1 x)⁻¹ := by
    unfold plaq4
    rw [pull_inv G h W x μ, pull_inv G h W (sh μ x) ν, pull_inv G h W (sh ν x) μ, pull_inv G h W x ν, e1, e2, G.comm μ ν x]
    group
  have h1 := four_links (hW x μ) (hW (sh μ x) ν) (hW (sh ν x) μ) (hW x ν) (hs μ x) (hs ν x) hδ hδε
  have h2 := pow_le_pow_left₀ (sz_nonneg _) h1 2
  rw [sz_sq] at h2
  rw [e, plaq_conj]
  nlinarith [sq_nonneg ε]

variable [Fintype X]

theorem act_of_pull {h : Moves G} {W : X → Fin 4 → SUN 2} {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ^ 2 ≤ ε)
    (ha : ∀ μ, sz (h.2 μ) ≤ δ) (hW : ∀ x μ, sz (pull G h W x μ) ≤ ε) :
    act4 sh W ≤ 150 * Fintype.card X * ε ^ 2 := by
  have h1 : ∀ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq 2 (plaq4 sh W x μ ν) ≤
      150 * ε ^ 2 := fun x => by
    calc _ ≤ ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), 25 * ε ^ 2 :=
          Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν hν =>
            plaq_of_pull G hδ hδε ha hW x (ne_of_lt (Finset.mem_filter.1 hν).2)
      _ = 150 * ε ^ 2 := by
          simp only [Finset.sum_filter, Fin.sum_univ_four]
          norm_num [Fin.lt_def]
          ring
  calc act4 sh W ≤ ∑ _x : X, 150 * ε ^ 2 := Finset.sum_le_sum fun x _ => h1 x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## The fibres are small -/

theorem ext_close {h h' : Moves G} {W : X → Fin 4 → SUN 2} {ε : ℝ} (hW : ∀ x μ, sz (pull G h W x μ) ≤ ε)
    (hW' : ∀ x μ, sz (pull G h' W x μ) ≤ ε) (n : ℕ) :
    ∀ x, G.d x = n → sz ((ext G h.1 x)⁻¹ * ext G h'.1 x) ≤ 2 * n * ε := by
  induction n with
  | zero =>
    intro x hx
    by_cases ho : x = G.o
    · simp [ext, ho, sz_one]
    · obtain ⟨μ, y, -, -, hd⟩ := G.step x ho
      omega
  | succ n ih =>
    intro x hx
    by_cases ho : x = G.o
    · have : 0 ≤ ε := (sz_nonneg _).trans (hW x 0)
      simp only [ext, ho, dif_pos, inv_one, one_mul, sz_one]
      positivity
    · obtain ⟨μ, y, hw, hy, hd⟩ := G.step x ho
      have h1 := ih y (by omega)
      have e : (ext G h.1 x)⁻¹ * ext G h'.1 x =
          (pull G h W y μ)⁻¹ * ((ext G h.1 y)⁻¹ * ext G h'.1 y) * pull G h' W y μ := by
        unfold pull seam
        rw [if_neg hw, if_neg hw, hy]; group
      rw [e]
      have h2 := sz_mul_le ((pull G h W y μ)⁻¹ * ((ext G h.1 y)⁻¹ * ext G h'.1 y)) (pull G h' W y μ)
      have h3 := sz_mul_le (pull G h W y μ)⁻¹ ((ext G h.1 y)⁻¹ * ext G h'.1 y)
      rw [sz_inv] at h3
      push_cast
      linarith [hW y μ, hW' y μ]

theorem fibre_close {h h' : Moves G} {W : X → Fin 4 → SUN 2} {ε : ℝ} (hW : ∀ x μ, sz (pull G h W x μ) ≤ ε)
    (hW' : ∀ x μ, sz (pull G h' W x μ) ≤ ε) :
    (∀ x, sz ((h.1 x)⁻¹ * h'.1 x) ≤ (4 * G.M + 2) * ε) ∧ ∀ μ, sz ((h.2 μ)⁻¹ * h'.2 μ) ≤ (4 * G.M + 2) * ε := by
  have hε : 0 ≤ ε := (sz_nonneg _).trans (hW G.o 0)
  have hx : ∀ x, sz ((ext G h.1 x)⁻¹ * ext G h'.1 x) ≤ 2 * G.M * ε := fun x => by
    refine (ext_close G hW hW' _ x rfl).trans (mul_le_mul_of_nonneg_right ?_ hε)
    have : (G.d x : ℝ) ≤ G.M := by exact_mod_cast G.d_le x
    linarith
  constructor
  · intro x
    have h1 := hx x.1
    have e : ∀ g : {x : X // x ≠ G.o} → SUN 2, ext G g x.1 = g x := fun g => by simp [ext, x.2]
    rw [e, e] at h1
    have : (0 : ℝ) ≤ G.M * ε := by positivity
    linarith
  · intro μ
    obtain ⟨x, hw⟩ := G.base μ
    have e : (h.2 μ)⁻¹ * h'.2 μ = ((h.2 μ)⁻¹ * ((ext G h.1 x)⁻¹ * ext G h'.1 x)⁻¹ * (h.2 μ)⁻¹⁻¹) *
        (pull G h W x μ * ((ext G h.1 (sh μ x))⁻¹ * ext G h'.1 (sh μ x)) * (pull G h' W x μ)⁻¹) := by
      unfold pull seam
      rw [if_pos hw, if_pos hw]; group
    rw [e]
    have h1 := sz_mul_le ((h.2 μ)⁻¹ * ((ext G h.1 x)⁻¹ * ext G h'.1 x)⁻¹ * (h.2 μ)⁻¹⁻¹)
      (pull G h W x μ * ((ext G h.1 (sh μ x))⁻¹ * ext G h'.1 (sh μ x)) * (pull G h' W x μ)⁻¹)
    rw [sz_conj, sz_inv] at h1
    have h2 := sz_mul_le (pull G h W x μ * ((ext G h.1 (sh μ x))⁻¹ * ext G h'.1 (sh μ x))) (pull G h' W x μ)⁻¹
    have h3 := sz_mul_le (pull G h W x μ) ((ext G h.1 (sh μ x))⁻¹ * ext G h'.1 (sh μ x))
    rw [sz_inv] at h2
    linarith [hx x, hx (sh μ x), hW x μ, hW' x μ]

/-! ## Fubini -/

/-- Product Haar measure on the configurations. -/
noncomputable abbrev cfg (X : Type) [Fintype X] : Measure (X → Fin 4 → SUN 2) :=
  Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar 2

/-- Product Haar measure on the moves. -/
noncomputable abbrev moves : Measure (Moves G) :=
  (Measure.pi fun _ : {x : X // x ≠ G.o} => sunHaar 2).prod (Measure.pi fun _ : Fin 4 => sunHaar 2)

/-- The measure of a ball. -/
noncomputable def vol (r : ℝ) : ENNReal := sunHaar 2 (ball r)

theorem vol_left (g : SUN 2) (r : ℝ) : sunHaar 2 {x | sz (g⁻¹ * x) ≤ r} = vol r :=
  (measurePreserving_mul_left (sunHaar 2) g⁻¹).measure_preimage (isClosed_ball r).measurableSet.nullMeasurableSet

theorem cfg_pull (h : Moves G) (ε : ℝ) :
    cfg X {W | ∀ x μ, sz (pull G h W x μ) ≤ ε} = vol ε ^ (4 * Fintype.card X) := by
  have hp : MeasurePreserving (fun W : X → Fin 4 → SUN 2 => fun x μ => pull G h W x μ) (cfg X) (cfg X) :=
    measurePreserving_pi _ _ fun x => measurePreserving_pi _ _ fun μ =>
      (measurePreserving_mul_right (sunHaar 2) (ext G h.1 (sh μ x))).comp
        (measurePreserving_mul_left (sunHaar 2) ((seam G h.2 μ x)⁻¹ * (ext G h.1 x)⁻¹))
  have e : {W | ∀ x μ, sz (pull G h W x μ) ≤ ε} = (fun W : X → Fin 4 → SUN 2 => fun x μ => pull G h W x μ) ⁻¹'
      Set.univ.pi fun _ => Set.univ.pi fun _ => ball ε := by
    ext W; simp [ball]
  have hm : MeasurableSet (Set.univ.pi fun _ : X => Set.univ.pi fun _ : Fin 4 => ball ε) :=
    MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => (isClosed_ball ε).measurableSet
  rw [e, hp.measure_preimage hm.nullMeasurableSet, Measure.pi_pi]
  simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul]; rfl

/-- **The volume of the nearly flat configurations.** -/
theorem flat_volume {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ^ 2 ≤ ε) :
    vol δ ^ 4 * vol ε ^ (4 * Fintype.card X) ≤
      vol ((4 * G.M + 2) * ε) ^ (Fintype.card X + 3) * cfg X {W | act4 sh W ≤ 150 * Fintype.card X * ε ^ 2} := by
  set R := (4 * G.M + 2) * ε
  set E : Set (X → Fin 4 → SUN 2) := {W | act4 sh W ≤ 150 * Fintype.card X * ε ^ 2} with hE
  have hEm : MeasurableSet E := (isClosed_le (continuous_act4 sh) continuous_const).measurableSet
  set Q : Set (Moves G × (X → Fin 4 → SUN 2)) :=
    {p | (∀ μ, sz (p.1.2 μ) ≤ δ) ∧ ∀ x μ, sz (pull G p.1 p.2 x μ) ≤ ε} with hQ
  have hQm : MeasurableSet Q := by
    refine IsClosed.measurableSet ?_
    have e : Q = (⋂ μ, {p : Moves G × (X → Fin 4 → SUN 2) | sz (p.1.2 μ) ≤ δ}) ∩
        ⋂ x, ⋂ μ, {p : Moves G × (X → Fin 4 → SUN 2) | sz (pull G p.1 p.2 x μ) ≤ ε} := by
      ext p; simp [hQ]
    rw [e]
    refine (isClosed_iInter fun μ => isClosed_le (continuous_sz.comp ?_) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun μ =>
        isClosed_le (continuous_sz.comp (continuous_pull G x μ)) continuous_const)
    exact (continuous_apply μ).comp (continuous_snd.comp continuous_fst)
  have k1 : (moves G).prod (cfg X) Q = vol δ ^ 4 * vol ε ^ (4 * Fintype.card X) := by
    set D : Set (Moves G) := Set.univ ×ˢ Set.univ.pi fun _ => ball δ with hD
    have hDm : MeasurableSet D := MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ => (isClosed_ball δ).measurableSet)
    have hDv : moves G D = vol δ ^ 4 := by
      rw [hD, Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi]
      simp [vol]
    rw [Measure.prod_apply hQm]
    have hs : ∀ h : Moves G, cfg X (Prod.mk h ⁻¹' Q) = D.indicator (fun _ => vol ε ^ (4 * Fintype.card X)) h := fun h => by
      by_cases hh : h ∈ D
      · rw [Set.indicator_of_mem hh, ← cfg_pull G h ε]
        congr 1
        ext W
        have : ∀ μ, sz (h.2 μ) ≤ δ := fun μ => hh.2 μ (Set.mem_univ μ)
        simp [hQ, this]
      · rw [Set.indicator_of_notMem hh]
        have : Prod.mk h ⁻¹' Q = ∅ := by
          ext W
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact fun hq => hh ⟨Set.mem_univ _, fun μ _ => hq.1 μ⟩
        rw [this, measure_empty]
    simp only [hs]
    rw [lintegral_indicator_const hDm, hDv, mul_comm]
  have k2 : (moves G).prod (cfg X) Q ≤ vol R ^ (Fintype.card X + 3) * cfg X E := by
    rw [Measure.prod_apply_symm hQm, ← lintegral_indicator_const hEm]
    refine lintegral_mono fun W => ?_
    by_cases hne : ((fun h : Moves G => (h, W)) ⁻¹' Q).Nonempty
    · obtain ⟨h₀, h0⟩ := hne
      have hWE : W ∈ E := act_of_pull G hδ hδε h0.1 h0.2
      rw [Set.indicator_of_mem hWE]
      have hsub : (fun h : Moves G => (h, W)) ⁻¹' Q ⊆
          (Set.univ.pi fun x => {g | sz ((h₀.1 x)⁻¹ * g) ≤ R}) ×ˢ (Set.univ.pi fun μ => {g | sz ((h₀.2 μ)⁻¹ * g) ≤ R}) :=
        fun h hh => ⟨fun x _ => (fibre_close G h0.2 hh.2).1 x, fun μ _ => (fibre_close G h0.2 hh.2).2 μ⟩
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
      simp only [vol_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add]
      congr 1
      have hc : Fintype.card {x : X // x ≠ G.o} = Fintype.card X - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨G.o⟩
      omega
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
      exact bot_le
  rw [← k1]; exact k2

end geo

end RH.FixedBox

#print axioms RH.FixedBox.flat_volume
