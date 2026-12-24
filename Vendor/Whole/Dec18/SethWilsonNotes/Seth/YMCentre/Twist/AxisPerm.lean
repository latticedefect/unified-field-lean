import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.TemporalSheet
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Action

/-!
# Axis permutations of the twisted SU(2) Wilson torus (`YMCentre/Twist/AxisPerm.lean`)

[AUTHOR: Claude (CLAUDE-T14-A) — pending non-author 3-Lens review]
CLAUDE-T14-A, draft in `scratch/claude/t14/`. Every symmetric torus `(ZMod L)⁴`, `L ≥ 1`.

For `σ ∈ S₄`, `axisSite σ x = x ∘ σ⁻¹` relabels the axes of a site and `axisConfig σ U (x, μ) =
U (axisSite σ x, σ μ)` relabels a link configuration.
* `axisSite_shift`: `axisSite σ (x + e_μ) = axisSite σ x + e_{σ μ}`, hence
  `plaquetteHolonomy_axisConfig`: the plaquette `(x; μ, ν)` of `T_σ U` is the plaquette
  `(π_σ x; σ μ, σ ν)` of `U`.
* `measurePreserving_axisConfig`: `T_σ` preserves `latticeHaar N L` (it permutes the links).
* `twBit_act`: the sheet representative of `act σ n` at `(x; μ, ν)` is that of `n` at
  `(π_σ x; σ μ, σ ν)`. The sheets are coordinate planes through the origin, which `π_σ` maps onto
  coordinate planes through the origin: no re-centring (`sheet_move`) is needed.
* **Orientation.** If `μ < ν` but `σ μ > σ ν`, the plaquette `(y; σ μ, σ ν)` is exactly the inverse
  of `(y; σ ν, σ μ)` (`plaquetteHolonomy_swap`, same base site, no conjugation), `Re tr` is inverse
  invariant, and the bit is symmetric (`twBit_comm`). So each plaquette term is symmetric in its two
  directions (`twPlaq_comm`) and `sum_lt_perm` reorders the six planes.
* **`twistedAction_axisConfig`**: `S_{act σ n}(T_σ U) = S_n(U)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Twist.ElectricRP

open StatementsV3 MeasureTheory YMIRBasin.ConcreteLink YMCentre.Reflection

/-! ### Relabelling sites, links and configurations -/

/-- Site relabelling `(π_σ x)_ρ = x_{σ⁻¹ ρ}` (axis `μ` of `x` becomes axis `σ μ`). -/
def axisSite {L : ℕ} (σ : Equiv.Perm (Fin 4)) : LatticeSite L ≃ LatticeSite L where
  toFun := fun x ρ => x (σ.symm ρ)
  invFun := fun y μ => y (σ μ)
  left_inv := fun x => funext fun μ => by simp
  right_inv := fun y => funext fun ρ => by simp

theorem axisSite_apply {L : ℕ} (σ : Equiv.Perm (Fin 4)) (x : LatticeSite L) (ρ : Fin 4) :
    axisSite σ x ρ = x (σ.symm ρ) := rfl

theorem axisSite_apply_perm {L : ℕ} (σ : Equiv.Perm (Fin 4)) (x : LatticeSite L) (μ : Fin 4) :
    axisSite σ x (σ μ) = x μ := by
  rw [axisSite_apply, Equiv.symm_apply_apply]

theorem axisSite_shift {L : ℕ} (σ : Equiv.Perm (Fin 4)) (x : LatticeSite L) (μ : Fin 4) :
    axisSite σ (latticeShift x μ) = latticeShift (axisSite σ x) (σ μ) := by
  funext ρ
  simp only [axisSite_apply, latticeShift, Pi.add_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- Link relabelling `(x, μ) ↦ (π_σ x, σ μ)`. -/
def axisLink {L : ℕ} (σ : Equiv.Perm (Fin 4)) : Link L ≃ Link L :=
  (axisSite σ).prodCongr σ

/-- Axis-permuted configuration `(T_σ U)(x, μ) = U(π_σ x, σ μ)`. -/
def axisConfig {N L : ℕ} (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L) : LatticeConfig N L :=
  fun x μ => U (axisSite σ x) (σ μ)

theorem plaquetteHolonomy_axisConfig {N L : ℕ} (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L)
    (x : LatticeSite L) (μ ν : Fin 4) :
    plaquetteHolonomy (axisConfig σ U) x μ ν = plaquetteHolonomy U (axisSite σ x) (σ μ) (σ ν) := by
  simp only [plaquetteHolonomy, axisConfig, axisSite_shift]

/-! ### Haar invariance -/

/-- Relabelling the links by any bijection preserves the flat product Haar measure. -/
theorem measurePreserving_flatRelabel (N L : ℕ) [NeZero L] (e : Link L ≃ Link L) :
    MeasurePreserving (fun W : Link L → SUN N => W ∘ e) (flatHaar N L) (flatHaar N L) := by
  have hm : Measurable (fun W : Link L → SUN N => W ∘ e) :=
    measurable_pi_iff.mpr fun d => measurable_pi_apply (e d)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun W : Link L → SUN N => W ∘ e) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun d => s (e.symm d)) := by
    ext W
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h d
      have hd := h (e.symm d)
      rwa [Equiv.apply_symm_apply] at hd
    · intro h c
      have hc := h (e c)
      rwa [Equiv.symm_apply_apply] at hc
  rw [hpre, flatHaar, Measure.pi_pi]
  exact Fintype.prod_equiv e.symm _ _ fun d => rfl

theorem axisConfig_eq_uncurry (N L : ℕ) (σ : Equiv.Perm (Fin 4)) :
    axisConfig (N := N) (L := L) σ =
      (uncurryEquiv N L).symm ∘ (fun W : Link L → SUN N => W ∘ axisLink σ) ∘ uncurryEquiv N L := by
  funext U x μ
  rfl

/-- **Haar invariance**: `T_σ` preserves `latticeHaar N L`. -/
theorem measurePreserving_axisConfig (N L : ℕ) [NeZero L] (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (axisConfig (N := N) (L := L) σ) (latticeHaar N L) (latticeHaar N L) := by
  rw [axisConfig_eq_uncurry N L σ]
  have he := measurePreserving_uncurry N L
  exact (MeasurePreserving.symm (uncurryEquiv N L) he).comp
    ((measurePreserving_flatRelabel N L (axisLink σ)).comp he)

/-- Change of variables `U ↦ T_σ U` for continuous integrands. -/
theorem integral_axisConfig (N L : ℕ) [NeZero L] (σ : Equiv.Perm (Fin 4))
    (g : LatticeConfig N L → ℝ) (hg : Continuous g) :
    ∫ U, g (axisConfig σ U) ∂(latticeHaar N L) = ∫ U, g U ∂(latticeHaar N L) := by
  have hΦ := measurePreserving_axisConfig N L σ
  rw [← integral_map hΦ.measurable.aemeasurable (by rw [hΦ.map_eq]; exact hg.aestronglyMeasurable),
    hΦ.map_eq]

/-! ### The twist sheet and the plaquette orientation -/

/-- `act σ` on plane labels: `(act σ n)(plane μ ν) = n(plane (σ μ) (σ ν))` for every ordered `μ ≠ ν`. -/
theorem act_plane (σ : Equiv.Perm (Fin 4)) (n : Tw) {μ ν : Fin 4} (h : μ ≠ ν) :
    act σ n (plane μ ν) = n (plane (σ μ) (σ ν)) := by
  unfold act
  rcases ends_plane μ ν h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, plane_comm]

theorem twBit_act {L : ℕ} (σ : Equiv.Perm (Fin 4)) (n : Tw) (x : LatticeSite L) {μ ν : Fin 4}
    (h : μ ≠ ν) : twBit (act σ n) x μ ν = twBit n (axisSite σ x) (σ μ) (σ ν) := by
  simp only [twBit, axisSite_apply_perm, act_plane σ n h]

theorem twBit_comm {L : ℕ} (n : Tw) (y : LatticeSite L) (a b : Fin 4) :
    twBit n y b a = twBit n y a b := by
  unfold twBit
  by_cases h : y a = 0 ∧ y b = 0
  · rw [if_pos h.symm, if_pos h, plane_comm]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

/-- Reversing the orientation inverts the plaquette (same base site, no conjugation). -/
theorem plaquetteHolonomy_swap {N L : ℕ} (U : LatticeConfig N L) (y : LatticeSite L) (a b : Fin 4) :
    plaquetteHolonomy U y b a = (plaquetteHolonomy U y a b)⁻¹ := by
  simp only [plaquetteHolonomy, mul_inv_rev, inv_inv, mul_assoc]

theorem rtr_plaq_comm {L : ℕ} (U : LatticeConfig 2 L) (y : LatticeSite L) (a b : Fin 4) :
    rtr (plaquetteHolonomy U y b a) = rtr (plaquetteHolonomy U y a b) := by
  rw [plaquetteHolonomy_swap U y a b]
  exact re_trace_inv_SUN _

/-! ### Reordering the six planes -/

theorem sum_lt_two_mul (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ a b, G a b = G b a) :
    2 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), G μ ν =
      ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν - ∑ μ : Fin 4, G μ μ := by
  simp only [Fin.sum_univ_four]
  rw [show Finset.univ.filter (fun ν : Fin 4 => (0 : Fin 4) < ν) = {1, 2, 3} by decide,
    show Finset.univ.filter (fun ν : Fin 4 => (1 : Fin 4) < ν) = {2, 3} by decide,
    show Finset.univ.filter (fun ν : Fin 4 => (2 : Fin 4) < ν) = {3} by decide,
    show Finset.univ.filter (fun ν : Fin 4 => (3 : Fin 4) < ν) = ∅ by decide]
  simp only [Finset.sum_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide),
    Finset.sum_singleton, Finset.sum_empty]
  rw [hG 1 0, hG 2 0, hG 3 0, hG 2 1, hG 3 1, hG 3 2]
  ring

/-- For direction-symmetric `G`, relabelling the axes by `σ` permutes the six planes `μ < ν`. -/
theorem sum_lt_perm (σ : Equiv.Perm (Fin 4)) (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ a b, G a b = G b a) :
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), G (σ μ) (σ ν) =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), G μ ν := by
  have h1 : 2 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), G (σ μ) (σ ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, G (σ μ) (σ ν) - ∑ μ : Fin 4, G (σ μ) (σ μ) :=
    sum_lt_two_mul (fun a b => G (σ a) (σ b)) fun a b => hG _ _
  have h2 := sum_lt_two_mul G hG
  have h3 : ∑ μ : Fin 4, ∑ ν : Fin 4, G (σ μ) (σ ν) = ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν :=
    calc ∑ μ : Fin 4, ∑ ν : Fin 4, G (σ μ) (σ ν) = ∑ μ : Fin 4, ∑ ν : Fin 4, G (σ μ) ν :=
          Finset.sum_congr rfl fun μ _ => Equiv.sum_comp σ (G (σ μ))
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν := Equiv.sum_comp σ fun a => ∑ ν : Fin 4, G a ν
  have h4 : ∑ μ : Fin 4, G (σ μ) (σ μ) = ∑ μ : Fin 4, G μ μ := Equiv.sum_comp σ fun a => G a a
  linarith

/-! ### The twisted action is axis-permutation covariant -/

/-- One plaquette term of the twisted action. -/
def twPlaq {L : ℕ} (n : Tw) (U : LatticeConfig 2 L) (y : LatticeSite L) (a b : Fin 4) : ℝ :=
  1 - (-1 : ℝ) ^ (twBit n y a b).val * (rtr (plaquetteHolonomy U y a b) / 2)

theorem twPlaq_comm {L : ℕ} (n : Tw) (U : LatticeConfig 2 L) (y : LatticeSite L) (a b : Fin 4) :
    twPlaq n U y b a = twPlaq n U y a b := by
  unfold twPlaq
  rw [twBit_comm, rtr_plaq_comm]

theorem twPlaq_axis {L : ℕ} (σ : Equiv.Perm (Fin 4)) (n : Tw) (U : LatticeConfig 2 L)
    (x : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) :
    twPlaq (act σ n) (axisConfig σ U) x μ ν = twPlaq n U (axisSite σ x) (σ μ) (σ ν) := by
  unfold twPlaq
  rw [twBit_act σ n x h, plaquetteHolonomy_axisConfig]

theorem twistedAction_eq_sum {L : ℕ} [NeZero L] (n : Tw) (U : LatticeConfig 2 L) :
    twistedAction n U = ∑ x : LatticeSite L, ∑ μ : Fin 4,
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), twPlaq n U x μ ν := rfl

/-- **Axis covariance**: `S_{act σ n}(T_σ U) = S_n(U)` for every `σ ∈ S₄`. -/
theorem twistedAction_axisConfig {L : ℕ} [NeZero L] (σ : Equiv.Perm (Fin 4)) (n : Tw)
    (U : LatticeConfig 2 L) : twistedAction (act σ n) (axisConfig σ U) = twistedAction n U := by
  have key : ∀ x : LatticeSite L,
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
          twPlaq (act σ n) (axisConfig σ U) x μ ν =
        ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
          twPlaq n U (axisSite σ x) μ ν := fun x =>
    calc ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
          twPlaq (act σ n) (axisConfig σ U) x μ ν =
        ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
          twPlaq n U (axisSite σ x) (σ μ) (σ ν) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν hν =>
            twPlaq_axis σ n U x (ne_of_lt (Finset.mem_filter.mp hν).2)
      _ = _ := sum_lt_perm σ (twPlaq n U (axisSite σ x)) fun a b => twPlaq_comm n U _ b a
  rw [twistedAction_eq_sum, twistedAction_eq_sum]
  calc ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
        twPlaq (act σ n) (axisConfig σ U) x μ ν =
      ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
        twPlaq n U (axisSite σ x) μ ν := Finset.sum_congr rfl fun x _ => key x
    _ = _ := Equiv.sum_comp (axisSite σ) fun y => ∑ μ : Fin 4,
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), twPlaq n U y μ ν

theorem continuous_twistedAction {L : ℕ} [NeZero L] (n : Tw) :
    Continuous (twistedAction (L := L) n) := by
  have h : twistedAction (L := L) n = fun U => ∑ x : LatticeSite L, ∑ μ : Fin 4,
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
        (1 - (-1 : ℝ) ^ (twBit n x μ ν).val * (rtr (plaquetteHolonomy U x μ ν) / 2)) := rfl
  rw [h]
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ =>
    continuous_finsetSum _ fun ν _ =>
      continuous_const.sub (continuous_const.mul ((continuous_rtr_plaq x μ ν).div_const 2))

end YMCentre.Twist.ElectricRP
