import Vendor.Whole.Dec25.WeakCoupling.MeanPlaquette
import Vendor.Whole.Dec25.WeakCoupling.BlockedCharges

/-!
# Doubling the block: a twist written in one fixed colour is lost, sixteen-fold at each doubling

Wilson's SU(2) state on `(ℤ/L)⁴`, every plaquette in the weight. `grid L r` is what is left after blocking to the spacing `r`: the products of links along the
straight lines of `r` links between the sites whose coordinates are multiples of `r`. The twist `flatTwist w` puts the amount `w x` on the plaquette at `x`
of one plane, in one fixed colour, read at `x`; its current is `β ∑ₓ w x · c₁(Pₓ)`. This is the form of ym_gap's `StiffnessIteration.unitTwist`.

* **`condExp_plaquette_zero`**: the current of a plaquette whose corner is not on the coarse lattice averages to zero given the coarse lattice. The frame at
  that corner can be rotated and nothing on the coarse lattice notices.
* **`seen_variance_le`**: so for a uniform twist at most the fraction `1/r⁴` of the current's variance is seen at the spacing `r`.
* **`flat_drop_le`**: the drop of the doubling from `2ᵏ` to `2ᵏ⁺¹` is at most `Var / 16ᵏ`. **`flat_drop_unit_flux`**: with the same total twist `A` through the
  plane on every lattice it is at most `(β A)² / 16ᵏ`, whatever `L` is.

So this twist has no fixed drop at every scale, and ym_gap's `ShellDropAt`, asked for it, is the wrong question, as `DeepColour` there expects.
* **`carried_seen`**: a coarse plaquette, whose sides are whole lines, is seen at the spacing `r` with nothing lost. A twist that is to be felt at every scale has
  to be carried to the coarse lattice, or put on the walls of the block.

Used by name: `cost_split`'s step `variance_step` (`ScaleSplit`), `lineHol`, `along` (`BlockedCharges`), `wilsonExpectation_gaugeTransform`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {ρ σ : Fin 4}

/-! ### Rotating the frame at one site -/

/-- The half turn that sends the first colour to its negative. -/
def flip1 : SUN 2 := su2 0 0 1 0 (by norm_num)

lemma flip1_c1 (U : SUN 2) : c1 (flip1 * U * flip1⁻¹) = -c1 U := by
  simp only [flip1, c1_mul, c2_mul, c0_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_su2, c1_su2, c2_su2, c3_su2]; ring

/-- The half turn at the site `z` only. -/
def frame (z : LatticeSite L) : LatticeSite L → SUN 2 := fun y => if y = z then flip1 else 1

lemma frame_self (z : LatticeSite L) : frame z z = flip1 := if_pos rfl
lemma frame_ne {z y : LatticeSite L} (h : y ≠ z) : frame z y = 1 := if_neg h

/-- The current of the plaquette at `x`, without the factor `β`. -/
def cur (ρ σ : Fin 4) (x : LatticeSite L) (U : LatticeConfig 2 L) : ℝ := c1 (plaquetteHolonomy U x ρ σ)

lemma continuous_cur (x : LatticeSite L) : Continuous (cur ρ σ x) := by
  unfold cur plaquetteHolonomy
  exact continuous_c1.comp ((((continuous_link _ _).mul (continuous_link _ _)).mul (continuous_link _ _).inv).mul (continuous_link _ _).inv)

lemma cur_frame_self (x : LatticeSite L) (U : LatticeConfig 2 L) : cur ρ σ x (gaugeTransform (frame x) U) = -cur ρ σ x U := by
  rw [cur, plaquetteHolonomy_gaugeTransform, frame_self, flip1_c1, cur]

lemma cur_frame_ne {x z : LatticeSite L} (h : x ≠ z) (U : LatticeConfig 2 L) : cur ρ σ x (gaugeTransform (frame z) U) = cur ρ σ x U := by
  rw [cur, plaquetteHolonomy_gaugeTransform, frame_ne h, one_mul, inv_one, mul_one, cur]

/-- An observable that does not notice the frame at `x` has no correlation with the current there. -/
lemma mean_mul_cur (x : LatticeSite L) (F : LatticeConfig 2 L → ℝ) (hF : ∀ U, F (gaugeTransform (frame x) U) = F U) :
    ∫ U, F U * cur ρ σ x U ∂(wilsonLaw L β) = 0 := by
  have h := wilsonExpectation_gaugeTransform 2 L β (frame x) (fun U => F U * cur ρ σ x U)
  simp only [hF, cur_frame_self, mul_neg] at h
  rw [← wilsonLaw_mean, ← wilsonLaw_mean, integral_neg] at h
  linarith

/-! ### What the coarse lattice sees -/

/-- The sites whose coordinates are multiples of `r`. -/
def Coarse (r : ℕ) (x : LatticeSite L) : Prop := ∀ i, r ∣ (x i).val

instance (r : ℕ) : DecidablePred (Coarse (L := L) r) := fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- What is seen at the spacing `r`: the straight lines of `r` links between coarse sites. -/
@[instance_reducible] def grid (L r : ℕ) [NeZero L] : MeasurableSpace (LatticeConfig 2 L) :=
  MeasurableSpace.comap (fun (U : LatticeConfig 2 L) (l : {x : LatticeSite L // Coarse r x} × Fin 4) => lineHol U l.2 r l.1.1) inferInstance

lemma grid_le (r : ℕ) : grid L r ≤ (inferInstance : MeasurableSpace (LatticeConfig 2 L)) := by
  refine Measurable.comap_le (measurable_pi_lambda _ fun l => ?_)
  exact (continuous_lineHol l.2 r l.1.1).measurable

/-- A straight line changes only through the frames at its two ends. -/
lemma lineHol_gauge (g : LatticeSite L → SUN 2) (U : LatticeConfig 2 L) (ν : Fin 4) (k : ℕ) (x : LatticeSite L) :
    lineHol (gaugeTransform g U) ν k x = g x * lineHol U ν k x * (g (along x ν k))⁻¹ := by
  induction k generalizing x with
  | zero => simp [lineHol, along]
  | succ k ih =>
    rw [lineHol, ih, along_shift, lineHol]
    simp only [gaugeTransform]; group

lemma lineHol_add (U : LatticeConfig 2 L) (ν : Fin 4) (j k : ℕ) (x : LatticeSite L) :
    lineHol U ν (j + k) x = lineHol U ν j x * lineHol U ν k (along x ν j) := by
  induction j generalizing x with
  | zero => simp [lineHol, along]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by ring, lineHol, ih, along_shift, lineHol, mul_assoc]

/-- The end of a line of `r` links from a coarse site is a coarse site. -/
lemma coarse_along {r : ℕ} (hr : r ∣ L) {x : LatticeSite L} (hx : Coarse r x) (ν : Fin 4) : Coarse r (along x ν r) := fun i => by
  by_cases hi : i = ν
  · subst hi
    simp only [along, Function.update_self]
    rw [ZMod.val_add, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hr).mpr (dvd_add (hx i) ((Nat.dvd_mod_iff hr).mpr dvd_rfl))
  · simp only [along, Function.update_of_ne hi]; exact hx i

/-- What is seen at the spacing `r` does not notice the frame at a site that is not coarse. -/
lemma grid_blind {r : ℕ} (hr : r ∣ L) {z : LatticeSite L} (hz : ¬ Coarse r z) {s : Set (LatticeConfig 2 L)} (hs : MeasurableSet[grid L r] s)
    (U : LatticeConfig 2 L) : gaugeTransform (frame z) U ∈ s ↔ U ∈ s := by
  obtain ⟨T, -, rfl⟩ := hs
  have e : (fun l : {x : LatticeSite L // Coarse r x} × Fin 4 => lineHol (gaugeTransform (frame z) U) l.2 r l.1.1) = fun l => lineHol U l.2 r l.1.1 := by
    funext l
    have a1 : l.1.1 ≠ z := fun h => hz (h ▸ l.1.2)
    have a2 : along l.1.1 l.2 r ≠ z := fun h => hz (h ▸ coarse_along hr l.1.2 l.2)
    rw [lineHol_gauge, frame_ne a1, frame_ne a2, one_mul, inv_one, mul_one]
  simp only [Set.mem_preimage]
  rw [e]

/-- **The current of a plaquette whose corner is not coarse averages to zero, given everything seen at the spacing `r`.** -/
theorem condExp_plaquette_zero {r : ℕ} (hr : r ∣ L) {z : LatticeSite L} (hz : ¬ Coarse r z) :
    (wilsonLaw L β)[cur ρ σ z | grid L r] =ᵐ[wilsonLaw L β] 0 := by
  have := wilsonLaw_prob (L := L) β
  refine (ae_eq_condExp_of_forall_setIntegral_eq (grid_le r) (cfg_integrable (continuous_cur z) _) (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  have hsm : MeasurableSet s := grid_le r s hs
  have h := mean_mul_cur (β := β) (ρ := ρ) (σ := σ) z (s.indicator fun _ => 1) (fun U => by
    by_cases hU : U ∈ s
    · simp [hU, (grid_blind hr hz hs U).mpr hU]
    · simp [hU, mt (grid_blind hr hz hs U).mp hU])
  have e : ∫ U in s, cur ρ σ z U ∂(wilsonLaw L β) = ∫ U, s.indicator (fun _ => (1 : ℝ)) U * cur ρ σ z U ∂(wilsonLaw L β) := by
    rw [← integral_indicator hsm]
    congr 1; ext U
    by_cases hU : U ∈ s <;> simp [hU]
  rw [e, h]; simp

lemma line_seen {r : ℕ} {y : LatticeSite L} (hy : Coarse r y) (ν : Fin 4) : Measurable[grid L r] fun U : LatticeConfig 2 L => lineHol U ν r y :=
  fun t ht => ⟨(fun f : {x : LatticeSite L // Coarse r x} × Fin 4 → SUN 2 => f (⟨y, hy⟩, ν)) ⁻¹' t, measurable_pi_apply _ ht, rfl⟩

/-- **A coarse plaquette, whose four sides are whole lines, is seen with nothing lost.** -/
theorem carried_seen {r : ℕ} (hr : r ∣ L) {x : LatticeSite L} (hx : Coarse r x) (ρ σ : Fin 4) :
    Measurable[grid L r] fun U : LatticeConfig 2 L =>
      lineHol U ρ r x * lineHol U σ r (along x ρ r) * (lineHol U ρ r (along x σ r))⁻¹ * (lineHol U σ r x)⁻¹ := by
  exact (((line_seen hx ρ).mul (line_seen (coarse_along hr hx ρ) σ)).mul (line_seen (coarse_along hr hx σ) ρ).inv).mul (line_seen hx σ).inv

/-- Doubling the spacing sees less. -/
lemma grid_double {r : ℕ} (hr : r ∣ L) : grid L (2 * r) ≤ grid L r := by
  refine Measurable.comap_le (@measurable_pi_lambda (LatticeConfig 2 L) _ _ (grid L r) _ _ fun l => ?_)
  have hx : Coarse r l.1.1 := fun i => (dvd_mul_left r 2).trans (l.1.2 i)
  have e : (fun U : LatticeConfig 2 L => lineHol U l.2 (2 * r) l.1.1) = fun U => lineHol U l.2 r l.1.1 * lineHol U l.2 r (along l.1.1 l.2 r) := by
    funext U; rw [← lineHol_add, ← two_mul]
  rw [e]
  exact (line_seen hx l.2).mul (line_seen (coarse_along hr hx l.2) l.2)

/-! ### The twist in one fixed colour -/

/-- The current of the twist `w` in the plane `ρ, σ`, in one fixed colour, each plaquette read at its own corner. -/
def flatTwist (β : ℝ) (ρ σ : Fin 4) (w : LatticeSite L → ℝ) (U : LatticeConfig 2 L) : ℝ := β * ∑ x, w x * cur ρ σ x U

lemma continuous_flatTwist (w : LatticeSite L → ℝ) : Continuous (flatTwist β ρ σ w) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_cur x))

/-- The mean square of one plaquette's current. -/
def curSq (L : ℕ) [NeZero L] (β : ℝ) (ρ σ : Fin 4) : ℝ := ∫ U, cur ρ σ (0 : LatticeSite L) U ^ 2 ∂(wilsonLaw L β)

lemma curSq_nonneg : 0 ≤ curSq L β ρ σ := integral_nonneg fun _ => sq_nonneg _

lemma curSq_le_one : curSq L β ρ σ ≤ 1 := by
  have := wilsonLaw_prob (L := L) β
  have h : curSq L β ρ σ ≤ ∫ _U, (1 : ℝ) ∂(wilsonLaw L β) :=
    integral_mono (cfg_integrable ((continuous_cur (0 : LatticeSite L)).pow 2) _) (integrable_const _) fun U => (sq_le_one_iff_abs_le_one _).mpr (abs_c1_le _)
  simpa using h

lemma curSq_shift (x : LatticeSite L) : ∫ U, cur ρ σ x U ^ 2 ∂(wilsonLaw L β) = curSq L β ρ σ := by
  have h := R35.Block.Reflected.wilsonExpectation_configShift 2 L β x (fun U => cur ρ σ 0 U ^ 2)
  rw [curSq, wilsonLaw_mean, wilsonLaw_mean, ← h]
  congr 1; ext U
  simp only [cur, plaquetteHolonomy, configShift, latticeShift, zero_add, add_comm x]

/-- **Currents at different corners do not interact**: the variance is a sum over the sites. -/
theorem variance_flatTwist (w : LatticeSite L → ℝ) : Var[flatTwist β ρ σ w; wilsonLaw L β] = β ^ 2 * curSq L β ρ σ * ∑ x, w x ^ 2 := by
  have := wilsonLaw_prob (L := L) β
  have hmean : ∫ U, flatTwist β ρ σ w U ∂(wilsonLaw L β) = 0 := by
    unfold flatTwist
    rw [integral_const_mul, integral_finsetSum _ fun x _ => (cfg_integrable (continuous_cur x) _).const_mul _]
    rw [Finset.sum_eq_zero fun x _ => mean_mul_cur x (fun _ => w x) fun _ => rfl, mul_zero]
  rw [variance_of_integral_eq_zero (continuous_flatTwist w).aemeasurable hmean]
  have e : ∀ U, flatTwist β ρ σ w U ^ 2 = β ^ 2 * ∑ x, ∑ y, (w x * w y) * (cur ρ σ x U * cur ρ σ y U) := fun U => by
    rw [flatTwist, mul_pow, sq (∑ x, _), Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have i : ∀ x y : LatticeSite L, Integrable (fun U => (w x * w y) * (cur ρ σ x U * cur ρ σ y U)) (wilsonLaw L β) := fun x y =>
    (cfg_integrable ((continuous_cur x).mul (continuous_cur y)) _).const_mul _
  calc _ = ∫ U, β ^ 2 * ∑ x, ∑ y, (w x * w y) * (cur ρ σ x U * cur ρ σ y U) ∂(wilsonLaw L β) := by congr 1; ext U; exact e U
    _ = β ^ 2 * ∑ x, ∑ y, (w x * w y) * ∫ U, cur ρ σ x U * cur ρ σ y U ∂(wilsonLaw L β) := by
        rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i x y]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_finsetSum _ fun y _ => i x y]
        exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
    _ = β ^ 2 * ∑ x, w x ^ 2 * curSq L β ρ σ := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x (fun y _ hy => by
          rw [mean_mul_cur y (cur ρ σ x) fun U => cur_frame_ne (Ne.symm hy) U, mul_zero]) (fun h => absurd (mem_univ x) h)]
        rw [← curSq_shift x]
        congr 1
        · ring
        · congr 1; ext U; ring
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Only the coarse corners are seen. -/
theorem condExp_flatTwist {r : ℕ} (hr : r ∣ L) (w : LatticeSite L → ℝ) :
    (wilsonLaw L β)[flatTwist β ρ σ w | grid L r] =ᵐ[wilsonLaw L β]
      (wilsonLaw L β)[flatTwist β ρ σ (fun x => if Coarse r x then w x else 0) | grid L r] := by
  have := wilsonLaw_prob (L := L) β
  set v : LatticeSite L → ℝ := fun x => if Coarse r x then 0 else w x with hv
  have e : flatTwist β ρ σ w = flatTwist β ρ σ (fun x => if Coarse r x then w x else 0) + flatTwist β ρ σ v := by
    funext U
    simp only [flatTwist, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by by_cases h : Coarse r x <;> simp [hv, h]
  have hz : (wilsonLaw L β)[flatTwist β ρ σ v | grid L r] =ᵐ[wilsonLaw L β] 0 := by
    have e1 : flatTwist β ρ σ v = β • ∑ x, v x • cur ρ σ x := by
      funext U; simp [flatTwist, Finset.sum_apply]
    have h1 : (wilsonLaw L β)[∑ x, v x • cur ρ σ x | grid L r] =ᵐ[wilsonLaw L β] ∑ x, (wilsonLaw L β)[v x • cur ρ σ x | grid L r] :=
      condExp_finsetSum (fun x _ => (cfg_integrable (continuous_cur x) _).smul (v x)) _
    have h2 : ∀ x, (wilsonLaw L β)[v x • cur ρ σ x | grid L r] =ᵐ[wilsonLaw L β] 0 := fun x => by
      by_cases h : Coarse r x
      · have : v x • cur ρ σ x = 0 := by simp [hv, h]
        rw [this, condExp_zero]
      · filter_upwards [condExp_smul (μ := wilsonLaw L β) (v x) (cur ρ σ x) (grid L r), condExp_plaquette_zero (β := β) (ρ := ρ) (σ := σ) hr h] with U a b
        rw [a, Pi.smul_apply, b]; simp
    rw [e1]
    filter_upwards [condExp_smul (μ := wilsonLaw L β) β (∑ x, v x • cur ρ σ x) (grid L r), h1, ae_all_iff.mpr h2] with U a b c
    rw [a, Pi.smul_apply, b, Finset.sum_apply]
    simp [c]
  rw [e]
  filter_upwards [condExp_add (cfg_integrable (continuous_flatTwist (β := β) (ρ := ρ) (σ := σ) (fun x => if Coarse r x then w x else 0)) (wilsonLaw L β))
    (cfg_integrable (continuous_flatTwist (β := β) (ρ := ρ) (σ := σ) v) (wilsonLaw L β)) (grid L r), hz] with U a b
  rw [a, Pi.add_apply, b]; simp

lemma memLp_flat (w : LatticeSite L → ℝ) : MemLp (flatTwist β ρ σ w) 2 (wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  exact (memLp_two_iff_integrable_sq (continuous_flatTwist w).aestronglyMeasurable).mpr (cfg_integrable ((continuous_flatTwist w).pow 2) _)

/-- **What is seen at the spacing `r` is at most the variance of the coarse corners alone.** -/
theorem seen_variance_le_sum {r : ℕ} (hr : r ∣ L) (w : LatticeSite L → ℝ) :
    Var[(wilsonLaw L β)[flatTwist β ρ σ w | grid L r]; wilsonLaw L β] ≤ β ^ 2 * curSq L β ρ σ * ∑ x, if Coarse r x then w x ^ 2 else 0 := by
  have := wilsonLaw_prob (L := L) β
  rw [variance_congr (condExp_flatTwist hr w)]
  have h := integral_condVar_add_variance_condExp (grid_le (L := L) r) (memLp_flat (β := β) (ρ := ρ) (σ := σ) fun x => if Coarse r x then w x else 0)
  have h0 := condVar_integral_nonneg (μ := wilsonLaw L β) (m := grid L r) (flatTwist β ρ σ fun x => if Coarse r x then w x else 0)
  rw [variance_flatTwist] at h
  have e : ∑ x : LatticeSite L, (if Coarse r x then w x else 0) ^ 2 = ∑ x, if Coarse r x then w x ^ 2 else 0 :=
    Finset.sum_congr rfl fun x _ => by by_cases hx : Coarse r x <;> simp [hx]
  rw [e] at h
  linarith

/-- The coarse sites are the fraction `1/r⁴` of all. -/
lemma coarse_count {r : ℕ} (hr : r ∣ L) : ((univ.filter (Coarse (L := L) r)).card : ℝ) * (r : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := by
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (Nat.pos_of_ne_zero (NeZero.ne L))
  have e : univ.filter (Coarse (L := L) r) = Fintype.piFinset fun _ : Fin 4 => univ.filter fun z : ZMod L => r ∣ z.val := by
    ext x; simp [Coarse, Fintype.mem_piFinset]
  have hc : (univ.filter fun z : ZMod L => r ∣ z.val).card ≤ L / r := by
    have h := Finset.card_le_card_of_injOn (s := univ.filter fun z : ZMod L => r ∣ z.val) (t := range (L / r)) (fun z => z.val / r)
      (fun z hz => by
        have hz' : r ∣ z.val := by simpa using hz
        simpa using Nat.div_lt_div_of_lt_of_dvd hr (ZMod.val_lt z))
      (fun a ha b hb hab => by
        have ha' : r ∣ a.val := by simpa using ha
        have hb' : r ∣ b.val := by simpa using hb
        exact ZMod.val_injective L (by rw [← Nat.div_mul_cancel ha', ← Nat.div_mul_cancel hb']; exact congrArg (· * r) hab))
    simpa using h
  rw [e, Fintype.card_piFinset]
  simp only [prod_const, card_univ, Fintype.card_fin]
  have h2 : (univ.filter fun z : ZMod L => r ∣ z.val).card * r ≤ L := (Nat.mul_le_mul_right r hc).trans (Nat.div_mul_le_self L r)
  have h3 : (((univ.filter fun z : ZMod L => r ∣ z.val).card : ℝ) * r) ≤ L := by exact_mod_cast h2
  push_cast
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h3 4

/-- **Of a uniform twist in one fixed colour, at most the fraction `1/r⁴` is seen at the spacing `r`.** -/
theorem seen_variance_le {r : ℕ} (hr : r ∣ L) (a : ℝ) :
    Var[(wilsonLaw L β)[flatTwist β ρ σ (fun _ => a) | grid L r]; wilsonLaw L β] ≤ Var[flatTwist β ρ σ (fun _ : LatticeSite L => a); wilsonLaw L β] / (r : ℝ) ^ 4 := by
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hr1 : (0 : ℝ) < (r : ℝ) ^ 4 := by positivity
  refine (seen_variance_le_sum hr _).trans ?_
  rw [variance_flatTwist, le_div_iff₀ hr1, ← Finset.sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ]
  have h1 : (Fintype.card (LatticeSite L) : ℝ) = (L : ℝ) ^ 4 := by simp [LatticeSite, ZMod.card]
  rw [h1]
  have h2 : 0 ≤ β ^ 2 * curSq L β ρ σ * a ^ 2 := mul_nonneg (mul_nonneg (sq_nonneg _) curSq_nonneg) (sq_nonneg _)
  calc _ = β ^ 2 * curSq L β ρ σ * a ^ 2 * (((univ.filter (Coarse (L := L) r)).card : ℝ) * (r : ℝ) ^ 4) := by ring
    _ ≤ β ^ 2 * curSq L β ρ σ * a ^ 2 * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (coarse_count hr) h2
    _ = _ := by ring

/-- **The drop of each doubling is at most a sixteenth of the last bound**: the doubling from `2ᵏ` to `2ᵏ⁺¹` removes at most `Var / 16ᵏ`. -/
theorem flat_drop_le {k : ℕ} (hk : 2 ^ (k + 1) ∣ L) (a : ℝ) :
    drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (flatTwist β ρ σ fun _ => a) k ≤ Var[flatTwist β ρ σ (fun _ : LatticeSite L => a); wilsonLaw L β] / 16 ^ k := by
  have := wilsonLaw_prob (L := L) β
  have hk' : 2 ^ k ∣ L := (pow_dvd_pow 2 k.le_succ).trans hk
  have hle : grid L (2 ^ (k + 1)) ≤ grid L (2 ^ k) := by rw [pow_succ, mul_comm]; exact grid_double hk'
  have h := variance_step hle (grid_le _) (memLp_flat (β := β) (ρ := ρ) (σ := σ) fun _ : LatticeSite L => a)
  have h1 := seen_variance_le (β := β) (ρ := ρ) (σ := σ) hk' a
  have h2 := variance_nonneg ((wilsonLaw L β)[flatTwist β ρ σ (fun _ : LatticeSite L => a) | grid L (2 ^ (k + 1))]) (wilsonLaw L β)
  have e : ((2 ^ k : ℕ) : ℝ) ^ 4 = 16 ^ k := by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e] at h1
  unfold drop
  linarith

/-- **With the same total twist `A` through the plane on every lattice, the drop is at most `(β A)² / 16ᵏ`, whatever the size `L`.** -/
theorem flat_drop_unit_flux {k : ℕ} (hk : 2 ^ (k + 1) ∣ L) (A : ℝ) :
    drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (flatTwist β ρ σ fun _ => A / (L : ℝ) ^ 2) k ≤ (β * A) ^ 2 / 16 ^ k := by
  refine (flat_drop_le hk _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [variance_flatTwist, sum_const, nsmul_eq_mul, card_univ]
  have h1 : (Fintype.card (LatticeSite L) : ℝ) = (L : ℝ) ^ 4 := by simp [LatticeSite, ZMod.card]
  rw [h1]
  have e : β ^ 2 * curSq L β ρ σ * ((L : ℝ) ^ 4 * (A / (L : ℝ) ^ 2) ^ 2) = (β * A) ^ 2 * curSq L β ρ σ := by field_simp
  rw [e]
  exact mul_le_of_le_one_right (sq_nonneg _) curSq_le_one

end Lattice

end RH.SharedLink

end
