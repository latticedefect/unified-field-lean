import Vendor.Whole.Dec25.WeakCoupling.SharedColumn
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate

/-!
# The drops of links that share no plaquette add, so the floor of a column grows with its length

Tom, 2026-12-25: "doesn't the glue flux show that", "I thought we have this already"; "how far apart a code's words are sets how heavy its lightest coloured state is".

He was right that the pieces were here: the integral over one link (`YMIRBasin.ConcreteLink.integral_linkUpdate`), the action as a function of one link (`action_link`), the drop of one link
(`DropSquare.linkDrop_ge_sq`). This file joins them, on the full four-dimensional SU(2) lattice, at every coupling.

* `linkMean`: the mean of a function over one link, the others held. **`mean_link`**, `condExp_off`: it is the conditional mean, for the links outside any set that the function and the
  plaquettes at the link do not hold.
* **`drops_add`**: for any set `S` of links no two of which share a plaquette (`Apart`), and any current that is a sum of parts holding one link of `S` each, the drop of averaging all of `S`
  is exactly the sum of the drops of its links. Held apart by the other links, they do not feel each other.
* **`frame_sum`**, `framed_link_ge`: a colour frame that the other links carry to a link turns its current rigidly, so in any such frame the drop of one link is at least `m²/(18 + 6/β)`.
* **`columnDrop_grows`**: so the drop of a column of `n` links in one carried colour is at least `⌈n/2⌉ · m²/(18 + 6/β)`: every second link of the column. It grows with the length, where the
  common turn of `SharedColumn` levels off at `m²/8`. `columnDrop_grows_uniform`: at least `⌈n/2⌉/73` for `β ≥ 256`.

Computed on `6⁴` and `8⁴`: the drop is about `0.32 n` at weak coupling; this floor is about `0.028 n`.

What is not here: the drop at the next spacing. All of this is one step, from the finest links; the coarse links that are left do share what was averaged. So no gap follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink staple forwardStaple backwardStaple shiftBack otherDir otherDir_ne latticeShift_shiftBack)
open YMIRBasin.ConcreteLink (Link)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {d τ σ : Fin 4} {n : ℕ} {y : LatticeSite L}

/-! ### The mean over one link, the others held -/

/-- The weight of the link `l` when it is `v`, from the six plaquettes at it. -/
def linkW (β : ℝ) (l : Link L) (U : LatticeConfig 2 L) (v : SUN 2) : ℝ := Real.exp (β * ∑ j : Fin 6, c0 (staple U l.1 l.2 j * v))

/-- The mean of `G` over the link `l`, the others held. -/
def linkMean (β : ℝ) (l : Link L) (G : LatticeConfig 2 L → ℝ) (U : LatticeConfig 2 L) : ℝ :=
  (∫ v, G (updateLink U l.1 l.2 v) * linkW β l U v ∂(sunHaar 2)) / ∫ v, linkW β l U v ∂(sunHaar 2)

lemma linkW_pos (l : Link L) (U : LatticeConfig 2 L) (v : SUN 2) : 0 < linkW β l U v := Real.exp_pos _

lemma continuous_linkW (l : Link L) : Continuous fun p : LatticeConfig 2 L × SUN 2 => linkW β l p.1 p.2 :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_c0.comp (((continuous_staple l.1 l.2 j).comp continuous_fst).mul continuous_snd)))

lemma continuous_upd (l : Link L) : Continuous fun p : LatticeConfig 2 L × SUN 2 => updateLink p.1 l.1 l.2 p.2 :=
  continuous_updateLink l.1 l.2 continuous_fst continuous_snd

lemma continuous_linkW_right (l : Link L) (U : LatticeConfig 2 L) : Continuous fun v : SUN 2 => linkW β l U v :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_c0.comp (continuous_const.mul continuous_id)))

lemma continuous_upd_right (z : LatticeSite L) (ρ : Fin 4) (U : LatticeConfig 2 L) : Continuous fun v : SUN 2 => updateLink U z ρ v :=
  continuous_updateLink z ρ continuous_const continuous_id

lemma linkW_int_pos (l : Link L) (U : LatticeConfig 2 L) : 0 < ∫ v, linkW β l U v ∂(sunHaar 2) := by
  have hc : Continuous fun v : SUN 2 => β * ∑ j : Fin 6, c0 (staple U l.1 l.2 j * v) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_c0.comp (continuous_const.mul continuous_id))
  exact integral_exp_pos (integrable_sunHaar (Real.continuous_exp.comp hc))

lemma continuous_linkMean (l : Link L) {G : LatticeConfig 2 L → ℝ} (hG : Continuous G) : Continuous (linkMean β l G) := by
  have h1 : Continuous fun U : LatticeConfig 2 L => ∫ v, G (updateLink U l.1 l.2 v) * linkW β l U v ∂(sunHaar 2) := by
    have := continuous_parametric_integral_of_continuous (μ := sunHaar 2) (f := fun (U : LatticeConfig 2 L) v => G (updateLink U l.1 l.2 v) * linkW β l U v)
      ((hG.comp (continuous_upd l)).mul (continuous_linkW l)) isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have h2 : Continuous fun U : LatticeConfig 2 L => ∫ v, linkW β l U v ∂(sunHaar 2) := by
    have := continuous_parametric_integral_of_continuous (μ := sunHaar 2) (f := fun (U : LatticeConfig 2 L) v => linkW β l U v) (continuous_linkW l) isCompact_univ
    simpa only [Measure.restrict_univ] using this
  exact h1.div h2 fun U => (linkW_int_pos l U).ne'

lemma updateLink_comm {l l' : Link L} (h : l ≠ l') (U : LatticeConfig 2 L) (v w : SUN 2) :
    updateLink (updateLink U l'.1 l'.2 w) l.1 l.2 v = updateLink (updateLink U l.1 l.2 v) l'.1 l'.2 w := by
  funext z μ
  by_cases h1 : z = l.1 ∧ μ = l.2
  · have h2 : ¬(z = l'.1 ∧ μ = l'.2) := fun hc => h (Prod.ext (h1.1.symm.trans hc.1) (h1.2.symm.trans hc.2))
    rw [updateLink_of_ne _ w h2, h1.1, h1.2, updateLink_same, updateLink_same]
  · by_cases h2 : z = l'.1 ∧ μ = l'.2
    · rw [updateLink_of_ne _ v h1, h2.1, h2.2, updateLink_same, updateLink_same]
    · rw [updateLink_of_ne _ v h1, updateLink_of_ne _ w h2, updateLink_of_ne _ w h2, updateLink_of_ne _ v h1]

/-- The mean over a link does not see the link. -/
lemma linkMean_self (hL : 2 ≤ L) (l : Link L) (G : LatticeConfig 2 L → ℝ) (U : LatticeConfig 2 L) (w : SUN 2) :
    linkMean β l G (updateLink U l.1 l.2 w) = linkMean β l G U := by
  simp only [linkMean, linkW, updateLink_twice, staple_update hL]

/-- Nor a link that neither the function nor the plaquettes at the link hold. -/
lemma linkMean_other {l l' : Link L} (h : l ≠ l') {G : LatticeConfig 2 L → ℝ} (hG : ∀ U v, G (updateLink U l'.1 l'.2 v) = G U)
    (hW : ∀ (U : LatticeConfig 2 L) v, staple (updateLink U l'.1 l'.2 v) l.1 l.2 = staple U l.1 l.2) (U : LatticeConfig 2 L) (w : SUN 2) :
    linkMean β l G (updateLink U l'.1 l'.2 w) = linkMean β l G U := by
  simp only [linkMean, linkW, hW, updateLink_comm h, hG]

/-- **A bounded function that does not see the link has the same mean against `G` and against the mean of `G` over the link.** -/
theorem mean_link (hL : 2 ≤ L) (l : Link L) {χ G : LatticeConfig 2 L → ℝ} (hχm : Measurable χ) {c : ℝ} (hχb : ∀ U, |χ U| ≤ c)
    (hχ : ∀ U v, χ (updateLink U l.1 l.2 v) = χ U) (hG : Continuous G) :
    ∫ U, χ U * G U ∂(wilsonLaw L β) = ∫ U, χ U * linkMean β l G U ∂(wilsonLaw L β) := by
  have cE : Continuous fun U : LatticeConfig 2 L => Real.exp (-wilsonAction 2 L β U) := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hi : ∀ {F : LatticeConfig 2 L → ℝ}, Continuous F → Integrable (fun U => χ U * F U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) := fun {F} hF => by
    have h := (cfg_integrable (hF.mul cE) (latticeHaar 2 L)).bdd_mul hχm.aestronglyMeasurable (Eventually.of_forall hχb)
    refine h.congr (Eventually.of_forall fun U => ?_)
    simp only [Pi.mul_apply]; ring
  rw [wilsonLaw_mean, wilsonLaw_mean, wilsonExpectation, wilsonExpectation]
  congr 1
  rw [YMIRBasin.ConcreteLink.integral_linkUpdate _ (hi hG) l.1 l.2, YMIRBasin.ConcreteLink.integral_linkUpdate _ (hi (continuous_linkMean l hG)) l.1 l.2]
  congr 1; ext U
  obtain ⟨C, hC⟩ := action_link hL β U l.1 l.2
  have e : ∀ v, Real.exp (-wilsonAction 2 L β (updateLink U l.1 l.2 v)) = Real.exp C * linkW β l U v := fun v => by rw [hC, Real.exp_add]; rfl
  show ∫ v, χ (updateLink U l.1 l.2 v) * G (updateLink U l.1 l.2 v) * Real.exp (-wilsonAction 2 L β (updateLink U l.1 l.2 v)) ∂(sunHaar 2) =
    ∫ v, χ (updateLink U l.1 l.2 v) * linkMean β l G (updateLink U l.1 l.2 v) * Real.exp (-wilsonAction 2 L β (updateLink U l.1 l.2 v)) ∂(sunHaar 2)
  simp only [hχ, linkMean_self hL, e]
  have a1 : ∀ v, χ U * G (updateLink U l.1 l.2 v) * (Real.exp C * linkW β l U v) = χ U * Real.exp C * (G (updateLink U l.1 l.2 v) * linkW β l U v) := fun v => by ring
  have a2 : ∀ v, χ U * linkMean β l G U * (Real.exp C * linkW β l U v) = χ U * Real.exp C * linkMean β l G U * linkW β l U v := fun v => by ring
  simp only [a1, a2]
  rw [integral_const_mul, integral_const_mul, linkMean]
  have := (linkW_int_pos (β := β) l U).ne'
  field_simp

/-! ### What the other links show -/

/-- The configuration with the links of `S` set to one. -/
def fill (S : Finset (Link L)) (U : LatticeConfig 2 L) : LatticeConfig 2 L := fun z μ => if (z, μ) ∈ S then 1 else U z μ

lemma fill_eq {S : Finset (Link L)} {G : LatticeConfig 2 L → ℝ} (h : ∀ l ∈ S, ∀ U v, G (updateLink U l.1 l.2 v) = G U) (U : LatticeConfig 2 L) : G (fill S U) = G U := by
  classical
  suffices H : ∀ T : Finset (Link L), T ⊆ S → G (fill T U) = G U from H S subset_rfl
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; congr 1
  | insert l T hl ih =>
    intro hT
    have e : fill (insert l T) U = updateLink (fill T U) l.1 l.2 1 := by
      funext z μ
      by_cases h1 : z = l.1 ∧ μ = l.2
      · rw [h1.1, h1.2, updateLink_same]; simp [fill]
      · rw [updateLink_of_ne _ _ h1]
        have : (z, μ) ≠ l := fun hc => h1 ⟨by rw [← hc], by rw [← hc]⟩
        simp [fill, this]
    rw [e, h l (hT (Finset.mem_insert_self l T)), ih fun x hx => hT (Finset.mem_insert_of_mem hx)]

/-- A continuous function that does not see the links of `S` is a function of the others. -/
lemma measurable_off {S : Finset (Link L)} {G : LatticeConfig 2 L → ℝ} (hG : Continuous G) (h : ∀ l ∈ S, ∀ U v, G (updateLink U l.1 l.2 v) = G U) :
    StronglyMeasurable[off (S : Set (Link L))] G := by
  have hf : Measurable[off (S : Set (Link L)), MeasurableSpace.pi] (fill S) := by
    refine @measurable_pi_lambda _ _ _ (off (S : Set (Link L))) _ _ fun z => @measurable_pi_lambda _ _ _ (off (S : Set (Link L))) _ _ fun μ => ?_
    by_cases hz : (z, μ) ∈ S
    · simp only [fill, if_pos hz]; exact measurable_const
    · simp only [fill, if_neg hz]; exact off_link (by simpa using hz)
  have e : G = G ∘ fill S := funext fun U => (fill_eq h U).symm
  rw [e]
  exact (hG.measurable.comp hf).stronglyMeasurable

/-- **Given the links outside `S`, the mean of a function of one link of `S` is its mean over that link.** -/
theorem condExp_off (hL : 2 ≤ L) {S : Finset (Link L)} {l : Link L} (hl : l ∈ S) {G : LatticeConfig 2 L → ℝ} (hG : Continuous G)
    (h : ∀ l' ∈ S, ∀ U v, linkMean β l G (updateLink U l'.1 l'.2 v) = linkMean β l G U) :
    (wilsonLaw L β)[G | off (S : Set (Link L))] =ᵐ[wilsonLaw L β] linkMean β l G := by
  have := wilsonLaw_prob (L := L) β
  have cM := continuous_linkMean (β := β) l hG
  refine (ae_eq_condExp_of_forall_setIntegral_eq (off_le _) (ic hG) (fun _ _ _ => (ic cM).integrableOn) (fun s hs _ => ?_) (measurable_off cM h).aestronglyMeasurable).symm
  have hb := off_blind (S := (S : Set (Link L))) (z := l.1) (ρ := l.2) (by simpa using hl) s hs
  have hsm : MeasurableSet s := off_le _ s hs
  have e : ∀ F : LatticeConfig 2 L → ℝ, ∫ U in s, F U ∂(wilsonLaw L β) = ∫ U, s.indicator (fun _ => (1 : ℝ)) U * F U ∂(wilsonLaw L β) := fun F => by
    rw [← integral_indicator hsm]; congr 1; ext U
    by_cases hU : U ∈ s <;> simp [hU]
  rw [e, e]
  refine (mean_link hL l (measurable_const.indicator hsm) (c := 1) (fun U => by by_cases hU : U ∈ s <;> simp [hU]) (fun U v => ?_) hG).symm
  by_cases hU : U ∈ s
  · simp [hU, (hb U v).mpr hU]
  · simp [hU, mt (hb U v).mp hU]

/-! ### The drops add -/

/-- Links that share no plaquette: the plaquettes at one do not hold another. -/
def Apart (S : Finset (Link L)) : Prop := ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → ∀ (U : LatticeConfig 2 L) v, staple (updateLink U l'.1 l'.2 v) l.1 l.2 = staple U l.1 l.2

/-- **The drops of links that share no plaquette add.** `Y l` is a part of the current that holds the link `l` of `S` and no other, `R` the part that holds none. -/
theorem drops_add (hL : 2 ≤ L) {S : Finset (Link L)} (hS : Apart S) {Y : Link L → LatticeConfig 2 L → ℝ} {R : LatticeConfig 2 L → ℝ} (cY : ∀ l, Continuous (Y l)) (cR : Continuous R)
    (hY : ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → ∀ U v, Y l (updateLink U l'.1 l'.2 v) = Y l U) (hR : ∀ l ∈ S, ∀ U v, R (updateLink U l.1 l.2 v) = R U) :
    ∫ U, (Var[fun U => ∑ l ∈ S, Y l U + R U; wilsonLaw L β | off (S : Set (Link L))]) U ∂(wilsonLaw L β) =
      ∑ l ∈ S, ∫ U, (Var[Y l; wilsonLaw L β | off ({l} : Set (Link L))]) U ∂(wilsonLaw L β) := by
  classical
  have := wilsonLaw_prob (L := L) β
  set μ := wilsonLaw L β with hμ
  set M : Link L → LatticeConfig 2 L → ℝ := fun l => linkMean β l (Y l) with hM
  have cM : ∀ l, Continuous (M l) := fun l => continuous_linkMean l (cY l)
  have bM : ∀ l ∈ S, ∀ l' ∈ S, ∀ U v, M l (updateLink U l'.1 l'.2 v) = M l U := fun l hl l' hl' U v => by
    by_cases e : l = l'
    · subst e; exact linkMean_self hL l _ U v
    · exact linkMean_other e (hY l hl l' hl' e) (hS l hl l' hl' e) U v
  have e1 : ∀ l ∈ S, μ[Y l | off (S : Set (Link L))] =ᵐ[μ] M l := fun l hl => condExp_off hL hl (cY l) (bM l hl)
  have e2 : ∀ l, μ[Y l | off ({l} : Set (Link L))] =ᵐ[μ] M l := fun l => by
    have h := condExp_off (β := β) hL (S := {l}) (Finset.mem_singleton_self l) (cY l) (fun l' hl' U v => by rw [Finset.mem_singleton] at hl'; subst hl'; exact linkMean_self hL _ _ U v)
    simpa only [Finset.coe_singleton] using h
  have cX : Continuous fun U => ∑ l ∈ S, Y l U + R U := (continuous_finsetSum _ fun l _ => cY l).add cR
  have eX : μ[fun U => ∑ l ∈ S, Y l U + R U | off (S : Set (Link L))] =ᵐ[μ] fun U => ∑ l ∈ S, M l U + R U := by
    have h1 : μ[∑ l ∈ S, Y l + R | off (S : Set (Link L))] =ᵐ[μ] μ[∑ l ∈ S, Y l | off (S : Set (Link L))] + μ[R | off (S : Set (Link L))] :=
      condExp_add (integrable_finsetSum' _ fun l _ => ic (cY l)) (ic cR) _
    have h2 : μ[∑ l ∈ S, Y l | off (S : Set (Link L))] =ᵐ[μ] ∑ l ∈ S, μ[Y l | off (S : Set (Link L))] := condExp_finsetSum (fun l _ => ic (cY l)) _
    have h3 : μ[R | off (S : Set (Link L))] = R := condExp_of_stronglyMeasurable (off_le _) (measurable_off cR hR) (ic cR)
    have h4 : ∀ᵐ U ∂μ, ∀ l ∈ S, (μ[Y l | off (S : Set (Link L))]) U = M l U := (ae_ball_iff S.countable_toSet).mpr fun l hl => e1 l hl
    have h0 : (fun U => ∑ l ∈ S, Y l U + R U) = ∑ l ∈ S, Y l + R := by funext U; simp [Finset.sum_apply]
    rw [h0]
    filter_upwards [h1, h2, h4] with U u1 u2 u4
    rw [u1, Pi.add_apply, u2, h3, Finset.sum_apply, Finset.sum_congr rfl u4]
  set D : Link L → LatticeConfig 2 L → ℝ := fun l U => Y l U - M l U with hD
  have cD : ∀ l, Continuous (D l) := fun l => (cY l).sub (cM l)
  have cross : ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → ∫ U, D l U * D l' U ∂μ = 0 := fun l hl l' hl' hne => by
    obtain ⟨c, hc⟩ := (isCompact_range (cD l')).isBounded.exists_norm_le
    have h := mean_link (β := β) hL l (χ := D l') (cD l').measurable (c := c) (fun U => hc _ ⟨U, rfl⟩)
      (fun U v => by simp only [hD, hY l' hl' l hl hne.symm, bM l' hl' l hl]) (cY l)
    have i1 : Integrable (fun U => D l' U * Y l U) μ := ic ((cD l').mul (cY l))
    have i2 : Integrable (fun U => D l' U * M l U) μ := ic ((cD l').mul (cM l))
    calc ∫ U, D l U * D l' U ∂μ = ∫ U, (D l' U * Y l U - D l' U * M l U) ∂μ := by congr 1; ext U; simp only [hD]; ring
      _ = 0 := by rw [integral_sub i1 i2, h, sub_self]
  have hsq : ∀ l, ∫ U, (Var[Y l; μ | off ({l} : Set (Link L))]) U ∂μ = ∫ U, D l U * D l U ∂μ := fun l => by
    rw [integral_condVar_eq (off_le _)]
    refine integral_congr_ae ?_
    filter_upwards [e2 l] with U hU
    rw [hU, sq]
  rw [integral_condVar_eq (off_le _)]
  have e3 : ∫ U, ((fun U => ∑ l ∈ S, Y l U + R U) U - (μ[fun U => ∑ l ∈ S, Y l U + R U | off (S : Set (Link L))]) U) ^ 2 ∂μ = ∫ U, ∑ l ∈ S, ∑ l' ∈ S, D l U * D l' U ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [eX] with U hU
    rw [hU]
    have : ∑ l ∈ S, Y l U + R U - (∑ l ∈ S, M l U + R U) = ∑ l ∈ S, D l U := by simp only [hD, Finset.sum_sub_distrib]; ring
    simp only [this]
    rw [sq, Finset.sum_mul_sum]
  have ii : ∀ l l', Integrable (fun U => D l U * D l' U) μ := fun l l' => ic ((cD l).mul (cD l'))
  rw [e3, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => ii l l']
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_finsetSum _ fun l' _ => ii l l', Finset.sum_eq_single l (fun l' hl' hne => cross l hl l' hl' hne.symm) (fun hc => absurd hl hc), hsq]

/-! ### One link, in a colour frame that the other links carry to it -/

lemma var_link (hL : 2 ≤ L) (l : Link L) {G : LatticeConfig 2 L → ℝ} (hG : Continuous G) :
    ∫ U, (Var[G; wilsonLaw L β | off ({l} : Set (Link L))]) U ∂(wilsonLaw L β) = ∫ U, (G U - linkMean β l G U) ^ 2 ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have h := condExp_off (β := β) hL (S := {l}) (Finset.mem_singleton_self l) hG (fun l' hl' U v => by
    rw [Finset.mem_singleton] at hl'; subst hl'; exact linkMean_self hL _ _ U v)
  rw [Finset.coe_singleton] at h
  rw [integral_condVar_eq (off_le _)]
  refine integral_congr_ae ?_
  filter_upwards [h] with U hU
  rw [hU]

lemma cv_frame (W Q : SUN 2) (a : Fin 3) : cv a (W * Q * W⁻¹) = ∑ b, cv b Q * cv a (W * unit b * W⁻¹) := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> colours <;> ring

/-- The twist current of one link in the plane of `d` and its `k`-th other direction, colour `a`, carried by `W`. -/
def fc (W : LatticeConfig 2 L → SUN 2) (d : Fin 4) (k a : Fin 3) (z : LatticeSite L) (U : LatticeConfig 2 L) : ℝ :=
  cv a (W U * pf d z k U * (W U)⁻¹) - cv a (W U * pb d z k U * (W U)⁻¹)

lemma continuous_fc {W : LatticeConfig 2 L → SUN 2} (hW : Continuous W) (k a : Fin 3) (z : LatticeSite L) : Continuous (fc W d k a z) :=
  ((continuous_cv a).comp ((hW.mul (continuous_pf z k)).mul hW.inv)).sub ((continuous_cv a).comp ((hW.mul (continuous_pb z k)).mul hW.inv))

lemma fc_ad (W : LatticeConfig 2 L → SUN 2) (k a : Fin 3) (z : LatticeSite L) (U : LatticeConfig 2 L) :
    fc W d k a z U = ad (W U) (fun b => cv b (pf d z k U) - cv b (pb d z k U)) a := by
  rw [fc, cv_frame, cv_frame, ad, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma tws_eq (k b : Fin 3) (z : LatticeSite L) (U : LatticeConfig 2 L) : tws (cv b) z d (otherDir d k) U = cv b (pf d z k U) - cv b (pb d z k U) := lf_wB _ _ _ _ _

/-- **The colour frame does not matter to the three colours together**: a frame that the other links carry to the link turns the current rigidly. -/
theorem frame_sum (hL : 2 ≤ L) {W : LatticeConfig 2 L → SUN 2} (hW : Continuous W) (k : Fin 3) (z : LatticeSite L) (hb : ∀ U v, W (updateLink U z d v) = W U) :
    ∑ a, ∫ U, (Var[fc W d k a z; wilsonLaw L β | off ({(z, d)} : Set (Link L))]) U ∂(wilsonLaw L β) =
      ∑ a, ∫ U, (Var[tws (cv a) z d (otherDir d k); wilsonLaw L β | off ({(z, d)} : Set (Link L))]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set B : Fin 3 → LatticeConfig 2 L → ℝ := fun b => tws (cv b) z d (otherDir d k) with hB
  have cB : ∀ b, Continuous (B b) := fun b => continuous_lf8 (continuous_cv b) wB z d _
  have cF : ∀ a, Continuous (fc W d k a z) := fun a => continuous_fc hW k a z
  have e0 : ∀ a U, fc W d k a z U = ad (W U) (fun b => B b U) a := fun a U => by
    rw [fc_ad]; congr 1; funext b; exact (tws_eq k b z U).symm
  have e1 : ∀ a U, linkMean β (z, d) (fc W d k a z) U = ad (W U) (fun b => linkMean β (z, d) (B b) U) a := fun a U => by
    have hc : ∀ b, Continuous fun v : SUN 2 => B b (updateLink U z d v) * linkW β (z, d) U v := fun b =>
      ((cB b).comp (continuous_upd_right z d U)).mul (continuous_linkW_right (z, d) U)
    have hi : ∀ b, Integrable (fun v : SUN 2 => cv a (W U * unit b * (W U)⁻¹) * (B b (updateLink U z d v) * linkW β (z, d) U v)) (sunHaar 2) := fun b => (integrable_sunHaar (hc b)).const_mul _
    have e2 : ∀ v, fc W d k a z (updateLink U z d v) * linkW β (z, d) U v = ∑ b, cv a (W U * unit b * (W U)⁻¹) * (B b (updateLink U z d v) * linkW β (z, d) U v) := fun v => by
      rw [e0, hb, ad, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    simp only [linkMean, e2]
    rw [integral_finsetSum _ fun b _ => hi b, ad, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]; ring
  rw [Finset.sum_congr rfl fun a _ => var_link (β := β) hL (z, d) (cF a), Finset.sum_congr rfl fun a _ => var_link (β := β) hL (z, d) (cB a)]
  have i1 : ∀ a, Integrable (fun U => (fc W d k a z U - linkMean β (z, d) (fc W d k a z) U) ^ 2) (wilsonLaw L β) := fun a => ic (((cF a).sub (continuous_linkMean _ (cF a))).pow 2)
  have i2 : ∀ a, Integrable (fun U => (B a U - linkMean β (z, d) (B a) U) ^ 2) (wilsonLaw L β) := fun a => ic (((cB a).sub (continuous_linkMean _ (cB a))).pow 2)
  rw [← integral_finsetSum _ fun a _ => i1 a]
  refine Eq.trans ?_ (integral_finsetSum _ fun a _ => i2 a)
  congr 1; ext U
  have e3 : ∀ a, fc W d k a z U - linkMean β (z, d) (fc W d k a z) U = ad (W U) (fun b => B b U - linkMean β (z, d) (B b) U) a := fun a => by
    rw [e0, e1]; simp only [ad, sub_mul, Finset.sum_sub_distrib]
  simp only [e3]
  exact ad_norm _ _

/-- The rotation of all the frames, for any current. -/
lemma var_turn (S : Set (Link L)) {G G' : LatticeConfig 2 L → ℝ} (hG : Continuous G) (hG' : Continuous G') (h : ∀ U, G (gaugeTransform (fun _ => turn) U) = G' U) :
    ∫ U, (Var[G'; wilsonLaw L β | off S]) U ∂(wilsonLaw L β) ≤ ∫ U, (Var[G; wilsonLaw L β | off S]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set T : LatticeConfig 2 L → LatticeConfig 2 L := gaugeTransform fun _ => turn with hT
  have hTp : MeasurePreserving T (wilsonLaw L β) (wilsonLaw L β) :=
    tilted_preserving (measurePreserving_gaugeTransform 2 L _) (wilsonAction_continuous 2 L β).neg.measurable fun U => by simp only [wilsonAction_gaugeTransform]
  set g := (wilsonLaw L β)[G | off S] with hg
  have mg : MemLp g 2 (wilsonLaw L β) := (memLp_cfg hG).condExp one_le_two
  have sg : StronglyMeasurable[off S] (g ∘ T) := stronglyMeasurable_condExp.comp_measurable (off_turn S)
  refine (condVar_le_of_fit (off_le S) (memLp_cfg hG') (mg.comp_measurePreserving hTp) sg).trans ?_
  rw [integral_condVar_eq (off_le S)]
  have h1 : ∫ U, (G' U - (g ∘ T) U) ^ 2 ∂(wilsonLaw L β) = ∫ U, (fun V => (G V - g V) ^ 2) (T U) ∂(wilsonLaw L β) := by
    congr 1; ext U; simp only [Function.comp, ← h, hT]
  rw [h1, wilsonLaw_mean, wilsonExpectation_gaugeTransform 2 L β (fun _ => turn) (fun V => (G V - g V) ^ 2), ← wilsonLaw_mean]

/-- **One link in any carried frame has the drop of one link.** -/
theorem framed_link_ge (hL : 2 ≤ L) (hβ : 0 < β) {W : LatticeConfig 2 L → SUN 2} (hW : Continuous W) (hT : ∀ U, W (gaugeTransform (fun _ => turn) U) = turn * W U * turn⁻¹)
    (k : Fin 3) (z : LatticeSite L) (hb : ∀ U v, W (updateLink U z d v) = W U) :
    meanFull L β 0 0 1 ^ 2 / (18 + 6 / β) ≤ β ^ 2 * ∫ U, (Var[fc W d k 0 z; wilsonLaw L β | off ({(z, d)} : Set (Link L))]) U ∂(wilsonLaw L β) := by
  set σ := otherDir d k with hσ
  have hk : σ ≠ d := otherDir_ne d k
  have hs := frame_sum (β := β) hL hW k z hb
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
  have g : ∀ a b : Fin 3, (∀ Q, cv a (turn * Q * turn⁻¹) = cv b Q) → ∀ U, fc W d k a z (gaugeTransform (fun _ => turn) U) = fc W d k b z U := fun a b h U => by
    have e2 : pf d z k (gaugeTransform (fun _ => turn) U) = turn * pf d z k U * turn⁻¹ := by unfold pf forwardStaple gaugeTransform; group
    have e3 : pb d z k (gaugeTransform (fun _ => turn) U) = turn * pb d z k U * turn⁻¹ := by unfold pb backwardStaple gaugeTransform; group
    have g : ∀ W Q : SUN 2, turn * W * turn⁻¹ * (turn * Q * turn⁻¹) * (turn * W * turn⁻¹)⁻¹ = turn * (W * Q * W⁻¹) * turn⁻¹ := fun W Q => by group
    rw [fc, hT, e2, e3, g, g, h, h, fc]
  have f1 := var_turn (β := β) ({(z, d)} : Set (Link L)) (continuous_fc hW k 0 z) (continuous_fc hW k 1 z) (g 0 1 turn_c1)
  have f2 := var_turn (β := β) ({(z, d)} : Set (Link L)) (continuous_fc hW k 1 z) (continuous_fc hW k 2 z) (g 1 2 turn_c2)
  have b1 : ∫ U, (Var[tws (cv 0) z d σ; wilsonLaw L β | off ({(z, d)} : Set (Link L))]) U ∂(wilsonLaw L β) ≤ ∫ U, (Var[tws (cv 2) z d σ; wilsonLaw L β | off ({(z, d)} : Set (Link L))]) U ∂(wilsonLaw L β) :=
    var_turn_le (x := z) (ρ := d) (σ := σ) continuous_c3 continuous_c1 turn_c3
  have b2 : ∫ U, (Var[tws (cv 2) z d σ; wilsonLaw L β | off ({(z, d)} : Set (Link L))]) U ∂(wilsonLaw L β) ≤ ∫ U, (Var[tws (cv 1) z d σ; wilsonLaw L β | off ({(z, d)} : Set (Link L))]) U ∂(wilsonLaw L β) :=
    var_turn_le (x := z) (ρ := d) (σ := σ) continuous_c2 continuous_c3 turn_c2
  have hd : linkDrop β z d σ = β ^ 2 * ∫ U, (Var[tws (cv 0) z d σ; wilsonLaw L β | off ({(z, d)} : Set (Link L))]) U ∂(wilsonLaw L β) := linkDrop_eq
  have h0 := linkDrop_ge_sq (x := z) hL hk hβ
  rw [meanFull_eq β z hk.symm, hd] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β))
  linarith

/-! ### The column -/

lemma staple_far {z z' : LatticeSite L} (h1 : ∀ k, latticeShift z (otherDir d k) ≠ z') (h2 : ∀ k, shiftBack z (otherDir d k) ≠ z') (U : LatticeConfig 2 L) (v : SUN 2) :
    staple (updateLink U z' d v) z d = staple U z d := by
  have hf : ∀ k, forwardStaple (updateLink U z' d v) z d (otherDir d k) = forwardStaple U z d (otherDir d k) := fun k => by
    unfold forwardStaple
    rw [updateLink_of_ne U _ (fun hc => otherDir_ne d k hc.2), updateLink_of_ne U _ (fun hc => h1 k hc.1), updateLink_of_ne U _ (fun hc => otherDir_ne d k hc.2)]
  have hb : ∀ k, backwardStaple (updateLink U z' d v) z d (otherDir d k) = backwardStaple U z d (otherDir d k) := fun k => by
    unfold backwardStaple
    rw [updateLink_of_ne U _ (fun hc => otherDir_ne d k hc.2), updateLink_of_ne U _ (fun hc => h2 k hc.1), updateLink_of_ne U _ (fun hc => otherDir_ne d k hc.2)]
  simp only [staple, hf, hb]

/-- The colour frame carried to the height `t`. -/
def carry (y : LatticeSite L) (τ : Fin 4) (t : ℕ) (U : LatticeConfig 2 L) : SUN 2 := lineHol U τ t y

lemma fc_far (hL : 2 ≤ L) (hτ : τ ≠ d) (hn : n < L) {k : Fin 3} (hk : otherDir d k ≠ τ) {t s : ℕ} (ht : t < n) (hs : s < n) (hts : t ≠ s) (a : Fin 3) (U : LatticeConfig 2 L) (v : SUN 2) :
    fc (carry y τ t) d k a (colSite y τ d t) (updateLink U (colSite y τ d s) d v) = fc (carry y τ t) d k a (colSite y τ d t) U := by
  have hkd := otherDir_ne d k
  have it := inCol_site (y := y) hτ hn.le ht
  have is := inCol_site (y := y) hτ hn.le hs
  have n1 : colSite y τ d t ≠ colSite y τ d s := fun hc => hts (by
    rw [← colT_site (y := y) hτ (lt_trans ht hn), hc, colT_site hτ (lt_trans hs hn)])
  have n2 : latticeShift (colSite y τ d t) (otherDir d k) ≠ colSite y τ d s := fun hc => hk ((nb_iff hL hτ hn it hkd).mp (hc ▸ is)).1
  have n3 : shiftBack (colSite y τ d t) (otherDir d k) ≠ colSite y τ d s := fun hc => by
    have hc' : latticeShift (colSite y τ d s) (otherDir d k) = colSite y τ d t := by rw [← hc, latticeShift_shiftBack]
    exact hk ((nb_iff hL hτ hn is hkd).mp (hc' ▸ it)).1
  have e1 : carry y τ t (updateLink U (colSite y τ d s) d v) = carry y τ t U := lineHol_update U v τ t y fun _ _ hc => hτ hc.2
  have e2 : pf d (colSite y τ d t) k (updateLink U (colSite y τ d s) d v) = pf d (colSite y τ d t) k U := by
    unfold pf forwardStaple
    rw [updateLink_of_ne U _ (fun hc => hkd hc.2), updateLink_of_ne U _ (fun hc => n2 hc.1), updateLink_of_ne U _ (fun hc => hkd hc.2), updateLink_of_ne U _ (fun hc => n1 hc.1)]
  have e3 : pb d (colSite y τ d t) k (updateLink U (colSite y τ d s) d v) = pb d (colSite y τ d t) k U := by
    unfold pb backwardStaple
    rw [updateLink_of_ne U _ (fun hc => hkd hc.2), updateLink_of_ne U _ (fun hc => n3 hc.1), updateLink_of_ne U _ (fun hc => hkd hc.2), updateLink_of_ne U _ (fun hc => n1 hc.1)]
  rw [fc, e1, e2, e3, fc]

/-- Every second link of the column. -/
def evens (y : LatticeSite L) (τ d : Fin 4) (n : ℕ) : Finset (Link L) := (range ((n + 1) / 2)).image fun i => (colSite y τ d (2 * i), d)

/-- Every second link: no two share a plaquette. -/
lemma evens_apart (hL : 2 ≤ L) (hτ : τ ≠ d) (hn : n < L) : Apart (evens y τ d n) := by
  intro l hl l' hl' hne U v
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl'
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hij : i ≠ j := fun h => hne (by rw [h])
  have it := inCol_site (y := y) hτ hn.le (show 2 * i < n by omega)
  have is := inCol_site (y := y) hτ hn.le (show 2 * j < n by omega)
  have far : ∀ {t s : ℕ}, t < n → s < n → ∀ k, latticeShift (colSite y τ d t) (otherDir d k) = colSite y τ d s → s = t + 1 := fun {t s} ht hs k hc => by
    have h1 := (nb_iff hL hτ hn (inCol_site (y := y) hτ hn.le ht) (otherDir_ne d k)).mp (hc ▸ inCol_site hτ hn.le hs)
    rw [colT_site hτ (lt_trans ht hn)] at h1
    rw [h1.1, step_up _ hτ] at hc
    rw [← colT_site (y := y) hτ (lt_trans hs hn), ← hc, colT_site hτ (lt_trans h1.2 hn)]
  refine staple_far (fun k hc => ?_) (fun k hc => ?_) U v
  · have := far (by omega) (by omega) k hc; omega
  · have hc0 : shiftBack (colSite y τ d (2 * i)) (otherDir d k) = colSite y τ d (2 * j) := hc
    have hc' : latticeShift (colSite y τ d (2 * j)) (otherDir d k) = colSite y τ d (2 * i) := by rw [← hc0, latticeShift_shiftBack]
    have := far (by omega) (by omega) k hc'; omega

/-- **The floor of a column grows with its length**: at least `⌈n/2⌉ · m²/(18 + 6/β)`, for every length `n < L`, every `β > 0` and every size of lattice. -/
theorem columnDrop_grows (hL : 2 ≤ L) (hτ : τ ≠ d) (hn : n < L) (hβ : 0 < β) {k : Fin 3} (hk : otherDir d k ≠ τ) :
    (((n + 1) / 2 : ℕ) : ℝ) * (meanFull L β 0 0 1 ^ 2 / (18 + 6 / β)) ≤ columnDrop β y τ d k n := by
  classical
  have := wilsonLaw_prob (L := L) β
  set S := evens y τ d n with hS
  set Ev : Finset ℕ := (range ((n + 1) / 2)).image fun i => 2 * i with hEv
  have hsub : Ev ⊆ range n := fun t ht => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have := mem_range.mp hi; exact mem_range.mpr (by omega)
  set Y : Link L → LatticeConfig 2 L → ℝ := fun l => fc (carry y τ (colT y τ l.1)) d k 0 l.1 with hY
  set R : LatticeConfig 2 L → ℝ := fun U => ∑ t ∈ range n \ Ev, fc (carry y τ t) d k 0 (colSite y τ d t) U with hR
  have cW : ∀ t, Continuous (carry (L := L) y τ t) := fun t => continuous_lineHol τ t y
  have inj : ∀ i ∈ range ((n + 1) / 2), ∀ j ∈ range ((n + 1) / 2), ((colSite y τ d (2 * i), d) : Link L) = (colSite y τ d (2 * j), d) → i = j := fun i hi j hj h => by
    have h1 := congrArg (fun l : Link L => colT y τ l.1) h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    simp only at h1
    rw [colT_site hτ (by omega), colT_site hτ (by omega)] at h1; omega
  have hX : colCur c1 y τ d k n = fun U => ∑ l ∈ S, Y l U + R U := by
    funext U
    have e1 : ∑ l ∈ S, Y l U = ∑ t ∈ Ev, fc (carry y τ t) d k 0 (colSite y τ d t) U := by
      rw [hS, evens, Finset.sum_image inj, hEv, Finset.sum_image fun i _ j _ h => by simpa using h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      simp only [hY]; rw [colT_site hτ (by omega)]
    rw [e1, hR, add_comm, Finset.sum_sdiff hsub]; rfl
  have key := drops_add (β := β) hL (evens_apart (y := y) hL hτ hn) (Y := Y) (R := R) (fun l => continuous_fc (cW _) k 0 l.1) (continuous_finsetSum _ fun t _ => continuous_fc (cW t) k 0 _)
    (fun l hl l' hl' hne U v => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl'
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have hij : i ≠ j := fun h => hne (by rw [h])
      simp only [hY]; rw [colT_site hτ (by omega)]
      exact fc_far hL hτ hn hk (by omega) (by omega) (by omega) 0 U v)
    (fun l hl U v => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
      have hi' := mem_range.mp hi
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_sdiff.mp ht
      exact fc_far hL hτ hn hk (mem_range.mp ht'.1) (by omega) (fun h => ht'.2 (Finset.mem_image.mpr ⟨i, hi, h.symm⟩)) 0 U v)
  -- averaging the whole column removes at least what averaging every second link removes
  have cX : Continuous (colCur (L := L) c1 y τ d k n) := continuous_colCur continuous_c1 k
  have hle : off (colLinks y τ d n) ≤ off (S : Set (Link L)) := by
    refine Measurable.comap_le (@measurable_pi_lambda _ _ _ (off (S : Set (Link L))) _ _ fun l => off_link fun hc => l.2 ?_)
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp (show l.1 ∈ evens y τ d n from hc)
    have := mem_range.mp hi
    rw [← h]; exact ⟨rfl, inCol_site hτ hn.le (by omega)⟩
  have mono : ∫ U, (Var[colCur c1 y τ d k n; wilsonLaw L β | off (S : Set (Link L))]) U ∂(wilsonLaw L β) ≤
      ∫ U, (Var[colCur c1 y τ d k n; wilsonLaw L β | off (colLinks y τ d n)]) U ∂(wilsonLaw L β) := by
    rw [integral_condVar_eq (off_le (colLinks y τ d n))]
    exact condVar_le_of_fit (off_le _) (memLp_cfg cX) ((memLp_cfg cX).condExp one_le_two) (stronglyMeasurable_condExp.mono hle)
  rw [columnDrop]
  rw [hX] at mono ⊢
  rw [key] at mono
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mono (sq_nonneg β))
  rw [Finset.mul_sum]
  have hcard : S.card = (n + 1) / 2 := by rw [hS, evens, Finset.card_image_of_injOn (fun i hi j hj h => inj i hi j hj h), card_range]
  rw [← hcard, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun l hl => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
  exact framed_link_ge hL hβ (cW _) (fun U => lineHol_gauge _ U τ _ y) k _ fun U v => lineHol_update U v τ _ y fun _ _ hc => hτ hc.2

/-- At `β ≥ 256`: at least `⌈n/2⌉/73`, on every size of lattice. -/
theorem columnDrop_grows_uniform (hL : 2 ≤ L) (hτ : τ ≠ d) (hn : n < L) (hβ : 256 ≤ β) {k : Fin 3} (hk : otherDir d k ≠ τ) :
    (((n + 1) / 2 : ℕ) : ℝ) / 73 ≤ columnDrop β y τ d k n := by
  have hβ0 : 0 < β := by linarith
  refine le_trans ?_ (columnDrop_grows hL hτ hn hβ0 hk)
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hm := half_le_meanPlaquette (L := L) hβ 0 (show (0 : Fin 4) ≠ 1 by decide)
  have hq : 6 / β ≤ 1 / 4 := by rw [div_le_iff₀ hβ0]; linarith
  rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

end Lattice

end RH.SharedLink

end
