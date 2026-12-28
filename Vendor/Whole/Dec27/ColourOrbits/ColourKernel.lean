import Vendor.Whole.Dec27.ColourOrbits.QuarkLink
import Vendor.Whole.Dec27.PrimeOrbits.Kinetic

/-!
# The orbits of `SU(N)`: four quark links, a line through every layer, and the 4D transfer kernel

Tom, 2026-12-27: "Do SU(3) next. Extend the orbit count and four-link mass to SU(3)".

On `QuarkLink.lean` and the count of `RH.PrimeOrbits`, which is for any compact group.

* `orbitMass N β = -4 log (quarkLink N β)`. **`first_orbit`**: for `N ≥ 3`, `0 < β ≤ 1/2`, every volume `L ≥ 4`: a gauge invariant state of mean zero falls by at least `e^{-orbitMass}` a step, and the plaquette in the quark's colour by exactly that.
* `orbit_all`: at every coupling and every `N ≥ 1` by at least `(1 - e^{-2β})⁴`.
* **`twist_colour`**: a state whose turns by the powers of a central element add to zero pays `u^L`. For `SU(2)` this is `twist_floor` at `s = -1`; for `SU(3)` the centre has three elements and the state is one of the two with triality.
* **`first_twist`**: the straight quark line round the torus is one and pays exactly `quarkLink^L`.
* **`kinetic_eq`**, `kinetic_first`, `transfer_ceiling`, **`excited_le`**: the join to the tree's 4D transfer kernel, as in `RH.PrimeOrbits` (`Kinetic.lean`), here for every `N` and every contraction `u` of one link: with the spatial plaquettes in, every state above the vacuum has eigenvalue at most `Λ u⁴`. The proofs are those of `Kinetic.lean` with `N` in place of 2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourOrbits

open MeasureTheory Function StatementsV3 RH.ColourGlue RH.PrimeOrbits RH.PatchGap RH.TransferOperator

variable {N : ℕ} [NeZero N]

/-! ### The count -/

section count

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- The mass of the lightest orbit: four quark links. -/
def orbitMass (N : ℕ) [NeZero N] (β : ℝ) : ℝ := -(4 * Real.log (quarkLink N β))

theorem orbitMass_pos (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) : 0 < orbitMass N β := by
  have := Real.log_neg (quarkLink_pos hN hβ hb) (quarkLink_lt_one hN hβ.le hb)
  unfold orbitMass; linarith

theorem exp_orbitMass (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) : Real.exp (-orbitMass N β) = quarkLink N β ^ 4 := by
  rw [orbitMass, neg_neg, show (4 : ℝ) * Real.log (quarkLink N β) = Real.log (quarkLink N β ^ 4) by rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos (quarkLink_pos hN hβ hb) 4)]

theorem qt_one_ne : qt N 1 ≠ 0 := by rw [qt_one]; exact N_pos.ne'

/-- **The lightest orbit of `SU(N)`, `N ≥ 3`, has four quark links**, in every volume, for `0 < β ≤ 1/2`. -/
theorem first_orbit (hN : 3 ≤ N) (hL : 4 ≤ L) (hβ : 0 < β) (hb : β ≤ 1 / 2) :
    0 < orbitMass N β ∧
    (∀ f : C(Lk L → SUN N, ℝ), GaugeInv f → ∫ z, f z ∂pr (sunHaar N) (Lk L) = 0 → nrm (sunHaar N) (steps (sunHaar N) (wt N β) Finset.univ.toList f) ≤ Real.exp (-orbitMass N β) ^ 2 * nrm (sunHaar N) f) ∧
    ∃ f : C(Lk L → SUN N, ℝ), GaugeInv f ∧ ∫ z, f z ∂pr (sunHaar N) (Lk L) = 0 ∧ 0 < nrm (sunHaar N) f ∧ steps (sunHaar N) (wt N β) Finset.univ.toList f = Real.exp (-orbitMass N β) • f := by
  have h1 := quarkLink_lt_one hN hβ.le hb
  rw [exp_orbitMass hN hβ hb]
  exact ⟨orbitMass_pos hN hβ hb, fun f hg h0 => orbit_floor hL integral_wt (quarkLink_pos hN hβ hb).le h1.le (one_quark hN hβ.le hb) hg h0, _,
    plaq_loop (by omega) integral_wt (letter_quark N β) h1.ne qt_conj qt_one_ne 0 (show (0 : Fin 3) ≠ 1 by decide)⟩

/-- **At every coupling and every `N`** a gauge invariant state of mean zero falls by at least `(1 - e^{-2β})⁴`. -/
theorem orbit_all (hL : 4 ≤ L) (hβ : 0 ≤ β) {f : C(Lk L → SUN N, ℝ)} (hg : GaugeInv f) (h0 : ∫ z, f z ∂pr (sunHaar N) (Lk L) = 0) :
    nrm (sunHaar N) (steps (sunHaar N) (wt N β) Finset.univ.toList f) ≤ ((1 - Real.exp (-(2 * β))) ^ 4) ^ 2 * nrm (sunHaar N) f :=
  orbit_floor hL integral_wt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) (by have := Real.exp_pos (-(2 * β)); linarith) (one_floor hβ) hg h0

/-- **Every closed orbit in the quark's colour** that uses no link twice weighs its length, at every coupling. -/
theorem quark_orbit {I : Type*} [Fintype I] [DecidableEq I] (β : ℝ) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) :
    steps (sunHaar N) (wt N β) Finset.univ.toList (loop (qt N) p) = quarkLink N β ^ p.length • loop (qt N) p := steps_loop integral_wt (letter_quark N β) hp

end count

/-! ### The twist -/

section twist

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {L : ℕ} [NeZero L]

theorem av_turn {I : Type*} [Fintype I] [DecidableEq I] (a b : I → G) (i : I) (f : C(I → G, ℝ)) (z : I → G) : av ν i f (two a b z) = ∫ g, f (two a b (update z i g)) ∂ν := by
  rw [av_apply]
  simp only [two_update]
  rw [← integral_mul_left_eq_self (μ := ν) (fun g => f (update (two a b z) i g)) (a i), ← integral_mul_right_eq_self (μ := ν) (fun g => f (update (two a b z) i (a i * g))) (b i)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp only [mul_assoc])

/-- The turns of `f` by the powers of `ζ` across the plane `x₀ = 0` add to zero. -/
def Twisted (ζ : G) (n : ℕ) (f : C(Lk L → G, ℝ)) : Prop := ∀ z, ∑ k ∈ Finset.range n, f (RH.PrimeOrbits.flip (ζ ^ k) z) = 0

theorem twisted_av {ζ : G} {n : ℕ} {f : C(Lk L → G, ℝ)} (hf : Twisted ζ n f) (i : Lk L) : Twisted ζ n (av ν i f) := fun z => by
  have e : ∀ k, av ν i f (RH.PrimeOrbits.flip (ζ ^ k) z) = ∫ g, f (RH.PrimeOrbits.flip (ζ ^ k) (update z i g)) ∂ν := fun k => av_turn _ _ i f z
  simp only [e]
  have hc : ∀ k, Continuous fun z : Lk L → G => RH.PrimeOrbits.flip (ζ ^ k) z := fun k => continuous_pi fun l => (continuous_const.mul (continuous_apply l)).mul continuous_const
  have hi : ∀ k ∈ Finset.range n, Integrable (fun g => f (RH.PrimeOrbits.flip (ζ ^ k) (update z i g))) ν := fun k _ => ig ν (f.continuous.comp ((hc k).comp (cu i z)))
  rw [← integral_finsetSum _ hi]
  have e2 : ∀ g, ∑ k ∈ Finset.range n, f (RH.PrimeOrbits.flip (ζ ^ k) (update z i g)) = 0 := fun g => hf (update z i g)
  simp only [e2, integral_zero]

/-- **A twisted state carries colour through every layer** and pays `u^L`. -/
theorem twist_colour {w : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h : One ν w u) {ζ : G} (hζ : ∀ g, ζ * g = g * ζ) {n : ℕ} (hn : n ≠ 0) {f : C(Lk L → G, ℝ)} (hg : GaugeInv f)
    (hf : Twisted ζ n f) : nrm ν (steps ν w Finset.univ.toList f) ≤ (u ^ L) ^ 2 * nrm ν f := by
  have hζk : ∀ k g, ζ ^ k * g = g * ζ ^ k := fun k g => ((Commute.pow_left (hζ g) k : Commute (ζ ^ k) g)).eq
  refine count_links hw hu0 hu1 h (fun f => GaugeInv f ∧ Twisted ζ n f) (fun i f hf => ⟨gaugeInv_av hf.1 i, twisted_av hf.2 i⟩)
    (fun i f hf => ⟨gaugeInv_sub hf.1 (gaugeInv_av hf.1 i), fun z => ?_⟩) L (fun T hT f hf a _ => ?_) f ⟨hg, hf⟩
  · simp only [ContinuousMap.sub_apply, Finset.sum_sub_distrib]
    rw [hf.2 z, twisted_av (ν := ν) hf.2 i z, sub_zero]
  · obtain ⟨c, hc⟩ : ∃ c : ZMod L, c ∉ T.image fun l : Lk L => l.1 0 := by
      by_contra hno
      push Not at hno
      have h1 : (Finset.univ : Finset (ZMod L)).card ≤ (T.image fun l : Lk L => l.1 0).card := Finset.card_le_card fun c _ => hno c
      rw [Finset.card_univ, ZMod.card] at h1
      exact absurd (h1.trans Finset.card_image_le) (by omega)
    ext z
    have e : ∀ k, f (RH.PrimeOrbits.flip (ζ ^ k) z) = f z := fun k => by
      have e1 : f (RH.PrimeOrbits.flip (ζ ^ k) z) = f (rot (layers (ζ ^ k) c) z) := reads a fun l hl => flip_eq_rot (hζk k) c z l fun _ e => hc (Finset.mem_image.2 ⟨l, hl, e⟩)
      rw [e1, hf.1]
    have e2 := hf.2 z
    simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e2
    exact (mul_eq_zero.1 e2).resolve_left (Nat.cast_ne_zero.2 hn)

/-- The turns of a quark by the centre of `SU(N)` add to zero. -/
theorem quark_turns (hN : 2 ≤ N) (g : SUN N) : ∑ k ∈ Finset.range N, qt N (centre N ^ k * g) = 0 := by
  have h1 : ∀ k, (quark N).char (centre N ^ k * g) = root N ^ k * (quark N).char g := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, char_centre nality_quark, ih, pow_one, pow_succ']; ring
  have h2 : ∑ k ∈ Finset.range N, root N ^ k = 0 := (root_primitive (N := N)).geom_sum_eq_zero (by omega)
  have h3 : ∑ k ∈ Finset.range N, (quark N).char (centre N ^ k * g) = 0 := by simp only [h1]; rw [← Finset.sum_mul, h2, zero_mul]
  have h4 := congrArg Complex.re h3
  rwa [Complex.re_sum, Complex.zero_re] at h4

/-- **The lightest twisted orbit of `SU(N)`, `N ≥ 3`**, has one quark link in every layer, for `0 < β ≤ 1/2`, in every volume. -/
theorem first_twist (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (hb : β ≤ 1 / 2) :
    (∀ f : C(Lk L → SUN N, ℝ), GaugeInv f → Twisted (centre N) N f → nrm (sunHaar N) (steps (sunHaar N) (wt N β) Finset.univ.toList f) ≤ (quarkLink N β ^ L) ^ 2 * nrm (sunHaar N) f) ∧
    ∃ f : C(Lk L → SUN N, ℝ), GaugeInv f ∧ Twisted (centre N) N f ∧ 0 < nrm (sunHaar N) f ∧ steps (sunHaar N) (wt N β) Finset.univ.toList f = quarkLink N β ^ L • f := by
  refine ⟨fun f hg hf => twist_colour integral_wt (quarkLink_pos hN hβ hb).le (quarkLink_lt_one hN hβ.le hb).le (one_quark hN hβ.le hb) centre_comm (by omega) hg hf,
    loop (qt N) (linePath L L), gaugeInv_line qt_conj, fun z => ?_, nrm_loop_pos qt_one_ne _, ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    have e : ∀ k, loop (qt N) (linePath L L) (RH.PrimeOrbits.flip (centre N ^ k) z) = qt N (centre N ^ k * hol z (linePath L L)) := fun k => by
      have := hol_line_flip (centre N ^ k) z n (by omega)
      rw [← hn] at this
      rw [loop_apply, this]
    simp only [e]
    exact quark_turns (by omega) _
  · have := quark_orbit (N := N) β (linePath_nodup (L := L) le_rfl)
    rwa [linePath_length] at this

end twist

/-! ### The kernel of the 4D lattice -/

variable {L : ℕ} [NeZero L] {β u : ℝ}

/-- A function of the slice, on the flat links. -/
def flat (F : C(SliceConfig N L, ℝ)) : C(Lk L → SUN N, ℝ) := ⟨fun z => F fun x i => z (x, i), F.continuous.comp (continuous_pi fun x => continuous_pi fun i => continuous_apply (x, i))⟩

theorem integral_flat (F : C(SliceConfig N L, ℝ)) : ∫ z, flat F z ∂pr (sunHaar N) (Lk L) = ∫ U, F U ∂sliceHaar N L :=
  (measurePreserving_curry (ι := SliceSite L) (κ := Fin 3) (sunHaar N)).integral_comp' (f := MeasurableEquiv.curry (SliceSite L) (Fin 3) (SUN N)) fun U => F U

theorem gaugeInv_flat {F : C(SliceConfig N L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) : GaugeInv (flat F) := fun g z => hF g fun x i => z (x, i)

/-- The kernel that turns the links. -/
def kin (β : ℝ) : C(SliceConfig N L × SliceConfig N L, ℝ) := ⟨fun p => linkKernel β p.1 p.2, continuous_linkKernel β⟩

/-- The eigenvalue of the empty slice. -/
def top (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ) : ℝ := (Real.exp (-β) * Zq N β) ^ Fintype.card (Lk L)

theorem top_pos (β : ℝ) : 0 < top N L β := pow_pos (mul_pos (Real.exp_pos _) (Zq_pos N β)) _

open RH.HurwitzGauge RH.SpectralWeight in
/-- **On gauge invariant functions the kernel of the time plaquettes is the step on the links.** -/
theorem kinetic_eq (hβ : 0 ≤ β) {F : C(SliceConfig N L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) (U : SliceConfig N L) :
    act (sliceHaar N L) (kin β) F U = top N L β * steps (sunHaar N) (wt N β) Finset.univ.toList (flat F) fun l => U l.1 l.2 := by
  let ω := wilson N hβ
  let T : C(SliceConfig N L × SliceConfig N L, ℝ) := ⟨timeOne ω, continuous_timeOne ω⟩
  have hT : ∀ U W V, timeW (L := L) ω U W V = Real.exp (-(β * timeAction U W V)) := fun U W V => by
    show ∏ x : SliceSite L, ∏ i : Fin 3, Real.exp (-(β * RH.TransferOperator.plaq N (timePlaquette U W V x i))) = _
    simp only [← Real.exp_sum]
    unfold timeAction
    simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  have hK : ∀ U V, kin β (U, V) = ∫ W, T (U, sliceRotate W V) ∂gaugeHaar N L := fun U V => by
    show linkKernel β U V = _
    unfold linkKernel
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    show Real.exp (-(β * timeAction U W V)) = timeOne ω (U, sliceRotate W V)
    rw [← timeW_one, timeW_rotate_right, ← hT]; simp
  have h1 : act (sliceHaar N L) T F = act (sliceHaar N L) (kin β) F :=
    act_of_average (X := SliceConfig N L) (Y := SliceGauge N L) (sliceHaar N L) (gaugeHaar N L) (r := sliceRotate) continuous_rotate_swap measurePreserving_sliceRotate hK F hF
  rw [← h1, act_apply, steps_eq, ← integral_const_mul]
  let H : C(SliceConfig N L, ℝ) := ⟨fun V => T (U, V) * F V, (T.continuous.comp (Continuous.prodMk_right U)).mul F.continuous⟩
  have h2 := integral_flat H
  show ∫ V, H V ∂sliceHaar N L = _
  rw [← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  show timeOne ω (U, fun x i => v (x, i)) * F (fun x i => v (x, i)) = top N L β * ((∏ l : Lk L, wt N β (v l * (U l.1 l.2)⁻¹)) * F (fun x i => v (x, i)))
  rw [← mul_assoc]
  congr 1
  have e : ∀ l : Lk L, ω.w (v l * (U l.1 l.2)⁻¹) = Real.exp (-β) * Zq N β * wt N β (v l * (U l.1 l.2)⁻¹) := fun l => by
    show Real.exp (-(β * RH.TransferOperator.plaq N _)) = _ * (ew N β _ / Zq N β)
    rw [exp_plaq]
    have := (Zq_pos N β).ne'
    field_simp
  show ∏ x : SliceSite L, ∏ i : Fin 3, ω.w (v (x, i) * (U x i)⁻¹) = _
  rw [← Fintype.prod_prod_type (f := fun l : Lk L => ω.w (v l * (U l.1 l.2)⁻¹))]
  simp only [e]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; rfl

/-- `∫ F²` on the slice. -/
theorem nrm_flat (F : C(SliceConfig N L, ℝ)) : nrm (sunHaar N) (flat F) = ∫ U, F U ^ 2 ∂sliceHaar N L := by
  let H : C(SliceConfig N L, ℝ) := ⟨fun U => F U ^ 2, F.continuous.pow 2⟩
  exact integral_flat H

theorem act_kin_sq (hβ : 0 ≤ β) {F : C(SliceConfig N L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) :
    ∫ U, act (sliceHaar N L) (kin β) F U ^ 2 ∂sliceHaar N L = top N L β ^ 2 * nrm (sunHaar N) (steps (sunHaar N) (wt N β) Finset.univ.toList (flat F)) := by
  rw [← nrm_flat]
  unfold nrm
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show act (sliceHaar N L) (kin β) F (fun x i => z (x, i)) ^ 2 = _
  rw [kinetic_eq hβ hF, mul_pow]

/-- **Nothing between the empty slice and the plaquette**, for the part of the step that turns the links. -/
theorem kinetic_first (hL : 4 ≤ L) (hβ : 0 ≤ β) (h1u : One (sunHaar N) (wt N β) u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {F : C(SliceConfig N L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) (h0 : ∫ U, F U ∂sliceHaar N L = 0) :
    ∫ U, act (sliceHaar N L) (kin β) F U ^ 2 ∂sliceHaar N L ≤ (top N L β * u ^ 4) ^ 2 * ∫ U, F U ^ 2 ∂sliceHaar N L := by
  rw [act_kin_sq hβ hF, mul_pow, mul_assoc, ← nrm_flat]
  exact mul_le_mul_of_nonneg_left (orbit_floor hL integral_wt hu0 hu1 h1u (gaugeInv_flat hF) (by rw [integral_flat, h0])) (sq_nonneg _)

/-! ### The spatial plaquettes -/

/-- The weight of the spatial plaquettes, half to each step. -/
def dC (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ) : C(SliceConfig N L, ℝ) := ⟨fun U => Real.exp (-(β / 2 * sliceAction U)), Real.continuous_exp.comp (continuous_const.mul continuous_sliceAction).neg⟩

theorem dC_le_one (hβ : 0 ≤ β) (U : SliceConfig N L) : dC N L β U ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sliceAction_nonneg U)))

theorem dC_pos (β : ℝ) (U : SliceConfig N L) : 0 < dC N L β U := Real.exp_pos _

theorem dC_rotate (β : ℝ) (g : SliceGauge N L) (U : SliceConfig N L) : dC N L β (sliceRotate g U) = dC N L β U := by
  show Real.exp _ = Real.exp _
  rw [sliceAction_rotate]

theorem act_transfer (β : ℝ) (F : C(SliceConfig N L, ℝ)) (U : SliceConfig N L) : act (sliceHaar N L) (transferKernel N L β) F U = dC N L β U * act (sliceHaar N L) (kin β) (dC N L β * F) U := by
  rw [act_apply, act_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  show transferKernel N L β (U, V) * F V = dC N L β U * (linkKernel β U V * (dC N L β V * F V))
  rw [transferKernel_apply]
  show dC N L β U * linkKernel β U V * dC N L β V * F V = _
  ring

theorem icont {F : SliceConfig N L → ℝ} (hF : Continuous F) : Integrable F (sliceHaar N L) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The full step lifts one state at most**: off the one function `D`, it still contracts by the mass of the lightest orbit. -/
theorem transfer_ceiling (hL : 4 ≤ L) (hβ : 0 ≤ β) (h1u : One (sunHaar N) (wt N β) u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {F : C(SliceConfig N L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) (h0 : ∫ U, dC N L β U * F U ∂sliceHaar N L = 0) :
    ∫ U, act (sliceHaar N L) (transferKernel N L β) F U ^ 2 ∂sliceHaar N L ≤ (top N L β * u ^ 4) ^ 2 * ∫ U, F U ^ 2 ∂sliceHaar N L := by
  have hdF : ∀ g U, (dC N L β * F) (sliceRotate g U) = (dC N L β * F) U := fun g U => by rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, dC_rotate, hF]
  have hd : ∀ (U : SliceConfig N L) (t : ℝ), (dC N L β U * t) ^ 2 ≤ t ^ 2 := fun U t => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ (dC_pos β U).le (dC_le_one hβ U))
  calc ∫ U, act (sliceHaar N L) (transferKernel N L β) F U ^ 2 ∂sliceHaar N L ≤ ∫ U, act (sliceHaar N L) (kin β) (dC N L β * F) U ^ 2 ∂sliceHaar N L := by
        refine integral_mono (icont ((ContinuousMap.continuous _).pow 2)) (icont ((ContinuousMap.continuous _).pow 2)) fun U => ?_
        simp only [act_transfer]; exact hd U _
    _ ≤ (top N L β * u ^ 4) ^ 2 * ∫ U, (dC N L β * F) U ^ 2 ∂sliceHaar N L := kinetic_first hL hβ h1u hu0 hu1 hdF h0
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_mono (icont ((ContinuousMap.continuous _).pow 2)) (icont (F.continuous.pow 2)) fun U => hd U _) (sq_nonneg _)

theorem eigen_gauge {κ : ℝ} (hκ : κ ≠ 0) {f : C(SliceConfig N L, ℝ)} (hf : act (sliceHaar N L) (transferKernel N L β) f = κ • f) (g : SliceGauge N L) (U : SliceConfig N L) : f (sliceRotate g U) = f U := by
  have h1 : ∀ V, f V = κ⁻¹ * act (sliceHaar N L) (transferKernel N L β) f V := fun V => by
    rw [hf, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rw [h1, h1 U, act_apply, act_apply]
  simp only [transferKernel_gauge_left]

/-- **Every state above the vacuum pays the lightest orbit.** `ω` an eigenfunction at `λ₀`, `f` one at `λ₁ ≤ λ₀`, orthogonal: then `λ₁ ≤ Λ e^{-orbitMass}`, with the spatial plaquettes in, in every volume. -/
theorem excited_le (hL : 4 ≤ L) (hβ : 0 ≤ β) (h1u : One (sunHaar N) (wt N β) u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {l0 l1 : ℝ} (h1 : 0 < l1) (h10 : l1 ≤ l0) {ω f : C(SliceConfig N L, ℝ)} (hω : act (sliceHaar N L) (transferKernel N L β) ω = l0 • ω) (hf : act (sliceHaar N L) (transferKernel N L β) f = l1 • f)
    (ho : ∫ U, ω U * f U ∂sliceHaar N L = 0) (nω : 0 < ∫ U, ω U ^ 2 ∂sliceHaar N L) (nf : 0 < ∫ U, f U ^ 2 ∂sliceHaar N L) : l1 ≤ top N L β * u ^ 4 := by
  have gω := eigen_gauge (h1.trans_le h10).ne' hω
  have gf := eigen_gauge h1.ne' hf
  have hM : 0 ≤ top N L β * u ^ 4 := mul_nonneg (top_pos β).le (pow_nonneg hu0 4)
  obtain ⟨a, b, hab, hd⟩ : ∃ a b : ℝ, 0 < a ^ 2 * (∫ U, ω U ^ 2 ∂sliceHaar N L) + b ^ 2 * ∫ U, f U ^ 2 ∂sliceHaar N L ∧ a * (∫ U, dC N L β U * ω U ∂sliceHaar N L) + b * ∫ U, dC N L β U * f U ∂sliceHaar N L = 0 := by
    by_cases h : ∫ U, dC N L β U * f U ∂sliceHaar N L = 0
    · exact ⟨0, 1, by simpa using nf, by simp [h]⟩
    · exact ⟨∫ U, dC N L β U * f U ∂sliceHaar N L, -∫ U, dC N L β U * ω U ∂sliceHaar N L, by positivity, by ring⟩
  have quad : ∀ c d : ℝ, ∫ U, (c * ω U + d * f U) ^ 2 ∂sliceHaar N L = c ^ 2 * (∫ U, ω U ^ 2 ∂sliceHaar N L) + d ^ 2 * ∫ U, f U ^ 2 ∂sliceHaar N L := fun c d => by
    have e : ∀ U, (c * ω U + d * f U) ^ 2 = c ^ 2 * ω U ^ 2 + 2 * c * d * (ω U * f U) + d ^ 2 * f U ^ 2 := fun U => by ring
    have i1 : Integrable (fun U => c ^ 2 * ω U ^ 2) (sliceHaar N L) := (icont (ω.continuous.pow 2)).const_mul _
    have i2 : Integrable (fun U => 2 * c * d * (ω U * f U)) (sliceHaar N L) := (icont (ω.continuous.mul f.continuous)).const_mul _
    have i3 : Integrable (fun U => d ^ 2 * f U ^ 2) (sliceHaar N L) := (icont (f.continuous.pow 2)).const_mul _
    have i12 : Integrable (fun U => c ^ 2 * ω U ^ 2 + 2 * c * d * (ω U * f U)) (sliceHaar N L) := i1.add i2
    simp only [e]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, ho]; ring
  set F : C(SliceConfig N L, ℝ) := a • ω + b • f with hF
  have hFa : ∀ U, F U = a * ω U + b * f U := fun U => rfl
  have hTF : ∀ U, act (sliceHaar N L) (transferKernel N L β) F U = a * l0 * ω U + b * l1 * f U := fun U => by
    have e1 := congrArg (fun h : C(SliceConfig N L, ℝ) => h U) hω
    have e2 := congrArg (fun h : C(SliceConfig N L, ℝ) => h U) hf
    simp only [act_apply, ContinuousMap.smul_apply, smul_eq_mul] at e1 e2
    rw [act_apply]
    have e : ∀ V, transferKernel N L β (U, V) * F V = a * (transferKernel N L β (U, V) * ω V) + b * (transferKernel N L β (U, V) * f V) := fun V => by rw [hFa]; ring
    have cT : Continuous fun V => transferKernel N L β (U, V) := (transferKernel N L β).continuous.comp (Continuous.prodMk_right U)
    have i1 : Integrable (fun V => a * (transferKernel N L β (U, V) * ω V)) (sliceHaar N L) := (icont (cT.mul ω.continuous)).const_mul _
    have i2 : Integrable (fun V => b * (transferKernel N L β (U, V) * f V)) (sliceHaar N L) := (icont (cT.mul f.continuous)).const_mul _
    simp only [e]
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, e1, e2]; ring
  have h0 : ∫ U, dC N L β U * F U ∂sliceHaar N L = 0 := by
    have e : ∀ U, dC N L β U * F U = a * (dC N L β U * ω U) + b * (dC N L β U * f U) := fun U => by rw [hFa]; ring
    have i1 : Integrable (fun U => a * (dC N L β U * ω U)) (sliceHaar N L) := (icont ((dC N L β).continuous.mul ω.continuous)).const_mul _
    have i2 : Integrable (fun U => b * (dC N L β U * f U)) (sliceHaar N L) := (icont ((dC N L β).continuous.mul f.continuous)).const_mul _
    simp only [e]
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hd]
  have key := transfer_ceiling hL hβ h1u hu0 hu1 (F := F) (fun g U => by rw [hFa, hFa, gω, gf]) h0
  simp only [hTF, hFa] at key
  rw [quad, quad] at key
  have h3 : l1 ^ 2 * (a ^ 2 * (∫ U, ω U ^ 2 ∂sliceHaar N L) + b ^ 2 * ∫ U, f U ^ 2 ∂sliceHaar N L) ≤ (a * l0) ^ 2 * (∫ U, ω U ^ 2 ∂sliceHaar N L) + (b * l1) ^ 2 * ∫ U, f U ^ 2 ∂sliceHaar N L := by
    have h4 : l1 ^ 2 ≤ l0 ^ 2 := pow_le_pow_left₀ h1.le h10 2
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (sq_nonneg a) nω.le)
    nlinarith
  exact (pow_le_pow_iff_left₀ h1.le hM two_ne_zero).1 (le_of_mul_le_mul_right (h3.trans key) hab)

end RH.ColourOrbits

end
