import Vendor.Whole.Dec25.WeakCoupling.FullLink
import Vendor.Whole.Dec25.WeakCoupling.BlockTwist

/-!
# What a step removes is at least a square: the turned current that is still seen, over the coupling

Tom, 2026-12-25: "so prove YM". The open step of the chain is that the cost of a twist drops at every doubling, at every coupling. This file is one inequality for that drop, for
**every** twist and **every** coupling, on the full four-dimensional SU(2) lattice.

`X` is any current (a function of the links with a continuous derivative), `m` is what is seen after a step, and `(x, ρ)` a link that `m` does not see (`Blind`). Turn that link about the
three axes, and let `Xₐ` be the three derivatives of `X`.

* **`drop_ge_square`**: `∑ₐ E[ E[Xₐ | m]² ] ≤ 6 β · E[Var(X | m)]`. What is removed is at least the square of the turned current that is still seen, over `6β`.
* **`still_only_if_commuting`**: if nothing is removed, the current turned about any axis at any link that is not seen averages to zero. For a twist current the turned current is
  the commutator with the turn.
* **`step_drop_ge_square`**: the doubling from `2ᵏ` to `2ᵏ⁺¹`, with the current as it is seen at `2ᵏ`; the link may lie on a line of the spacing `2ᵏ`, and then a coarse link is turned.
* **`linkDrop_fraction`**: for one link of the full lattice the inequality closes on itself, because the turned current is the twist in the other two colours: averaging the link removes
  at least the fraction `1/(3β + 1)` of the current's variance. **`linkDrop_ge_sq`**: so the drop is at least `m²/(18 + 6/β)`, `m` the mean plaquette, for every `β > 0` and `L ≥ 2`, and
  `linkDrop_uniform`: at least `1/73` for `β ≥ 256`. (`FullLink` had `m³/(36 + 27m + 6m/β)` and `1/400`.)

How: the energy's derivative at the link is a trial function for the current. Its mean given what is seen is zero, its square costs at most `β` times the six plaquettes at the link, its
three components do not mix, and against the current it gives the turned current (`cond_stein`). It is Bogoliubov's inequality, conditional on what is seen. Computed on `4⁴`: at one link the
square is 55% of the drop at `β = 2.4`, 88% at `β = 8`, over 99% at `β = 256`.

**Triviality check.** With the current itself in place of the current as seen, a coarser `m` adds nothing: both sides of `drop_ge_square` move the right way by themselves, and everything
follows from one link with all others held. The content at larger spacing is in `step_drop_ge_square`, where the current is the averaged one, and that needs its derivative.

What is not here: a lower bound on the square at the larger spacings. There one link is a weak move, `6β` is the cost of a single link, and a move of many links together needs the colour
frames of its sites to agree, which in a gauge field they do not. So this is not a drop of a fixed size at every scale, and no gap follows from it yet.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink)
open YMIRBasin.ConcreteLink (Link)
open RH.WeakCoupling (lineHol along along_shift)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {x : LatticeSite L} {ρ σ : Fin 4} {m : MeasurableSpace (LatticeConfig 2 L)}

/-! ### What does not see a link -/

/-- `m` does not see the link `(x, ρ)`. -/
def Blind (m : MeasurableSpace (LatticeConfig 2 L)) (x : LatticeSite L) (ρ : Fin 4) : Prop :=
  ∀ s : Set (LatticeConfig 2 L), MeasurableSet[m] s → ∀ (U : LatticeConfig 2 L) (g : SUN 2), updateLink U x ρ g ∈ s ↔ U ∈ s

lemma others_blind : Blind (others x ρ) x ρ := by
  rintro _ ⟨T, -, rfl⟩ U g
  have e : (fun l : {l : Link L // l ≠ (x, ρ)} => updateLink U x ρ g l.1.1 l.1.2) = fun l : {l : Link L // l ≠ (x, ρ)} => U l.1.1 l.1.2 := by
    funext l
    exact updateLink_of_ne U g fun hc => l.2 (Prod.ext hc.1 hc.2)
  simp only [Set.mem_preimage]
  rw [e]

lemma lineHol_update (U : LatticeConfig 2 L) (g : SUN 2) (ν : Fin 4) (k : ℕ) (y : LatticeSite L) (h : ∀ t < k, ¬(along y ν t = x ∧ ν = ρ)) :
    lineHol (updateLink U x ρ g) ν k y = lineHol U ν k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have h0 : ¬(y = x ∧ ν = ρ) := by simpa [along] using h 0 (Nat.succ_pos k)
    rw [lineHol, lineHol, updateLink_of_ne U g h0, ih _ fun t ht => by rw [along_shift]; exact h (t + 1) (Nat.succ_lt_succ ht)]

/-- **The coarse lattice does not see a link that is not on one of its lines.** -/
lemma grid_blind_link {r : ℕ} {i : Fin 4} (hi : i ≠ ρ) (hx : ¬ r ∣ (x i).val) : Blind (grid L r) x ρ := by
  rintro _ ⟨T, -, rfl⟩ U g
  have e : (fun l : {y : LatticeSite L // Coarse r y} × Fin 4 => lineHol (updateLink U x ρ g) l.2 r l.1.1) = fun l => lineHol U l.2 r l.1.1 := by
    funext l
    refine lineHol_update U g l.2 r l.1.1 fun t _ hc => hx ?_
    have h1 := congrFun hc.1 i
    rw [along, Function.update_of_ne (hc.2 ▸ hi)] at h1
    rw [← h1]; exact l.1.2 i
  simp only [Set.mem_preimage]
  rw [e]

/-! ### Integration by parts, given what is seen -/

/-- The three components of the energy's derivative at the link. -/
def En (x : LatticeSite L) (ρ σ : Fin 4) (a : Axis3) (U : LatticeConfig 2 L) : ℝ :=
  lf c1 wS (read8 x ρ σ U) * a.a1 + lf c2 wS (read8 x ρ σ U) * a.a2 + lf c3 wS (read8 x ρ σ U) * a.a3

lemma continuous_En (a : Axis3) : Continuous (En (L := L) x ρ σ a) :=
  (((continuous_lf8 continuous_c1 wS x ρ σ).mul continuous_const).add ((continuous_lf8 continuous_c2 wS x ρ σ).mul continuous_const)).add
    ((continuous_lf8 continuous_c3 wS x ρ σ).mul continuous_const)

lemma cond_zero (hm : m ≤ MeasurableSpace.pi) {G : LatticeConfig 2 L → ℝ} (hG : Continuous G)
    (h : ∀ s, MeasurableSet[m] s → ∫ U, s.indicator (fun _ => (1 : ℝ)) U * G U ∂(wilsonLaw L β) = 0) : (wilsonLaw L β)[G | m] =ᵐ[wilsonLaw L β] 0 := by
  have := wilsonLaw_prob (L := L) β
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (ic hG) (g := 0) (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero).symm
  have e : ∫ U in s, G U ∂(wilsonLaw L β) = ∫ U, s.indicator (fun _ => (1 : ℝ)) U * G U ∂(wilsonLaw L β) := by
    rw [← integral_indicator (hm s hs)]
    congr 1; ext U
    by_cases hU : U ∈ s <;> simp [hU]
  rw [e, h s hs]; simp

/-- **The current against the energy's derivative is the turned current**, given what is seen. -/
theorem cond_stein (hL : 2 ≤ L) (hm : m ≤ MeasurableSpace.pi) (hb : Blind m x ρ) (a : Axis3) {F F' : LatticeConfig 2 L → ℝ}
    (hF : Continuous F) (hF' : Continuous F') (hd : ∀ U, HasDerivAt (fun s => F (turnR x ρ a s U)) (F' U) 0) :
    (wilsonLaw L β)[fun U => β * (F U * En x ρ σ a U) | m] =ᵐ[wilsonLaw L β] (wilsonLaw L β)[F' | m] := by
  have := wilsonLaw_prob (L := L) β
  have cG : Continuous fun U => β * (F U * En x ρ σ a U) := continuous_const.mul (hF.mul (continuous_En a))
  have h0 : (wilsonLaw L β)[F' - fun U => β * (F U * En x ρ σ a U) | m] =ᵐ[wilsonLaw L β] 0 := by
    refine cond_zero hm (hF'.sub cG) fun s hs => ?_
    have h := stein_right (β := β) (x := x) (ρ := ρ) hL σ a hF hF' hd (χ := s.indicator fun _ => 1) (measurable_const.indicator (hm s hs))
      (fun U => by by_cases h : U ∈ s <;> simp [h]) (fun U g => by
        by_cases h : U ∈ s
        · simp [h, (hb s hs U g).mpr h]
        · simp [h, mt (hb s hs U g).mp h])
    rw [← h]; congr 1; ext U
    simp only [Pi.sub_apply, En]; ring
  filter_upwards [h0, condExp_sub (ic hF') (ic cG) m] with U h1 h2
  rw [h2, Pi.sub_apply, Pi.zero_apply] at h1
  linarith

/-- A bounded function of what is seen comes out of the mean. -/
lemma pull {h G : LatticeConfig 2 L → ℝ} (hm : m ≤ MeasurableSpace.pi) (hh : StronglyMeasurable[m] h) {C : ℝ}
    (hC : ∀ᵐ U ∂(wilsonLaw L β), |h U| ≤ C) (hG : Continuous G) :
    ∫ U, h U * G U ∂(wilsonLaw L β) = ∫ U, h U * ((wilsonLaw L β)[G | m]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have hi : Integrable (h * G) (wilsonLaw L β) := (ic hG).bdd_mul (hh.mono hm).aestronglyMeasurable hC
  have h1 := condExp_mul_of_stronglyMeasurable_left hh hi (ic hG)
  calc ∫ U, h U * G U ∂(wilsonLaw L β) = ∫ U, ((wilsonLaw L β)[h * G | m]) U ∂(wilsonLaw L β) := (integral_condExp hm).symm
    _ = _ := integral_congr_ae h1

/-- **`β` times the mean of `h F Eₐ` is the mean of `h` against the turned `F`**, for `h` that is seen. -/
lemma pull_stein (hL : 2 ≤ L) (hm : m ≤ MeasurableSpace.pi) (hb : Blind m x ρ) (a : Axis3) {h F F' : LatticeConfig 2 L → ℝ} (hh : StronglyMeasurable[m] h) {C : ℝ}
    (hC : ∀ᵐ U ∂(wilsonLaw L β), |h U| ≤ C) (hF : Continuous F) (hF' : Continuous F') (hd : ∀ U, HasDerivAt (fun s => F (turnR x ρ a s U)) (F' U) 0) :
    β * ∫ U, h U * (F U * En x ρ σ a U) ∂(wilsonLaw L β) = ∫ U, h U * F' U ∂(wilsonLaw L β) := by
  rw [pull hm hh hC hF', ← integral_const_mul]
  have e : ∫ U, β * (h U * (F U * En x ρ σ a U)) ∂(wilsonLaw L β) = ∫ U, h U * (β * (F U * En x ρ σ a U)) ∂(wilsonLaw L β) := by congr 1; ext U; ring
  rw [e, pull (G := fun U => β * (F U * En x ρ σ a U)) hm hh hC (continuous_const.mul (hF.mul (continuous_En a)))]
  refine integral_congr_ae ?_
  filter_upwards [cond_stein (β := β) (σ := σ) hL hm hb a hF hF' hd] with U hU
  rw [hU]

/-- The energy's derivative along one axis, turned about another. -/
lemma turn_En (hL : 2 ≤ L) (hσ : σ ≠ ρ) (a b : Axis3) (U : LatticeConfig 2 L) :
    HasDerivAt (fun s => En x ρ σ b (turnR x ρ a s U)) (lf c0 wS (read8 x ρ σ U) * (a.a1 * b.a1 + a.a2 * b.a2 + a.a3 * b.a3) +
      (lf c1 wS (read8 x ρ σ U) * (a.a3 * b.a2 - a.a2 * b.a3) + lf c2 wS (read8 x ρ σ U) * (a.a1 * b.a3 - a.a3 * b.a1) +
        lf c3 wS (read8 x ρ σ U) * (a.a2 * b.a1 - a.a1 * b.a2))) 0 := by
  simp only [En, read8_turnR hL x hσ]
  refine ((((d1 a wS (read8 x ρ σ U)).mul_const b.a1).fun_add ((d2 a wS (read8 x ρ σ U)).mul_const b.a2)).fun_add
    ((d3 a wS (read8 x ρ σ U)).mul_const b.a3)).congr_deriv ?_
  ring

/-- The three axes. -/
def axis : Fin 3 → Axis3 := ![ax1, ax2, ax3]

lemma axis_dot (a b : Fin 3) : (axis a).a1 * (axis b).a1 + (axis a).a2 * (axis b).a2 + (axis a).a3 * (axis b).a3 = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [axis, ax1, ax2, ax3]

lemma mean_En (hL : 2 ≤ L) (hβ : β ≠ 0) (hm : m ≤ MeasurableSpace.pi) (hb : Blind m x ρ) (a : Axis3) {h : LatticeConfig 2 L → ℝ} (hh : StronglyMeasurable[m] h) {C : ℝ}
    (hC : ∀ᵐ U ∂(wilsonLaw L β), |h U| ≤ C) : ∫ U, h U * En x ρ σ a U ∂(wilsonLaw L β) = 0 := by
  have h1 := pull_stein (β := β) (σ := σ) hL hm hb a hh hC (F := fun _ => 1) (F' := fun _ => 0) continuous_const continuous_const (fun U => hasDerivAt_const _ _)
  simp only [one_mul, mul_zero, integral_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hβ

/-- The components of the energy's derivative do not mix, and each costs the plaquettes at the link. -/
lemma mean_En_En (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : β ≠ 0) (hm : m ≤ MeasurableSpace.pi) (hb : Blind m x ρ) (a b : Fin 3) {h : LatticeConfig 2 L → ℝ}
    (hh : StronglyMeasurable[m] h) {C : ℝ} (hC : ∀ᵐ U ∂(wilsonLaw L β), |h U| ≤ C) :
    β * ∫ U, h U * (En x ρ σ (axis b) U * En x ρ σ (axis a) U) ∂(wilsonLaw L β) =
      if a = b then ∫ U, h U * lf c0 wS (read8 x ρ σ U) ∂(wilsonLaw L β) else 0 := by
  have := wilsonLaw_prob (L := L) β
  have k0 := continuous_lf8 (L := L) continuous_c0 wS x ρ σ
  have k1 := continuous_lf8 (L := L) continuous_c1 wS x ρ σ
  have k2 := continuous_lf8 (L := L) continuous_c2 wS x ρ σ
  have k3 := continuous_lf8 (L := L) continuous_c3 wS x ρ σ
  have hi : ∀ {G : LatticeConfig 2 L → ℝ}, Continuous G → Integrable (fun U => h U * G U) (wilsonLaw L β) := fun hG =>
    (ic hG).bdd_mul (hh.mono hm).aestronglyMeasurable hC
  have z : ∀ c : Axis3, ∫ U, h U * En x ρ σ c U ∂(wilsonLaw L β) = 0 := fun c => mean_En hL hβ hm hb c hh hC
  set t : ℝ := if a = b then 1 else 0 with ht
  set r1 := (axis a).a3 * (axis b).a2 - (axis a).a2 * (axis b).a3
  set r2 := (axis a).a1 * (axis b).a3 - (axis a).a3 * (axis b).a1
  set r3 := (axis a).a2 * (axis b).a1 - (axis a).a1 * (axis b).a2
  have cR : Continuous fun U : LatticeConfig 2 L => lf c1 wS (read8 x ρ σ U) * r1 + lf c2 wS (read8 x ρ σ U) * r2 + lf c3 wS (read8 x ρ σ U) * r3 :=
    ((k1.mul continuous_const).add (k2.mul continuous_const)).add (k3.mul continuous_const)
  have hR : ∫ U, h U * (lf c1 wS (read8 x ρ σ U) * r1 + lf c2 wS (read8 x ρ σ U) * r2 + lf c3 wS (read8 x ρ σ U) * r3) ∂(wilsonLaw L β) = 0 := by
    have e : ∀ U : LatticeConfig 2 L, h U * (lf c1 wS (read8 x ρ σ U) * r1 + lf c2 wS (read8 x ρ σ U) * r2 + lf c3 wS (read8 x ρ σ U) * r3) =
        r1 * (h U * En x ρ σ ax1 U) + r2 * (h U * En x ρ σ ax2 U) + r3 * (h U * En x ρ σ ax3 U) := fun U => by simp only [En, ax1, ax2, ax3]; ring
    have j1 : Integrable (fun U => r1 * (h U * En x ρ σ ax1 U)) (wilsonLaw L β) := (hi (continuous_En ax1)).const_mul r1
    have j2 : Integrable (fun U => r2 * (h U * En x ρ σ ax2 U)) (wilsonLaw L β) := (hi (continuous_En ax2)).const_mul r2
    have j3 : Integrable (fun U => r3 * (h U * En x ρ σ ax3 U)) (wilsonLaw L β) := (hi (continuous_En ax3)).const_mul r3
    have j12 : Integrable (fun U => r1 * (h U * En x ρ σ ax1 U) + r2 * (h U * En x ρ σ ax2 U)) (wilsonLaw L β) := j1.add j2
    simp only [e]
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, z, z, z]; ring
  have h1 := pull_stein (β := β) (σ := σ) hL hm hb (axis a) hh hC (F := En x ρ σ (axis b))
    (F' := fun U => lf c0 wS (read8 x ρ σ U) * t + (lf c1 wS (read8 x ρ σ U) * r1 + lf c2 wS (read8 x ρ σ U) * r2 + lf c3 wS (read8 x ρ σ U) * r3))
    (continuous_En _) ((k0.mul continuous_const).add cR) (fun U => by
      have := turn_En (x := x) hL hσ (axis a) (axis b) U
      rwa [axis_dot] at this)
  rw [h1]
  have e2 : ∀ U : LatticeConfig 2 L, h U * (lf c0 wS (read8 x ρ σ U) * t + (lf c1 wS (read8 x ρ σ U) * r1 + lf c2 wS (read8 x ρ σ U) * r2 + lf c3 wS (read8 x ρ σ U) * r3)) =
      t * (h U * lf c0 wS (read8 x ρ σ U)) + h U * (lf c1 wS (read8 x ρ σ U) * r1 + lf c2 wS (read8 x ρ σ U) * r2 + lf c3 wS (read8 x ρ σ U) * r3) := fun U => by ring
  have i0 : Integrable (fun U => t * (h U * lf c0 wS (read8 x ρ σ U))) (wilsonLaw L β) := (hi k0).const_mul t
  simp only [e2]
  rw [integral_add i0 (hi cR), integral_const_mul, hR, add_zero, ht]
  by_cases hab : a = b <;> simp [hab]

/-- A continuous function of the links, averaged, is bounded. -/
lemma cond_bdd {G : LatticeConfig 2 L → ℝ} (hG : Continuous G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ U ∂(wilsonLaw L β), |((wilsonLaw L β)[G | m]) U| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range hG).isBounded.exists_norm_le
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨1, rfl⟩)
  exact ⟨C, h0, ae_bdd_abs_condExp_of_ae_bdd_abs (R := C) (Eventually.of_forall fun U => hC _ ⟨U, rfl⟩)⟩

/-! ### The inequality -/

/-- **What a step removes is at least the square of the turned current that is still seen, over `6β`.** For any current `X`, any link `(x, ρ)` and anything `m` that does not see
the link; `X' a` is the derivative of `X` when the link is turned about the axis `a`. -/
theorem drop_ge_square (hL : 2 ≤ L) (hβ : 0 < β) (hm : m ≤ MeasurableSpace.pi) (hb : Blind m x ρ) {X : LatticeConfig 2 L → ℝ} {X' : Fin 3 → LatticeConfig 2 L → ℝ}
    (hX : Continuous X) (hX' : ∀ a, Continuous (X' a)) (hd : ∀ a U, HasDerivAt (fun s => X (turnR x ρ (axis a) s U)) (X' a U) 0) :
    ∑ a, ∫ U, ((wilsonLaw L β)[X' a | m]) U ^ 2 ∂(wilsonLaw L β) ≤ 6 * β * ∫ U, (Var[X; wilsonLaw L β | m]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 4, σ ≠ ρ := exists_ne ρ
  set μ := wilsonLaw L β with hμ
  set h : Fin 3 → LatticeConfig 2 L → ℝ := fun a => μ[X' a | m] with hh
  set M := μ[X | m] with hM
  have sm : ∀ a, StronglyMeasurable[m] (h a) := fun a => stronglyMeasurable_condExp
  have sM : StronglyMeasurable[m] M := stronglyMeasurable_condExp
  choose C hC0 hC using fun a => cond_bdd (β := β) (m := m) (hX' a)
  obtain ⟨D, hD0, hD⟩ := cond_bdd (β := β) (m := m) hX
  have hi : ∀ {g G : LatticeConfig 2 L → ℝ} {c : ℝ}, StronglyMeasurable[m] g → (∀ᵐ U ∂μ, |g U| ≤ c) → Continuous G → Integrable (fun U => g U * G U) μ :=
    fun hg hc hG => (ic hG).bdd_mul (hg.mono hm).aestronglyMeasurable hc
  set E : Fin 3 → LatticeConfig 2 L → ℝ := fun a => En x ρ σ (axis a) with hE
  have cE : ∀ a, Continuous (E a) := fun a => continuous_En _
  set Y : LatticeConfig 2 L → ℝ := fun U => ∑ a, h a U * E a U with hY
  have bMh : ∀ a, ∀ᵐ U ∂μ, |M U * h a U| ≤ D * C a := fun a => by
    filter_upwards [hD, hC a] with U h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hD0
  have bhh : ∀ a b, ∀ᵐ U ∂μ, |h a U * h b U| ≤ C a * C b := fun a b => by
    filter_upwards [hC a, hC b] with U h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (hC0 a)
  set q : ℝ := ∑ a, ∫ U, h a U ^ 2 ∂μ with hq
  have q0 : 0 ≤ q := Finset.sum_nonneg fun a _ => integral_nonneg fun U => sq_nonneg _
  -- against the current
  have e1 : β * ∫ U, (X U - M U) * Y U ∂μ = q := by
    have e : ∀ U, (X U - M U) * Y U = ∑ a, (h a U * (X U * E a U) - (M U * h a U) * E a U) := fun U => by
      rw [hY, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have ia : ∀ a, Integrable (fun U => h a U * (X U * E a U)) μ := fun a => hi (sm a) (hC a) (hX.mul (cE a))
    have ib : ∀ a, Integrable (fun U => M U * h a U * E a U) μ := fun a => hi (sM.mul (sm a)) (bMh a) (cE a)
    have ic' : ∀ a, Integrable (fun U => h a U * (X U * E a U) - M U * h a U * E a U) μ := fun a => (ia a).sub (ib a)
    simp only [e]
    rw [integral_finsetSum _ fun a _ => ic' a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_sub (ia a) (ib a)]
    have z := mean_En (β := β) (σ := σ) hL hβ.ne' hm hb (axis a) (sM.mul (sm a)) (bMh a)
    have z' : ∫ U, M U * h a U * E a U ∂μ = 0 := z
    have p := pull_stein (β := β) (σ := σ) hL hm hb (axis a) (sm a) (hC a) hX (hX' a) (hd a)
    rw [z', sub_zero, p, pull hm (sm a) (hC a) (hX' a)]
    congr 1; ext U; rw [sq]
  -- its size
  have e2 : β * ∫ U, Y U ^ 2 ∂μ ≤ 6 * q := by
    have e : ∀ U, Y U ^ 2 = ∑ a, ∑ b, (h a U * h b U) * (E b U * E a U) := fun U => by
      rw [hY, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have i2 : ∀ a b, Integrable (fun U => (h a U * h b U) * (E b U * E a U)) μ := fun a b => hi ((sm a).mul (sm b)) (bhh a b) ((cE b).mul (cE a))
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i2 a b, Finset.mul_sum, hq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => i2 a b, Finset.mul_sum]
    have t : ∀ b, β * ∫ U, (h a U * h b U) * (E b U * E a U) ∂μ = if a = b then ∫ U, (h a U * h b U) * lf c0 wS (read8 x ρ σ U) ∂μ else 0 := fun b =>
      mean_En_En (β := β) hL hσ hβ.ne' hm hb a b ((sm a).mul (sm b)) (bhh a b)
    simp only [t, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← integral_const_mul]
    refine integral_mono (hi ((sm a).mul (sm a)) (bhh a a) (continuous_lf8 continuous_c0 wS x ρ σ)) ?_ fun U => ?_
    · have := hi ((sm a).mul (sm a)) (bhh a a) (continuous_const (y := (6 : ℝ)))
      refine this.congr (Eventually.of_forall fun U => ?_)
      simp only [Pi.mul_apply]; ring
    · have h6 := abs_S0_le (x := x) (ρ := ρ) (σ := σ) U
      simp only
      nlinarith [mul_self_nonneg (h a U)]
  -- Cauchy–Schwarz
  have mX : MemLp X 2 μ := memLp_cfg hX
  have mY : MemLp Y 2 μ := by
    refine memLp_finsetSum _ fun a _ => ?_
    obtain ⟨K, hK⟩ := (isCompact_range (cE a)).isBounded.exists_norm_le
    refine MemLp.of_bound (((sm a).mono hm).aestronglyMeasurable.mul (cE a).aestronglyMeasurable) (C a * K) ?_
    filter_upwards [hC a] with U h1
    rw [norm_mul]; exact mul_le_mul h1 (hK _ ⟨U, rfl⟩) (norm_nonneg _) (hC0 a)
  have cs := sq_integral_mul_le (mX.sub (mX.condExp (m := m) one_le_two)) mY
  have cs' : (∫ U, (X U - M U) * Y U ∂μ) ^ 2 ≤ (∫ U, (Var[X; μ | m]) U ∂μ) * ∫ U, Y U ^ 2 ∂μ := by
    rw [integral_condVar_eq hm]; exact cs
  set V := ∫ U, (Var[X; μ | m]) U ∂μ with hV
  have V0 : 0 ≤ V := condVar_integral_nonneg _
  have k1 : q ^ 2 ≤ (6 * β * V) * q := by
    calc q ^ 2 = β ^ 2 * (∫ U, (X U - M U) * Y U ∂μ) ^ 2 := by rw [← e1]; ring
      _ ≤ β ^ 2 * (V * ∫ U, Y U ^ 2 ∂μ) := mul_le_mul_of_nonneg_left cs' (sq_nonneg β)
      _ = β * V * (β * ∫ U, Y U ^ 2 ∂μ) := by ring
      _ ≤ β * V * (6 * q) := mul_le_mul_of_nonneg_left e2 (mul_nonneg hβ.le V0)
      _ = _ := by ring
  show q ≤ 6 * β * V
  rcases q0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact k1) h0

/-- **A step that removes nothing sees nothing turn**: the current turned about any axis at any link that was averaged is not seen after the step. -/
theorem still_only_if_commuting (hL : 2 ≤ L) (hβ : 0 < β) (hm : m ≤ MeasurableSpace.pi) (hb : Blind m x ρ) {X : LatticeConfig 2 L → ℝ} {X' : Fin 3 → LatticeConfig 2 L → ℝ}
    (hX : Continuous X) (hX' : ∀ a, Continuous (X' a)) (hd : ∀ a U, HasDerivAt (fun s => X (turnR x ρ (axis a) s U)) (X' a U) 0)
    (h0 : ∫ U, (Var[X; wilsonLaw L β | m]) U ∂(wilsonLaw L β) = 0) (a : Fin 3) : (wilsonLaw L β)[X' a | m] =ᵐ[wilsonLaw L β] 0 := by
  have := wilsonLaw_prob (L := L) β
  have h := drop_ge_square hL hβ hm hb hX hX' hd
  rw [h0, mul_zero] at h
  have hn : ∀ b, 0 ≤ ∫ U, ((wilsonLaw L β)[X' b | m]) U ^ 2 ∂(wilsonLaw L β) := fun b => integral_nonneg fun U => sq_nonneg _
  have ha : ∫ U, ((wilsonLaw L β)[X' a | m]) U ^ 2 ∂(wilsonLaw L β) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ a)).trans h) (hn a)
  have hi : Integrable (fun U => ((wilsonLaw L β)[X' a | m]) U ^ 2) (wilsonLaw L β) := ((memLp_cfg (hX' a)).condExp one_le_two).integrable_sq
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg _) hi).mp ha] with U hU
  exact pow_eq_zero_iff two_ne_zero |>.mp hU

/-- **Each doubling of the spacing**: let `Z` be the current as it is seen at the spacing `2ᵏ`, with continuous derivatives `Z'` when a link is turned that is not on a line of the
spacing `2ᵏ⁺¹`. What the doubling removes is at least the square of `Z'` still seen after it, over `6β`. -/
theorem step_drop_ge_square (hL : 2 ≤ L) (hβ : 0 < β) {k : ℕ} {i : Fin 4} (hi : i ≠ ρ) (hx : ¬ 2 ^ (k + 1) ∣ (x i).val) {X Z : LatticeConfig 2 L → ℝ}
    {Z' : Fin 3 → LatticeConfig 2 L → ℝ} (hZX : (wilsonLaw L β)[X | grid L (2 ^ k)] =ᵐ[wilsonLaw L β] Z) (hZ : Continuous Z) (hZ' : ∀ a, Continuous (Z' a))
    (hd : ∀ a U, HasDerivAt (fun s => Z (turnR x ρ (axis a) s U)) (Z' a U) 0) :
    ∑ a, ∫ U, ((wilsonLaw L β)[Z' a | grid L (2 ^ (k + 1))]) U ^ 2 ∂(wilsonLaw L β) ≤ 6 * β * drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) X k := by
  have := wilsonLaw_prob (L := L) β
  have h := drop_ge_square hL hβ (grid_le (2 ^ (k + 1))) (grid_blind_link hi hx) hZ hZ' hd
  have e : drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) X k = ∫ U, (Var[Z; wilsonLaw L β | grid L (2 ^ (k + 1))]) U ∂(wilsonLaw L β) := by
    rw [drop, integral_condVar_eq (grid_le _), integral_condVar_eq (grid_le _)]
    refine integral_congr_ae ?_
    filter_upwards [hZX, condExp_congr_ae (m := grid L (2 ^ (k + 1))) hZX] with U h1 h2
    rw [h1, h2]
  rwa [e]

/-! ### One link of the full lattice: the inequality closes on itself -/

/-- The three colours of the twist current on the two plaquettes, without the factor `β`. -/
def tws (c : SUN 2 → ℝ) (x : LatticeSite L) (ρ σ : Fin 4) (U : LatticeConfig 2 L) : ℝ := lf c wB (read8 x ρ σ U)

lemma seen_sq (hm : m ≤ MeasurableSpace.pi) {G : LatticeConfig 2 L → ℝ} (hG : Continuous G) :
    ∫ U, ((wilsonLaw L β)[G | m]) U ^ 2 ∂(wilsonLaw L β) = ∫ U, G U ^ 2 ∂(wilsonLaw L β) - ∫ U, (Var[G; wilsonLaw L β | m]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have mG : MemLp G 2 (wilsonLaw L β) := memLp_cfg hG
  have h := integral_condVar_add_variance_condExp hm mG
  rw [variance_eq_sub mG, variance_eq_sub (mG.condExp (m := m) one_le_two), integral_condExp hm] at h
  simp only [Pi.pow_apply] at h
  linarith

/-- The rotation of all the frames keeps what the other links show. -/
lemma others_turn : Measurable[others x ρ, others x ρ] (gaugeTransform fun _ => turn : LatticeConfig 2 L → LatticeConfig 2 L) := by
  have hc : Measurable fun u : SUN 2 => turn * u * turn⁻¹ := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hφ : Measurable fun (V : {l : Link L // l ≠ (x, ρ)} → SUN 2) (l : {l : Link L // l ≠ (x, ρ)}) => turn * V l * turn⁻¹ :=
    measurable_pi_lambda _ fun l => hc.comp (measurable_pi_apply l)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, hφ ht, rfl⟩

/-- The half of the symmetry between the colours: the rotation of all the frames keeps the state and what the other links show. -/
lemma var_turn_le {f f' : SUN 2 → ℝ} (hf : Continuous f) (hf' : Continuous f') (h : ∀ U, f (turn * U * turn⁻¹) = f' U) :
    ∫ U, (Var[tws f' x ρ σ; wilsonLaw L β | others x ρ]) U ∂(wilsonLaw L β) ≤ ∫ U, (Var[tws f x ρ σ; wilsonLaw L β | others x ρ]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set T : LatticeConfig 2 L → LatticeConfig 2 L := gaugeTransform fun _ => turn with hT
  have hTp : MeasurePreserving T (wilsonLaw L β) (wilsonLaw L β) :=
    tilted_preserving (measurePreserving_gaugeTransform 2 L _) (wilsonAction_continuous 2 L β).neg.measurable fun U => by
      simp only [wilsonAction_gaugeTransform]
  have cf : Continuous (tws (L := L) f x ρ σ) := continuous_lf8 hf wB x ρ σ
  have cf' : Continuous (tws (L := L) f' x ρ σ) := continuous_lf8 hf' wB x ρ σ
  have e : ∀ U, tws f' x ρ σ U = tws f x ρ σ (T U) := fun U => by simp only [tws, hT, read8_gauge, lf, h]
  have hTm : Measurable[others x ρ, others x ρ] T := others_turn
  set g := (wilsonLaw L β)[tws f x ρ σ | others x ρ] with hg
  have mg : MemLp g 2 (wilsonLaw L β) := (memLp_cfg cf).condExp one_le_two
  have sg : StronglyMeasurable[others x ρ] (g ∘ T) := stronglyMeasurable_condExp.comp_measurable hTm
  refine (condVar_le_of_fit others_le (memLp_cfg cf') (mg.comp_measurePreserving hTp) sg).trans ?_
  rw [integral_condVar_eq others_le]
  have h1 : ∫ U, (tws f' x ρ σ U - (g ∘ T) U) ^ 2 ∂(wilsonLaw L β) = ∫ U, (fun V => (tws f x ρ σ V - g V) ^ 2) (T U) ∂(wilsonLaw L β) := by
    congr 1; ext U; simp only [Function.comp, e]
  rw [h1, wilsonLaw_mean, wilsonExpectation_gaugeTransform 2 L β (fun _ => turn) (fun V => (tws f x ρ σ V - g V) ^ 2), ← wilsonLaw_mean]

lemma linkDrop_eq : linkDrop (L := L) β x ρ σ = β ^ 2 * ∫ U, (Var[tws c1 x ρ σ; wilsonLaw L β | others x ρ]) U ∂(wilsonLaw L β) := by
  have e : linkCurrent (L := L) β x ρ σ = β • tws c1 x ρ σ := rfl
  rw [linkDrop, e, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [condVar_smul (μ := wilsonLaw L β) (m := others x ρ) β (tws c1 x ρ σ)] with U hU
  rw [hU, Pi.smul_apply, smul_eq_mul]

/-- **Averaging one link removes at least the fraction `1/(3β + 1)` of the current's variance**, on the full lattice, at every coupling and size. -/
theorem linkDrop_fraction (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 0 < β) :
    ∫ U, linkCurrent β x ρ σ U ^ 2 ∂(wilsonLaw L β) ≤ (3 * β + 1) * linkDrop β x ρ σ := by
  have := wilsonLaw_prob (L := L) β
  have l0 := continuous_lf8 (L := L) continuous_c0 wB x ρ σ
  have l1 := continuous_lf8 (L := L) continuous_c1 wB x ρ σ
  have l2 := continuous_lf8 (L := L) continuous_c2 wB x ρ σ
  have l3 := continuous_lf8 (L := L) continuous_c3 wB x ρ σ
  set V : (SUN 2 → ℝ) → ℝ := fun c => ∫ U, (Var[tws c x ρ σ; wilsonLaw L β | others x ρ]) U ∂(wilsonLaw L β) with hV
  set b := ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) with hb
  have h := drop_ge_square (β := β) (x := x) (ρ := ρ) (m := others x ρ) hL hβ others_le others_blind (X := tws c1 x ρ σ)
    (X' := ![tws c0 x ρ σ, tws c3 x ρ σ, fun U => -tws c2 x ρ σ U]) l1 (fun a => by fin_cases a; exacts [l0, l3, l2.neg]) (fun a U => by
      have d := d1 (axis a) wB (read8 x ρ σ U)
      simp only [tws, read8_turnR hL x hσ]
      refine d.congr_deriv ?_
      fin_cases a <;> simp [axis, ax1, ax2, ax3, tws])
  have h' : 0 ≤ ∫ U, ((wilsonLaw L β)[tws c0 x ρ σ | others x ρ]) U ^ 2 ∂(wilsonLaw L β) := integral_nonneg fun U => sq_nonneg _
  have n2 : ∫ U, ((wilsonLaw L β)[fun U => -tws c2 x ρ σ U | others x ρ]) U ^ 2 ∂(wilsonLaw L β) =
      ∫ U, ((wilsonLaw L β)[tws c2 x ρ σ | others x ρ]) U ^ 2 ∂(wilsonLaw L β) := by
    refine integral_congr_ae ?_
    filter_upwards [condExp_neg (μ := wilsonLaw L β) (tws c2 x ρ σ) (others x ρ)] with U hU
    have hU' : ((wilsonLaw L β)[fun U => -tws c2 x ρ σ U | others x ρ]) U = -((wilsonLaw L β)[tws c2 x ρ σ | others x ρ]) U := hU
    simp only [hU', neg_sq]
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  rw [n2] at h
  have s3 := seen_sq (β := β) (m := others x ρ) (G := tws c3 x ρ σ) others_le l3
  have s2 := seen_sq (β := β) (m := others x ρ) (G := tws c2 x ρ σ) others_le l2
  have b12 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun _ _ _ b1 _ _ => b1 ^ 2
  have b23 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun _ _ _ _ b2 _ => b2 ^ 2
  have e2 : ∫ U, tws c2 x ρ σ U ^ 2 ∂(wilsonLaw L β) = b := b12.symm
  have e3 : ∫ U, tws c3 x ρ σ U ^ 2 ∂(wilsonLaw L β) = b := (b12.trans b23).symm
  have v21 : V c2 ≤ V c1 := var_turn_le continuous_c1 continuous_c2 turn_c1
  have v32 : V c3 ≤ V c2 := var_turn_le continuous_c2 continuous_c3 turn_c2
  have hD : linkDrop β x ρ σ = β ^ 2 * V c1 := linkDrop_eq
  have hX : ∫ U, linkCurrent β x ρ σ U ^ 2 ∂(wilsonLaw L β) = β ^ 2 * b := by
    rw [hb, ← integral_const_mul]; congr 1; ext U
    show (β * lf c1 wB (read8 x ρ σ U)) ^ 2 = _
    ring
  rw [s3, s2, e2, e3] at h
  have k : b ≤ (3 * β + 1) * V c1 := by
    change _ + (b - V c3) + (b - V c2) ≤ 6 * β * V c1 at h
    linarith
  rw [hD, hX]
  nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg β)]

/-- **One link of the full lattice: the drop is at least `m²/(18 + 6/β)`**, `m` the mean plaquette, for every `β > 0`. -/
theorem linkDrop_ge_sq (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 0 < β) : meanFull L β x ρ σ ^ 2 / (18 + 6 / β) ≤ linkDrop β x ρ σ := by
  have h := linkDrop_fraction (x := x) hL hσ hβ
  have hc := current_sq_ge (x := x) hL hσ hβ
  have hX : ∫ U, linkCurrent β x ρ σ U ^ 2 ∂(wilsonLaw L β) = β ^ 2 * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) := by
    rw [← integral_const_mul]; congr 1; ext U
    show (β * lf c1 wB (read8 x ρ σ U)) ^ 2 = _
    ring
  rw [hX] at h
  have h1 : β * meanFull L β x ρ σ ^ 2 ≤ 6 * ((3 * β + 1) * linkDrop β x ρ σ) := by nlinarith [mul_le_mul_of_nonneg_left hc hβ.le]
  rw [div_le_iff₀ (by positivity)]
  have e : β * (linkDrop β x ρ σ * (18 + 6 / β)) = 6 * ((3 * β + 1) * linkDrop β x ρ σ) := by field_simp; ring
  exact le_of_mul_le_mul_left (by rw [e]; exact h1) hβ

/-- On every size of lattice, at `β ≥ 256`: at least `1/73`. -/
theorem linkDrop_uniform (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 256 ≤ β) : 1 / 73 ≤ linkDrop β x ρ σ := by
  have hβ0 : 0 < β := by linarith
  refine le_trans ?_ (linkDrop_ge_sq hL hσ hβ0)
  have hm := half_le_meanPlaquette (L := L) hβ x hσ.symm
  have hq : 6 / β ≤ 1 / 4 := by rw [div_le_iff₀ hβ0]; linarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

end Lattice

end RH.SharedLink

end
