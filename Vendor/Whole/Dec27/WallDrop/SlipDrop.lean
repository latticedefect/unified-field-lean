import Vendor.Whole.Dec25.WeakCoupling.WallTwist

/-!
# The part of a wall twist that light does not have: what slips out of its colour, at every doubling

Tom, 2026-12-27: "Start the wall twist. Prove its drop at the fourth doubling; the full 4β count stays open".

Wilson's SU(2) state on `(ℤ/L)⁴`, every plaquette in the weight. The flux `Q` through a big plaquette of side `2ʳ`, `r = k + 1`, stands on the wall at a corner `y`. Its colour can be carried round the block in two ways: along the wall, which is still seen at
the spacing `2ᵏ⁺¹`, or through the middle of the block at the depth `2ᵏ`, which is seen at `2ᵏ` and not after the doubling. The two differ by the loop `H = way` between them, and the current `slip a H Q = c_a(Q) − c_a(H Q H⁻¹)` is what `WallTwist` calls the leak.

* `frames_sum`: a frame held by the other links changes nothing for the three colours together (`LinkAdd.frame_sum`, for any current).
* **`carried_fraction`**: a held flux carried across one link that is averaged loses at least the fraction `1/(3β/4 + 1)` of its square in each colour.
* `loop_sq_ge`: the mean of `½tr` of a loop, squared, is at most `6β` times the mean square of its flux in one colour.
* **`slip_drop`**: so at every doubling `2ᵏ → 2ᵏ⁺¹` the drop of `β · slip` is at least `M²/(9/2 + 6/β)`, `M` the mean of `½tr` over the big plaquette, for every `β > 0`, every `L` and each colour.
* For light it is exactly zero, at every doubling and every coupling: `RH.SharedLink.slip_commute`.

**Triviality check.** The bound uses one link of the middle line, all others held, so it is not sharp. It is not a bound of light's part: with commuting colours the current vanishes identically.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WallDrop

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit RH.SharedLink Filter Topology Finset
open YMCentre.StrongCoupling (updateLink)
open YMIRBasin.ConcreteLink (Link)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {e : LatticeSite L} {ρ σ ω : Fin 4}

/-! ### What the other links hold -/

/-- `W` does not read the link `(e, ρ)`. -/
def Held (e : LatticeSite L) (ρ : Fin 4) (W : LatticeConfig 2 L → SUN 2) : Prop := ∀ U v, W (updateLink U e ρ v) = W U

/-- `W` turns with the frames when all are turned alike. -/
def Cov (W : LatticeConfig 2 L → SUN 2) : Prop := ∀ U, W (gaugeTransform (fun _ => turn) U) = turn * W U * turn⁻¹

lemma held_of_blind {m : MeasurableSpace (LatticeConfig 2 L)} (hb : Blind m e ρ) {W : LatticeConfig 2 L → SUN 2} (hW : Measurable[m] W) : Held e ρ W := fun U v =>
  (hb (W ⁻¹' {W U}) (hW (measurableSet_singleton _)) U v).mpr rfl

lemma Held.mul {W V : LatticeConfig 2 L → SUN 2} (hW : Held e ρ W) (hV : Held e ρ V) : Held e ρ fun U => W U * V U := fun U v => by simp only [hW U v, hV U v]
lemma Held.inv {W : LatticeConfig 2 L → SUN 2} (hW : Held e ρ W) : Held e ρ fun U => (W U)⁻¹ := fun U v => by simp only [hW U v]
lemma Cov.mul {W V : LatticeConfig 2 L → SUN 2} (hW : Cov W) (hV : Cov V) : Cov fun U => W U * V U := fun U => by simp only [hW U, hV U]; group
lemma Cov.inv {W : LatticeConfig 2 L → SUN 2} (hW : Cov W) : Cov fun U => (W U)⁻¹ := fun U => by simp only [hW U]; group
lemma cov_line (ν : Fin 4) (n : ℕ) (y : LatticeSite L) : Cov fun U : LatticeConfig 2 L => lineHol U ν n y := fun U => lineHol_gauge _ U ν n y

/-- **The colour frame does not matter to the three colours together**, for any current. -/
theorem frames_sum (hL : 2 ≤ L) {W : LatticeConfig 2 L → SUN 2} (hW : Continuous W) (hb : Held e ρ W) {B : Fin 3 → LatticeConfig 2 L → ℝ} (cB : ∀ b, Continuous (B b)) :
    ∑ a, ∫ U, (Var[fun U => ad (W U) (fun b => B b U) a; wilsonLaw L β | off ({(e, ρ)} : Set (Link L))]) U ∂(wilsonLaw L β) =
      ∑ a, ∫ U, (Var[B a; wilsonLaw L β | off ({(e, ρ)} : Set (Link L))]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set F : Fin 3 → LatticeConfig 2 L → ℝ := fun a U => ad (W U) (fun b => B b U) a with hF
  have cF : ∀ a, Continuous (F a) := fun a => by
    simp only [hF, ad]
    exact continuous_finsetSum _ fun b _ => (cB b).mul ((continuous_cv a).comp ((hW.mul continuous_const).mul hW.inv))
  have e1 : ∀ a U, linkMean β (e, ρ) (F a) U = ad (W U) (fun b => linkMean β (e, ρ) (B b) U) a := fun a U => by
    have hc : ∀ b, Continuous fun v : SUN 2 => B b (updateLink U e ρ v) * linkW β (e, ρ) U v := fun b =>
      ((cB b).comp (continuous_upd_right e ρ U)).mul (continuous_linkW_right (e, ρ) U)
    have hi : ∀ b, Integrable (fun v : SUN 2 => cv a (W U * unit b * (W U)⁻¹) * (B b (updateLink U e ρ v) * linkW β (e, ρ) U v)) (sunHaar 2) := fun b => (integrable_sunHaar (hc b)).const_mul _
    have e2 : ∀ v, F a (updateLink U e ρ v) * linkW β (e, ρ) U v = ∑ b, cv a (W U * unit b * (W U)⁻¹) * (B b (updateLink U e ρ v) * linkW β (e, ρ) U v) := fun v => by
      simp only [hF]
      rw [hb, ad, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    simp only [linkMean, e2]
    rw [integral_finsetSum _ fun b _ => hi b, ad, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]; ring
  rw [Finset.sum_congr rfl fun a _ => var_link (β := β) hL (e, ρ) (cF a), Finset.sum_congr rfl fun a _ => var_link (β := β) hL (e, ρ) (cB a)]
  have i1 : ∀ a, Integrable (fun U => (F a U - linkMean β (e, ρ) (F a) U) ^ 2) (wilsonLaw L β) := fun a => ic (((cF a).sub (continuous_linkMean _ (cF a))).pow 2)
  have i2 : ∀ a, Integrable (fun U => (B a U - linkMean β (e, ρ) (B a) U) ^ 2) (wilsonLaw L β) := fun a => ic (((cB a).sub (continuous_linkMean _ (cB a))).pow 2)
  rw [← integral_finsetSum _ fun a _ => i1 a]
  refine Eq.trans ?_ (integral_finsetSum _ fun a _ => i2 a)
  congr 1; ext U
  have e3 : ∀ a, F a U - linkMean β (e, ρ) (F a) U = ad (W U) (fun b => B b U - linkMean β (e, ρ) (B b) U) a := fun a => by
    rw [e1]; simp only [hF, ad, sub_mul, Finset.sum_sub_distrib]
  simp only [e3]
  exact ad_norm _ _

/-! ### A held flux, carried across one link -/

/-- The flux `V` carried across the link `(e, ρ)`, from its start to its end. -/
def across (e : LatticeSite L) (ρ : Fin 4) (V : LatticeConfig 2 L → SUN 2) (U : LatticeConfig 2 L) : SUN 2 := (U e ρ)⁻¹ * V U * U e ρ

lemma continuous_across {V : LatticeConfig 2 L → SUN 2} (hV : Continuous V) : Continuous (across e ρ V) := ((continuous_link e ρ).inv.mul hV).mul (continuous_link e ρ)

lemma cov_across {V : LatticeConfig 2 L → SUN 2} (hV : Cov V) : Cov (across e ρ V) := fun U => by
  have h : gaugeTransform (fun _ => turn) U e ρ = turn * U e ρ * turn⁻¹ := rfl
  rw [across, h, hV, across]; group

/-- The colour of a flux between two turns, as the turn grows. -/
lemma conj_poly (a : Fin 3) (Q : SUN 2) (s : ℝ) : cv 0 ((rot (axis a) s)⁻¹ * Q * rot (axis a) s) =
    cv 0 Q * Real.cos s ^ 2 + (cv 0 (Q * unit a) - cv 0 (unit a * Q)) * (Real.cos s * Real.sin s) + -cv 0 (unit a * Q * unit a) * Real.sin s ^ 2 := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axis, ax1, ax2, ax3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, c0_rot, c1_rot, c2_rot, c3_rot, cv, unit, c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv,
    c0_su2, c1_su2, c2_su2, c3_su2] <;> ring

lemma conj_deriv (a : Fin 3) (Q : SUN 2) : HasDerivAt (fun s => cv 0 ((rot (axis a) s)⁻¹ * Q * rot (axis a) s)) (cv 0 (Q * unit a) - cv 0 (unit a * Q)) 0 := by
  simp only [conj_poly]
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  refine ((((hc.pow 2).const_mul (cv 0 Q)).add ((hc.mul hs).const_mul _)).add ((hs.pow 2).const_mul _)).congr_deriv ?_
  simp

lemma across_turn {V : LatticeConfig 2 L → SUN 2} (hV : Held e ρ V) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    across e ρ V (turnR e ρ a s U) = (rot a s)⁻¹ * across e ρ V U * rot a s := by
  have h1 : V (turnR e ρ a s U) = V U := hV U _
  rw [across, h1, across]
  simp only [turnR, updateLink_same]; group

lemma seen_mul {m : MeasurableSpace (LatticeConfig 2 L)} (c : ℝ) (G : LatticeConfig 2 L → ℝ) :
    ∫ U, ((wilsonLaw L β)[fun U => c * G U | m]) U ^ 2 ∂(wilsonLaw L β) = c ^ 2 * ∫ U, ((wilsonLaw L β)[G | m]) U ^ 2 ∂(wilsonLaw L β) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [condExp_smul (μ := wilsonLaw L β) c G m] with U hU
  have hU' : ((wilsonLaw L β)[fun U => c * G U | m]) U = c * ((wilsonLaw L β)[G | m]) U := hU
  simp only [hU']; ring

/-- For a flux that turns with the frames each colour carries a third. -/
lemma cov_third {P : LatticeConfig 2 L → SUN 2} (cP : Continuous P) (hP : Cov P) : 3 * ∫ U, cv 0 (P U) ^ 2 ∂(wilsonLaw L β) = ∫ U, (1 - c0 (P U) ^ 2) ∂(wilsonLaw L β) := by
  have c : ∀ a, Continuous fun U => cv a (P U) ^ 2 := fun a => ((continuous_cv a).comp cP).pow 2
  have h1 := sq_turn (β := β) (G := fun U => cv 0 (P U)) (G' := fun U => cv 1 (P U)) fun U => by simp only [hP U]; exact turn_c1 _
  have h2 := sq_turn (β := β) (G := fun U => cv 1 (P U)) (G' := fun U => cv 2 (P U)) fun U => by simp only [hP U]; exact turn_c2 _
  have e1 : ∀ U, 1 - c0 (P U) ^ 2 = ∑ a, cv a (P U) ^ 2 := fun U => (cv_sq _).symm
  simp only [e1]
  rw [integral_finsetSum _ fun a _ => ic (c a), Fin.sum_univ_three]
  linarith

/-- **A held flux carried across one averaged link loses at least the fraction `1/(3β/4 + 1)`** of its square, here at the end of the link. -/
theorem across_fraction (hL : 2 ≤ L) (hβ : 0 < β) {V : LatticeConfig 2 L → SUN 2} (cV : Continuous V) (hV : Held e ρ V) (kV : Cov V) :
    ∫ U, cv 0 (across e ρ V U) ^ 2 ∂(wilsonLaw L β) ≤ (3 * β / 4 + 1) * ∫ U, (Var[fun U => cv 0 (across e ρ V U); wilsonLaw L β | off ({(e, ρ)} : Set (Link L))]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set m := off ({(e, ρ)} : Set (Link L)) with hm
  set g : Fin 3 → LatticeConfig 2 L → ℝ := fun a U => cv a (across e ρ V U) with hg
  have cg : ∀ a, Continuous (g a) := fun a => (continuous_cv a).comp (continuous_across cV)
  have kP := cov_across (e := e) (ρ := ρ) kV
  have t01 : ∀ U, g 0 (gaugeTransform (fun _ => turn) U) = g 1 U := fun U => by simp only [hg, kP U]; exact turn_c1 _
  have t12 : ∀ U, g 1 (gaugeTransform (fun _ => turn) U) = g 2 U := fun U => by simp only [hg, kP U]; exact turn_c2 _
  have h := drop_ge_square (β := β) (x := e) (ρ := ρ) hL hβ (off_le _) (off_blind (Set.mem_singleton (e, ρ))) (X := g 0)
    (X' := ![fun _ => 0, fun U => 2 * g 2 U, fun U => -2 * g 1 U]) (cg 0) (fun a => by fin_cases a; exacts [continuous_const, continuous_const.mul (cg 2), continuous_const.mul (cg 1)]) fun a U => by
      simp only [hg, across_turn hV]
      refine (conj_deriv a _).congr_deriv ?_
      fin_cases a
      · show cv 0 (_ * unit 0) - cv 0 (unit 0 * _) = 0
        colours; ring
      · show cv 0 (_ * unit 1) - cv 0 (unit 1 * _) = 2 * cv 2 (across e ρ V U)
        colours; ring
      · show cv 0 (_ * unit 2) - cv 0 (unit 2 * _) = -2 * cv 1 (across e ρ V U)
        colours; ring
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  rw [seen_mul, seen_mul, seen_sq (off_le _) (cg 2), seen_sq (off_le _) (cg 1), sq_turn (β := β) t12, sq_turn (β := β) t01] at h
  have h0 : 0 ≤ ∫ U, ((wilsonLaw L β)[fun _ => (0 : ℝ) | m]) U ^ 2 ∂(wilsonLaw L β) := integral_nonneg fun U => sq_nonneg _
  have v1 := var_turn (β := β) ({(e, ρ)} : Set (Link L)) (cg 0) (cg 1) t01
  have v2 := var_turn (β := β) ({(e, ρ)} : Set (Link L)) (cg 1) (cg 2) t12
  linarith

/-- The same, read in any colour frame that the other links hold. -/
theorem carried_fraction (hL : 2 ≤ L) (hβ : 0 < β) {W V : LatticeConfig 2 L → SUN 2} (cW : Continuous W) (cV : Continuous V) (hW : Held e ρ W) (hV : Held e ρ V) (kW : Cov W) (kV : Cov V) (a : Fin 3) :
    ∫ U, cv 0 (V U) ^ 2 ∂(wilsonLaw L β) ≤ (3 * β / 4 + 1) * ∫ U, (Var[fun U => cv a (W U * across e ρ V U * (W U)⁻¹); wilsonLaw L β | off ({(e, ρ)} : Set (Link L))]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have cA := continuous_across (e := e) (ρ := ρ) cV
  have kA := cov_across (e := e) (ρ := ρ) kV
  have h0 := across_fraction (β := β) hL hβ cV hV kV
  have hs := frames_sum (β := β) hL cW hW (B := fun b U => cv b (across e ρ V U)) fun b => (continuous_cv b).comp cA
  have eF : ∀ a, (fun U => ad (W U) (fun b => cv b (across e ρ V U)) a) = fun U => cv a (W U * across e ρ V U * (W U)⁻¹) := fun a => by
    funext U; rw [cv_frame]; rfl
  simp only [eF] at hs
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
  have k : Cov fun U => W U * across e ρ V U * (W U)⁻¹ := (kW.mul kA).mul kW.inv
  have c : ∀ a, Continuous fun U => cv a (W U * across e ρ V U * (W U)⁻¹) := fun a => (continuous_cv a).comp ((cW.mul cA).mul cW.inv)
  have c' : ∀ a, Continuous fun U => cv a (across e ρ V U) := fun a => (continuous_cv a).comp cA
  have f1 := var_turn (β := β) ({(e, ρ)} : Set (Link L)) (c 0) (c 1) fun U => by simp only [k U]; exact turn_c1 _
  have f2 := var_turn (β := β) ({(e, ρ)} : Set (Link L)) (c 1) (c 2) fun U => by simp only [k U]; exact turn_c2 _
  have f3 := var_turn (β := β) ({(e, ρ)} : Set (Link L)) (c 2) (c 0) fun U => by simp only [k U]; exact turn_c3 _
  have g2 := var_turn (β := β) ({(e, ρ)} : Set (Link L)) (c' 1) (c' 2) fun U => by simp only [kA U]; exact turn_c2 _
  have g3 := var_turn (β := β) ({(e, ρ)} : Set (Link L)) (c' 2) (c' 0) fun U => by simp only [kA U]; exact turn_c3 _
  -- the square of the flux does not see the link
  have s1 := cov_third (β := β) cV kV
  have s2 := cov_third (β := β) cA kA
  have s3 : ∀ U, c0 (across e ρ V U) = c0 (V U) := fun U => by
    have := c0_conj (U e ρ)⁻¹ (V U); rwa [inv_inv] at this
  simp only [s3] at s2
  have hb : ∫ U, cv 0 (V U) ^ 2 ∂(wilsonLaw L β) = ∫ U, cv 0 (across e ρ V U) ^ 2 ∂(wilsonLaw L β) := by linarith
  rw [hb]
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- **The mean of `½tr` of a loop, squared, is at most `6β` times the mean square of its flux**, if some link turns the loop. -/
theorem loop_sq_ge (hL : 2 ≤ L) (hβ : 0 < β) {Q : LatticeConfig 2 L → SUN 2} (cQ : Continuous Q) (hQ : ∀ a s U, Q (turnR e ρ a s U) = Q U * rot a s) :
    (∫ U, c0 (Q U) ∂(wilsonLaw L β)) ^ 2 ≤ 6 * β * ∫ U, cv 0 (Q U) ^ 2 ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have cB : ∀ a, Continuous fun U : LatticeConfig 2 L => cv 0 (Q U * unit a) := fun a => (continuous_cv 0).comp (cQ.mul continuous_const)
  have c1' : Continuous fun U : LatticeConfig 2 L => cv 0 (Q U) := (continuous_cv 0).comp cQ
  have hle : off ({(e, ρ)} : Set (Link L)) ≤ MeasurableSpace.pi := off_le _
  have h := drop_ge_square (β := β) (x := e) (ρ := ρ) hL hβ hle (off_blind (Set.mem_singleton _)) (X := fun U => cv 0 (Q U)) (X' := fun a U => cv 0 (Q U * unit a)) c1' cB fun a U => by
    simp only [hQ]
    have d := deriv_mid 0 a (Q U) 1
    simp only [mul_one] at d
    exact d
  have hn : ∀ a, 0 ≤ ∫ U, ((wilsonLaw L β)[fun U => cv 0 (Q U * unit a) | off ({(e, ρ)} : Set (Link L))]) U ^ 2 ∂(wilsonLaw L β) := fun a => integral_nonneg fun U => sq_nonneg _
  have h0 := (Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ (0 : Fin 3))).trans h
  set g := (wilsonLaw L β)[fun U => cv 0 (Q U * unit 0) | off ({(e, ρ)} : Set (Link L))] with hg
  have mg : MemLp g 2 (wilsonLaw L β) := (memLp_cfg (cB 0)).condExp one_le_two
  have e1 : ∫ U, g U ∂(wilsonLaw L β) = ∫ U, c0 (Q U) ∂(wilsonLaw L β) := by
    rw [hg, integral_condExp hle]; congr 1; ext U; colours; ring
  have cs := sq_integral_mul_le mg (memLp_const (μ := wilsonLaw L β) (p := 2) (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at cs
  have l3 : ∫ U, (Var[fun U => cv 0 (Q U); wilsonLaw L β | off ({(e, ρ)} : Set (Link L))]) U ∂(wilsonLaw L β) ≤ ∫ U, cv 0 (Q U) ^ 2 ∂(wilsonLaw L β) := by
    refine (condVar_le_of_fit hle (memLp_cfg c1') (g := fun _ => 0) (memLp_const 0) stronglyMeasurable_const).trans (le_of_eq ?_)
    simp
  rw [← e1]
  exact cs.trans (h0.trans (mul_le_mul_of_nonneg_left l3 (by positivity)))

/-! ### Round the block -/

/-- The loop between the two ways round the block, read at the far corner: `R` links along the wall and back through the depth `r`. -/
def way (x : LatticeSite L) (ρ σ : Fin 4) (R r : ℕ) (U : LatticeConfig 2 L) : SUN 2 :=
  lineHol U σ r (along x ρ R) * (lineHol U ρ R (along x σ r))⁻¹ * (lineHol U σ r x)⁻¹ * lineHol U ρ R x

/-- What slips when the colour of the big plaquette `(x, ρ, ω)` is carried through the middle of the block, at the depth `2ᵏ`, and not along the wall. -/
def wallSlip (a : Fin 3) (x : LatticeSite L) (ρ σ ω : Fin 4) (k : ℕ) (U : LatticeConfig 2 L) : ℝ := slip a (way x ρ σ (2 ^ (k + 1)) (2 ^ k) U) (bigB x ρ ω (2 ^ (k + 1)) U)

lemma continuous_way (x : LatticeSite L) (R r : ℕ) : Continuous (way (L := L) x ρ σ R r) :=
  (((continuous_lineHol σ r _).mul (continuous_lineHol ρ R _).inv).mul (continuous_lineHol σ r _).inv).mul (continuous_lineHol ρ R _)

lemma continuous_wallSlip (a : Fin 3) (x : LatticeSite L) (k : ℕ) : Continuous (wallSlip (L := L) a x ρ σ ω k) :=
  ((continuous_cv a).comp continuous_bigB).sub ((continuous_cv a).comp (((continuous_way x _ _).mul continuous_bigB).mul (continuous_way x _ _).inv))

/-- The coarse lattice holds its lines, so it holds nothing of a link off them. -/
lemma grid_off {r : ℕ} {i : Fin 4} (hi : i ≠ ρ) (hx : ¬ r ∣ (e i).val) : grid L r ≤ off ({(e, ρ)} : Set (Link L)) := by
  refine Measurable.comap_le (@measurable_pi_lambda _ _ _ (off ({(e, ρ)} : Set (Link L))) _ _ fun l => line_outside l.2 r l.1.1 fun j _ hc => hx ?_)
  have h : (along l.1.1 l.2 j, l.2) = (e, ρ) := hc
  have h1 : l.2 = ρ := congrArg Prod.snd h
  have h2 : along l.1.1 l.2 j = e := congrArg Prod.fst h
  rw [← h2, along_ne _ (h1 ▸ hi)]
  exact l.1.2 i

lemma bigB_seen {r : ℕ} (hr : r ∣ L) {x : LatticeSite L} (hx : Coarse r x) : Measurable[grid L r] (bigB x ρ ω r) := by
  have hb := coarse_back (σ := ω) hr hx
  exact (((line_seen (coarse_along hr hb ρ) ω).inv.mul (line_seen hb ρ).inv).mul (line_seen hb ω)).mul (line_seen hx ρ)

lemma cov_bigB (x : LatticeSite L) (r : ℕ) : Cov (bigB (L := L) x ρ ω r) :=
  (((cov_line _ _ _).inv.mul (cov_line _ _ _).inv).mul (cov_line _ _ _)).mul (cov_line _ _ _)

/-- **What slips out of its colour at the doubling from `2ᵏ` to `2ᵏ⁺¹`**: at least `M²/(9/2 + 6/β)`, `M` the mean of `½tr` over the big plaquette whose flux it is, at every coupling and on every size of lattice. For light it is zero (`slip_commute`). -/
theorem slip_drop (hβ : 0 < β) {k : ℕ} (hL : 2 ^ (k + 1) ∣ L) (hlt : 2 ^ (k + 1) < L) (hσ : σ ≠ ρ) (hω : ω ≠ ρ) {x : LatticeSite L} (hx : Coarse (2 ^ (k + 1)) x) (a : Fin 3) :
    (∫ U, c0 (bigB x ρ ω (2 ^ (k + 1)) U) ∂(wilsonLaw L β)) ^ 2 / (9 / 2 + 6 / β) ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * wallSlip a x ρ σ ω k U) k := by
  have := wilsonLaw_prob (L := L) β
  have hk : 2 ^ k ∣ L := (pow_dvd_pow 2 k.le_succ).trans hL
  have r0 : 0 < 2 ^ k := Nat.two_pow_pos k
  have hR2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  have hxk : Coarse (2 ^ k) x := fun i => (pow_dvd_pow 2 k.le_succ).trans (hx i)
  set r := 2 ^ k with hr
  set R := 2 ^ (k + 1) with hR
  have hL2 : 2 ≤ L := by omega
  -- the last fine link of the middle line
  set y := along x σ r with hy
  set e := last y ρ R with he
  have eσ : ¬ R ∣ (e σ).val := by
    rw [he, last, along_ne _ hσ, hy, along_self, ZMod.val_add, ZMod.val_natCast]
    intro hc
    have h1 := (Nat.dvd_mod_iff hL).mp hc
    have h2 := (Nat.dvd_add_right (hx σ)).mp h1
    have h3 := Nat.le_of_dvd (by rw [Nat.mod_eq_of_lt (by omega)]; exact r0) h2
    rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
  have hle : grid L R ≤ off ({(e, ρ)} : Set (Link L)) := grid_off hσ eσ
  have hbl : Blind (grid L R) e ρ := grid_blind_link hσ eσ
  -- the pieces
  let Q : LatticeConfig 2 L → SUN 2 := bigB x ρ ω R
  let S₁ : LatticeConfig 2 L → SUN 2 := fun U => lineHol U σ r (along x ρ R)
  let S₀ : LatticeConfig 2 L → SUN 2 := fun U => lineHol U σ r x
  let P : LatticeConfig 2 L → SUN 2 := fun U => lineHol U ρ (R - 1) y
  let l₀ : LatticeConfig 2 L → SUN 2 := fun U => lineHol U ρ R x
  let T : LatticeConfig 2 L → SUN 2 := fun U => (P U)⁻¹ * (S₀ U)⁻¹ * l₀ U
  let V : LatticeConfig 2 L → SUN 2 := fun U => T U * Q U * (T U)⁻¹
  have sQ : Measurable[grid L R] Q := bigB_seen hL hx
  have cQ : Continuous Q := continuous_bigB
  have cS₁ : Continuous S₁ := continuous_lineHol σ r _
  have cT : Continuous T := ((continuous_lineHol ρ _ _).inv.mul (continuous_lineHol σ r _).inv).mul (continuous_lineHol ρ R _)
  have cV : Continuous V := (cT.mul cQ).mul cT.inv
  have hS₁ : Held e ρ S₁ := fun U v => lineHol_update U v σ r _ fun _ _ hc => hσ hc.2
  have hS₀ : Held e ρ S₀ := fun U v => lineHol_update U v σ r _ fun _ _ hc => hσ hc.2
  have hP : Held e ρ P := fun U v => lineHol_update U v ρ (R - 1) y fun t ht hc => by
    have h := congrFun hc.1 ρ
    rw [he, last, along_self, along_self, add_right_inj] at h
    exact absurd (cast_inj' (by omega) (by omega) h) (by omega)
  have hl₀ : Held e ρ l₀ := held_of_blind hbl (line_seen hx ρ)
  have hQ : Held e ρ Q := held_of_blind hbl sQ
  have hT : Held e ρ T := (hP.inv.mul hS₀.inv).mul hl₀
  have hV : Held e ρ V := (hT.mul hQ).mul hT.inv
  have kQ : Cov Q := cov_bigB x R
  have kT : Cov T := ((cov_line _ _ _).inv.mul (cov_line _ _ _).inv).mul (cov_line _ _ _)
  have kV : Cov V := (kT.mul kQ).mul kT.inv
  -- the carried flux, across the link
  have eG : ∀ U, way x ρ σ R r U * Q U * (way x ρ σ R r U)⁻¹ = S₁ U * across e ρ V U * (S₁ U)⁻¹ := fun U => by
    have h1 : lineHol U ρ R y = P U * U e ρ := by
      have h2 : R = (R - 1) + 1 := by omega
      show lineHol U ρ R y = lineHol U ρ (R - 1) y * U (along y ρ (R - 1)) ρ
      conv_lhs => rw [h2, lineHol_add]
      simp [lineHol]
    show lineHol U σ r (along x ρ R) * (lineHol U ρ R y)⁻¹ * (lineHol U σ r x)⁻¹ * lineHol U ρ R x * Q U * (lineHol U σ r (along x ρ R) * (lineHol U ρ R y)⁻¹ * (lineHol U σ r x)⁻¹ * lineHol U ρ R x)⁻¹ = _
    rw [h1]
    show S₁ U * (P U * U e ρ)⁻¹ * (S₀ U)⁻¹ * l₀ U * Q U * (S₁ U * (P U * U e ρ)⁻¹ * (S₀ U)⁻¹ * l₀ U)⁻¹ = S₁ U * ((U e ρ)⁻¹ * ((P U)⁻¹ * (S₀ U)⁻¹ * l₀ U * Q U * ((P U)⁻¹ * (S₀ U)⁻¹ * l₀ U)⁻¹) * U e ρ) * (S₁ U)⁻¹
    group
  set G : LatticeConfig 2 L → ℝ := fun U => cv a (S₁ U * across e ρ V U * (S₁ U)⁻¹) with hG
  have cG : Continuous G := (continuous_cv a).comp ((cS₁.mul (continuous_across cV)).mul cS₁.inv)
  have eX : (fun U => β * wallSlip a x ρ σ ω k U) = fun U => β * (cv a (Q U) - G U) := by
    funext U; rw [wallSlip, slip, ← hr, ← hR, eG U]
  -- what is seen
  have sX : StronglyMeasurable[grid L r] fun U => β * wallSlip a x ρ σ ω k U := by
    have g2 : grid L R ≤ grid L r := by have := grid_double (L := L) hk; rwa [show 2 * r = R by omega] at this
    have m1 : Measurable[grid L r] Q := sQ.mono g2 le_rfl
    have m2 : ∀ {z : LatticeSite L}, Coarse r z → ∀ ν, Measurable[grid L r] fun U : LatticeConfig 2 L => lineHol U ν R z := fun {z} hz ν => by
      have e2 : (fun U : LatticeConfig 2 L => lineHol U ν R z) = fun U => lineHol U ν r z * lineHol U ν r (along z ν r) := by
        funext U; rw [← lineHol_add, ← hR2]
      rw [e2]; exact (line_seen hz ν).mul (line_seen (coarse_along hk hz ν) ν)
    have cxR : Coarse r (along x ρ R) := by
      have := coarse_along hL hx ρ; exact fun i => (pow_dvd_pow 2 k.le_succ).trans (this i)
    have m3 : Measurable[grid L r] (way x ρ σ R r) := (((line_seen cxR σ).mul (m2 (coarse_along hk hxk σ) ρ).inv).mul (line_seen hxk σ).inv).mul (m2 hxk ρ)
    have m4 : Measurable[grid L r] (wallSlip a x ρ σ ω k) := ((continuous_cv a).measurable.comp m1).sub ((continuous_cv a).measurable.comp ((m3.mul m1).mul m3.inv))
    exact (m4.const_mul β).stronglyMeasurable
  have sq : StronglyMeasurable[grid L R] fun U => cv a (Q U) := ((continuous_cv a).measurable.comp sQ).stronglyMeasurable
  have cX : Continuous fun U => β * wallSlip (L := L) a x ρ σ ω k U := continuous_const.mul (continuous_wallSlip a x k)
  have cq : Continuous fun U => cv a (Q U) := (continuous_cv a).comp cQ
  have eD : drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * wallSlip a x ρ σ ω k U) k = β ^ 2 * ∫ U, (Var[G; wilsonLaw L β | grid L R]) U ∂(wilsonLaw L β) := by
    rw [drop, condExp_of_stronglyMeasurable (grid_le _) sX (ic cX), eX]
    show ∫ U, (Var[fun U => β * (cv a (Q U) - G U); wilsonLaw L β | grid L R]) U ∂(wilsonLaw L β) = _
    rw [integral_condVar_eq (grid_le _), integral_condVar_eq (grid_le _), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [condExp_smul (μ := wilsonLaw L β) β (fun U => cv a (Q U) - G U) (grid L R), condExp_sub (ic cq) (ic cG) (grid L R)] with U h1 h2
    have h1' : ((wilsonLaw L β)[fun U => β * (cv a (Q U) - G U) | grid L R]) U = β * ((wilsonLaw L β)[fun U => cv a (Q U) - G U | grid L R]) U := h1
    have h2' : ((wilsonLaw L β)[fun U => cv a (Q U) - G U | grid L R]) U = ((wilsonLaw L β)[fun U => cv a (Q U) | grid L R]) U - ((wilsonLaw L β)[G | grid L R]) U := h2
    rw [h1', h2', condExp_of_stronglyMeasurable (grid_le _) sq (ic cq)]
    ring
  have mono : ∫ U, (Var[G; wilsonLaw L β | off ({(e, ρ)} : Set (Link L))]) U ∂(wilsonLaw L β) ≤ ∫ U, (Var[G; wilsonLaw L β | grid L R]) U ∂(wilsonLaw L β) := by
    rw [integral_condVar_eq (grid_le R)]
    exact condVar_le_of_fit (off_le _) (memLp_cfg cG) ((memLp_cfg cG).condExp one_le_two) (stronglyMeasurable_condExp.mono hle)
  have f1 := carried_fraction (β := β) hL2 hβ cS₁ cV hS₁ hV (cov_line _ _ _) kV a
  -- the size of the flux
  have f2 := loop_sq_ge (β := β) (e := last x ρ R) (ρ := ρ) hL2 hβ cQ fun b s U => bigB_turn hω (by omega) hlt b s U
  have s1 := cov_third (β := β) cV kV
  have s2 := cov_third (β := β) cQ kQ
  have s3 : ∀ U, c0 (V U) = c0 (Q U) := fun U => c0_conj _ _
  simp only [s3] at s1
  have hb : ∫ U, cv 0 (V U) ^ 2 ∂(wilsonLaw L β) = ∫ U, cv 0 (Q U) ^ 2 ∂(wilsonLaw L β) := by linarith
  rw [hb] at f1
  rw [eD, div_le_iff₀ (by positivity)]
  set v := ∫ U, (Var[G; wilsonLaw L β | grid L R]) U ∂(wilsonLaw L β)
  have f3 := f1.trans (mul_le_mul_of_nonneg_left mono (by positivity))
  calc _ ≤ _ := f2
    _ ≤ 6 * β * ((3 * β / 4 + 1) * v) := mul_le_mul_of_nonneg_left f3 (by positivity)
    _ = _ := by field_simp; ring

end Lattice

end RH.WallDrop

end
