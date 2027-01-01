import Vendor.Whole.Jan01.FixedNetwork.Truncate
import Vendor.Whole.Jan01.FixedNetwork.Torus

/-!
# No fixed network carries the 4D lattice: ym_gap's Hecke step equation is false

ym_gap's reading A (`ClassTimeModel`, `.lake/ym_gap/YMGap/ClassClock.lean:218`) asks that the half-step of a network of classes, carrying one group
element, be the time step of the 4D theory: the covariance of two observables at time distance `t` is `⟨E Φ, Sᵗ E₀ Ψ⟩`. With Ramanujan's bound for the
network, which is proved at every prime level, that equation would give clustering at the reference coupling.

**The equation has no solution.** `ClassTimeModelAt` is that structure, field by field, for OpenAI's Wilson law (`YM.Wilson.law`) on tori of any unbounded
sequence of sides at one coupling `b > 0`.

* **`no_fixed_network`**: for a gauge group whose defining representation is irreducible and whose trace has Haar mean zero, every finite family of
  classes, every coupling of the network, every size, every encoding: there is none.
* **`no_fixed_network_su3`**, `no_fixed_network_su`: so for `SU(3)`, and every `SU(N)`, `N ≥ 2`, with nothing assumed.

**Why it holds there.** In ym_gap the law is the level-`0` law of OpenAI's history at every cutoff `N`. At `N = 0` that is the Wilson law at the coupling
`β 0 p 0` (`History.levelLaw_top`, `.lake/ym_gap/YMGap/ReferenceLevel.lean:423`), which is one number for all `p` (`reaches`, `YM/RG/History.lean:239`), on
the torus of side `period p`, and the periods increase strictly (`period_strict`, `YM/Lattice/Scale.lean:34`). So a `ClassTimeModel` restricted to
`N = 0` is the structure here. OpenAI's history is not compiled at this pin, so that restriction is read from their source and is not in Lean.

**The argument.** On the torus of side `n` there are `2ⁿ` observables of the slice `0`, and as many of the other slices, whose covariance matrix is
diagonal less a matrix of rank one (`corr`), with diagonal at least `δ^(n⁴)`. At the order `K` one half-step reads only `|ι| K^(2d²)` numbers of an
observable, and the rest of it is at most `β^K/K!` (`pair_small`). With `K = n⁵`, `|ι| K^(2d²) + 1 < 2ⁿ` for large `n`, and `K!` beats every `D^(n⁵)`.
The plaquettes are on throughout.

**What it says.** One network step carries one group element; a slice of the lattice carries one for every link. A network that is to be the time step
has to grow with the volume, as the tower of levels does (`RH.ThesisCh9.tower_ratio_isLUB`), and then the statement is the gap itself
(`RH.PastExtremal.uniformGap_iff_root`).

**What it is not.** Nothing on the gap: it closes a door to it. `ClassRicciModel`, where the step is `(1 - s) + s S` with `s < 1`, is not compact and is
not reached by this. `ClassBlockModel` was known to carry no number theory (`RH.YmGapSupplied`, `Dec25/YmGapSupplied/ClassModels.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedNetwork

open MeasureTheory YM Finset YM.Lattice YM.Wilson YangMills YangMills.LatticeLetter RH.YmGapSupplied Filter Topology
open scoped BigOperators Nat

/-- Two sets of sites of the torus are at least `t` apart in time (`ReferenceLevel.lean:718`). -/
def TimeApart {n : Side} (X Y : Finset (Site n)) (t : ℕ) : Prop := ∀ x ∈ X, ∀ y ∈ Y, t ≤ (lift (x - y) timeAxis).natAbs

/-- **ym_gap's `ClassTimeModel`** for the Wilson law at the coupling `b` on the tori of sides `side p`, field by field. -/
structure ClassTimeModelAt (G : Gauge) (side : ℕ → Side) (b : ℝ) {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) where
  β : ℝ
  hβ : 0 ≤ β
  θ : ℝ
  hθ : 0 ≤ θ
  enc : ∀ p : ℕ, (Config G (side p) → ℝ) → ι → G.El → ℝ
  cen : ∀ p : ℕ, (Config G (side p) → ℝ) → ι → G.El → ℝ
  enc_cont : ∀ p Φ j, Continuous (enc p Φ j)
  cen_cont : ∀ p Φ j, Continuous (cen p Φ j)
  cen_mean : ∀ p Φ, wmean G F (cen p Φ) = 0
  enc_size : ∀ (p : ℕ) (X : Finset (Site (side p))) (Φ : Config G (side p) → ℝ), Measurable Φ → (∀ V, |Φ V| ≤ 1) →
    LocalOn (X : Set (Site (side p))) Φ → sqNorm G F (enc p Φ) ≤ (θ ^ X.card) ^ 2
  cen_size : ∀ (p : ℕ) (X : Finset (Site (side p))) (Φ : Config G (side p) → ℝ), Measurable Φ → (∀ V, |Φ V| ≤ 1) →
    LocalOn (X : Set (Site (side p))) Φ → sqNorm G F (cen p Φ) ≤ (θ ^ X.card) ^ 2
  time : ∀ (p : ℕ) (X Y : Finset (Site (side p))) (t : ℕ) (Φ Ψ : Config G (side p) → ℝ), Measurable Φ → Measurable Ψ →
    (∀ V, |Φ V| ≤ 1) → (∀ V, |Ψ V| ≤ 1) → LocalOn (X : Set (Site (side p))) Φ → LocalOn (Y : Set (Site (side p))) Ψ → TimeApart X Y t →
    ∫ V, Φ V * Ψ V ∂law G (side p) b - (∫ V, Φ V ∂law G (side p) b) * ∫ V, Ψ V ∂law G (side p) b =
      pair G F (enc p Φ) ((holonomyStep G F β)^[t] (cen p Ψ))

variable {G : Gauge}

/-- At a positive coupling the letter is positive, when the trace has Haar mean zero. -/
theorem letter_pos (h0 : letter G 0 = 0) {b : ℝ} (hb : 0 < b) : 0 < letter G b := by
  have hr := continuous_ret G
  have hc : Continuous fun g : G.El => ret G g * (Real.exp (b * ret G g) - 1) := hr.mul ((Real.continuous_exp.comp (continuous_const.mul hr)).sub continuous_const)
  have h1 : 0 < ∫ g, ret G g * (Real.exp (b * ret G g) - 1) ∂G.probHaar := by
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun g => ?_) (x := 1) ?_
    · show 0 ≤ ret G g * (Real.exp (b * ret G g) - 1)
      rcases le_total 0 (ret G g) with h | h
      · exact mul_nonneg h (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hb.le h)))
      · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hb.le h)))
    · have h2 : ret G 1 = 1 := by simp [ret]
      show ret G 1 * (Real.exp (b * ret G 1) - 1) ≠ 0
      rw [h2, mul_one, one_mul]
      exact (sub_pos.2 (Real.one_lt_exp_iff.2 hb)).ne'
  have h2 : ∫ g, ret G g * (Real.exp (b * ret G g) - 1) ∂G.probHaar = ∫ g, ret G g * Real.exp (b * ret G g) ∂G.probHaar := by
    have i1 : Integrable (fun g => ret G g * Real.exp (b * ret G g)) G.probHaar :=
      integrable_of_continuous G (hr.mul (Real.continuous_exp.comp (continuous_const.mul hr)))
    have i2 : Integrable (fun g => ret G g) G.probHaar := integrable_of_continuous G hr
    have e : ∀ g, ret G g * (Real.exp (b * ret G g) - 1) = ret G g * Real.exp (b * ret G g) - ret G g := fun g => by ring
    simp_rw [e]
    rw [integral_sub i1 i2, ← letter_zero, h0, sub_zero]
  rw [h2] at h1
  unfold letter
  refine div_pos ?_ (linkZ_pos G hb.le)
  have h3 : ∫ g, ret G g * linkWeight G b g ∂G.probHaar = Real.exp (-b) * ∫ g, ret G g * Real.exp (b * ret G g) ∂G.probHaar := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show ret G g * linkWeight G b g = Real.exp (-b) * (ret G g * Real.exp (b * ret G g))
    have : linkWeight G b g = Real.exp (-b) * Real.exp (b * ret G g) := by
      unfold linkWeight ret; rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [h3]
  exact mul_pos (Real.exp_pos _) h1

/-- The number below the diagonal. -/
def dl (G : Gauge) (b : ℝ) : ℝ := Real.exp (-(24 * b)) * linkZ G b ^ 4 * letter G b ^ 4 * qq G

theorem dl_pos (h0 : letter G 0 = 0) {b : ℝ} (hb : 0 < b) : 0 < dl G b := by
  have h1 := letter_pos h0 hb
  have h2 := linkZ_pos G hb.le
  have h3 := qq_pos G
  unfold dl; positivity

theorem partition_le_one {n : Side} {b : ℝ} (hb : 0 ≤ b) : partition G n b ≤ 1 := by
  unfold partition
  have h := integral_mono (μ := prior G n) (bare_integrable b) (integrable_const (1 : ℝ)) fun U => by
    show bare b U ≤ 1
    exact Real.exp_le_one_iff.2 (by have := mul_nonneg hb (energy_nonneg U); linarith)
  simpa using h

/-- **The diagonal is at least `dl^(n⁴)`.** -/
theorem dl_le (h0 : letter G 0 = 0) {b : ℝ} (hb : 0 < b) {n : Side} (S : Finset (Per n)) : dl G b ^ n.val ^ 4 ≤ dd G n b S := by
  have hl0 := letter_pos h0 hb
  have hl1 := (letter_mem G hb.le).2
  have hz0 := linkZ_pos G hb.le
  have hz1 := linkZ_le_one G hb.le
  have hq0 := qq_pos G
  have hq1 := qq_le_one G
  have hP := partition_pos (G := G) (n := n) b
  have hn1 : n.val ≤ n.val ^ 4 := Nat.le_self_pow (by norm_num) _
  have hS : S.card ≤ n.val ^ 4 := (Finset.card_le_univ S).trans (by rw [ZMod.card]; exact hn1)
  have hQ : Fintype.card {e : Edge (Site n) // Qe e} ≤ 4 * n.val ^ 4 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, site_card, Fintype.card_fin, mul_comm]
  have hF : Bd n = 12 * (n.val : ℝ) ^ 4 := by
    have : Fintype.card PlaqAxes = 6 := by decide
    unfold Bd
    rw [Fintype.card_prod, site_card, this]; push_cast; ring
  have e1 : Real.exp (-(b * Bd n)) ^ 2 = Real.exp (-(24 * b)) ^ n.val ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hF]; congr 1; push_cast; ring
  have a1 : linkZ G b ^ (4 * n.val ^ 4) ≤ linkZ G b ^ Fintype.card {e : Edge (Site n) // Qe e} := pow_le_pow_of_le_one hz0.le hz1 hQ
  have a2 : letter G b ^ (4 * n.val ^ 4) ≤ letter G b ^ (4 * S.card) := pow_le_pow_of_le_one hl0.le hl1 (by omega)
  have a3 : qq G ^ n.val ^ 4 ≤ qq G ^ S.card := pow_le_pow_of_le_one hq0.le hq1 hS
  have hone : 1 ≤ (partition G n b)⁻¹ := (one_le_inv₀ hP).2 (partition_le_one hb.le)
  unfold dd
  rw [e1]
  calc dl G b ^ n.val ^ 4 = Real.exp (-(24 * b)) ^ n.val ^ 4 * (linkZ G b ^ (4 * n.val ^ 4) * letter G b ^ (4 * n.val ^ 4) * qq G ^ n.val ^ 4) := by
        unfold dl; rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ Real.exp (-(24 * b)) ^ n.val ^ 4 * (linkZ G b ^ Fintype.card {e : Edge (Site n) // Qe e} * letter G b ^ (4 * S.card) * qq G ^ S.card) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 (by positivity) (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hone

/-- The sites of the slice `0`, and the others, are at least one step apart. -/
theorem apart {n : Side} : TimeApart (n := n) (Finset.univ.filter fun x => x timeAxis = 0) (Finset.univ.filter fun x => x timeAxis ≠ 0) 1 := by
  intro x hx y hy
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 := (Finset.mem_filter.1 hy).2
  rw [Nat.one_le_iff_ne_zero, Int.natAbs_ne_zero]
  unfold lift
  rw [Ne, ZMod.valMinAbs_eq_zero, Pi.sub_apply, h1, zero_sub, neg_eq_zero]
  exact h2

/-- **What a model gives on one torus.** -/
theorem model_bound (hirr : ScalarCommutant G) (h0 : letter G 0 = 0) {side : ℕ → Side} {b : ℝ} (hb : 0 < b) {ι : Type*} [Fintype ι]
    {F : HalfStepFamily ι} (M : ClassTimeModelAt G side b F) (p K : ℕ) (hn : 3 ≤ (side p).val)
    (hK : Fintype.card ι * K ^ Fintype.card (Co G) + 1 < 2 ^ (side p).val) :
    dl G b ^ (side p).val ^ 4 ≤ (∑ i, (F.mass i + 1)) * (∑ i, (F.mass i + 1) / F.mass i) * (Real.exp M.β / linkZ G M.β) *
      ((max M.θ 1 ^ 4) ^ (side p).val ^ 4 * 2 ^ (side p).val * (M.β ^ K / K !)) := by
  classical
  set n := side p with hnd
  set N4 := n.val ^ 4 with hN4
  set Θ := max M.θ 1 with hΘ
  have hΘ1 : 1 ≤ Θ := le_max_right _ _
  set A := Θ ^ (2 * N4) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ hΘ1
  set X : Finset (Site n) := Finset.univ.filter fun x => x timeAxis = 0 with hX
  set Y : Finset (Site n) := Finset.univ.filter fun x => x timeAxis ≠ 0 with hY
  have hXs : (X : Set (Site n)) = {x | x timeAxis = 0} := by ext x; simp [hX]
  have hYs : (Y : Set (Site n)) = {x | x timeAxis ≠ 0} := by ext x; simp [hY]
  have hcard : ∀ Z : Finset (Site n), (M.θ ^ Z.card) ^ 2 ≤ A := fun Z => by
    have h1 : Z.card ≤ N4 := (Finset.card_le_univ Z).trans (site_card n).le
    calc (M.θ ^ Z.card) ^ 2 ≤ (Θ ^ N4) ^ 2 := pow_le_pow_left₀ (pow_nonneg M.hθ _)
          ((pow_le_pow_left₀ M.hθ (le_max_left _ _) _).trans (pow_le_pow_right₀ hΘ1 h1)) 2
      _ = A := by rw [hA, ← pow_mul, mul_comm]
  have hΦl : ∀ S, LocalOn (X : Set (Site n)) (Phi (G := G) b S) := fun S => by rw [hXs]; exact Phi_local b S
  have hΨl : ∀ S, LocalOn (Y : Set (Site n)) (Psi (G := G) b S) := fun S => by rw [hYs]; exact Psi_local hn b S
  have hΦm : ∀ S : Finset (Per n), Measurable (Phi (G := G) b S) := fun S => (continuous_Phi b S).measurable
  have hΨm : ∀ S : Finset (Per n), Measurable (Psi (G := G) b S) := fun S => (continuous_Psi b S).measurable
  obtain ⟨a, ⟨S, hS⟩, ha1, hap, hkill⟩ := exists_killed G (J := Finset (Per n)) K (fun T => M.cen p (Psi b T)) (fun T => ∫ U, Psi b T U ∂law G n b)
    (by rw [Fintype.card_finset, ZMod.card]; exact hK)
  have hsum : ∑ T, a T * pair G F (M.enc p (Phi b S)) (holonomyStep G F M.β (M.cen p (Psi b T))) = a S * dd G n b S := by
    have h1 : ∀ T, pair G F (M.enc p (Phi b S)) (holonomyStep G F M.β (M.cen p (Psi b T))) =
        (if S = T then dd G n b S else 0) - (∫ U, Phi b S U ∂law G n b) * ∫ U, Psi b T U ∂law G n b := fun T => by
      have h := M.time p X Y 1 (Phi b S) (Psi b T) (hΦm S) (hΨm T) (abs_Phi_le hb.le S) (abs_Psi_le hb.le T) (hΦl S) (hΨl T) apart
      rw [Function.iterate_one] at h
      rw [← h, ← corr hn hirr h0 hb.le S T]
    simp_rw [h1, mul_sub]
    rw [Finset.sum_sub_distrib]
    have h2 : ∑ T, a T * (if S = T then dd G n b S else 0) = a S * dd G n b S := by simp
    have h3 : ∑ T, a T * ((∫ U, Phi b S U ∂law G n b) * ∫ U, Psi b T U ∂law G n b) = 0 := by
      have : ∀ T, a T * ((∫ U, Phi b S U ∂law G n b) * ∫ U, Psi b T U ∂law G n b) = (∫ U, Phi b S U ∂law G n b) * (a T * ∫ U, Psi b T U ∂law G n b) :=
        fun T => by ring
      simp_rw [this]; rw [← Finset.mul_sum, hap, mul_zero]
    rw [h2, h3, sub_zero]
  have hdd0 : 0 < dd G n b S := (pow_pos (dl_pos h0 hb) _).trans_le (dl_le h0 hb S)
  have hsmall := pair_small G F M.hβ (h := fun T : Finset (Per n) => M.cen p (Psi b T)) (fun T i => M.cen_cont p _ i) (zero_le_one.trans hA1)
    (fun T => (M.cen_size p Y _ (hΨm T) (abs_Psi_le hb.le T) (hΨl T)).trans (hcard Y)) ha1 hkill
    (fun i => M.enc_cont p (Phi b S) i) ((M.enc_size p X _ (hΦm S) (abs_Phi_le hb.le S) (hΦl S)).trans (hcard X))
  rw [hsum, abs_mul, hS, one_mul, abs_of_pos hdd0] at hsmall
  have hZ := linkZ_pos G M.hβ
  have hm := F.mass_pos
  have c1 : ∑ i, (F.mass i + A) ≤ A * ∑ i, (F.mass i + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by nlinarith [hm i]
  have c2 : ∑ i, (F.mass i + A) / F.mass i ≤ A * ∑ i, (F.mass i + 1) / F.mass i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [hm i]) (hm i).le
  have p1 : 0 ≤ ∑ i, (F.mass i + A) := Finset.sum_nonneg fun i _ => by have := hm i; linarith
  have p2 : 0 ≤ ∑ i, (F.mass i + A) / F.mass i := Finset.sum_nonneg fun i _ => div_nonneg (by have := hm i; linarith) (hm i).le
  have p3 : 0 ≤ ∑ i, (F.mass i + 1) := Finset.sum_nonneg fun i _ => by have := hm i; linarith
  have hJ : (Fintype.card (Finset (Per n)) : ℝ) = 2 ^ n.val := by rw [Fintype.card_finset, ZMod.card]; push_cast; rfl
  have hβK : 0 ≤ M.β ^ K / K ! := div_nonneg (pow_nonneg M.hβ _) (Nat.cast_nonneg _)
  refine (dl_le h0 hb S).trans (hsmall.trans ?_)
  rw [hJ]
  calc (∑ i, (F.mass i + A)) * ((∑ i, (F.mass i + A) / F.mass i) * 2 ^ n.val * Real.exp M.β / linkZ G M.β) * (M.β ^ K / K !)
      = ((∑ i, (F.mass i + A)) * (∑ i, (F.mass i + A) / F.mass i)) * (2 ^ n.val * Real.exp M.β / linkZ G M.β * (M.β ^ K / K !)) := by ring
    _ ≤ ((A * ∑ i, (F.mass i + 1)) * (A * ∑ i, (F.mass i + 1) / F.mass i)) * (2 ^ n.val * Real.exp M.β / linkZ G M.β * (M.β ^ K / K !)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul c1 c2 p2 (by positivity)) (by positivity)
    _ = _ := by
        have : A * A = (Θ ^ 4) ^ N4 := by rw [hA, ← pow_add, ← pow_mul]; congr 1; ring
        rw [← this]; ring

/-- **No fixed network carries the lattice.** On tori of unbounded side, at a coupling `b > 0`, for a gauge group with irreducible defining
representation and trace of mean zero, ym_gap's `ClassTimeModel` has no instance: whatever the finite family of classes. -/
theorem no_fixed_network (hirr : ScalarCommutant G) (h0 : letter G 0 = 0) {side : ℕ → Side} (hside : ∀ N : ℕ, ∃ p, N ≤ (side p).val) {b : ℝ} (hb : 0 < b)
    {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) : IsEmpty (ClassTimeModelAt G side b F) := by
  refine ⟨fun M => ?_⟩
  set C := (∑ i, (F.mass i + 1)) * (∑ i, (F.mass i + 1) / F.mass i) * (Real.exp M.β / linkZ G M.β) with hC
  set δ := dl G b with hδ
  have hδ0 : 0 < δ := dl_pos h0 hb
  set m := Fintype.card (Co G) with hm
  set Θ := max M.θ 1 with hΘ
  have hΘ1 : 1 ≤ Θ := le_max_right _ _
  set D := max δ⁻¹ 1 * Θ ^ 4 * 2 * (M.β + 1) with hD
  have hC0 : 0 ≤ C := by
    have hZ := linkZ_pos G M.hβ
    refine mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun i _ => ?_)) (by positivity)
    · have := F.mass_pos i; linarith
    · have := F.mass_pos i; positivity
  -- the factorial wins
  have t1 : Tendsto (fun n : ℕ => C * (D ^ n ^ 5 / (n ^ 5)!)) atTop (𝓝 0) := by
    have h := ((FloorSemiring.tendsto_pow_div_factorial_atTop D).comp (tendsto_pow_atTop (α := ℕ) (n := 5) (by norm_num))).const_mul C
    simpa using h
  -- the observables outnumber the moments
  have t2 : Tendsto (fun n : ℕ => ((Fintype.card ι : ℝ) + 1) * ((n : ℝ) ^ (5 * m) / 2 ^ n)) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt (5 * m) (r := (2 : ℝ)) (by norm_num)).const_mul ((Fintype.card ι : ℝ) + 1)
    simpa using h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((t1.eventually (gt_mem_nhds one_pos)).and ((t2.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 3)))
  obtain ⟨p, hp⟩ := hside N₀
  obtain ⟨h1, h2, h3⟩ := hN₀ _ hp
  set n := (side p).val with hn
  have hn1 : 1 ≤ n := by omega
  have hK : Fintype.card ι * (n ^ 5) ^ m + 1 < 2 ^ n := by
    have h4 : ((Fintype.card ι : ℝ) + 1) * (n : ℝ) ^ (5 * m) < 2 ^ n := by
      rw [← mul_div_assoc, div_lt_one (by positivity)] at h2; exact h2
    have h5 : (1 : ℝ) ≤ (n : ℝ) ^ (5 * m) := one_le_pow₀ (by exact_mod_cast hn1)
    have h6 : ((Fintype.card ι * (n ^ 5) ^ m + 1 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      push_cast; rw [← pow_mul]; nlinarith
    exact_mod_cast h6
  have hmain := model_bound hirr h0 hb M p (n ^ 5) h3 hK
  rw [← hn, ← hC, ← hδ, ← hΘ] at hmain
  have h45 : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hn1 (by norm_num)
  have h15 : n ≤ n ^ 5 := Nat.le_self_pow (by norm_num) _
  have hδ1 : 1 ≤ max δ⁻¹ 1 := le_max_right _ _
  have hΘ4 : 1 ≤ Θ ^ 4 := one_le_pow₀ hΘ1
  have hfac : (0 : ℝ) < ((n ^ 5)! : ℕ) := by exact_mod_cast Nat.factorial_pos _
  have hone : 1 ≤ C * (D ^ n ^ 5 / (n ^ 5)!) := by
    have h6 : 1 ≤ max δ⁻¹ 1 ^ n ^ 4 * δ ^ n ^ 4 := by
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [← inv_mul_cancel₀ hδ0.ne']; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0.le)
    have hδ' : (0 : ℝ) ≤ max δ⁻¹ 1 ^ n ^ 4 := by positivity
    refine h6.trans ((mul_le_mul_of_nonneg_left hmain hδ').trans ?_)
    have e1 : max δ⁻¹ 1 ^ n ^ 4 * (C * ((Θ ^ 4) ^ n ^ 4 * 2 ^ n * (M.β ^ n ^ 5 / (n ^ 5)!))) =
        C * ((max δ⁻¹ 1 ^ n ^ 4 * (Θ ^ 4) ^ n ^ 4 * 2 ^ n * M.β ^ n ^ 5) / (n ^ 5)!) := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hfac.le) hC0
    rw [hD, mul_pow, mul_pow, mul_pow]
    have b1 := pow_le_pow_right₀ hδ1 h45
    have b2 := pow_le_pow_right₀ hΘ4 h45
    have b3 := pow_le_pow_right₀ (one_le_two (α := ℝ)) h15
    have b4 : M.β ^ n ^ 5 ≤ (M.β + 1) ^ n ^ 5 := pow_le_pow_left₀ M.hβ (by linarith) _
    have hβ0 := M.hβ
    gcongr
  exact absurd h1 (not_lt.2 hone)

/-- **For every `SU(N)`, `N = d + 1 ≥ 2`, no fixed network carries the 4D lattice**, with nothing assumed. -/
theorem no_fixed_network_su (d : ℕ) (hd : 1 ≤ d) {side : ℕ → Side} (hside : ∀ N : ℕ, ∃ p, N ≤ (side p).val) {b : ℝ} (hb : 0 < b)
    {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) : IsEmpty (ClassTimeModelAt (YangMills.SpecialUnitary.suGauge d) side b F) :=
  no_fixed_network (YangMills.SpecialUnitary.scalarCommutant_suGauge d) (YangMills.LetterCoupling.letter_zero_su d hd) hside hb F

/-- **`SU(3)`: no fixed network carries the 4D lattice**, at any coupling `b > 0`, on tori of any unbounded sequence of sides. -/
theorem no_fixed_network_su3 {side : ℕ → Side} (hside : ∀ N : ℕ, ∃ p, N ≤ (side p).val) {b : ℝ} (hb : 0 < b) {ι : Type*} [Fintype ι]
    (F : HalfStepFamily ι) : IsEmpty (ClassTimeModelAt (YangMills.SpecialUnitary.suGauge 2) side b F) :=
  no_fixed_network_su 2 (by norm_num) hside hb F

end RH.FixedNetwork

#print axioms RH.FixedNetwork.corr
#print axioms RH.FixedNetwork.pair_small
#print axioms RH.FixedNetwork.no_fixed_network
#print axioms RH.FixedNetwork.no_fixed_network_su3
