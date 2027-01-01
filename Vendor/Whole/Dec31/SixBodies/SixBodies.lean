import Vendor.Whole.Dec25.ColeyProblems.Statements
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Six bodies: Coley's problem BS1 is settled by OpenAI's theorem

Tom, 2026-12-31: "okay great keep going do all of them".

The tree states Simon's problem on gravitating particles, Coley's BS1, without deciding it (`RH.ColeyProblems.BS1A`, `BS1B`): (A) almost every initial state moves for ever; (B) some singularity is not a collision.
OpenAI's theorems of December 29, 2026 (family 391, "Sharp phase-volume thresholds for Newtonian explosion and superhyperbolic escape"), copied from `lean/ComparatorChallenges/NewtonianEscapeThreshold.lean` at `a2bbc6fd79ca`, are named here:

* `AlmostEverywhereComplete`: with two to five bodies almost every state moves for ever. `PositiveVolumeEscape`: with six or more, a set of states of positive volume flies apart in finite time.

Proved on them:
* **`not_bs1A`**: (A) is false. **`bs1A_fails_from_six`**: it fails for every choice of masses as soon as there are six bodies. **`bs1A_to_five`**: it holds for two to five.
* **`bs1B`**: (B) holds, with six bodies of any masses.

**What had to be proved here** is that an exploding motion is the only one from its initial state (`unique`): Newton's equations are locally Lipschitz away from collisions (`field_contDiffAt`), so a motion that lasted for ever would agree with it up to the explosion, and be unbounded there.

**Since 2027-01-01** both are theorems here, OpenAI's proofs compiled (`RH.ShrinkingPair.almost_every_motion_lasts`, `six_fly_off`), so `RH.ShrinkingPair.simon_is_false` and `painleve` have no hypothesis. What pays for a flight is in `Jan01/ShrinkingPair`.

**Not here.** Nothing on collisions: the exploding states never collide.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SixBodies

open Set Filter Topology MeasureTheory RH.ColeyProblems

/-! ## 1. OpenAI's statements -/

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Config (ι : Type) (d : ℕ) := ι → V d
abbrev Phase (ι : Type) (d : ℕ) := Config ι d × Config ι d
abbrev Mass (ι : Type) := ι → ℝ

/-- Collision-free Newtonian motion in units with G = 1. The state consists
of positions and velocities. The diagonal summand vanishes. -/
def IsNewtonianMotion {n d : ℕ} (m : Mass (Fin n)) (z : Phase (Fin n) d)
    (I : Set ℝ) (f : ℝ → Phase (Fin n) d) : Prop :=
  f 0 = z ∧ ∀ t ∈ I, Function.Injective (f t).1 ∧
    HasDerivAt f ((f t).2, fun i =>
      ∑ j, m j • ((‖(f t).1 j - (f t).1 i‖ ^ 3)⁻¹ • ((f t).1 j - (f t).1 i))) t

/-- OpenAI's `almostEverywhereComplete`: up to five bodies, almost every initial state admits a global solution. -/
def AlmostEverywhereComplete : Prop := ∀ {n d : ℕ} (_ : 2 ≤ n) (_ : n ≤ 5)
    (_ : d = 2 ∨ d = 3) (m : Mass (Fin n)) (_ : ∀ i, 0 < m i),
    ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f

/-- OpenAI's `positiveVolumeEscape`: from six bodies on, escape to infinity at a finite time T occurs
on a set of positive Lebesgue measure, with T in any prescribed interval. -/
def PositiveVolumeEscape : Prop := ∀ {n d : ℕ} (_ : 6 ≤ n) (_ : d = 2 ∨ d = 3)
    (m : Mass (Fin n)) (_ : ∀ i, 0 < m i) (a b : ℝ) (_ : 0 ≤ a) (_ : a < b),
    0 < volume {z : Phase (Fin n) d | ∃ T ∈ Ioo a b, ∃ f,
      IsNewtonianMotion m z (Ico 0 T) f ∧
      Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop}

/-! ## 2. Newton's equations have one solution -/

variable {N : ℕ} {m : Fin N → ℝ}

theorem accel_eq (m : Fin N → ℝ) (x : Fin N → E3) (i : Fin N) : accel m x i = ∑ j, m j • ((‖x j - x i‖ ^ 3)⁻¹ • (x j - x i)) := by
  unfold accel
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h, sub_self, smul_zero, smul_zero]
  · rw [smul_smul, inv_pow]

/-- Newton's vector field on positions and velocities. -/
def field (m : Fin N → ℝ) (z : (Fin N → E3) × (Fin N → E3)) : (Fin N → E3) × (Fin N → E3) := (z.2, fun i => accel m z.1 i)

/-- Away from collisions the field is `C¹`. -/
theorem field_contDiffAt (m : Fin N → ℝ) {z : (Fin N → E3) × (Fin N → E3)} (h : ∀ i j, i ≠ j → z.1 i ≠ z.1 j) : ContDiffAt ℝ 1 (field m) z := by
  refine contDiffAt_snd.prodMk (contDiffAt_pi.2 fun i => ?_)
  unfold accel
  refine ContDiffAt.sum fun j _ => ?_
  by_cases hj : j = i
  · simp only [hj, if_true]; exact contDiffAt_const
  · simp only [hj, if_false]
    have hx : ∀ k, ContDiffAt ℝ 1 (fun w : (Fin N → E3) × (Fin N → E3) => w.1 k) z := fun k => (contDiff_apply ℝ E3 k).contDiffAt.comp z contDiffAt_fst
    have hd := (hx j).sub (hx i)
    have h0 : z.1 j - z.1 i ≠ 0 := sub_ne_zero.2 (h j i hj)
    exact (contDiffAt_const.mul (((hd.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).pow 3)).smul hd

/-- A motion from `0` to `T`, as one curve. -/
def IsCurve (m : Fin N → ℝ) (T : ℝ) (f : ℝ → (Fin N → E3) × (Fin N → E3)) : Prop :=
  ∀ t ∈ Ico 0 T, (∀ i j, i ≠ j → (f t).1 i ≠ (f t).1 j) ∧ HasDerivWithinAt f (field m (f t)) (Ici 0) t

/-- **Newton's equations have one solution**: two motions with the same start agree while both last. -/
theorem unique {T : ℝ} {f g : ℝ → (Fin N → E3) × (Fin N → E3)} (hf : IsCurve m T f) (hg : IsCurve m T g) (h0 : f 0 = g 0) : ∀ t ∈ Ico 0 T, f t = g t := by
  intro b hb
  have hcf : ContinuousOn f (Icc 0 b) := fun t ht => ((hf t ⟨ht.1, ht.2.trans_lt hb.2⟩).2.continuousWithinAt).mono Icc_subset_Ici_self
  have hcg : ContinuousOn g (Icc 0 b) := fun t ht => ((hg t ⟨ht.1, ht.2.trans_lt hb.2⟩).2.continuousWithinAt).mono Icc_subset_Ici_self
  have hcl : IsClosed ({t | f t = g t} ∩ Icc 0 b) := by
    have := (hcf.prodMk hcg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    rwa [inter_comm] at this
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin h0 (fun t ht => ?_) (right_mem_Icc.2 hb.1)
  obtain ⟨he, ht0, htb⟩ := ht
  have htT : t ∈ Ico 0 T := ⟨ht0, htb.trans hb.2⟩
  obtain ⟨K, s, hs, hK⟩ := (field_contDiffAt m (hf t htT).1).exists_lipschitzOnWith
  have h1 : ∀ᶠ r in 𝓝[≥] t, f r ∈ s := ((hf t htT).2.continuousWithinAt.mono (Ici_subset_Ici.2 ht0)).eventually hs
  have h2 : ∀ᶠ r in 𝓝[≥] t, g r ∈ s := ((hg t htT).2.continuousWithinAt.mono (Ici_subset_Ici.2 ht0)).eventually (by rw [← show f t = g t from he]; exact hs)
  obtain ⟨c, hc, hcs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' htb).1 (h1.and h2)
  set e := min ((t + c) / 2) b
  have hte : t < e := lt_min (by linarith [show t < c from hc]) htb
  have hec : e < c := (min_le_left _ _).trans_lt (by linarith [show t < c from hc])
  have hsub : Icc t e ⊆ Icc 0 b := Icc_subset_Icc ht0 (min_le_right _ _)
  have hin : ∀ r ∈ Ico t e, r ∈ Ico 0 T := fun r hr => ⟨ht0.trans hr.1, (hr.2.le.trans (min_le_right _ _)).trans_lt hb.2⟩
  have heq : EqOn f g (Icc t e) := ODE_solution_unique_of_mem_Icc_right (v := fun _ => field m) (s := fun _ => s) (K := K) (fun _ _ => hK)
    (hcf.mono hsub) (fun r hr => (hf r (hin r hr)).2.mono (Ici_subset_Ici.2 (ht0.trans hr.1))) (fun r hr => (hcs ⟨hr.1, hr.2.trans hec⟩).1)
    (hcg.mono hsub) (fun r hr => (hg r (hin r hr)).2.mono (Ici_subset_Ici.2 (ht0.trans hr.1))) (fun r hr => (hcs ⟨hr.1, hr.2.trans hec⟩).2) he
  exact mem_of_superset (Icc_mem_nhdsGT hte) heq

theorem curve_of_motion {T : ℝ} {z : Phase (Fin N) 3} {f : ℝ → Phase (Fin N) 3} (h : IsNewtonianMotion m z (Ico 0 T) f) : IsCurve m T f := fun t ht => by
  obtain ⟨h1, h2⟩ := h.2 t ht
  refine ⟨fun i j hij he => hij (h1 he), ?_⟩
  have e : field m (f t) = ((f t).2, fun i => ∑ j, m j • ((‖(f t).1 j - (f t).1 i‖ ^ 3)⁻¹ • ((f t).1 j - (f t).1 i))) := by
    unfold field; rw [Prod.mk.injEq]; exact ⟨rfl, funext fun i => accel_eq m _ i⟩
  rw [e]; exact h2.hasDerivWithinAt

theorem curve_of_solution {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) : IsCurve m T fun t => (q t, v t) := fun t ht =>
  ⟨(h.2.2 t ht).1, (h.2.2 t ht).2.1.prodMk (h.2.2 t ht).2.2⟩

theorem solution_of_motion {T : ℝ} {z : Phase (Fin N) 3} {f : ℝ → Phase (Fin N) 3} (h : IsNewtonianMotion m z (Ico 0 T) f) : IsNBodySolution m T z.1 z.2 (fun t => (f t).1) (fun t => (f t).2) := by
  refine ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := curve_of_motion h t ht
  exact ⟨h1, h2.fst, h2.snd⟩

/-! ## 3. Coley's problem -/

/-- Flying apart rules out a limit of the positions. -/
theorem no_limit {T : ℝ} {q : ℝ → Fin N → E3} (h : Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop) : ¬ ∃ L, Tendsto q (𝓝[<] T) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 : ∀ᶠ t in 𝓝[<] T, dist (q t) L < 1 := hL.eventually (Metric.ball_mem_nhds L one_pos)
  have h2 : ∀ᶠ t in 𝓝[<] T, Metric.diam (range (q t)) ≤ 2 * (1 + ‖L‖) := by
    filter_upwards [h1] with t ht
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    have hb : ∀ i, ‖q t i‖ ≤ 1 + ‖L‖ := fun i => by
      have h3 : ‖q t i - L i‖ ≤ 1 := by rw [← dist_eq_norm]; exact (dist_le_pi_dist (q t) L i).trans ht.le
      calc ‖q t i‖ = ‖(q t i - L i) + L i‖ := by rw [sub_add_cancel]
        _ ≤ 1 + ‖L‖ := (norm_add_le _ _).trans (add_le_add h3 (norm_le_pi_norm L i))
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [dist_eq_norm]
    linarith [norm_sub_le (q t i) (q t j), hb i, hb j]
  obtain ⟨t, h3, h4⟩ := (h2.and (h.eventually_gt_atTop (2 * (1 + ‖L‖)))).exists
  linarith

/-- **A state that flies apart in finite time has no global solution.** -/
theorem no_global {T : ℝ} (hT : 0 < T) {z : Phase (Fin N) 3} {f : ℝ → Phase (Fin N) 3} (h : IsNewtonianMotion m z (Ico 0 T) f)
    (hd : Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop) : ¬ HasGlobalSolution m z := by
  rintro ⟨q, v, hq⟩
  have he := unique (curve_of_motion h) (curve_of_solution (hq T)) (by rw [h.1]; exact Prod.ext (hq T).1.symm (hq T).2.1.symm)
  refine no_limit hd ⟨q T, ?_⟩
  have h1 : Tendsto q (𝓝[<] T) (𝓝 (q T)) :=
    (((hq (T + 1)).2.2 T ⟨hT.le, by linarith⟩).2.1.continuousWithinAt).mono_left (by
      rw [← nhdsWithin_Ico_eq_nhdsLT hT]; exact nhdsWithin_mono _ Ico_subset_Ici_self)
  refine h1.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  rw [he t ht]

/-- **(A) fails from six bodies on**, whatever the masses. -/
theorem bs1A_fails_from_six (H : PositiveVolumeEscape) (hN : 6 ≤ N) (hm : ∀ i, 0 < m i) :
    0 < volume {z : (Fin N → E3) × (Fin N → E3) | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z} := by
  refine (H (d := 3) hN (Or.inr rfl) m hm 0 1 le_rfl one_pos).trans_le (measure_mono ?_)
  rintro z ⟨T, hT, f, hf, hd⟩
  refine ⟨fun i j hij he => hij ((hf.2 0 ⟨le_rfl, hT.1⟩).1 (by rw [hf.1]; exact he)), no_global hT.1 hf hd⟩

/-- **Coley's BS1 (A) is false.** -/
theorem not_bs1A (H : PositiveVolumeEscape) : ¬ BS1A := fun h =>
  (bs1A_fails_from_six (N := 6) (m := fun _ => 1) H le_rfl fun _ => one_pos).ne' (h 6 _ fun _ => one_pos)

/-- **(A) holds for two to five bodies.** -/
theorem bs1A_to_five (H : AlmostEverywhereComplete) (h2 : 2 ≤ N) (h5 : N ≤ 5) (hm : ∀ i, 0 < m i) :
    volume {z : (Fin N → E3) × (Fin N → E3) | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z} = 0 := by
  refine measure_mono_null ?_ (ae_iff.1 (H (d := 3) h2 h5 (Or.inr rfl) m hm))
  rintro z ⟨_, hz⟩ ⟨f, hf⟩
  exact hz ⟨fun t => (f t).1, fun t => (f t).2, fun T => solution_of_motion ⟨hf.1, fun t _ => hf.2 t (mem_univ t)⟩⟩

/-- **Coley's BS1 (B) holds**: a singularity that is not a collision, with six bodies of any masses. -/
theorem bs1B (H : PositiveVolumeEscape) : BS1B := by
  obtain ⟨z, T, hT, f, hf, hd⟩ := nonempty_of_measure_ne_zero (H (n := 6) (d := 3) le_rfl (Or.inr rfl) (fun _ => 1) (fun _ => one_pos) 0 1 le_rfl one_pos).ne'
  exact ⟨6, fun _ => 1, T, z.1, z.2, _, _, fun _ => one_pos, hT.1, solution_of_motion hf, no_limit hd⟩

end RH.SixBodies

end

#print axioms RH.SixBodies.unique
#print axioms RH.SixBodies.no_global
#print axioms RH.SixBodies.bs1A_fails_from_six
#print axioms RH.SixBodies.not_bs1A
#print axioms RH.SixBodies.bs1A_to_five
#print axioms RH.SixBodies.bs1B
