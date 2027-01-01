import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Why a cascade locks: the mechanism of OpenAI's locking theorem

Tom, 2027-01-01: "Read it". OpenAI, *Robust blowup in unforced 3D Navier–Stokes V* (December 28, 2026), Theorem 8.3 and §§10 to 15: two cascades, or one cascade and itself one step later, agree up to an error that falls exponentially, and so the collapse repeats. Their estimates are about the fluid and rest on papers I to IV. The four steps that carry the argument need no fluid, and are proved here with no hypothesis.

* **`locks`** (their §10.5, Lemma 10.2, used in §14.7). Suppose that whenever differences `D i` lie under a slowly varying bound `σ`, they lie under `θ σ`, `θ < 1`, from some index on. Then they fall exponentially. They argue by contradiction with a sequence of bounds; here it is direct, with the constants: `D i ≤ e^{εN} (D 0 + … + D (N−1)) e^{−εi}`, where `ε` is the slowness that was allowed.
* **`finite_range_decay`**: the case of a rule with a finite range, in both directions: if each `D i` is at most `θ` times some `D j` with `|i − j| ≤ J`, and `D` is bounded, it falls at every rate `ε` with `θ e^{εJ} < 1`. Iteration alone would give this only for a rule that looks back.
* **`small_slope`** (Lemma 11.2): a map that is small everywhere, with a bounded second derivative, has a small first derivative. **`small_difference`**: so an error that is merely small becomes one that is small *compared with the distance of the two inputs*, however close they are. This is the step from trapping to locking.
* **`vortex_is_area`** (14.8): in a flow that keeps volume the line of a vortex is carried as an area is pulled back. `area_shrinks`: where the way back to the start shrinks lengths, the vorticity left over shrinks by the square.
* **`locked_returns`** (§9, Lemmas 9.1, 9.2): states with `x (i + 1)` exponentially near `g (x i)`, `g` an isometry, follow one repeating state `g^i w`. That is the path that `RH.LightVortex.Turned` supposes.

**What it teaches.** To be trapped and to be locked are different things: a fixed error allowed at every step keeps a cascade near its pattern and never makes it repeat. What makes it repeat is that the error depends weakly on the state.

**For the gap.** `finite_range_decay` is the shape of a mass gap: a bounded correlation that is at every distance at most `θ < 1` times one near by falls exponentially. Nothing here gives such a `θ` at weak coupling; that is the open statement. In the tree: `BlockContraction` (`hasMassGap_of_contractsAt`) has the gap of the constructed theory from one contracting step in time, a rule that looks one way, and `RH.RotorGap` has the inequality of Simon and Lieb for rotors. New here is the rule that looks both ways, with the constants.

**Not here.** That the differences of two flows obey the hypothesis of `locks`: that is their §§11 to 15, with papers I to IV.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set

/-! ## 1. Locking -/

/-- **Locking.** If a bounded sequence improves by `θ < 1` under every bound that falls no faster than `e^{−ε}` a step, it falls at least as `e^{−εi}`. -/
theorem locks {D : ℕ → ℝ} {K θ ε : ℝ} {N : ℕ} (h0 : ∀ i, 0 ≤ D i) (hK : ∀ i, D i ≤ K) (hε : 0 ≤ ε) (hθ : θ < 1)
    (h : ∀ σ : ℕ → ℝ, (∀ i, 0 < σ i) → Antitone σ → (∀ i, Real.exp (-ε) * σ i ≤ σ (i + 1)) → (∀ i, D i ≤ σ i) → ∀ i, N ≤ i → D i ≤ θ * σ i) (i : ℕ) :
    D i ≤ Real.exp (ε * N) * (∑ k ∈ Finset.range N, D k) * Real.exp (-(ε * i)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun k : ℕ => max (Real.exp (-(ε * i))) (Real.exp (-(ε * k))) := ⟨_, rfl⟩
  have wp : ∀ k, 0 < w k := fun k => by rw [hw]; exact lt_max_of_lt_left (Real.exp_pos _)
  have wl : ∀ k, Real.exp (-(ε * i)) ≤ w k := fun k => by rw [hw]; exact le_max_left _ _
  have wr : ∀ k : ℕ, Real.exp (-(ε * k)) ≤ w k := fun k => by rw [hw]; exact le_max_right _ _
  have wi : w i = Real.exp (-(ε * i)) := by rw [hw]; exact max_self _
  have wa : Antitone w := fun a b hab => by
    rw [hw]
    exact max_le_max le_rfl (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hε)))
  have ws : ∀ k, Real.exp (-ε) * w k ≤ w (k + 1) := fun k => by
    have e1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hw]; dsimp only
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
    refine max_le_max ?_ (le_of_eq ?_)
    · exact mul_le_of_le_one_left (Real.exp_pos _).le e1
    · rw [← Real.exp_add]; congr 1; push_cast; ring
  obtain ⟨m, hm⟩ : ∃ m, m = Real.exp (ε * N) * ∑ k ∈ Finset.range N, D k := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => h0 k)
  have bdd : BddAbove (range fun k => D k / w k) := ⟨K / Real.exp (-(ε * i)), by
    rintro _ ⟨k, rfl⟩
    exact div_le_div₀ ((h0 k).trans (hK k)) (hK k) (Real.exp_pos _) (wl k)⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ⨆ k, D k / w k := ⟨_, rfl⟩
  have hDS : ∀ k, D k ≤ S * w k := fun k => by rw [← div_le_iff₀ (wp k), hS]; exact le_ciSup bdd k
  have key : S ≤ m := by
    by_contra hn
    have hmS := not_le.1 hn
    have hSp : 0 < S := hm0.trans_lt hmS
    have h1 := h (fun k => S * w k) (fun k => mul_pos hSp (wp k)) (fun a b hab => mul_le_mul_of_nonneg_left (wa hab) hSp.le)
      (fun k => by nlinarith [mul_le_mul_of_nonneg_left (ws k) hSp.le]) hDS
    have h2 : S ≤ max (θ * S) m := by
      conv_lhs => rw [hS]
      refine ciSup_le fun k => ?_
      rw [div_le_iff₀ (wp k)]
      rcases lt_or_ge k N with hk | hk
      · have h3 : D k ≤ ∑ k ∈ Finset.range N, D k := Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_range.2 hk)
        have h4 : 1 ≤ Real.exp (ε * N) * w k := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (wr k) (Real.exp_pos _).le)
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have : (k : ℝ) ≤ N := by exact_mod_cast hk.le
          nlinarith
        have h5 : D k ≤ m * w k := by
          rw [hm]
          calc D k ≤ (∑ k ∈ Finset.range N, D k) * 1 := by rw [mul_one]; exact h3
            _ ≤ (∑ k ∈ Finset.range N, D k) * (Real.exp (ε * N) * w k) := mul_le_mul_of_nonneg_left h4 (Finset.sum_nonneg fun k _ => h0 k)
            _ = _ := by ring
        exact h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (wp k).le)
      · refine (h1 k hk).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (wp k).le
    rcases le_max_iff.1 h2 with h3 | h3
    · nlinarith
    · exact hn h3
  have := hDS i
  rw [wi] at this
  rw [← hm]
  exact this.trans (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le)

/-- **A rule with a finite range, forwards and backwards**: a bounded sequence each of whose terms is at most `θ` times one within `J` of it falls at every rate `ε` with `θ e^{εJ} < 1`. -/
theorem finite_range_decay {D : ℕ → ℝ} {K θ ε : ℝ} {N J : ℕ} (h0 : ∀ i, 0 ≤ D i) (hK : ∀ i, D i ≤ K) (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ : θ * Real.exp (ε * J) < 1)
    (h : ∀ i, N ≤ i → ∃ j, j ≤ i + J ∧ i ≤ j + J ∧ D i ≤ θ * D j) (i : ℕ) :
    D i ≤ Real.exp (ε * N) * (∑ k ∈ Finset.range N, D k) * Real.exp (-(ε * i)) := by
  refine locks h0 hK hε hθ (fun σ hp ha hs hD i hi => ?_) i
  obtain ⟨j, -, h2, h3⟩ := h i hi
  have back : ∀ n k : ℕ, σ k ≤ Real.exp (ε * n) * σ (k + n) := fun n => by
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      have h4 := hs (k + n)
      have h5 : σ (k + n) ≤ Real.exp ε * σ (k + n + 1) := by
        have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos ε).le
        rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
      calc σ k ≤ Real.exp (ε * n) * σ (k + n) := ih k
        _ ≤ Real.exp (ε * n) * (Real.exp ε * σ (k + n + 1)) := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        _ = Real.exp (ε * (n + 1 : ℕ)) * σ (k + (n + 1)) := by rw [← mul_assoc, ← Real.exp_add, ← add_assoc]; congr 2; push_cast; ring
  have h6 : σ j ≤ Real.exp (ε * J) * σ i := (back J j).trans (mul_le_mul_of_nonneg_left (ha h2) (Real.exp_pos _).le)
  calc D i ≤ θ * D j := h3
    _ ≤ θ * (Real.exp (ε * J) * σ i) := mul_le_mul_of_nonneg_left ((hD j).trans h6) hθ0
    _ = _ := by ring

/-! ## 2. From a small error to a small dependence -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Small, and not too curved, means a small slope.** -/
theorem small_slope {f f' f'' : ℝ → E} {M B h x : ℝ} (hh : 0 < h) (hf : ∀ t ∈ Icc x (x + h), HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc x (x + h), HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Icc x (x + h), ‖f t‖ ≤ M) (hB : ∀ t ∈ Icc x (x + h), ‖f'' t‖ ≤ B) : ‖f' x‖ ≤ 2 * M / h + B * h := by
  have hx : x ∈ Icc x (x + h) := ⟨le_rfl, by linarith⟩
  have hxh : x + h ∈ Icc x (x + h) := ⟨by linarith, le_rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
  have h1 : ∀ t ∈ Icc x (x + h), ‖f' t - f' x‖ ≤ B * h := fun t ht => by
    have := (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (hf' t ht).hasDerivWithinAt) hB hx ht
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    rw [Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have h2 := (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => f t - t • f' x) (f' := fun t => f' t - f' x)
    (fun t ht => ((hf t ht).sub (by simpa using (hasDerivAt_id t).smul_const (f' x))).hasDerivWithinAt) h1 hx hxh
  have e : f (x + h) - (x + h) • f' x - (f x - x • f' x) = (f (x + h) - f x) - h • f' x := by rw [add_smul]; abel
  rw [e, add_sub_cancel_left, Real.norm_of_nonneg hh.le] at h2
  have h3 : h * ‖f' x‖ ≤ 2 * M + B * h * h := by
    have a := norm_sub_norm_le (h • f' x) (f (x + h) - f x)
    rw [norm_sub_rev (h • f' x), norm_smul, Real.norm_of_nonneg hh.le] at a
    have b := norm_sub_le (f (x + h)) (f x)
    linarith [hM x hx, hM _ hxh]
  have h4 : ‖f' x‖ ≤ (2 * M + B * h * h) / h := by rw [le_div_iff₀ hh]; linarith
  refine h4.trans (le_of_eq ?_)
  field_simp

/-- **A small error is small compared with the distance of the inputs**, however close they are: on a segment that can be prolonged by `h`, an error of size `M` with second derivative at most `B` changes by at most `(2M/h + Bh)` times the distance. -/
theorem small_difference {f f' f'' : ℝ → E} {M B h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hf : ∀ t ∈ Icc 0 (s + h), HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc 0 (s + h), HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Icc 0 (s + h), ‖f t‖ ≤ M) (hB : ∀ t ∈ Icc 0 (s + h), ‖f'' t‖ ≤ B) : ‖f s - f 0‖ ≤ (2 * M / h + B * h) * s := by
  have sub : ∀ x ∈ Icc 0 s, Icc x (x + h) ⊆ Icc 0 (s + h) := fun x hx t ht => ⟨hx.1.trans ht.1, by linarith [hx.2, ht.2]⟩
  have h1 := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (hf t ⟨ht.1, by linarith [ht.2]⟩).hasDerivWithinAt)
    (fun x hx => small_slope hh (fun t ht => hf t (sub x hx ht)) (fun t ht => hf' t (sub x hx ht)) (fun t ht => hM t (sub x hx ht)) fun t ht => hB t (sub x hx ht))
    (left_mem_Icc.2 hs) (right_mem_Icc.2 hs)
  rwa [sub_zero, Real.norm_of_nonneg hs] at h1

/-! ## 3. A vortex is an area -/

open Matrix in
/-- **The line of a vortex is carried as an area is pulled back**: for a deformation `F` that keeps volume, with the way back `B`, `F (u × v) = (Bᵀ u) × (Bᵀ v)`. -/
theorem vortex_is_area {F B : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det = 1) (hB : F * B = 1) (u v : Fin 3 → ℝ) : F *ᵥ (u ⨯₃ v) = (Bᵀ *ᵥ u) ⨯₃ (Bᵀ *ᵥ v) := by
  have hdB : B.det = 1 := by have := congrArg det hB; rwa [det_mul, hF, one_mul, det_one] at this
  have e : F = B.adjugate := by
    have h1 : B * B.adjugate = 1 := by rw [mul_adjugate, hdB, one_smul]
    calc F = F * (B * B.adjugate) := by rw [h1, mul_one]
      _ = B.adjugate := by rw [← mul_assoc, hB, one_mul]
  rw [e, adjugate_fin_three]
  ext i
  fin_cases i <;> simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

open Matrix in
/-- **Where the way back shrinks lengths by `κ`, what is left of the vorticity shrinks by `κ²`**, measured by the area it crosses. -/
theorem area_shrinks {F B : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det = 1) (hB : F * B = 1) {κ : ℝ} (hκ : ∀ w : Fin 3 → ℝ, (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) ≤ κ ^ 2 * (w ⬝ᵥ w)) (u v : Fin 3 → ℝ) :
    (F *ᵥ (u ⨯₃ v)) ⬝ᵥ (F *ᵥ (u ⨯₃ v)) ≤ κ ^ 4 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
  rw [vortex_is_area hF hB]
  obtain ⟨a, ha⟩ : ∃ a, a = Bᵀ *ᵥ u := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Bᵀ *ᵥ v := ⟨_, rfl⟩
  have h1 := hκ u
  have h2 := hκ v
  rw [← ha] at h1 ⊢
  rw [← hb] at h2 ⊢
  have nn : ∀ w : Fin 3 → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
    rw [cross_dot_cross, dotProduct_comm b a]; nlinarith [mul_self_nonneg (a ⬝ᵥ b)]
  calc _ ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := h3
    _ ≤ (κ ^ 2 * (u ⬝ᵥ u)) * (κ ^ 2 * (v ⬝ᵥ v)) := mul_le_mul h1 h2 (nn b) (mul_nonneg (sq_nonneg κ) (nn u))
    _ = _ := by ring

/-! ## 4. What is locked returns -/

/-- **Locked states follow one repeating state**: if `x (i + 1)` is within `C r^i` of `g (x i)`, `g` an isometry and `r < 1`, there is one `w` with `x i` within `C r^i / (1 − r)` of `g^i w`. -/
theorem locked_returns {X : Type*} [MetricSpace X] [CompleteSpace X] (g : X ≃ᵢ X) {x : ℕ → X} {C r : ℝ} (hr : r < 1) (h : ∀ i, dist (g (x i)) (x (i + 1)) ≤ C * r ^ i) :
    ∃ w, ∀ i, dist (x i) ((g ^ i) w) ≤ C * r ^ i / (1 - r) := by
  have h1 : ∀ i, dist ((g ^ i).symm (x i)) ((g ^ (i + 1)).symm (x (i + 1))) ≤ C * r ^ i := fun i => by
    have e : (g ^ i).symm (x i) = (g ^ (i + 1)).symm (g (x i)) := by
      rw [IsometryEquiv.eq_symm_apply, pow_succ', IsometryEquiv.mul_apply, IsometryEquiv.apply_symm_apply]
    rw [e, (g ^ (i + 1)).symm.isometry.dist_eq]; exact h i
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C hr h1)
  refine ⟨w, fun i => ?_⟩
  have h2 := dist_le_of_le_geometric_of_tendsto r C hr h1 hw i
  rwa [← (g ^ i).isometry.dist_eq, IsometryEquiv.apply_symm_apply] at h2

end RH.LightVortex

end

#print axioms RH.LightVortex.locks
#print axioms RH.LightVortex.finite_range_decay
#print axioms RH.LightVortex.small_slope
#print axioms RH.LightVortex.small_difference
#print axioms RH.LightVortex.vortex_is_area
#print axioms RH.LightVortex.area_shrinks
#print axioms RH.LightVortex.locked_returns
