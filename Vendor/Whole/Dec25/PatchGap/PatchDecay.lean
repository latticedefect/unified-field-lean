import Vendor.Whole.Dec25.PatchGap.HeatL2
import Mathlib.Data.List.Sort

/-!
# The decay of a covariance from the patch inequality

The setting of `HeatL2.lean`. The sites have a depth `t`, and two sites of one patch have depths that differ by at most one.

* `PatchLoss ρ S δ`: the patch inequality for continuous functions; `patch_of_loss`: it holds on all of `L²`.
* `sweep_deep`: a sweep in the order of falling depth, the smallest depth acting first, turns a function that reads only depths `≥ m`
  into one that reads only depths `≥ m - 1`, and does not change its pairing with a function that reads only depths `< m`.
* **`cov_decay`**: if the losses of the patches through each site add up to at most `s < 1`, a function `h` of the depths `≤ 1` and a function
  `ψ` of the depths `≥ n` with mean zero have `(∫ h ψ ρ)² ≤ ∫ h² ρ · (q^{n-1} ∫ ψ² ρ)` with `q = g²/(g² + 1 - s)`, `g` a bound of
  the number of sites that share a patch with a given one. The number of sites does not enter.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory Function Finset R35.Block RH.SpectralWeight RH.TransferOperator
open scoped InnerProductSpace

variable {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] {I : Type*} [Fintype I] [DecidableEq I] (ρ : Wt G I)

/-- **The loss of a patch**: the squares of the fluctuations of the sites of `S` add up, up to the share `δ`. -/
def PatchLoss (S : Finset I) (δ : ℝ) : Prop :=
  ∀ f : C(I → G, ℝ), (1 - δ) * ∑ i ∈ S, ∫ z, (f - fl ν ρ i f) z ^ 2 * ρ.w z ∂pr ν I ≤
    ∫ z, (∑ i ∈ S, (f - fl ν ρ i f)) z ^ 2 * ρ.w z ∂pr ν I

theorem patch_of_loss {S : Finset I} {δ : ℝ} (h : PatchLoss ν ρ S δ) (x : L2 (pr ν I)) :
    (1 - δ) * ∑ i ∈ S, ‖lossMap (Kf ν ρ) i x‖ ^ 2 ≤ ‖∑ i ∈ S, lossMap (Kf ν ρ) i x‖ ^ 2 := by
  refine (emb_dense ν ρ).induction_on (p := fun x => (1 - δ) * ∑ i ∈ S, ‖lossMap (Kf ν ρ) i x‖ ^ 2 ≤
    ‖∑ i ∈ S, lossMap (Kf ν ρ) i x‖ ^ 2) x (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
  have h1 := h f
  simp only [loss_emb, norm_emb_sq]
  rw [← map_sum, norm_emb_sq]
  exact h1

/-! ## Sweeps of continuous functions -/

/-- The sweep over a list, the last site first. -/
def sweepC : List I → C(I → G, ℝ) → C(I → G, ℝ)
  | [], f => f
  | i :: l, f => fl ν ρ i (sweepC l f)

theorem sweep_emb (l : List I) (f : C(I → G, ℝ)) : sweepL (Kf ν ρ) l (emb ν ρ f) = emb ν ρ (sweepC ν ρ l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    show keep (Kf ν ρ) i (sweepL (Kf ν ρ) l (emb ν ρ f)) = emb ν ρ (fl ν ρ i (sweepC ν ρ l f))
    rw [ih, keep_emb]

/-- A flip does not make a function read a site that it did not read, unless the two sites interact. -/
theorem fl_keeps {i j : I} (hij : j ≠ i) (hs : Splits ρ j i) {f : C(I → G, ℝ)} (hf : Free j f) : Free j (fl ν ρ i f) := fun z g => by
  have hz := (ρ.pos z).ne'
  have hg := (ρ.pos (update z j g)).ne'
  have hr : ∀ h, ρ.w (update (update z j g) i h) = ρ.w (update z j g) / ρ.w z * ρ.w (update z i h) := fun h => by
    rw [div_mul_eq_mul_div, eq_div_iff hz]; exact hs z g h
  have hf' : ∀ h, f (update (update z j g) i h) = f (update z i h) := fun h => by rw [update_comm hij]; exact hf _ _
  rw [fl_apply, fl_apply]
  simp only [hr, hf']
  have e : ∀ h, f (update z i h) * (ρ.w (update z j g) / ρ.w z * ρ.w (update z i h)) =
      ρ.w (update z j g) / ρ.w z * (f (update z i h) * ρ.w (update z i h)) := fun h => by ring
  simp only [e]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (div_ne_zero hg hz)]

theorem free_one (i : I) : Free i (1 : C(I → G, ℝ)) := fun _ _ => rfl

theorem sweep_mean (l : List I) (f : C(I → G, ℝ)) :
    ∫ z, sweepC ν ρ l f z * ρ.w z ∂pr ν I = ∫ z, f z * ρ.w z ∂pr ν I := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h := fl_pair ν ρ i (sweepC ν ρ l f) 1 (free_one i)
    simp only [ContinuousMap.one_apply, one_mul] at h
    exact h.trans ih

variable (t : I → ℕ)

/-- `f` reads only sites of depth at least `m`. -/
def Deep (m : ℕ) (f : (I → G) → ℝ) : Prop := ∀ j, t j < m → Free j f

/-- **One sweep moves a function by one depth.** -/
theorem sweep_deep (hstep : ∀ i j, j ≠ i → t j + 1 < t i → Splits ρ j i) {m : ℕ} {f : C(I → G, ℝ)} (hf : Deep t m f) :
    ∀ l : List I, l.Pairwise (fun a b => t b ≤ t a) →
      Deep t (m - 1) (sweepC ν ρ l f) ∧ ((∀ i ∈ l, t i < m) → sweepC ν ρ l f = f) ∧
        ∀ h : C(I → G, ℝ), (∀ i, m ≤ t i → Free i h) →
          ∫ z, h z * sweepC ν ρ l f z * ρ.w z ∂pr ν I = ∫ z, h z * f z * ρ.w z ∂pr ν I := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨fun j hj => hf j (by omega), fun _ => rfl, fun _ _ => rfl⟩
  | cons i l ih =>
    intro hl
    rw [List.pairwise_cons] at hl
    obtain ⟨h1, h2, h3⟩ := ih hl.2
    by_cases hi : t i < m
    · have e : sweepC ν ρ (i :: l) f = f := by
        show fl ν ρ i (sweepC ν ρ l f) = f
        rw [h2 fun k hk => (hl.1 k hk).trans_lt hi, fl_of_free ν ρ (hf i hi)]
      rw [e]
      exact ⟨fun j hj => hf j (by omega), fun _ => rfl, fun _ _ => rfl⟩
    · refine ⟨fun j hj => ?_, fun h => absurd (h i (List.mem_cons_self ..)) hi, fun h hh => ?_⟩
      · have hji : j ≠ i := fun h => by subst h; omega
        exact fl_keeps ν ρ hji (hstep i j hji (by omega)) (h1 j hj)
      · exact (fl_pair ν ρ i (sweepC ν ρ l f) h (hh i (by omega))).trans (h3 h hh)

/-- **The decay of a covariance from the patches.** -/
theorem cov_decay {P : Type*} [DecidableEq P] (Q : Finset P) (S : P → Finset I) (δ : P → ℝ)
    (hone : ∀ i j, i ≠ j → (Q.filter fun p => i ∈ S p ∧ j ∈ S p).card ≤ 1)
    (hsplit : ∀ i j, i ≠ j → (∀ p ∈ Q, ¬(i ∈ S p ∧ j ∈ S p)) → Splits ρ i j)
    (hpatch : ∀ p ∈ Q, PatchLoss ν ρ (S p) (δ p))
    {s : ℝ} (hs : ∀ i, ∑ p ∈ Q.filter (fun p => i ∈ S p), δ p ≤ s) (hs1 : s < 1)
    (hdep : ∀ p ∈ Q, ∀ i ∈ S p, ∀ j ∈ S p, t i ≤ t j + 1)
    {g : ℕ} (hg : ∀ j, (univ.filter fun i => ∃ p ∈ Q, i ∈ S p ∧ j ∈ S p).card ≤ g)
    {n : ℕ} (hn : 1 ≤ n) (h ψ : C(I → G, ℝ)) (hh : ∀ i, 2 ≤ t i → Free i h) (hψ : Deep t n ψ)
    (h0 : ∫ z, ψ z * ρ.w z ∂pr ν I = 0) :
    (∫ z, h z * ψ z * ρ.w z ∂pr ν I) ^ 2 ≤ (∫ z, h z ^ 2 * ρ.w z ∂pr ν I) *
      (((g : ℝ) ^ 2 / ((g : ℝ) ^ 2 + (1 - s))) ^ (n - 1) * ∫ z, ψ z ^ 2 * ρ.w z ∂pr ν I) := by
  classical
  set R : I → I → Prop := fun i j => ∃ p ∈ Q, i ∈ S p ∧ j ∈ S p with hR
  have hRs : ∀ i j, R i j → R j i := fun i j ⟨p, hp, h1, h2⟩ => ⟨p, hp, h2, h1⟩
  have hns : ∀ i j, i ≠ j → ¬ R i j → Splits ρ i j := fun i j hij hr => hsplit i j hij fun p hp hc => hr ⟨p, hp, hc⟩
  have hcomm : ∀ i j, ¬ R i j → ∀ x : L2 (pr ν I),
      lossMap (Kf ν ρ) j (lossMap (Kf ν ρ) i x) = lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) j x) := fun i j hr x => by
    by_cases hij : i = j
    · rw [hij]
    · exact loss_comm ν ρ hij (hns i j hij hr) (hns j i (Ne.symm hij) fun h => hr (hRs _ _ h)) x
  have hfar : ∀ i j, i ≠ j → (∀ p ∈ Q, ¬(i ∈ S p ∧ j ∈ S p)) → ∀ x : L2 (pr ν I),
      0 ≤ ⟪lossMap (Kf ν ρ) i x, lossMap (Kf ν ρ) j x⟫_ℝ := fun i j hij hr x =>
    loss_pair_nonneg ν ρ hij (hsplit i j hij hr) (hsplit j i hij.symm fun p hp hc => hr p hp ⟨hc.2, hc.1⟩) x
  -- the order of the sweep
  set l : List I := univ.toList.insertionSort fun a b => t b ≤ t a with hl
  have hperm : l.Perm univ.toList := List.perm_insertionSort _ _
  have hnd : l.Nodup := hperm.nodup_iff.2 univ.nodup_toList
  have hall : ∀ i, i ∈ l := fun i => hperm.mem_iff.2 (mem_toList.2 (mem_univ i))
  have hsort : l.Pairwise fun a b => t b ≤ t a := by
    have : Std.Total fun a b : I => t b ≤ t a := ⟨fun a b => le_total _ _⟩
    have : IsTrans I fun a b => t b ≤ t a := ⟨fun a b c h1 h2 => h2.trans h1⟩
    exact List.pairwise_insertionSort _ _
  set q : ℝ := (g : ℝ) ^ 2 / ((g : ℝ) ^ 2 + (1 - s)) with hq
  have hγ : 0 < 1 - s := by linarith
  have hden : 0 < (g : ℝ) ^ 2 + (1 - s) := by positivity
  have hq0 : 0 ≤ q := by positivity
  -- one sweep of a function of mean zero
  have hone1 : ∀ f : C(I → G, ℝ), ∫ z, f z * ρ.w z ∂pr ν I = 0 →
      ‖emb ν ρ (sweepC ν ρ l f)‖ ^ 2 ≤ q * ‖emb ν ρ f‖ ^ 2 := fun f hf => by
    have hk := emb_orth_ker ν ρ (sweepC ν ρ l f) (by rw [sweep_mean, hf])
    have he := patch_energy (Kf ν ρ) Q S δ hone hfar (fun p hp x => patch_of_loss ν ρ (hpatch p hp) x) hs hs1 hk
    rw [← sweep_emb] at he
    have hc := sweep_contract (Kf ν ρ) R hcomm hg (fun i => by
      refine (le_of_eq ?_).trans (hg i)
      congr 1; ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨hRs _ _, hRs _ _⟩) hnd hall he
    rw [← sweep_emb, hq, div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  -- several sweeps
  have hk : ∀ k, k + 1 ≤ n → Deep t (n - k) ((sweepC ν ρ l)^[k] ψ) ∧
      ∫ z, h z * ((sweepC ν ρ l)^[k] ψ) z * ρ.w z ∂pr ν I = ∫ z, h z * ψ z * ρ.w z ∂pr ν I ∧
      ∫ z, ((sweepC ν ρ l)^[k] ψ) z * ρ.w z ∂pr ν I = 0 ∧
      ‖emb ν ρ ((sweepC ν ρ l)^[k] ψ)‖ ^ 2 ≤ q ^ k * ‖emb ν ρ ψ‖ ^ 2 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hψ, rfl, h0, by simp⟩
    | succ k ih =>
      intro hkn
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      rw [iterate_succ_apply']
      obtain ⟨d1, -, d3⟩ := sweep_deep ν ρ t (fun i j hji hlt => hns j i hji fun ⟨p, hp, h1, h2⟩ => by
        have := hdep p hp i h2 j h1; omega) i1 l hsort
      refine ⟨by rw [show n - (k + 1) = n - k - 1 by omega]; exact d1, (d3 h fun i hi => hh i (by omega)).trans i2,
        by rw [sweep_mean, i3], (hone1 _ i3).trans ?_⟩
      calc q * ‖emb ν ρ ((sweepC ν ρ l)^[k] ψ)‖ ^ 2 ≤ q * (q ^ k * ‖emb ν ρ ψ‖ ^ 2) := mul_le_mul_of_nonneg_left i4 hq0
        _ = q ^ (k + 1) * ‖emb ν ρ ψ‖ ^ 2 := by ring
  obtain ⟨-, k2, -, k4⟩ := hk (n - 1) (by omega)
  rw [← k2, ← inner_emb, ← norm_emb_sq, ← norm_emb_sq]
  calc ⟪emb ν ρ h, emb ν ρ ((sweepC ν ρ l)^[n - 1] ψ)⟫_ℝ ^ 2 ≤ (‖emb ν ρ h‖ * ‖emb ν ρ ((sweepC ν ρ l)^[n - 1] ψ)‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖emb ν ρ h‖ ^ 2 * ‖emb ν ρ ((sweepC ν ρ l)^[n - 1] ψ)‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left k4 (sq_nonneg _)

end RH.PatchGap

#print axioms RH.PatchGap.patch_of_loss
#print axioms RH.PatchGap.cov_decay
