import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.LogConvexGap
import Vendor.Whole.Dec23.TransferOperator.LatticeGap

/-!
# What a blocking does not see: the leaks take a minimum, they do not add

Tom, 2026-12-27: "Take the leaks. Try to bound each step's leak from OpenAI's estimates; leaves the bottom open".

In `Blocking.lean` the leak of a step is a distance between laws of whole slices, and the leaks of all the steps add. Here the transfer operator is used, and much less is asked.

`T` is symmetric with `0 ≤ T`, `T Ω = Ω`. A set `𝒱` of vectors is *visible*: for each `φ ∈ 𝒱` its own correlation `⟪φ, T^s φ⟫ − ⟪Ω, φ⟫²` falls like `K e^{−ms}`, with a constant `K` of its own. Think of the vectors made by functions of a blocked field: their correlations are correlations of the
blocked field and nothing else. A vector is *invisible* when it is orthogonal to `Ω` and to all of `𝒱`.

* **`visible_or_fast`**: if every invisible `ψ` has `⟪ψ, T ψ⟫ ≤ θ ‖ψ‖²`, then every `f ⟂ Ω` has `⟪f, T f⟫ ≤ max(e^{−m}, θ) ‖f‖²`. The constants `K` have dropped out: neither the volume nor the size of the observables enters. The step from one vector's decay to its exact rate is
  `YMCentre.LogConvexGap.norm_le_of_gram_windows` (Tom Blackburn and Seth Schultz), used by name.
* **`ladder`**: for a growing sequence of invariant closed subspaces `S 0 ≤ S 1 ≤ …` with dense union (the levels of a blocking, coarse to fine), one bound `q` for `S 0` off `Ω` and for what is in `S (k + 1)` and orthogonal to `S k`, for each `k`, is a bound for everything. Infinitely many steps cost nothing.
* **`hasRatio_of_visible`**, `wilson_gap_of_visible`: the same for an operator with top value `λ`, and for the transfer operator of the 4D Wilson lattice, `SU(N)`, `β ≥ 0`, on every side.

**What is asked of a step now.** One number: that a state which the blocked field does not see has at least a fixed energy, in units of the block. It is a statement on `L²`, at one step of time, with no factor of the volume. It is **not proved** here for OpenAI's blocking; see `Readings.lean`.

**Where it applies.** To an operator with all powers `T^s`: a transfer operator on a slice with time going on for ever, or the semigroup of a limit theory. On a torus of side `L` the correlations stop at the time `L/2`, and `gap_from_bottom` is the form for that.

**Triviality check.** `ladder` is orthogonal decomposition. `visible_or_fast` uses in addition that a symmetric operator's decay on one vector fixes the rate with constant 1.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OwnTorus

open RH.TransferOperator

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H)

theorem pow_iter (s : ℕ) (f : H) : (T ^ s) f = T^[s] f := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, Function.iterate_succ_apply']

/-- The vectors that fall like `e^{−ms}`, each with its own constant. -/
def decaying (m : ℝ) : Submodule ℝ H where
  carrier := {f | ∃ K : ℝ, ∀ s : ℕ, ‖(T ^ s) f‖ ≤ K * Real.exp (-(m * s))}
  zero_mem' := ⟨0, fun s => by simp⟩
  add_mem' := by
    rintro f g ⟨K, hK⟩ ⟨K', hK'⟩
    refine ⟨K + K', fun s => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hK s) (hK' s))
  smul_mem' := by
    rintro c f ⟨K, hK⟩
    refine ⟨|c| * K, fun s => ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK s) (abs_nonneg c)

variable {T}

/-- **The constant drops out.** -/
theorem decaying_le (hT : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) {m : ℝ} {f : H} (hf : f ∈ decaying T m) : ‖T f‖ ≤ Real.exp (-m) * ‖f‖ := by
  obtain ⟨K, hK⟩ := hf
  refine YMCentre.LogConvexGap.norm_le_of_gram_windows hT f (K := K ^ 2) fun s₀ => ⟨s₀, le_rfl, ?_⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) (hK s₀) 2
  rw [pow_iter] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

theorem decaying_map {m : ℝ} {f : H} (hf : f ∈ decaying T m) : T f ∈ decaying T m := by
  obtain ⟨K, hK⟩ := hf
  refine ⟨K * Real.exp (-m), fun s => ?_⟩
  have h := hK (s + 1)
  rw [pow_succ, ContinuousLinearMap.mul_apply] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- The form splits along an invariant subspace. -/
theorem split_le (hT : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) {M : Submodule ℝ H} (hinv : ∀ f ∈ M, T f ∈ M) {p q : H} (hp : p ∈ M) (hq : q ∈ Mᗮ) {c : ℝ}
    (h1 : inner ℝ p (T p) ≤ c * ‖p‖ ^ 2) (h2 : inner ℝ q (T q) ≤ c * ‖q‖ ^ 2) : inner ℝ (p + q) (T (p + q)) ≤ c * ‖p + q‖ ^ 2 := by
  have a : inner ℝ p q = (0 : ℝ) := (Submodule.mem_orthogonal M q).1 hq p hp
  have b : inner ℝ (T p) q = (0 : ℝ) := (Submodule.mem_orthogonal M q).1 hq (T p) (hinv p hp)
  have b1 : inner ℝ p (T q) = (0 : ℝ) := by rw [← hT]; exact b
  have b2 : inner ℝ q (T p) = (0 : ℝ) := by rw [real_inner_comm]; exact b
  have n : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by rw [@norm_add_sq_real, a]; ring
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, b1, b2, n]
  linarith

variable [CompleteSpace H] {Ω : H}

/-- **Visible or fast.** -/
theorem visible_or_fast (hT : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) (hΩ : T Ω = Ω) (hΩ1 : ‖Ω‖ = 1) {m θ : ℝ} (𝒱 : Set H)
    (hvis : ∀ φ ∈ 𝒱, ∃ K : ℝ, ∀ s : ℕ, inner ℝ φ ((T ^ s) φ) - inner ℝ Ω φ ^ 2 ≤ K * Real.exp (-(m * s)))
    (hfast : ∀ ψ : H, inner ℝ Ω ψ = 0 → (∀ φ ∈ 𝒱, inner ℝ φ ψ = 0) → inner ℝ ψ (T ψ) ≤ θ * ‖ψ‖ ^ 2) (f : H) (hf : inner ℝ Ω f = 0) :
    inner ℝ f (T f) ≤ max (Real.exp (-m)) θ * ‖f‖ ^ 2 := by
  have hΩΩ : inner ℝ Ω Ω = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hΩ1, one_pow]
  have hTs : ∀ (s : ℕ) (x y : H), inner ℝ ((T ^ s) x) y = inner ℝ x ((T ^ s) y) := fun s => by
    induction s with
    | zero => intro x y; simp
    | succ s ih => intro x y; rw [pow_succ', ContinuousLinearMap.mul_apply, hT, ih, ← ContinuousLinearMap.mul_apply, ← pow_succ, pow_succ']
  have hΩs : ∀ s : ℕ, (T ^ s) Ω = Ω := fun s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hΩ]
  -- the visible vectors off `Ω`
  have hdec : ∀ φ ∈ 𝒱, φ - inner ℝ Ω φ • Ω ∈ decaying T m := fun φ hφ => by
    obtain ⟨K, hK⟩ := hvis φ hφ
    refine ⟨Real.sqrt (max K 0), fun s => ?_⟩
    set c := inner ℝ Ω φ with hc
    have h1 : ‖(T ^ s) (φ - c • Ω)‖ ^ 2 = inner ℝ φ ((T ^ (2 * s)) φ) - c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hTs, ← ContinuousLinearMap.mul_apply, ← pow_add, ← two_mul, map_sub, map_smul, hΩs, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, hΩΩ, ← hTs (2 * s) Ω φ, hΩs, real_inner_comm Ω φ, ← hc]
      simp only [conj_trivial]; ring
    have h2 : ‖(T ^ s) (φ - c • Ω)‖ ^ 2 ≤ (Real.sqrt (max K 0) * Real.exp (-(m * s))) ^ 2 := by
      rw [h1, mul_pow, Real.sq_sqrt (le_max_right _ _), ← Real.exp_nat_mul]
      refine (hK (2 * s)).trans ?_
      rw [show ((2 : ℕ) : ℝ) * -(m * s) = -(m * ((2 * s : ℕ) : ℝ)) by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  -- the closed invariant space they span
  let D : Submodule ℝ H := decaying T m ⊓ (Submodule.span ℝ {Ω})ᗮ
  let M : Submodule ℝ H := D.topologicalClosure
  have hDΩ : ∀ g ∈ D, inner ℝ Ω g = 0 := fun g hg => (Submodule.mem_orthogonal _ g).1 hg.2 Ω (Submodule.mem_span_singleton_self Ω)
  have cM : IsClosed {g : H | ‖T g‖ ≤ Real.exp (-m) * ‖g‖} := isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)
  have hM : ∀ g ∈ M, ‖T g‖ ≤ Real.exp (-m) * ‖g‖ := fun g hg => closure_minimal (fun x hx => decaying_le hT hx.1) cM hg
  have hMΩ : ∀ g ∈ M, inner ℝ Ω g = 0 := fun g hg => closure_minimal (s := (D : Set H)) (t := {g : H | inner ℝ Ω g = 0}) hDΩ (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hg
  have hDmem : ∀ g, g ∈ decaying T m → inner ℝ Ω g = 0 → g ∈ D := fun g h1 h2 => Submodule.mem_inf.2 ⟨h1, Submodule.mem_orthogonal_singleton_iff_inner_right.2 h2⟩
  have hDT : ∀ g ∈ D, T g ∈ D := fun g hg => hDmem _ (decaying_map hg.1) (by rw [← hT, hΩ]; exact hDΩ g hg)
  have hMT : ∀ g ∈ M, T g ∈ M := fun g hg => by
    have : Set.MapsTo T (D : Set H) (D : Set H) := hDT
    exact this.closure T.continuous hg
  have : CompleteSpace M := D.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨p, hp, q, hq, rfl⟩ := M.exists_add_mem_mem_orthogonal f
  have hqΩ : inner ℝ Ω q = 0 := by rw [inner_add_right, hMΩ p hp, zero_add] at hf; exact hf
  refine split_le hT hMT hp hq ?_ ?_
  · calc inner ℝ p (T p) ≤ ‖p‖ * ‖T p‖ := real_inner_le_norm _ _
      _ ≤ ‖p‖ * (Real.exp (-m) * ‖p‖) := mul_le_mul_of_nonneg_left (hM p hp) (norm_nonneg _)
      _ = Real.exp (-m) * ‖p‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · refine (hfast q hqΩ fun φ hφ => ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hmem : φ - inner ℝ Ω φ • Ω ∈ D := hDmem _ (hdec φ hφ) (by rw [inner_sub_right, inner_smul_right, hΩΩ]; ring)
    have h := (Submodule.mem_orthogonal M q).1 hq _ (D.le_topologicalClosure hmem)
    rw [inner_sub_left, inner_smul_left, hqΩ, mul_zero, sub_zero] at h
    exact h

/-- **Infinitely many levels cost nothing.** -/
theorem ladder (hT : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) (hΩ1 : ‖Ω‖ = 1) (S : ℕ → Submodule ℝ H) (hcl : ∀ k, IsClosed (S k : Set H)) (hmono : Monotone S) (hinv : ∀ k, ∀ f ∈ S k, T f ∈ S k)
    (hdense : ∀ f : H, f ∈ closure (⋃ k, (S k : Set H))) (hΩ0 : Ω ∈ S 0) {c : ℝ} (h0 : ∀ f ∈ S 0, inner ℝ Ω f = 0 → inner ℝ f (T f) ≤ c * ‖f‖ ^ 2)
    (hstep : ∀ k, ∀ f ∈ S (k + 1), f ∈ (S k)ᗮ → inner ℝ f (T f) ≤ c * ‖f‖ ^ 2) (f : H) (hf : inner ℝ Ω f = 0) : inner ℝ f (T f) ≤ c * ‖f‖ ^ 2 := by
  have hΩΩ : inner ℝ Ω Ω = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hΩ1, one_pow]
  have hfin : ∀ k, ∀ g ∈ S k, inner ℝ Ω g = 0 → inner ℝ g (T g) ≤ c * ‖g‖ ^ 2 := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro g hg hgΩ
      have : CompleteSpace (S k) := (hcl k).completeSpace_coe
      obtain ⟨p, hp, q, hq, rfl⟩ := (S k).exists_add_mem_mem_orthogonal g
      have hqΩ : inner ℝ Ω q = 0 := (Submodule.mem_orthogonal _ q).1 hq Ω (hmono (Nat.zero_le k) hΩ0)
      have hpΩ : inner ℝ Ω p = 0 := by rw [inner_add_right, hqΩ, add_zero] at hgΩ; exact hgΩ
      have hqS : q ∈ S (k + 1) := by
        have h := (S (k + 1)).sub_mem hg (hmono k.le_succ hp)
        rwa [add_sub_cancel_left] at h
      exact split_le hT (hinv k) hp hq (ih p hp hpΩ) (hstep k q hqS hq)
  -- pass to the closure
  let P : H → H := fun g => g - inner ℝ Ω g • Ω
  have cP : Continuous P := continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)
  have hc : IsClosed {g : H | inner ℝ (P g) (T (P g)) ≤ c * ‖P g‖ ^ 2} := isClosed_le (cP.inner (T.continuous.comp cP)) (continuous_const.mul (cP.norm.pow 2))
  have hsub : (⋃ k, (S k : Set H)) ⊆ {g : H | inner ℝ (P g) (T (P g)) ≤ c * ‖P g‖ ^ 2} := by
    refine Set.iUnion_subset fun k g hg => ?_
    refine hfin k (P g) ((S k).sub_mem hg ((S k).smul_mem _ (hmono (Nat.zero_le k) hΩ0))) ?_
    show inner ℝ Ω (g - inner ℝ Ω g • Ω) = 0
    rw [inner_sub_right, inner_smul_right, hΩΩ]; ring
  have h := closure_minimal hsub hc (hdense f)
  have e : P f = f := by show f - inner ℝ Ω f • Ω = f; rw [hf, zero_smul, sub_zero]
  have h' : inner ℝ (P f) (T (P f)) ≤ c * ‖P f‖ ^ 2 := h
  rwa [e] at h'

omit [CompleteSpace H] in
/-- From the form to the norm, off the top vector. -/
theorem norm_of_form (hT : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) (hp : ∀ f, 0 ≤ inner ℝ f (T f)) (hΩ : T Ω = Ω) {c : ℝ} (hc : 0 < c) (h : ∀ f, inner ℝ Ω f = 0 → inner ℝ f (T f) ≤ c * ‖f‖ ^ 2) (f : H)
    (hf : inner ℝ Ω f = 0) : ‖T f‖ ≤ c * ‖f‖ := by
  have hTf : inner ℝ Ω (T f) = 0 := by rw [← hT, hΩ]; exact hf
  have h1 := hp (f - c⁻¹ • T f)
  have e1 : inner ℝ (T f) (T f) = ‖T f‖ ^ 2 := real_inner_self_eq_norm_sq _
  have e2 : inner ℝ f (T (T f)) = ‖T f‖ ^ 2 := by rw [← e1, hT]
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, e1, e2] at h1
  simp only [conj_trivial] at h1
  have h2 : c⁻¹ * (c⁻¹ * inner ℝ (T f) (T (T f))) ≤ c⁻¹ * ‖T f‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hc).le
    calc _ ≤ c⁻¹ * (c * ‖T f‖ ^ 2) := mul_le_mul_of_nonneg_left (h (T f) hTf) (inv_pos.2 hc).le
      _ = _ := by field_simp
  have h3 : c⁻¹ * ‖T f‖ ^ 2 ≤ c * ‖f‖ ^ 2 := by linarith [h f hf]
  have h4 : ‖T f‖ ^ 2 ≤ (c * ‖f‖) ^ 2 := by
    calc ‖T f‖ ^ 2 = c * (c⁻¹ * ‖T f‖ ^ 2) := by field_simp
      _ ≤ c * (c * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hc.le
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

/-- **The same for an operator with the top value `lam`.** -/
theorem hasRatio_of_visible {A : H →L[ℝ] H} (hA : ∀ x y : H, inner ℝ (A x) y = inner ℝ x (A y)) (hp : ∀ f, 0 ≤ inner ℝ f (A f)) {lam : ℝ} (hl : 0 < lam) (hΩ : A Ω = lam • Ω) (hΩ1 : ‖Ω‖ = 1) {m θ : ℝ} (𝒱 : Set H)
    (hvis : ∀ φ ∈ 𝒱, ∃ K : ℝ, ∀ s : ℕ, inner ℝ φ ((A ^ s) φ) - lam ^ s * inner ℝ Ω φ ^ 2 ≤ K * (lam * Real.exp (-m)) ^ s)
    (hfast : ∀ ψ : H, inner ℝ Ω ψ = 0 → (∀ φ ∈ 𝒱, inner ℝ φ ψ = 0) → inner ℝ ψ (A ψ) ≤ θ * lam * ‖ψ‖ ^ 2) : HasRatio A (max (Real.exp (-m)) θ) := by
  let T : H →L[ℝ] H := lam⁻¹ • A
  have hli := inv_pos.2 hl
  have tA : ∀ f, T f = lam⁻¹ • A f := fun f => rfl
  have hT : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y) := fun x y => by rw [tA, tA, inner_smul_left, inner_smul_right, hA]; simp
  have hTp : ∀ f, 0 ≤ inner ℝ f (T f) := fun f => by rw [tA, inner_smul_right]; exact mul_nonneg hli.le (hp f)
  have hTΩ : T Ω = Ω := by rw [tA, hΩ, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  have hTs : ∀ (s : ℕ) (f : H), (T ^ s) f = (lam⁻¹) ^ s • (A ^ s) f := fun s f => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, tA, smul_smul, pow_succ' A, ContinuousLinearMap.mul_apply, pow_succ]
  have key := visible_or_fast hT hTΩ hΩ1 (m := m) (θ := θ) 𝒱 (fun φ hφ => by
    obtain ⟨K, hK⟩ := hvis φ hφ
    refine ⟨K, fun s => ?_⟩
    have h := mul_le_mul_of_nonneg_left (hK s) (pow_nonneg hli.le s)
    have e : lam⁻¹ ^ s * lam ^ s = 1 := by rw [← mul_pow, inv_mul_cancel₀ hl.ne', one_pow]
    have e2 : Real.exp (-m) ^ s = Real.exp (-(m * s)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hTs, inner_smul_right]
    calc _ = lam⁻¹ ^ s * (inner ℝ φ ((A ^ s) φ) - lam ^ s * inner ℝ Ω φ ^ 2) := by rw [mul_sub, ← mul_assoc, e, one_mul]
      _ ≤ _ := h
      _ = K * ((lam⁻¹ ^ s * lam ^ s) * Real.exp (-m) ^ s) := by rw [mul_pow]; ring
      _ = _ := by rw [e, one_mul, e2]) (fun ψ h1 h2 => by
    rw [tA, inner_smul_right]
    calc _ ≤ lam⁻¹ * (θ * lam * ‖ψ‖ ^ 2) := mul_le_mul_of_nonneg_left (hfast ψ h1 h2) hli.le
      _ = _ := by field_simp)
  refine ⟨lam, Ω, hl, hΩ1, hΩ, fun f hf => ?_⟩
  have h := norm_of_form hT hTp hTΩ (lt_max_of_lt_left (Real.exp_pos _)) key f hf
  rw [tA, norm_smul, Real.norm_of_nonneg hli.le] at h
  calc ‖A f‖ = lam * (lam⁻¹ * ‖A f‖) := by field_simp
    _ ≤ lam * (max (Real.exp (-m)) θ * ‖f‖) := mul_le_mul_of_nonneg_left h hl.le
    _ = _ := by ring

end Hilbert

/-- **The 4D Wilson lattice.** Its transfer operator, on a slice of any side `L`, has the gap of the visible vectors or of the invisible ones, whichever is less. -/
theorem wilson_gap_of_visible (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {Ω : L2 (sliceHaar N L)} {lam : ℝ} (hl : 0 < lam) (hΩ : transfer N L β Ω = lam • Ω) (hΩ1 : ‖Ω‖ = 1) {m θ : ℝ} (𝒱 : Set (L2 (sliceHaar N L)))
    (hvis : ∀ φ ∈ 𝒱, ∃ K : ℝ, ∀ s : ℕ, inner ℝ φ ((transfer N L β ^ s) φ) - lam ^ s * inner ℝ Ω φ ^ 2 ≤ K * (lam * Real.exp (-m)) ^ s)
    (hfast : ∀ ψ, inner ℝ Ω ψ = 0 → (∀ φ ∈ 𝒱, inner ℝ φ ψ = 0) → inner ℝ ψ (transfer N L β ψ) ≤ θ * lam * ‖ψ‖ ^ 2) : HasRatio (transfer N L β) (max (Real.exp (-m)) θ) :=
  hasRatio_of_visible (fun x y => transfer_symm N L β x y) (transfer_nonneg N L hβ) hl hΩ hΩ1 𝒱 hvis hfast

end RH.OwnTorus

end
