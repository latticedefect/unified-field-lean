import Vendor.Whole.Dec30.ThesisCh9.RootFrame

/-!
# The root at `q = 2` (AdS₅, `d = 4`) on a block of time steps: the gap needs a growing block, not `q → 1`

Tom, 2026-12-30: "what are you missing". `RootFrame.lean` showed that a strict root at a prime certifies at most the lattice mass
`log cosh η_q` per step, and that a continuum family read one Hecke step per lattice step needs `q → 1`, AdS dimension `→ ∞`. The
large-`d` reading built on that failed against the running (LIVE_PROOF §5, 2026-12-30). What was missing: one Hecke step need not
be one lattice step. ym_gap's `WickAngle.heckeSpan` already counts how many lattice steps one Hecke step spans, and it tends to
infinity as the mass per step goes to zero (`tendsto_heckeSpan`). Here that is put in the root frame, on the tree's transfer
operator.

* `hasRatio_pow`: a symmetric operator with ratio `r` off its vacuum has ratio `rᵇ` for its `b`-th power (the orthogonal complement
  of the vacuum is invariant).
* `strictRootAt_of_hasRatio`: a ratio below `netRatio q` is a strict root at `q`.
* **`blocked_root_two`**: if the 4D transfer operator has the volume-uniform gap `e^{−δ}` (`UniformGap`), then for every block of
  `b` time steps with `b δ > log(3/(2√2))` the block `Tᵇ` is a strict root at `q = 2`, in every large volume.
* `exists_block_two`: so `UniformGap N β` gives a block length at which the root sits at `q = 2`.

**What it teaches.** The physical dimension and the prime agree: `q = 2` is the Hecke degree of the AdS₅ horizon, boundary dimension
`4` (`RH.HorizonHecke.degree_four`), and it serves at every coupling where there is a gap, provided the Hecke step spans
`b > log(3/(2√2))/δ ≈ 0.059 ξ/a` lattice steps. The continuum does not ask for `q → 1` or a large dimension; it asks for that block
to be a root in every large volume, which is the growing box of the open link (`RH.YmChainJoins.fixed_box_fails`: a box of fixed
side fails at weak coupling). The reading "one Hecke step per lattice step" is what made `q` run.

**Triviality check.** `hasRatio_pow` is the invariance of the vacuum's complement under a symmetric operator, iterated;
`blocked_root_two` composes it with `strictRoot_iff_ratio`. It is not a gap theorem: it takes `UniformGap` as its hypothesis and says
at which `q` and block length the root then sits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

open Real RH.PastExtremal RH.TransferOperator

section abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Ratios multiply under powers** for a symmetric operator. -/
theorem hasRatio_pow {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {r : ℝ} (hr : 0 ≤ r) (h : HasRatio T r) (b : ℕ) :
    ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ (T ^ b) Ω = lam ^ b • Ω ∧
      ∀ f, inner ℝ Ω f = 0 → ‖(T ^ b) f‖ ≤ r ^ b * lam ^ b * ‖f‖ := by
  obtain ⟨lam, Ω, hlam, hΩ, hTΩ, hf⟩ := h
  have hinv : ∀ f, inner ℝ Ω f = 0 → inner ℝ Ω (T f) = 0 := fun f hf0 => by
    have := hT Ω f
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, hTΩ, real_inner_smul_left, hf0, mul_zero]
  have key : ∀ n : ℕ, ∀ f, inner ℝ Ω f = 0 →
      inner ℝ Ω ((T ^ n) f) = 0 ∧ ‖(T ^ n) f‖ ≤ r ^ n * lam ^ n * ‖f‖ := by
    intro n
    induction n with
    | zero => intro f hf0; simp [hf0]
    | succ n ih =>
      intro f hf0
      obtain ⟨h1, h2⟩ := ih f hf0
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      refine ⟨hinv _ h1, ?_⟩
      calc ‖T ((T ^ n) f)‖ ≤ r * lam * ‖(T ^ n) f‖ := hf _ h1
        _ ≤ r * lam * (r ^ n * lam ^ n * ‖f‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = r ^ (n + 1) * lam ^ (n + 1) * ‖f‖ := by ring
  have hpowΩ : ∀ n : ℕ, (T ^ n) Ω = lam ^ n • Ω := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hTΩ, smul_smul, pow_succ, mul_comm]
  exact ⟨lam, Ω, hlam, hΩ, hpowΩ b, fun f hf0 => (key b f hf0).2⟩

/-- **A ratio below `netRatio q` is a strict root at `q`.** -/
theorem strictRootAt_of_hasRatio {S : H →L[ℝ] H} {q ρ lam : ℝ} {Ω : H} (hq : 0 < q) (hlam : 0 < lam) (hΩ : ‖Ω‖ = 1)
    (hSΩ : S Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖S f‖ ≤ ρ * lam * ‖f‖) (hρ : ρ < netRatio q) :
    StrictRootAt q S := by
  refine ⟨lam, Ω, hlam, hΩ, hSΩ, ?_⟩
  rw [strictRoot_iff_ratio (opStep q S lam Ω) hlam hq]
  rintro l ⟨f, ho, hne, hl⟩
  have h1 := hf f ho
  rw [hl, norm_smul, Real.norm_eq_abs] at h1
  have hn : 0 < ‖f‖ := norm_pos_iff.2 hne
  have h2 : |l| ≤ ρ * lam := le_of_mul_le_mul_right (by linarith) hn
  show |l| / lam < netRatio q
  rw [div_lt_iff₀ hlam]
  nlinarith

end abstract

/-- **The root at `q = 2` on a block.** If the 4D transfer operator has the volume-uniform gap `e^{−δ}`, every block of `b` time
steps with `b δ > log(3/(2√2))` is a strict root at `q = 2` (the AdS₅ degree), in every large volume. -/
theorem blocked_root_two {N : ℕ} {β δ : ℝ} {L₀ : ℕ}
    (hgap : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasRatio (transfer N L β) (exp (-δ)))
    {b : ℕ} (hb : log (3 / (2 * √2)) < b * δ) :
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt 2 (transfer N L β ^ b) := by
  intro L _ hL
  obtain ⟨lam, Ω, hlam, hΩ, hTΩ, hf⟩ := hasRatio_pow (transfer_symm N L β) (exp_pos _).le (hgap L hL) b
  refine strictRootAt_of_hasRatio (by norm_num) (pow_pos hlam b) hΩ hTΩ (ρ := exp (-δ) ^ b) hf ?_
  rw [← exp_nat_mul, netRatio_two]
  have h3 : 0 < 2 * √2 / 3 := by positivity
  rw [← exp_log h3, exp_lt_exp]
  have : log (2 * √2 / 3) = -log (3 / (2 * √2)) := by
    rw [← log_inv, inv_div]
  rw [this]
  nlinarith

/-- **A gap gives a block length at which the root sits at `q = 2`.** -/
theorem exists_block_two {N : ℕ} {β : ℝ} (h : UniformGap N β) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt 2 (transfer N L β ^ b) := by
  obtain ⟨δ, hδ, L₀, hg⟩ := h
  obtain ⟨b, hb⟩ := exists_nat_gt (log (3 / (2 * √2)) / δ)
  refine ⟨b + 1, by omega, L₀, blocked_root_two hg ?_⟩
  rw [div_lt_iff₀ hδ] at hb
  push_cast
  nlinarith

end RH.ThesisCh9
