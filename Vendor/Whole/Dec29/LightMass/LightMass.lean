import Vendor.Whole.Dec26.LightCoupling.OneUnit
import Vendor.Whole.Dec26.ScratchAlpha.SelfAdjust

/-!
# The level-167 coupling split: the photon's share, the mass modes' share and the `1/240`

**Status: speculative and exploratory** (Tom, 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"). The theorems below are proved mathematics; every reading of them as `α`, light, a share of the coupling or the electromagnetic force is a guess, not a result.

Tom, 2026-12-29: "it is the probability of a electrons emitting or absorbing a energy photon so it has to be relative to the lattice light mode vs. the mass mode and the
duty cycle"; "Split light and mass. Lean: split the tree's 0.036 into the photon's share, the mass modes' share and the 1/240".

**What the tree had**, used here by name: the equation `β = 137 + 1/240 + Σ λ/(β − λ)` over the fifteen values of `B₂(167)` (`RH.DressedLight.Dressed`, `bare167`, `steps`), its one
coupling between `137.036032` and `137.036033` (`light_at_167`), and that it misses the measured number (`not_measured`); the values `spec167`, each `|λ| ≤ 3` (`abs_spec167_le`),
`3` among them (`RH.JitterbugPhase.three_is_value`), the `3`-eigenspace the photon line alone (`RH.GapSurvival.eigen_three_photon`), the rest under Ramanujan's bound
(`ramanujan_two`, `perp_of_ne_three`); the walk counts `σ_k = Σ λᵏ` (`sum_pow_spec167`, `sigma_values`).

* **`photon_unique`**: exactly one of the fifteen values is the photon's, `3` (`photon_value`). The other fourteen are the mass modes, each with `|λ| ≤ 2√2`
  (`mass_modes`); their walk counts are `1, 41, 7, 197` (`mass_traces`: `σ_k − 3ᵏ`).
* **`split`**: the walks split into the photon's term and the mass modes': `Σ λ/(β − λ) = 3/(β − 3) + Σ_mass λ/(β − λ)` (`light`, `mass`). So the coupling is
  `1/α = 137 + light + mass + 1/240` (`coupling_split`).
* **`shares`**: at the coupling the photon's share is `0.0223820…`, the mass modes' `0.009483…` to `0.009484…`, and the zero-point term `1/240 = 0.0041666…`.
* **`measured_needs`**: at the measured `1/α = 137.035999177`, with the photon's share and the `1/240` kept, the mass modes' share would have to be smaller by between
  `3.34·10⁻⁵` and `3.36·10⁻⁵`, that is by `0.35 %` of it: switched on `99.64 %` to `99.66 %` of the time.

**What it teaches.** The equation already has the shape of the reading: `137` whole channels, then what the photon hands on, what the mass modes hand on, and the vacuum's
`1/240`. The photon carries `62 %` of the excess, the mass modes `26 %`, the vacuum `12 %`. If the excess is the chance of emitting and absorbing, the photon's part is fixed by
its one value `3`, and the miss sits in a factor of about `0.9965` on the mass modes: a duty cycle on matter. Nothing here derives that factor.

**Triviality check.** `split` is taking one term out of a sum; the content is that exactly one term is the photon (`photon_unique`, from the uniqueness of the vacuum at 167) and the
brackets. `measured_needs` is the tree's miss (`not_measured`) written as a fraction of the mass modes' share; the light term cancels from it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightMass

open Finset Matrix RH.GapSurvival RH.AlphaDigits RH.DressedLight

/-! ### The photon and the mass modes -/

/-- The photon's place among the fifteen values. -/
def i₀ : Fin 15 := RH.JitterbugPhase.three_is_value.choose

/-- Its value is `3`, the number of ways out of a place. -/
theorem photon_value : spec167 i₀ = 3 := RH.JitterbugPhase.three_is_value.choose_spec

/-- **One photon**: no other of the fifteen values is `3`, because at 167 the vacuum is unique. -/
theorem photon_unique (i : Fin 15) (h : spec167 i = 3) : i = i₀ := by
  by_contra hne
  obtain ⟨hn1, he1⟩ := spec167_eigen i
  obtain ⟨hn0, he0⟩ := spec167_eigen i₀
  rw [h] at he1; rw [photon_value] at he0
  obtain ⟨c, hc⟩ := eigen_three_photon he1
  obtain ⟨c0, hc0⟩ := eigen_three_photon he0
  have hc0ne : c0 ≠ 0 := by rintro rfl; apply hn0; rw [hc0, zero_smul]
  have hz : P167 *ᵥ (c0 • Pi.single i (1 : ℝ) - c • Pi.single i₀ 1) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hc, hc0, smul_smul, smul_smul, mul_comm, sub_self]
  have hq := congrArg (fun v => Q167 *ᵥ v) hz
  simp only [mulVec_mulVec, Q_mul_P, one_mulVec, mulVec_zero] at hq
  have := congrFun hq i
  simp [hne] at this
  exact hc0ne this

/-- **The mass modes**: the other fourteen values, each under Ramanujan's bound `2√2`. -/
theorem mass_modes (i : Fin 15) (hi : i ≠ i₀) : spec167 i ≠ 3 ∧ |spec167 i| ≤ 2 * Real.sqrt 2 := by
  have h3 : spec167 i ≠ 3 := fun h => hi (photon_unique i h)
  obtain ⟨hne, hev⟩ := spec167_eigen i
  exact ⟨h3, ramanujan_two ⟨hne, perp_of_ne_three hev h3, hev⟩⟩

theorem erase_card : (univ.erase i₀).card = 14 := by rw [card_erase_of_mem (mem_univ _)]; rfl

/-- **The mass modes' walks**: `σ_k − 3ᵏ` closed walks of `k` steps, `1, 41, 7, 197`. -/
theorem mass_traces : ∑ i ∈ univ.erase i₀, spec167 i = 1 ∧ ∑ i ∈ univ.erase i₀, spec167 i ^ 2 = 41 ∧
    ∑ i ∈ univ.erase i₀, spec167 i ^ 3 = 7 ∧ ∑ i ∈ univ.erase i₀, spec167 i ^ 4 = 197 := by
  have h : ∀ k : ℕ, ∑ i ∈ univ.erase i₀, spec167 i ^ k = (sigma k : ℝ) - 3 ^ k := fun k => by
    have := sum_pow_spec167 k
    rw [← add_sum_erase _ _ (mem_univ i₀), photon_value] at this
    linarith
  obtain ⟨-, s1, s2, s3, s4, -⟩ := sigma_values
  have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  rw [s1] at h1; rw [s2] at h2; rw [s3] at h3; rw [s4] at h4
  simp only [pow_one] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num
  · rw [h4]; norm_num

/-! ### The split -/

/-- **What the photon hands on**: `3/(β − 3)`. -/
def light (β : ℝ) : ℝ := 3 / (β - 3)

/-- **What the mass modes hand on.** -/
def mass (β : ℝ) : ℝ := ∑ i ∈ univ.erase i₀, spec167 i / (β - spec167 i)

/-- **The walks split into the photon's and the mass modes'.** -/
theorem split (β : ℝ) : steps β = light β + mass β := by
  rw [steps, ← add_sum_erase _ _ (mem_univ i₀), photon_value]; rfl

/-- **The coupling, split**: `1/α = 137 + light + mass + 1/240`. -/
theorem coupling_split {β : ℝ} (h : Dressed bare167 β) : β = 137 + light β + mass β + 1 / 240 := by
  have := h.2; rw [split] at this; unfold bare167 at this; linarith

/-- **The three shares at the coupling**: the photon `0.0223820…`, the mass modes `0.009483…` to `0.009484…`, the vacuum `1/240`. -/
theorem shares {β : ℝ} (h : Dressed bare167 β) :
    0.02238204 < light β ∧ light β < 0.02238205 ∧ 0.0094832 < mass β ∧ mass β < 0.0094843 ∧ (0.0041666 : ℝ) < 1 / 240 ∧ (1 : ℝ) / 240 < 0.0041667 := by
  obtain ⟨b, ⟨hb, h1, h2⟩, -⟩ := light_at_167
  have e := dressed_unique h hb
  subst e
  have hs := coupling_split h
  have l1 : 0.02238204 < light β := by
    unfold light; rw [lt_div_iff₀ (by linarith)]; nlinarith
  have l2 : light β < 0.02238205 := by
    unfold light; rw [div_lt_iff₀ (by linarith)]; nlinarith
  refine ⟨l1, l2, by linarith, by linarith, by norm_num, by norm_num⟩

/-! ### Against the measured number -/

/-- The walks at the measured coupling `137.035999177`, bracketed by five walk counts and the tail. -/
theorem steps_measured : 0.03186598 < steps 137.035999177 ∧ steps 137.035999177 < 0.03186599 := by
  have hl := alphaFull_lower (β := (137.035999177 : ℝ)) (by norm_num) (N := 5) (by decide)
  have hu := alphaFull_upper (β := (137.035999177 : ℝ)) (by norm_num) (N := 5) (by decide)
  have e := steps_shift 137.035999177
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := counts
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s1, s2, s3, s4, s5, s6] at hl hu
  constructor
  · have : (0.03186598 : ℝ) < ((4 : ℤ) : ℝ) / 137.035999177 ^ 1 + ((50 : ℤ) : ℝ) / 137.035999177 ^ 2 + ((34 : ℤ) : ℝ) / 137.035999177 ^ 3 +
        ((278 : ℤ) : ℝ) / 137.035999177 ^ 4 + ((284 : ℤ) : ℝ) / 137.035999177 ^ 5 := by norm_num
    linarith
  · have : ((4 : ℤ) : ℝ) / 137.035999177 ^ 1 + ((50 : ℤ) : ℝ) / 137.035999177 ^ 2 + ((34 : ℤ) : ℝ) / 137.035999177 ^ 3 +
        ((278 : ℤ) : ℝ) / 137.035999177 ^ 4 + ((284 : ℤ) : ℝ) / 137.035999177 ^ 5 + ((1844 : ℤ) : ℝ) / (137.035999177 ^ 5 * (137.035999177 - 3)) < (0.03186599 : ℝ) := by
      norm_num
    linarith

/-- What the mass modes would have to hand on at `β`, with the photon's share and the `1/240` kept. -/
def need (β : ℝ) : ℝ := β - 137 - 1 / 240 - light β

/-- **What the measured number asks of the mass modes**: with the photon's share and the `1/240` kept, the mass modes' share at `137.035999177` would have to be smaller by
between `3.34·10⁻⁵` and `3.36·10⁻⁵`, `0.35 %` of it; the photon's share drops out of the difference. -/
theorem measured_needs :
    0.0000334 < mass 137.035999177 - need 137.035999177 ∧ mass 137.035999177 - need 137.035999177 < 0.0000336 ∧
      0.0094838 < mass 137.035999177 ∧ mass 137.035999177 < 0.0094841 ∧
      0.9964 < need 137.035999177 / mass 137.035999177 ∧ need 137.035999177 / mass 137.035999177 < 0.9966 := by
  obtain ⟨s1, s2⟩ := steps_measured
  have hsp := split 137.035999177
  have hl1 : 0.02238204 < light 137.035999177 := by unfold light; norm_num
  have hl2 : light 137.035999177 < 0.02238205 := by unfold light; norm_num
  have hd : mass 137.035999177 - need 137.035999177 = steps 137.035999177 + 137 + 1 / 240 - 137.035999177 := by unfold need; linarith
  have hm1 : 0.0094838 < mass 137.035999177 := by linarith
  have hm2 : mass 137.035999177 < 0.0094841 := by linarith
  have d1 : 0.0000334 < mass 137.035999177 - need 137.035999177 := by rw [hd]; linarith
  have d2 : mass 137.035999177 - need 137.035999177 < 0.0000336 := by rw [hd]; linarith
  have hmpos : 0 < mass 137.035999177 := by linarith
  refine ⟨d1, d2, hm1, hm2, ?_, ?_⟩
  · rw [lt_div_iff₀ hmpos]; linarith
  · rw [div_lt_iff₀ hmpos]; linarith

end RH.LightMass

end
