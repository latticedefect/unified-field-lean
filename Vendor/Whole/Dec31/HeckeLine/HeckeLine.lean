import Vendor.Whole.Dec14.ProofStitch.AlpogeAtRat
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Every unitary Hecke character: OpenAI's theorem from the arithmetic tensor curve, and the tree's zeta statements inside it

Tom, 2026-12-31: "okay great keep going do all of them".

* `HeckeRiemannHypothesis`: OpenAI's `heckeRiemannHypothesis` (family 389, the arithmetic tensor curve, papers I and II; `ComparatorChallenges/HeckeRiemannHypothesis.lean` at `a2bbc6fd79ca`), copied word for word. For every number field and every unitary character of the idèles trivial on the field, the Euler product continues and every zero in the open strip is on `Re s = ½`. A named statement: their proof is not built here.
* **`dedekind_line`**: at the trivial character it is the Riemann hypothesis for the zeta function of every number field, and **`zeta_line`** is Riemann's own case.

**What is new in it.** The tree had the line for Hecke characters of finite order (`heckeCriticalStrip_of_criticalLine`). Those of infinite order, which carry the curves with complex multiplication, are in this statement and not in that one.

**Triviality check.** The zeros of these zeta functions are already on the line in the tree (`RH.OpenAIERH.dedekindZeta_criticalLine`; `zeta_line` uses it for the entire continuation of `(s − 1)ζ(s)` and not for the zeros), so `dedekind_line` proves nothing new about them: it shows that the named statement says what it should at the one character where the tree can test it. The test works because a meromorphic function is determined by its Euler product (`eq_of_meromorphic`).

**Not here.** The curve itself. That the multiplicity of a zero is the dimension of a space of harmonic forms is in their paper II, Theorem 1.2, and not in this statement; for `ζ` the tree has it from constantterm/gln (`RH.MeetIntegers.count_eq`, on the points of the same curve `y² = x³ − x`). The passage from a curve with complex multiplication to its character.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeLine

/-! ## OpenAI's statement -/

section
open NumberField IsDedekindDomain

open scoped Classical

local notation "P" K:arg => HeightOneSpectrum (𝓞 K)
local notation "Kv" K:arg v:arg => HeightOneSpectrum.adicCompletion K v
local notation "A" K:arg => AdeleRing (𝓞 K) K
local notation "q" v:arg => Ideal.absNorm (HeightOneSpectrum.asIdeal v)

/-- The Hecke Euler product has a meromorphic continuation, analytic in the
open critical strip, with every zero in that strip on the critical line. -/
def HeckeRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : (A K)ˣ →ₜ* ℂˣ),
    (∀ z, ‖(χ z : ℂ)‖ = 1) →
    (∀ z : Kˣ, χ (Units.map (algebraMap K (A K)) z) = 1) →
    ∃ (j : ∀ v : P K, (Kv K v)ˣ → (A K)ˣ) (L : ℂ → ℂ),
      (∀ v x, (j v x).val.1 = 1 ∧ (j v x).val.2 v = x ∧ ∀ w, w ≠ v → (j v x).val.2 w = 1) ∧
      (∀ v : P K, ∃ x : (Kv K v)ˣ, ‖x.val‖ = (q v : ℝ)⁻¹) ∧
      (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ L s ∧ L s ≠ 0 ∧
        ∀ (π : ∀ v : P K, (Kv K v)ˣ), (∀ v, ‖(π v).val‖ = (q v : ℝ)⁻¹) →
          HasProd (fun v =>
            if ∀ x, ‖Units.val x‖ = 1 → χ (j v x) = 1 then
              (1 - (χ (j v (π v)) : ℂ) * (q v : ℂ) ^ (-s))⁻¹
            else 1) (L s)) ∧
      Meromorphic L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s ∧ (L s = 0 → s.re = 1 / 2))
end

open Filter Topology Complex IsDedekindDomain NumberField

/-- Two meromorphic functions equal on a half-plane are equal wherever both are analytic. -/
theorem eq_of_meromorphic {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) (h : ∀ s : ℂ, 1 < s.re → f s = g s) {s : ℂ} (hfs : AnalyticAt ℂ f s) (hgs : AnalyticAt ℂ g s) : f s = g s := by
  have hd : Meromorphic (f - g) := fun z => (hf z).sub (hg z)
  have h2 : meromorphicOrderAt (f - g) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hO : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with z hz
    rw [Pi.sub_apply, h z hz, sub_self]
  have hs : meromorphicOrderAt (f - g) s = ⊤ := by
    by_contra hne
    exact (hd.exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨s, hne⟩ 2) h2
  rw [meromorphicOrderAt_eq_top_iff] at hs
  have hc : ContinuousAt (f - g) s := hfs.continuousAt.sub hgs.continuousAt
  have h0 : (f - g) s = 0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (by filter_upwards [hs] with z hz using hz.symm))
  exact sub_eq_zero.1 h0

/-- At the trivial character OpenAI's function is the zeta function of the field. -/
theorem trivial_character (H : HeckeRiemannHypothesis) (K : Type) [Field K] [NumberField K] : ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 1 < s.re → L s = dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s ∧ (L s = 0 → s.re = 1 / 2) := by
  obtain ⟨j, L, _, hπ, hL, hm, hz⟩ := H K 1 (fun z => by simp) (fun z => rfl)
  choose π hπ' using hπ
  refine ⟨L, hm, fun s hs => ?_, hz⟩
  have h1 := (hL s hs).2.2 π hπ'
  have h2 := OAI.NumberTheory.Transcendence.Artin.Dedekind.euler K hs
  refine h1.unique ?_
  convert h2 using 2 with v
  split_ifs with hv
  · simp [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight]
  · exact absurd (fun _ _ => rfl) hv

/-- **The zeta function of every number field**: an entire function that is `(s − 1) ζ_K(s)` for `Re s > 1` has its zeros in the strip on `Re s = ½`. -/
theorem dedekind_line (H : HeckeRiemannHypothesis) (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : g s = 0) : s.re = 1 / 2 := by
  obtain ⟨L, hm, hL, hs⟩ := trivial_character H K
  have hM : Meromorphic fun z : ℂ => (z - 1) * L z := fun z => ((analyticAt_id.sub analyticAt_const).meromorphicAt).mul (hm z)
  have e := eq_of_meromorphic (s := s) (fun z => (hg.analyticAt z).meromorphicAt) hM (fun z hz => by rw [h z hz, hL z hz]) (hg.analyticAt s)
    ((analyticAt_id.sub analyticAt_const).mul (hs s h0 h1).1)
  rw [hz] at e
  have hne : s - 1 ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at h1; simp at h1
  exact (hs s h0 h1).2 ((mul_eq_zero.1 e.symm).resolve_left hne)

/-- **Riemann's own function**: the zeros of `ζ` in the strip, from the Hecke statement at `ℚ`. -/
theorem zeta_line (H : HeckeRiemannHypothesis) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) : s.re = 1 / 2 := by
  obtain ⟨g, hg1, _, hg2, _⟩ := RH.OpenAIERH.dedekindZeta_criticalLine ℚ
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
  have e2 : g s = (s - 1) * riemannZeta s := RH.ProofStitch.eq_sub_one_mul_riemannZeta hg1 hg2 hs1
  exact dedekind_line H ℚ hg1 hg2 h0 h1 (by rw [e2, hz, mul_zero])

end RH.HeckeLine

end

#print axioms RH.HeckeLine.eq_of_meromorphic
#print axioms RH.HeckeLine.trivial_character
#print axioms RH.HeckeLine.dedekind_line
#print axioms RH.HeckeLine.zeta_line
