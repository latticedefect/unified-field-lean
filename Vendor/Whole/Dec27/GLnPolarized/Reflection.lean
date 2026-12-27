import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Pole
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The mirror: OpenAI's zero-free half-plane and a functional equation put every zero on the line

Tom, 2026-12-27: "Port 191 modules at 0364b3e0, compile Pole.goal, write the GL_n join to GeneralGLn".

OpenAI's pole theorem (`BSDSpec.Trace.Pole.goal`, the paper's `th:tensor`, ported in `intake/raw/plans_2026-12-27/pole_port/`)
gives, for Euler data `Λ` of a realization with integral Frobenius polynomials bounded by `q^α`, `HasPole q Λ α n`: an analytic
nonvanishing `u` on `Re s > α + ½` with `∏ factor = u(s)/(s − m α − 1)^n` on `Re s > α + 1`. This file is the rest of the
paper's argument for `th:automorphic` (`literature/papers/openai2026bsdabelian.md`), written on `HasPole` alone:

* `eqOn_of_hasProd`: a completion `L = (Euler product) · G` with `G` analytic and nonvanishing on `Re s > α + ½` is
  `G u /(s − c)^n` on all of `Re s > α + ½` off the pole, if it is analytic there (identity theorem; the half-plane minus a
  point is preconnected, `isPreconnected_half_diff`).
* `ne_zero_of_hasPole`: so the completion has no zero right of `Re s = α + ½`.
* `zeros_on_line`: **the paper's `prop:reflection`.** With a second such completion `Ld` for the dual data and a functional
  equation `L(s) = ε(s) Ld(2α + 1 − s)`, `ε` nowhere zero, every zero of `L` off the two pole points is on `Re s = α + ½`.
* `le_one_of_order`: if the completion has at most a simple pole at `m α + 1` (`meromorphicOrderAt ≥ −1`), then `n ≤ 1`: the
  step of `th:automorphic` that turns the simple pole of the completed self-product into irreducibility.

**Triviality check.** No hypothesis here says the completion has no zeros: that comes from `HasPole`, whose `u` is OpenAI's
theorem. `zeros_on_line` uses the functional equation only to the left of the line; to the right it uses `u ≠ 0`. With
`HasPole` dropped the statements are false (any entire `L` with an equation `L(s) = L(1 − s)` and zeros off the line).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Set
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole (HasPole)

namespace RH.GLnPolarized

/-- The open half-plane `Re s > a`. -/
def half (a : ℝ) : Set ℂ := {s | a < s.re}

theorem isOpen_half (a : ℝ) : IsOpen (half a) := isOpen_lt continuous_const Complex.continuous_re

theorem convex_half (a : ℝ) : Convex ℝ (half a) := convex_halfSpace_re_gt a

/-- The point where `HasPole` puts its pole: `m α + 1`. -/
def poleAt (α : ℝ) : ℂ := (Transfer.m α : ℂ) + 1

/-! ## 1. The half-plane minus a point is preconnected -/

theorem isPreconnected_half_diff (a : ℝ) (c : ℂ) : IsPreconnected (half a \ {c}) := by
  by_cases hc : c ∈ half a
  · have hca : a < c.re := hc
    let U1 := half a ∩ {s : ℂ | c.im < s.im}
    let U2 := half a ∩ {s : ℂ | s.im < c.im}
    let U3 := half a ∩ {s : ℂ | c.re < s.re}
    let U4 := half a ∩ {s : ℂ | s.re < c.re}
    have h1 : IsPreconnected U1 := ((convex_half a).inter (convex_halfSpace_im_gt c.im)).isPreconnected
    have h2 : IsPreconnected U2 := ((convex_half a).inter (convex_halfSpace_im_lt c.im)).isPreconnected
    have h3 : IsPreconnected U3 := ((convex_half a).inter (convex_halfSpace_re_gt c.re)).isPreconnected
    have h4 : IsPreconnected U4 := ((convex_half a).inter (convex_halfSpace_re_lt c.re)).isPreconnected
    have p13 : (U1 ∩ U3).Nonempty :=
      ⟨⟨c.re + 1, c.im + 1⟩, ⟨⟨show a < c.re + 1 by linarith, show c.im < c.im + 1 by linarith⟩,
        ⟨show a < c.re + 1 by linarith, show c.re < c.re + 1 by linarith⟩⟩⟩
    have p32 : (U3 ∩ U2).Nonempty :=
      ⟨⟨c.re + 1, c.im - 1⟩, ⟨⟨show a < c.re + 1 by linarith, show c.re < c.re + 1 by linarith⟩,
        ⟨show a < c.re + 1 by linarith, show c.im - 1 < c.im by linarith⟩⟩⟩
    have p14 : (U1 ∩ U4).Nonempty :=
      ⟨⟨(a + c.re) / 2, c.im + 1⟩, ⟨⟨show a < (a + c.re) / 2 by linarith, show c.im < c.im + 1 by linarith⟩,
        ⟨show a < (a + c.re) / 2 by linarith, show (a + c.re) / 2 < c.re by linarith⟩⟩⟩
    have a13 := IsPreconnected.union' p13 h1 h3
    have a132 := IsPreconnected.union'
      (p32.mono (inter_subset_inter_left _ subset_union_right)) a13 h2
    have a1324 := IsPreconnected.union'
      (p14.mono (inter_subset_inter_left _ (subset_union_left.trans subset_union_left))) a132 h4
    have e : half a \ {c} = ((U1 ∪ U3) ∪ U2) ∪ U4 := by
      ext s
      simp only [U1, U2, U3, U4, half, Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨hs, hne⟩
        rcases lt_trichotomy c.im s.im with h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hs, h⟩))
        · rcases lt_trichotomy c.re s.re with h' | h' | h'
          · exact Or.inl (Or.inl (Or.inr ⟨hs, h'⟩))
          · exact absurd (Complex.ext h'.symm h.symm) hne
          · exact Or.inr ⟨hs, h'⟩
        · exact Or.inl (Or.inr ⟨hs, h⟩)
      · rintro (((⟨hs, h⟩ | ⟨hs, h⟩) | ⟨hs, h⟩) | ⟨hs, h⟩) <;> refine ⟨hs, ?_⟩ <;> rintro rfl <;>
          exact lt_irrefl _ h
    rw [e]
    exact a1324
  · rw [sdiff_singleton_eq_self hc]
    exact (convex_half a).isPreconnected

/-! ## 2. The completion off the pole -/

variable {ι : Type}

/-- A completion `L = (product) · G` that is analytic on `Re s > a + ½` off `c` is `G u /(s − c)^n` there. -/
theorem eqOn_of_hasProd {f : ι → ℂ → ℂ} {a : ℝ} {c : ℂ} {n : ℕ} {u G L : ℂ → ℂ}
    (hu : ∀ s : ℂ, a + 1/2 < s.re → AnalyticAt ℂ u s)
    (hG : ∀ s : ℂ, a + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hLa : ∀ s : ℂ, a + 1/2 < s.re → s ≠ c → AnalyticAt ℂ L s)
    (hp : ∀ s : ℂ, a + 1 < s.re → HasProd (fun v => f v s) (u s / (s - c) ^ n))
    (hL : ∀ s : ℂ, a + 1 < s.re → HasProd (fun v => f v s) (L s / G s)) :
    ∀ s : ℂ, a + 1/2 < s.re → s ≠ c → L s = G s * u s / (s - c) ^ n := by
  intro s hs hsc
  set z₀ : ℂ := ((max (a + 1) c.re + 1 : ℝ) : ℂ) with hz₀
  have hz₀re : z₀.re = max (a + 1) c.re + 1 := by simp [hz₀]
  have key : EqOn L (fun z => G z * u z / (z - c) ^ n) (half (a + 1/2) \ {c}) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := z₀) ?_ ?_
      (isPreconnected_half_diff _ _) ?_ ?_
    · intro z hz
      exact hLa z hz.1 hz.2
    · intro z hz
      have hz1 : a + 1/2 < z.re := hz.1
      have hzc : z - c ≠ 0 := sub_ne_zero.mpr hz.2
      have hpow : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ n) z := by fun_prop
      exact ((hG z hz1).1.mul (hu z hz1)).div hpow (pow_ne_zero n hzc)
    · refine ⟨show a + 1/2 < z₀.re by rw [hz₀re]; linarith [le_max_left (a + 1) c.re], ?_⟩
      intro h
      have := congrArg Complex.re h
      rw [hz₀re] at this
      linarith [le_max_right (a + 1) c.re]
    · have hmem : half (a + 1) ∈ 𝓝 z₀ :=
        (isOpen_half (a + 1)).mem_nhds (show a + 1 < z₀.re by rw [hz₀re]; linarith [le_max_left (a + 1) c.re])
      filter_upwards [hmem] with z hz
      have hz' : a + 1 < z.re := hz
      have e := (hL z hz').unique (hp z hz')
      have hG0 := (hG z (by linarith)).2
      rw [div_eq_iff hG0] at e
      rw [e]
      ring
  exact key ⟨hs, hsc⟩

variable {q : ι → ℕ} {Λ : ι → Multiset ℂ} {α : ℝ} {n : ℕ}

theorem sub_poleAt (s : ℂ) (α : ℝ) : s - (Transfer.m α : ℂ) - 1 = s - poleAt α := by
  unfold poleAt
  ring

/-- **No zero right of the line**: a completion of Euler data with `HasPole` has no zero on `Re s > α + ½` off the pole. -/
theorem ne_zero_of_hasPole (hP : HasPole q Λ α n) {L G : ℂ → ℂ}
    (hG : ∀ s : ℂ, α + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hL : ∀ s : ℂ, α + 1 < s.re → HasProd (fun v => Log.factor (q v) (Λ v) s) (L s / G s))
    (hLa : ∀ s : ℂ, α + 1/2 < s.re → s ≠ poleAt α → AnalyticAt ℂ L s) :
    ∀ s : ℂ, α + 1/2 < s.re → s ≠ poleAt α → L s ≠ 0 := by
  obtain ⟨-, u, hu, hp⟩ := hP
  have hp' : ∀ s : ℂ, α + 1 < s.re →
      HasProd (fun v => Log.factor (q v) (Λ v) s) (u s / (s - poleAt α) ^ n) := by
    intro s hs
    rw [← sub_poleAt]
    exact hp s hs
  intro s hs hsc
  rw [eqOn_of_hasProd (fun s hs => (hu s hs).1) hG hLa hp' hL s hs hsc]
  exact div_ne_zero (mul_ne_zero (hG s hs).2 (hu s hs).2) (pow_ne_zero _ (sub_ne_zero.mpr hsc))

/-! ## 3. The mirror -/

/-- **The paper's `prop:reflection`, on OpenAI's pole theorem.** Euler data `Λ` and dual data `Λd` with `HasPole`, completed by
factors `G`, `Gd` analytic and nonvanishing on `Re s > α + ½`, with `L(s) = ε(s) Ld(2α + 1 − s)` and `ε` nowhere zero: every zero
of `L` off the pole `m α + 1` and its mirror is on `Re s = α + ½`. -/
theorem zeros_on_line {Λ Λd : ι → Multiset ℂ} {nd : ℕ} (hP : HasPole q Λ α n) (hPd : HasPole q Λd α nd)
    {L Ld G Gd ε : ℂ → ℂ}
    (hG : ∀ s : ℂ, α + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hGd : ∀ s : ℂ, α + 1/2 < s.re → AnalyticAt ℂ Gd s ∧ Gd s ≠ 0)
    (hL : ∀ s : ℂ, α + 1 < s.re → HasProd (fun v => Log.factor (q v) (Λ v) s) (L s / G s))
    (hLd : ∀ s : ℂ, α + 1 < s.re → HasProd (fun v => Log.factor (q v) (Λd v) s) (Ld s / Gd s))
    (hLa : ∀ s : ℂ, α + 1/2 < s.re → s ≠ poleAt α → AnalyticAt ℂ L s)
    (hLda : ∀ s : ℂ, α + 1/2 < s.re → s ≠ poleAt α → AnalyticAt ℂ Ld s)
    (hfe : ∀ s : ℂ, L s = ε s * Ld (2 * α + 1 - s)) (hε : ∀ s : ℂ, ε s ≠ 0)
    {s : ℂ} (hs : s ≠ poleAt α) (hs' : s ≠ 2 * α + 1 - poleAt α) (h0 : L s = 0) :
    s.re = α + 1/2 := by
  rcases lt_trichotomy s.re (α + 1/2) with h | h | h
  · exfalso
    have ht : α + 1/2 < (2 * (α : ℂ) + 1 - s).re := by simp; linarith
    have htc : (2 * (α : ℂ) + 1 - s) ≠ poleAt α := fun e => hs' (by rw [← e]; ring)
    have := ne_zero_of_hasPole hPd hGd hLd hLda _ ht htc
    rw [hfe s] at h0
    exact mul_ne_zero (hε s) this h0
  · exact h
  · exact absurd h0 (ne_zero_of_hasPole hP hG hL hLa s h hs)

/-! ## 4. A simple pole bounds the pole order -/

/-- **At most a simple pole**: if a completion of Euler data with `HasPole q Λ α n` has meromorphic order at least `−1` at
`m α + 1`, then `n ≤ 1`. -/
theorem le_one_of_order (hP : HasPole q Λ α n) {L G : ℂ → ℂ}
    (hG : ∀ s : ℂ, α + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hL : ∀ s : ℂ, α + 1 < s.re → HasProd (fun v => Log.factor (q v) (Λ v) s) (L s / G s))
    (hLa : ∀ s : ℂ, α + 1/2 < s.re → s ≠ poleAt α → AnalyticAt ℂ L s)
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L (poleAt α)) : n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  obtain ⟨hact, u, hu, hp⟩ := hP
  have hA := hact hn
  have hc : α + 1/2 < (poleAt α).re := by
    have hm : (Transfer.m α : ℝ) = (⌊α⌋₊ : ℝ) := by unfold Transfer.m; rw [if_pos hA]
    simp only [poleAt, add_re, natCast_re, one_re]
    rw [hm]
    unfold Transfer.Active at hA
    linarith
  have hp' : ∀ s : ℂ, α + 1 < s.re →
      HasProd (fun v => Log.factor (q v) (Λ v) s) (u s / (s - poleAt α) ^ n) := by
    intro s hs
    rw [← sub_poleAt]
    exact hp s hs
  have heq := eqOn_of_hasProd (fun s hs => (hu s hs).1) hG hLa hp' hL
  set c := poleAt α with hcdef
  set g : ℂ → ℂ := fun z => G z * u z with hgdef
  have hg : AnalyticAt ℂ g c := (hG c hc).1.mul (hu c hc).1
  have hg0 : g c ≠ 0 := mul_ne_zero (hG c hc).2 (hu c hc).2
  have hev : L =ᶠ[𝓝[≠] c] fun z => (z - c) ^ (-(n : ℤ)) • g z := by
    have hH : ∀ᶠ z in 𝓝 c, α + 1/2 < z.re := (isOpen_half _).mem_nhds hc
    filter_upwards [nhdsWithin_le_nhds hH, self_mem_nhdsWithin] with z hz hzc
    rw [heq z hz hzc, smul_eq_mul, zpow_neg, zpow_natCast, hgdef]
    field_simp
  have hmer : MeromorphicAt L c := by
    have hR : MeromorphicAt (fun z => (z - c) ^ (-(n : ℤ)) • g z) c :=
      (((MeromorphicAt.id c).sub (MeromorphicAt.const _ c)).zpow _).smul hg.meromorphicAt
    exact hR.congr hev.symm
  have hord' : meromorphicOrderAt L c = ((-(n : ℤ) : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff hmer).mpr ⟨g, hg, hg0, hev⟩
  rw [hord'] at hord
  have h' : ((-1 : ℤ) : WithTop ℤ) ≤ ((-(n : ℤ) : ℤ) : WithTop ℤ) := by simpa using hord
  have : (-1 : ℤ) ≤ -(n : ℤ) := WithTop.coe_le_coe.mp h'
  omega

end RH.GLnPolarized
