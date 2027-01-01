import Vendor.Whole.Dec31.VacuumCensorship.Tensors
import Vendor.Whole.Dec25.ColeyProblems.Families
import Vendor.Whole.Dec25.ColeyProblems.KerrMetric

/-!
# The two ways cosmic censorship can fail, in one language

Tom, 2026-12-31: "look at my work around gravity cosmic censorship and 7", then "Cosmic censorship".

`Statement.lean` has OpenAI's theorem that weak and strong cosmic censorship fail together on an open set of smooth vacuum data (`CosmicCensorshipFails`, a named statement: proved in their Lean, not built here). `RH.ColeyProblems` has censorship on the Kerr family.
By `Tensors.lean` their curvature is the tree's, so the two can be compared.

* **`kerr_in_their_language`** (no hypothesis): Kerr's metric on their manifold `ℝ⁴` is Ricci flat in their sense, and their curvature scalar on it is `48 Re Ψ₂²`.
* **`strong_fails`**, **`weak_fails`** (on `CosmicCensorshipFails`): in their topology, at every high enough order, data with no smooth extension are not dense, and data that hide a singularity from infinity are not dense. These are the generic forms of strong and weak censorship (`StrongCensorship`, `WeakCensorship`).

**The two failures are different** (`two_failures`).
* Overspun Kerr, `M² < a²`: light leaves the region near `r = 0` along a ray that lasts for ever both ways, and off the equator the curvature on it is at most `48 M²/(a cos θ₀)⁶` (`overspun_bounded`). It meets nothing singular: it fails their test at every time (`overspun_ray_not_singular`).
* Theirs: the ray ends in finite time, and on it the curvature is not bounded by any multiple of `1/t²`.

**What it teaches.** On Kerr, censorship is the bound `J ≤ M²`, and a wave does not carry the extremal hole past it (`RH.ColeyProblems.no_overspin`). Their data break censorship without going near that bound: every event is seen from infinity, so there is no hole to overspin. The Kerr bound is a statement about holes; it does not protect collapse.

**Triviality check.** `strong_fails` and `weak_fails` are their statement read as the negation of density. `overspun_ray_not_singular` is `t² × bounded → 0`. What is not a rewording is that one curvature scalar measures both.

**Not here.** Their proof. That overspun Kerr does not arise from data of their kind. The ring itself, which the equatorial ray does meet. Their September theorem (near Kerr, `C²` extensions are not generic), which has no Lean.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VacuumCensorship

open Filter Topology Set Real
open RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.KerrVacuum
open RH.VacuumCollapse.SmoothBranching RH.VacuumCollapse.CosmicCensorship

/-! ## 1. Kerr in their language -/

theorem kerrBL_isMetricOn (M a : ℝ) : IsMetricOn (Horizon.kerrBL M a) (Horizon.kerrDomain M a) := by
  have h := (kerrAnsatz_isMetricOn (contDiff_const.mul contDiff_id) a : IsMetricOn (kerrCos M a) (ansatzDomain a (kerrH M))).pullback (cosChart_isLocalChange M a)
  have e : ∀ q ∈ Horizon.kerrDomain M a, Horizon.kerrBL M a q = pullback cosChart (kerrCos M a) q := fun q hq => kerrBL_eq_pullback M a hq.2.2
  refine ⟨fun p hp i j => (h.smooth p hp i j).congr_of_eventuallyEq ?_, fun p _ => Horizon.kerrBL_isSymm M a p, fun p hp => by rw [e p hp]; exact h.nondeg p hp⟩
  filter_upwards [(isOpen_kerrDomain M a).mem_nhds hp] with q hq
  rw [e q hq]; rfl

/-- **Kerr in their language**: any of their spacetimes on `ℝ⁴` with Kerr's metric is Ricci flat, and its curvature scalar is `48 Re Ψ₂²`. -/
theorem kerr_in_their_language (M a : ℝ) (L : Lor (flat 4)) (hL : ∀ p, L.mat p = Horizon.kerrBL M a p) {p : RH.GravityLaw.Coord 4} (hp : p ∈ Horizon.kerrDomain M a) :
    (flat 4).ricci L.mat p = 0 ∧ L.kretsch p = 48 * ((RH.HoleComplexTime.weyl M a (p 1) (p 2)) ^ 2).re := by
  have e : (fun x => L.mat x) = Horizon.kerrBL M a := funext hL
  have hO := isOpen_kerrDomain M a
  have hg := kerrBL_isMetricOn M a
  constructor
  · ext i j
    show (flat 4).ricci (fun x => L.mat x) p i j = 0
    rw [e, flat_ricci hO hg hp]; exact kerrBL_isVacuum M a p hp i j
  · rw [flat_kretsch L hO (e ▸ hg) hp, e]; exact RH.ColeyProblems.kerr_kretschmann_weyl M a hp

/-! ## 2. What their theorem says about censorship -/

theorem hasDev_mono {C C' : DevPred} (h : ∀ N g M σ, C N g M σ → C' N g M σ) {d : Data} : HasDev C d → HasDev C' d := fun ⟨N, g, M, σ, h1, h2, h3⟩ => ⟨N, g, M, σ, h1, h2, h _ _ _ _ h3⟩

/-- **Strong cosmic censorship, generic form**, at order `j`: data whose development has no smooth vacuum extension are dense among smooth vacuum data. -/
def StrongCensorship (j : ℕ) : Prop := ∀ u, WideOpen j u → u.Nonempty → ∃ d ∈ u, ¬ HasDev (fun _ g M σ => SmoothExtension g M σ) d

/-- **Weak cosmic censorship, generic form**, at order `j`: dense are the data whose development does not have a singularity with every event visible from infinity and infinity itself cut off. -/
def WeakCensorship (j : ℕ) : Prop := ∀ u, WideOpen j u → u.Nonempty → ∃ d ∈ u, ¬ HasDev (fun _ g M _ => (∀ massive, Singular g M massive) ∧ (∀ x ∈ M, g.Seen M x) ∧ FiniteArrival g M) d

theorem strong_fails (H : CosmicCensorshipFails) : ∀ᶠ j in atTop, ¬ StrongCensorship j := by
  filter_upwards [H] with j ⟨u, hu, hne, h⟩ hS
  obtain ⟨d, hd, hn⟩ := hS u hu hne
  exact hn (hasDev_mono (fun _ _ _ _ c => c.2.2.2.2) (h d hd))

theorem weak_fails (H : CosmicCensorshipFails) : ∀ᶠ j in atTop, ¬ WeakCensorship j := by
  filter_upwards [H] with j ⟨u, hu, hne, h⟩ hW
  obtain ⟨d, hd, hn⟩ := hW u hu hne
  exact hn (hasDev_mono (fun _ _ _ _ c => ⟨c.2.2.2.1, c.2.1, c.2.2.1⟩) (h d hd))

/-! ## 3. The overspun hole -/

/-- Off the equator, overspun Kerr's curvature is bounded along a cone `θ = θ₀`. -/
theorem weyl_bounded (M : ℝ) {a θ : ℝ} (hc : a * cos θ ≠ 0) (r : ℝ) : |48 * ((RH.HoleComplexTime.weyl M a r θ) ^ 2).re| ≤ 48 * M ^ 2 / (a * cos θ) ^ 6 := by
  have hc2 : 0 < (a * cos θ) ^ 2 := by positivity
  have hS : 0 < r ^ 2 + a ^ 2 * cos θ ^ 2 := by nlinarith [sq_nonneg r]
  have h1 : ‖RH.HoleComplexTime.weyl M a r θ‖ ^ 2 = M ^ 2 / (r ^ 2 + a ^ 2 * cos θ ^ 2) ^ 3 := by
    rw [RH.HoleComplexTime.weyl, norm_div, norm_neg, norm_pow, RH.HoleComplexTime.distance_norm, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs, ← pow_mul, pow_mul' _ 3 2, Real.sq_sqrt hS.le]
  have h2 : |((RH.HoleComplexTime.weyl M a r θ) ^ 2).re| ≤ M ^ 2 / (r ^ 2 + a ^ 2 * cos θ ^ 2) ^ 3 := by
    rw [← h1, ← norm_pow]; exact Complex.abs_re_le_norm _
  have h3 : M ^ 2 / (r ^ 2 + a ^ 2 * cos θ ^ 2) ^ 3 ≤ M ^ 2 / (a * cos θ) ^ 6 := by
    have e : (a * cos θ) ^ 6 = ((a * cos θ) ^ 2) ^ 3 := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) (pow_le_pow_left₀ hc2.le (by nlinarith [sq_nonneg r]) 3)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num)

theorem overspun_mem {M a θ : ℝ} (h : M ^ 2 < a ^ 2) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) {p : RH.GravityLaw.Coord 4} (hp : p 2 = θ) : p ∈ Horizon.kerrDomain M a := by
  have ha : a ≠ 0 := by rintro rfl; nlinarith [sq_nonneg M]
  refine ⟨?_, ?_, by rw [hp]; exact hs⟩
  · rw [Horizon.Sig, hp]; have : 0 < a ^ 2 * cos θ ^ 2 := by positivity
    nlinarith [sq_nonneg (p 1)]
  · rw [Horizon.Del]; nlinarith [sq_nonneg (p 1 - M)]

/-- **On an overspun hole's ray their curvature scalar is bounded.** -/
theorem overspun_bounded {M a θ : ℝ} (h : M ^ 2 < a ^ 2) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (L : Lor (flat 4)) (hL : ∀ p, L.mat p = Horizon.kerrBL M a p) {p : RH.GravityLaw.Coord 4} (hp : p 2 = θ) :
    |L.kretsch p| ≤ 48 * M ^ 2 / (a * cos θ) ^ 6 := by
  have ha : a ≠ 0 := by rintro rfl; nlinarith [sq_nonneg M]
  rw [(kerr_in_their_language M a L hL (overspun_mem h hs hc hp)).2, hp]
  exact weyl_bounded M (mul_ne_zero ha hc) _

/-- **The overspun hole's ray fails their test for a singularity**, at every time `s₀`. -/
theorem overspun_ray_not_singular {M a θ : ℝ} (h : M ^ 2 < a ^ 2) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (L : Lor (flat 4)) (hL : ∀ p, L.mat p = Horizon.kerrBL M a p) {γ : ℝ → RH.GravityLaw.Coord 4} (hγ : ∀ s, γ s 2 = θ) (s₀ : ℝ) :
    ¬ ∀ K : ℝ, ∃ᶠ s in 𝓝[<] s₀, K < (s - s₀) ^ 2 * |L.kretsch (γ s)| := by
  intro H
  set B := 48 * M ^ 2 / (a * cos θ) ^ 6
  have hB : 0 ≤ B := (abs_nonneg _).trans (overspun_bounded h hs hc L hL (hγ s₀))
  refine H B ?_
  have h1 : ∀ᶠ s in 𝓝[<] s₀, s ∈ Ioo (s₀ - 1) s₀ := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [h1] with s hs'
  rw [not_lt]
  have h2 : (s - s₀) ^ 2 ≤ 1 := by nlinarith [hs'.1, hs'.2]
  calc (s - s₀) ^ 2 * |L.kretsch (γ s)| ≤ 1 * B := mul_le_mul h2 (overspun_bounded h hs hc L hL (hγ s)) (abs_nonneg _) (by norm_num)
    _ = B := one_mul B

/-! ## 4. Side by side -/

/-- **The two failures of censorship.** Past `J = M²` a Kerr hole lets out a null ray that lasts for ever and on which the curvature, by their own measure, is never singular; and a wave does not carry the extremal hole there. In their collapse a null ray ends, its curvature outgrows every multiple of `1/t²`, and every event is seen from infinity. -/
theorem two_failures (H : CosmicCensorshipFails) :
    (∀ {M a θ ε : ℝ}, M ^ 2 < a ^ 2 → ε ^ 2 = 1 → sin θ ≠ 0 → cos θ ≠ 0 → ∀ L : Lor (flat 4), (∀ p, L.mat p = Horizon.kerrBL M a p) →
      ∃ γ : ℝ → RH.GravityLaw.Coord 4, IsGeodesic (Horizon.kerrBL M a) γ ∧ (∀ s, γ s 1 = ε * s) ∧ (∀ s, quad (Horizon.kerrBL M a) (γ s) (RH.GravityLaw.KerrGeodesic.vel γ s) = 0) ∧
        ∀ s₀, ¬ ∀ K : ℝ, ∃ᶠ s in 𝓝[<] s₀, K < (s - s₀) ^ 2 * |L.kretsch (γ s)|) ∧
    (∀ᶠ j in atTop, ∃ u, WideOpen j u ∧ u.Nonempty ∧ ∀ d ∈ u, HasDev (fun _ g M _ => (∀ x ∈ M, g.Seen M x) ∧ Singular g M false) d) := by
  refine ⟨fun {M a θ ε} h hε hs hc L hL => ?_, ?_⟩
  · obtain ⟨γ, h1, h2⟩ := RH.GravityLaw.KerrGeodesic.principal_complete h hε hs hc
    exact ⟨γ, h1, fun s => (h2 s).1, fun s => (h2 s).2.2.2, overspun_ray_not_singular h hs hc L hL fun s => (h2 s).2.1⟩
  · filter_upwards [H] with j ⟨u, hu, hne, h⟩
    exact ⟨u, hu, hne, fun d hd => hasDev_mono (fun _ _ _ _ c => ⟨c.2.1, c.2.2.2.1 false⟩) (h d hd)⟩

end RH.VacuumCensorship

end
