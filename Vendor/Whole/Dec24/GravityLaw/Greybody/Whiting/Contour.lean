import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.Kernel
import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.HolomorphicODE

/-!
# The contour of Whiting's transformation: the shared objects

The definitions that the steps of the mode-stability proof have in common, so that the files that prove them agree on what they
prove. No step of the proof is in this file.

* `Hdom M a = {r : Re r > 0 and (Re r − r₊) + Im r > 0}`: an open convex set that contains the real ray `(r₊, ∞)` and the contour
  `r₊ + i t`, `t > 0`, and no singular point of the radial system (`Hdom_isOpen`, `Hdom_convex`, `ofReal_mem_Hdom`, `cpt_mem_Hdom`,
  `DelC_ne_zero_of_Hdom`).
* `cpt M a t = r₊ + i t`, the point of the contour.
* `Continued M a om m lam u u′ R P`: `R`, `P` are holomorphic on `Hdom`, satisfy the radial system `R′ = P/Δ`,
  `P′ = −((K² − lam Δ)/Δ) R` there, and on the real ray they are the pair `Rr`, `Pr` of the solution `u` on the line.
* `ContourMode M a om m lam L Rc Pc`: what the transform needs of a mode on the contour: the system along the contour, the behaviour
  at the horizon end (`Rc/(it)^ξ → L`, and `Pc − ξ d Rc → 0`, which says that the other solution `(it)^{−ξ}` is absent), a bound near
  that end and decay `≤ C t^N e^{−ω t}` at the far end. It is the hypothesis of a proof by contradiction: by
  `contourMode_eq_zero` (`Ends.lean`) every `ContourMode` has `L = 0`.
* `Gw M a om m Rc j x = ∫_0^∞ kern(x, r₊ + it) κ(t)^j Rc(t) i dt`, `κ = (2iω/d)(r₊ + it − r₋)`: the transform (`j = 0`) and its first
  two derivatives in `x` (`j = 1, 2`), as integrals.

On the proof path: `Whiting/HorizonEnd.lean` and `Whiting/InfinityEnd.lean` produce a `ContourMode` from a mode on the line;
`Whiting/Transform.lean` and `Whiting/Ends.lean` consume it; `ModeStability.lean` joins them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody.Whiting

open Filter Topology Set Complex MeasureTheory RH.GravityLaw.Greybody
open RH.GravityLaw.Horizon (rm_lt_rp rp_pos')
open RH.KerrComplexTime (rp rm)

variable {M a : ℝ}

/-! ## The domain -/

/-- The convex domain of the continuation: `Re r > 0` and `(Re r − r₊) + Im r > 0`. -/
def Hdom (M a : ℝ) : Set ℂ := {r | 0 < r.re ∧ 0 < r.re - rp M a + r.im}

theorem Hdom_isOpen (M a : ℝ) : IsOpen (Hdom M a) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const ((Complex.continuous_re.sub continuous_const).add Complex.continuous_im))

theorem Hdom_convex (M a : ℝ) : Convex ℝ (Hdom M a) := by
  have h1 : Convex ℝ {c : ℂ | 0 < c.re} := convex_halfSpace_re_gt 0
  have h2 : Convex ℝ {c : ℂ | rp M a < c.re + c.im} :=
    convex_halfSpace_gt (f := fun z : ℂ => z.re + z.im)
      ⟨fun x y => by simp only [Complex.add_re, Complex.add_im]; ring,
        fun c x => by
          simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
          ring⟩ (rp M a)
  have e : Hdom M a = {c : ℂ | 0 < c.re} ∩ {c : ℂ | rp M a < c.re + c.im} := by
    ext r
    simp only [Hdom, Set.mem_ofPred_eq, mem_inter_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [e]
  exact h1.inter h2

/-- The point `r₊ + i t` of the contour. -/
def cpt (M a t : ℝ) : ℂ := rp M a + I * t

theorem cpt_re (M a t : ℝ) : (cpt M a t).re = rp M a := by simp [cpt]

theorem cpt_im (M a t : ℝ) : (cpt M a t).im = t := by simp [cpt]

theorem cpt_sub_rp (M a t : ℝ) : cpt M a t - rp M a = I * t := by unfold cpt; ring

theorem cpt_sub_rm (M a t : ℝ) : cpt M a t - rm M a = gap M a + I * t := by
  unfold cpt gap; push_cast; ring

theorem cpt_hasDerivAt (M a t : ℝ) : HasDerivAt (fun t : ℝ => cpt M a t) I t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul I).const_add ((rp M a : ℝ) : ℂ)
  simpa [cpt] using h

theorem cpt_mem_Hdom (ha : 0 ≤ a) (h : a < M) {t : ℝ} (ht : 0 < t) : cpt M a t ∈ Hdom M a := by
  refine ⟨?_, ?_⟩
  · rw [cpt_re]; exact rp_pos' ha h
  · rw [cpt_re, cpt_im]; linarith

theorem ofReal_mem_Hdom (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) : (r : ℂ) ∈ Hdom M a := by
  refine ⟨?_, ?_⟩
  · rw [Complex.ofReal_re]; exact (rp_pos' ha h).trans hr
  · rw [Complex.ofReal_re, Complex.ofReal_im]; linarith

theorem sub_rp_mem_of_Hdom {r : ℂ} (hr : r ∈ Hdom M a) : r - rp M a ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  have h1 : r.re - rp M a ≤ 0 := by simpa using hc.1
  have h2 : r.im = 0 := by simpa using hc.2
  have h3 := hr.2
  linarith

theorem sub_rm_mem_of_Hdom (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : r ∈ Hdom M a) : r - rm M a ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  have h1 : r.re - rm M a ≤ 0 := by simpa using hc.1
  have h2 : r.im = 0 := by simpa using hc.2
  have h3 := hr.2
  have h4 := rm_lt_rp ha h
  linarith

theorem DelC_ne_zero_of_Hdom (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : r ∈ Hdom M a) : DelC M a r ≠ 0 := by
  unfold DelC
  exact mul_ne_zero (Complex.slitPlane_ne_zero (sub_rp_mem_of_Hdom hr))
    (Complex.slitPlane_ne_zero (sub_rm_mem_of_Hdom ha h hr))

theorem cpt_sub_rp_mem {t : ℝ} (ha : 0 ≤ a) (h : a < M) (ht : 0 < t) : cpt M a t - rp M a ∈ slitPlane :=
  sub_rp_mem_of_Hdom (cpt_mem_Hdom ha h ht)

theorem cpt_sub_rm_mem {t : ℝ} (ha : 0 ≤ a) (h : a < M) (ht : 0 < t) : cpt M a t - rm M a ∈ slitPlane :=
  sub_rm_mem_of_Hdom ha h (cpt_mem_Hdom ha h ht)

/-! ## The continuation and the mode on the contour -/

/-- **A continuation of a solution on the line**: `R`, `P` satisfy the radial system on `Hdom` (complex derivatives), and on the real
ray they are the pair `Rr`, `Pr` of the solution `u`, `u′`. -/
structure Continued (M a om m lam : ℝ) (u u' : ℝ → ℂ) (R P : ℂ → ℂ) : Prop where
  hR : ∀ r ∈ Hdom M a, HasDerivAt R (P r / DelC M a r) r
  hP : ∀ r ∈ Hdom M a, HasDerivAt P (-((Kc a om m r ^ 2 - lam * DelC M a r) / DelC M a r * R r)) r
  real_R : ∀ r : ℝ, rp M a < r → R r = Rr M a u r
  real_P : ∀ r : ℝ, rp M a < r → P r = Pr M a u u' r

/-- `(it)^ξ`: the factor of the ingoing wave on the contour, with the principal logarithm. -/
def Eh (M a om m t : ℝ) : ℂ := cexp (xiW M a om m * Complex.log (I * t))

/-- **What the transform needs of a mode on the contour `r₊ + i t`.** `Rc`, `Pc` are the values of `R` and `P = Δ R′` there.
`ode_R`, `ode_P`: the radial system along the contour. `horizon_R`: `Rc/(it)^ξ → L` as `t → 0⁺`. `horizon_P`: `Pc − ξ d Rc → 0`
there (no admixture of `(it)^{−ξ}`). `bounded`: a bound on `(0, 1]`. `decay`: `‖Rc‖ + ‖Pc‖ ≤ C t^N e^{−ω t}` for `t ≥ 1`. -/
structure ContourMode (M a om m lam : ℝ) (L : ℂ) (Rc Pc : ℝ → ℂ) : Prop where
  ode_R : ∀ t, 0 < t → HasDerivAt Rc (I * (Pc t / DelC M a (cpt M a t))) t
  ode_P : ∀ t, 0 < t → HasDerivAt Pc
    (-(I * ((Kc a om m (cpt M a t) ^ 2 - lam * DelC M a (cpt M a t)) / DelC M a (cpt M a t) * Rc t))) t
  horizon_R : Tendsto (fun t => Rc t / Eh M a om m t) (𝓝[>] 0) (𝓝 L)
  horizon_P : Tendsto (fun t => Pc t - xiW M a om m * gap M a * Rc t) (𝓝[>] 0) (𝓝 0)
  bounded : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ‖Rc t‖ + ‖Pc t‖ ≤ C
  decay : ∃ (C : ℝ) (N : ℕ), ∀ t, 1 ≤ t → ‖Rc t‖ + ‖Pc t‖ ≤ C * t ^ N * Real.exp (-(om * t))

/-- A continuation satisfies the radial system along the contour. -/
theorem Continued.contour_ode {om m lam : ℝ} {u u' : ℝ → ℂ} {R P : ℂ → ℂ} (hc : Continued M a om m lam u u' R P)
    (ha : 0 ≤ a) (h : a < M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => R (cpt M a t)) (I * (P (cpt M a t) / DelC M a (cpt M a t))) t ∧
      HasDerivAt (fun t : ℝ => P (cpt M a t))
        (-(I * ((Kc a om m (cpt M a t) ^ 2 - lam * DelC M a (cpt M a t)) / DelC M a (cpt M a t) * R (cpt M a t)))) t := by
  have hm := cpt_mem_Hdom ha h ht
  have h1 := (hc.hR _ hm).scomp t (cpt_hasDerivAt M a t)
  have h2 := (hc.hP _ hm).scomp t (cpt_hasDerivAt M a t)
  refine ⟨h1.congr_deriv (by rw [smul_eq_mul]), h2.congr_deriv (by rw [smul_eq_mul]; ring)⟩

/-! ## The transform -/

/-- The integrand of the transform and of its `x`-derivatives: `kern(x, r₊ + it) κ^j Rc(t) i`, `κ = (2iω/d)(r₊ + it − r₋)`. -/
def Gint (M a om m : ℝ) (Rc : ℝ → ℂ) (j : ℕ) (x t : ℝ) : ℂ :=
  kern M a om m x (cpt M a t) * ((2 * I * om / gap M a) * (cpt M a t - rm M a)) ^ j * Rc t * I

/-- **The transform** (`j = 0`) and its first two `x`-derivatives (`j = 1, 2`), as integrals over the contour. -/
def Gw (M a om m : ℝ) (Rc : ℝ → ℂ) (j : ℕ) (x : ℝ) : ℂ := ∫ t in Ioi (0 : ℝ), Gint M a om m Rc j x t

end RH.GravityLaw.Greybody.Whiting
