import Vendor.Whole.Jan01.OnTheWall.Bond
import Vendor.Whole.Jan01.OnTheWall.AlongW
import Vendor.Whole.Dec30.EinsteinLimit.VacState

/-!
# The force on the current along a wall

Eighth file on universes that lie on a wall.

* `lip_rt`: an observable of one point changes by at most a constant times the distance, whatever copies the two points are in.
* `Ef p q`: the pull on `p` by `q`, cut off. `Ef_le`, `Ef_pair` (the two ends cancel up to `d²`), `Ef_near`.
* `wV_sum`, **`force_int`**: the force tested with `a` is the integral of `∑ a_j (Ef z_j z_{j+1} + Ef z_j z_{j−1})`.
* **`force_bd`**: it is `∑ 2 (a_{i+1} − a_i)(f(z_{i+1}) − f(z_i))`, `f = log|z − c|`, up to a small part near the wall and a part that lives far from it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

variable {N : ℕ} {c : ℝ} {σ : W} {D : Set ℍ}

theorem exists_gapD (w : Wl c σ D) {K : Set ℍ} (hK : IsCompact K) (hKD : K ⊆ D) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : ℍ, dist x y ≤ δ → y ∈ D := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open w.op hKD
  exact ⟨δ, hδ, fun x hx y hy => h (Metric.mem_cthickening_of_dist_le y x δ _ hx (by rwa [dist_comm]))⟩

/-- **An observable of one point is Lipschitz in the distance of the half plane.** -/
theorem lip_rt (w : Wl c σ D) {ψ : ℂ → ℝ} {K : Set ℍ} (hψ : SiteW σ D ψ K) (hs : tsupport ψ ⊆ UpperHalfPlane.coe '' K) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ a b : ℍ, |ψ a - ψ b| ≤ A * dist a b) ∧ ∀ p q : ℍ, |rt D ψ p - rt D ψ q| ≤ A * dist p q := by
  obtain ⟨B, hB, hb⟩ := hψ.bound
  obtain ⟨δ, hδ, hD⟩ := exists_gapD w hψ.cpt hψ.sub
  have cs : HasCompactSupport ψ := (hψ.cpt.image UpperHalfPlane.continuous_coe).of_isClosed_subset (isClosed_tsupport ψ) hs
  obtain ⟨L₀, hL₀⟩ := (hψ.smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ _)).lipschitzWith_of_hasCompactSupport cs one_ne_zero
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, z.im ≤ R := by
    obtain ⟨R, hR⟩ := hψ.cpt.exists_bound_of_continuousOn UpperHalfPlane.continuous_im.continuousOn
    exact ⟨max R 0, le_max_right _ _, fun z hz => ((le_abs_self _).trans (hR z hz)).trans (le_max_left _ _)⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * B + L₀ * (R * 2) + 2 * B / δ := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) ≤ L₀ := L₀.2
  have one : ∀ a ∈ K, ∀ b : ℍ, |ψ b - ψ a| ≤ (2 * B + L₀ * (R * 2)) * dist a b := fun a ha b => by
    have d0 : 0 ≤ dist a b := dist_nonneg
    rcases le_or_gt 1 (dist a b) with h | h
    · have h1 : |ψ b - ψ a| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hb a, hb b])
      have h2 : 2 * B ≤ 2 * B * dist a b := le_mul_of_one_le_right (by positivity) h
      have h3 : 0 ≤ L₀ * (R * 2) * dist a b := by positivity
      linarith
    · have h1 := hL₀.dist_le_mul (b : ℂ) a
      rw [Real.dist_eq] at h1
      have h2 := UpperHalfPlane.dist_coe_le b a
      have h3 := Real.abs_exp_sub_one_le (x := dist b a) (by rw [abs_of_nonneg dist_nonneg, dist_comm]; exact h.le)
      rw [abs_of_nonneg (dist_nonneg (x := b) (y := a))] at h3
      have h4 := (le_abs_self _).trans h3
      have h5 : dist (b : ℂ) a ≤ R * (2 * dist a b) := h2.trans (mul_le_mul (hR a ha) (by rwa [dist_comm a b]) (sub_nonneg.2 (Real.one_le_exp dist_nonneg)) hR0)
      have h6 := mul_le_mul_of_nonneg_left h5 hL0
      have h7 : 0 ≤ 2 * B * dist a b := by positivity
      linarith
  have flat : ∀ a b : ℍ, |ψ a - ψ b| ≤ (2 * B + L₀ * (R * 2)) * dist a b := fun a b => by
    by_cases ha : a ∈ K
    · rw [abs_sub_comm]; exact one a ha b
    · by_cases hb' : b ∈ K
      · rw [dist_comm]; exact one b hb' a
      · rw [hψ.off a ha, hψ.off b hb', sub_zero, abs_zero]; positivity
  have up : ∀ d : ℝ, 0 ≤ d → (2 * B + L₀ * (R * 2)) * d ≤ A * d := fun d hd => by
    have h1 : 0 ≤ 2 * B / δ * d := by positivity
    rw [hA, add_mul _ (2 * B / δ)]; linarith
  have farc : ∀ p q : ℍ, (¬∃ g : W, g • p ∈ D ∧ g • q ∈ D) → rt D ψ p ≠ 0 → |rt D ψ p - rt D ψ q| ≤ A * dist p q := fun p q hn h0 => by
    obtain ⟨g, hg⟩ : ∃ g : W, g • p ∈ D := by by_contra h; exact h0 (rt_not h)
    have hk : g • p ∈ K := by by_contra h; exact h0 (by rw [rt_of w hψ hg, hψ.off _ h])
    have h1 : δ ≤ dist p q := by
      by_contra h
      exact hn ⟨g, hg, hD _ hk _ (by rw [dist_smul]; exact (not_le.1 h).le)⟩
    have h2 : |rt D ψ p - rt D ψ q| ≤ 2 * B := (abs_sub _ _).trans (by linarith [rt_bd w hψ hB hb p, rt_bd w hψ hB hb q])
    have h3 : 2 * B ≤ 2 * B / δ * dist p q := by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 ≤ (2 * B + L₀ * (R * 2)) * dist p q := by positivity
    rw [hA, add_mul]; linarith
  refine ⟨A, by rw [hA]; positivity, fun a b => (flat a b).trans (up _ dist_nonneg), fun p q => ?_⟩
  by_cases h : ∃ g : W, g • p ∈ D ∧ g • q ∈ D
  · obtain ⟨g, h1, h2⟩ := h
    rw [rt_of w hψ h1, rt_of w hψ h2, ← dist_smul g p q]
    exact (flat _ _).trans (up _ dist_nonneg)
  · by_cases h1 : rt D ψ p = 0
    · by_cases h2 : rt D ψ q = 0
      · rw [h1, h2, sub_zero, abs_zero]; have : 0 ≤ A := by rw [hA]; positivity
        positivity
      · rw [abs_sub_comm, dist_comm]; exact farc q p (fun ⟨g, a, b⟩ => h ⟨g, b, a⟩) h2
    · exact farc p q h h1

/-! ## The pull, cut off -/

open Classical in
/-- **The pull on `p` by `q`**, with the cut-off at `p`. -/
def Ef (c : ℝ) (D : Set ℍ) (χ : ℂ → ℝ) (p q : ℍ) : ℝ := if h : ∃ g : W, g • p ∈ D then χ (Classical.choose h • p : ℍ) ^ 2 * pl c (Classical.choose h • p) (Classical.choose h • q) else 0

section ef
variable {χ χ₂ : ℂ → ℝ} {K K₂ K' : Set ℍ} {s₀ C : ℝ} {U₁ : Set ℂ} (hc : Ct c σ D χ χ₂ K K₂ s₀ C K') (hx : CutW σ D χ K U₁)
include hc

theorem Ef_of {g : W} {p : ℍ} (hg : g • p ∈ D) (q : ℍ) : Ef c D χ p q = χ (g • p : ℍ) ^ 2 * pl c (g • p) (g • q) := by
  have he : ∃ g : W, g • p ∈ D := ⟨g, hg⟩
  rw [Ef, dif_pos he]
  rcases two_copies (N := 0) (j := 0) (z := fun _ => p) hc.wl hg (Classical.choose_spec he) with e | e
  · rw [e]
  · rw [e, mul_smul, mul_smul, hc.one.even, pl_smul hc.wl]

omit hc in
theorem Ef_not {p : ℍ} (h : ¬∃ g : W, g • p ∈ D) (q : ℍ) : Ef c D χ p q = 0 := by rw [Ef, dif_neg h]

include hx

theorem Ef_le (p q : ℍ) : |Ef c D χ p q| ≤ 2 * C * dist p q := by
  have hC := hc.rm.nonneg
  have d0 : 0 ≤ dist p q := dist_nonneg
  by_cases h : ∃ g : W, g • p ∈ D
  · obtain ⟨g, hg⟩ := h
    rw [Ef_of hc hg]
    by_cases hk : g • p ∈ K
    · have h1 := pl_le (c := c) hc.rm.pos hC (p := g • p) (fun s hs => (hc.rm.keep s hs _ (hc.sub hk)).2) (g • q)
      rw [dist_smul] at h1
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hx.nonneg _) (hx.le_one _))).trans h1
    · rw [hc.one.off _ hk]; simp; positivity
  · rw [Ef_not h, abs_zero]; positivity

/-- **The two ends of a bond cancel**, up to the square of its length. -/
theorem Ef_pair : ∃ A : ℝ, 0 ≤ A ∧ ∀ p q : ℍ, |Ef c D χ p q + Ef c D χ q p| ≤ A * dist p q ^ 2 := by
  have hC := hc.rm.nonneg
  obtain ⟨δ, hδ, hD⟩ := exists_gapD hc.wl hc.one.cpt hc.one.sub
  obtain ⟨A, hA, hl, -⟩ := lip_rt hc.wl hc.one hx.supp
  refine ⟨2 * A * (2 * C) + 4 * C / δ, by positivity, fun p q => ?_⟩
  have d0 : 0 ≤ dist p q := dist_nonneg
  by_cases h : ∃ g : W, g • p ∈ D ∧ g • q ∈ D
  · obtain ⟨g, h1, h2⟩ := h
    have e : Ef c D χ p q + Ef c D χ q p = (χ (g • p : ℍ) - χ (g • q : ℍ)) * ((χ (g • p : ℍ) + χ (g • q : ℍ)) * pl c (g • p) (g • q)) := by
      rw [Ef_of hc h1, Ef_of hc h2, pl_anti (g • q)]; ring
    have b1 : |χ (g • p : ℍ) - χ (g • q : ℍ)| ≤ A * dist p q := by have := hl (g • p) (g • q); rwa [dist_smul] at this
    have b2 : |(χ (g • p : ℍ) + χ (g • q : ℍ)) * pl c (g • p) (g • q)| ≤ 2 * (2 * C * dist p q) := by
      have s0 : 0 ≤ χ (g • p : ℍ) + χ (g • q : ℍ) := add_nonneg (hx.nonneg _) (hx.nonneg _)
      have s2 : χ (g • p : ℍ) + χ (g • q : ℍ) ≤ 2 := by linarith [hx.le_one (g • p : ℍ), hx.le_one (g • q : ℍ)]
      rw [abs_mul, abs_of_nonneg s0]
      by_cases hk : g • p ∈ K
      · have h3 := pl_le (c := c) hc.rm.pos hC (p := g • p) (fun s hs => (hc.rm.keep s hs _ (hc.sub hk)).2) (g • q)
        rw [dist_smul] at h3
        exact mul_le_mul s2 h3 (abs_nonneg _) (by norm_num)
      · by_cases hk' : g • q ∈ K
        · have h3 := pl_le (c := c) hc.rm.pos hC (p := g • q) (fun s hs => (hc.rm.keep s hs _ (hc.sub hk')).2) (g • p)
          rw [dist_smul, dist_comm] at h3
          rw [pl_anti, abs_neg]
          exact mul_le_mul s2 h3 (abs_nonneg _) (by norm_num)
        · rw [hc.one.off _ hk, hc.one.off _ hk']; simp; positivity
    rw [e, abs_mul]
    have b3 := mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
    have b4 : 0 ≤ 4 * C / δ * dist p q ^ 2 := by positivity
    refine b3.trans (le_trans (le_add_of_nonneg_right b4) (le_of_eq ?_))
    ring
  · by_cases h0 : Ef c D χ p q + Ef c D χ q p = 0
    · rw [h0, abs_zero]; positivity
    · have key : ∀ x y : ℍ, (¬∃ g : W, g • x ∈ D ∧ g • y ∈ D) → Ef c D χ x y ≠ 0 → δ ≤ dist x y := fun x y hn hne => by
        obtain ⟨g, hg⟩ : ∃ g : W, g • x ∈ D := by by_contra h; exact hne (Ef_not h _)
        have hk : g • x ∈ K := by by_contra h; exact hne (by rw [Ef_of hc hg, hc.one.off _ h]; simp)
        by_contra h
        exact hn ⟨g, hg, hD _ hk _ (by rw [dist_smul]; exact (not_le.1 h).le)⟩
      have hd : δ ≤ dist p q := by
        by_cases h1 : Ef c D χ p q = 0
        · rw [dist_comm]; exact key q p (fun ⟨g, a, b⟩ => h ⟨g, b, a⟩) fun h2 => h0 (by rw [h1, h2, add_zero])
        · exact key p q h h1
      have b1 := Ef_le hc hx p q
      have b2 := Ef_le hc hx q p
      rw [dist_comm q p] at b2
      have b3 := (abs_add_le _ _).trans (add_le_add b1 b2)
      refine b3.trans ?_
      have b4 : 4 * C * dist p q ≤ 4 * C / δ * dist p q ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ, _root_.sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hd (by positivity)
      have b5 : 0 ≤ 2 * A * (2 * C) * dist p q ^ 2 := by positivity
      rw [add_mul]; linarith

end ef

/-! ## The force as an integral -/

/-- The derivative of the coupling when one point moves: the pulls of its two neighbours. -/
theorem dV_eq (hN : 1 ≤ N) (j : Fin (N + 1)) (v : Cf N) : dV c j v = pl c (v j) (v (finRotate (N + 1) j)) + pl c (v j) (v ((finRotate (N + 1)).symm j)) := by
  have hr : ∀ i : Fin (N + 1), finRotate (N + 1) i ≠ i := EinsteinLimit.rot_ne hN
  obtain ⟨k, hk⟩ : ∃ k, k = (finRotate (N + 1)).symm j := ⟨_, rfl⟩
  have hkj : finRotate (N + 1) k = j := by rw [hk, Equiv.apply_symm_apply]
  have hne : k ≠ j := fun e => hr j (by rw [← e] at hkj ⊢; exact hkj)
  rw [← hk]
  have h1 := hasDerivAt_dV (c := c) j 0 v
  rw [slj_zero] at h1
  have h2 : HasDerivAt (fun s => ∑ i, gap i (slj c j s v) ^ 2) (∑ i, ((if i = j then pl c (v j) (v (finRotate (N + 1) j)) else 0) + if i = k then pl c (v j) (v k) else 0)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    by_cases hi : i = j
    · subst hi
      rw [if_pos rfl, if_neg (Ne.symm hne), add_zero]
      refine (hasDerivAt_pl (c := c) (v i) (v (finRotate (N + 1) i))).congr_of_eventuallyEq (.of_forall fun s => ?_)
      show dist (slj c i s v i) (slj c i s v (finRotate (N + 1) i)) ^ 2 = _
      rw [slj_self, slj_ne (hr i)]
    · rw [if_neg hi, zero_add]
      by_cases hi' : i = k
      · subst hi'
        rw [if_pos rfl]
        refine (hasDerivAt_pl (c := c) (v j) (v i)).congr_of_eventuallyEq (.of_forall fun s => ?_)
        show dist (slj c j s v i) (slj c j s v (finRotate (N + 1) i)) ^ 2 = _
        rw [hkj, slj_self, slj_ne hi, dist_comm]
      · rw [if_neg hi']
        have h3 : finRotate (N + 1) i ≠ j := fun e => hi' (by rw [hk, ← e, Equiv.symm_apply_apply])
        refine (hasDerivAt_const (0 : ℝ) (gap i v ^ 2)).congr_of_eventuallyEq (.of_forall fun s => ?_)
        show dist (slj c j s v i) (slj c j s v (finRotate (N + 1) i)) ^ 2 = dist _ _ ^ 2
        rw [slj_ne hi, slj_ne h3]
  have h3 := h1.unique h2
  rw [h3, Finset.sum_add_distrib]
  simp

/-- The force tested with `a`. -/
def FF (c : ℝ) (D : Set ℍ) (χ : ℂ → ℝ) (a : Fin (N + 1) → ℝ) (z : Cf N) : ℝ := ∑ j, a j * (Ef c D χ (z j) (z (finRotate (N + 1) j)) + Ef c D χ (z j) (z ((finRotate (N + 1)).symm j)))

section force
variable {χ χ₂ : ℂ → ℝ} {K K₂ K' : Set ℍ} {s₀ C : ℝ} {U₁ : Set ℂ} (hc : Ct c σ D χ χ₂ K K₂ s₀ C K') (hx : CutW σ D χ K U₁)
include hc

theorem wV_sum (hN : 1 ≤ N) (j : Fin (N + 1)) (z : Cf N) : (wV hc j z).re * (1 + coupling z) * rt D χ (z j) ^ 2 = Ef c D χ (z j) (z (finRotate (N + 1) j)) + Ef c D χ (z j) (z ((finRotate (N + 1)).symm j)) := by
  have hV := coupling_nn z
  have e1 : (wV hc j z).re * (1 + coupling z) = (xt D (fun _ => 1) j (cutR χ₂ j (dV c j)) z).re := by
    rw [wV_ap, show (1 + (coupling z : ℂ)) = ((1 + coupling z : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; field_simp
  rw [e1]
  by_cases h : ∃ g : W, g • z ∈ dset D j
  · obtain ⟨g, hg⟩ := h
    have hg' : g • z j ∈ D := hg
    rw [xr_of hc j (dV_ev hc j) hg, Complex.ofReal_re, rt_of hc.wl hc.one hg', Ef_of hc hg', Ef_of hc hg', dV_eq hN]
    show χ₂ (g • z j : ℍ) * (pl c (g • z j) (g • z _) + pl c (g • z j) (g • z _)) * _ = _
    by_cases hk : g • z j ∈ K
    · rw [hc.eq_one _ hk]; ring
    · rw [hc.one.off _ hk]; ring
  · have h' : ¬∃ g : W, g • z j ∈ D := fun ⟨g, hg⟩ => h ⟨g, hg⟩
    rw [xt_not h, Ef_not h', Ef_not h']; simp

/-- **The force as an integral.** -/
theorem force_int (hN : 1 ≤ N) {B : ℝ} (hj : ∀ j : Fin (N + 1), Inv (fun z : Cf N => rt D χ (z j)) B) (a : Fin (N + 1) → ℝ) (u : QU N 1) :
    Integrable (fun z => FF c D χ a z * ‖embU N 1 u z‖ ^ 2) (muU N) ∧ ∑ j, a j * wq (wV hc j) _ (wV_le hc j) ((hj j).mulQ u) = ∫ z, FF c D χ a z * ‖embU N 1 u z‖ ^ 2 ∂muU N := by
  have e1 : ∀ j, (fun z => (wV hc j z).re * (1 + coupling z) * ‖embU N 1 ((hj j).mulQ u) z‖ ^ 2) =ᵐ[muU N] fun z => (Ef c D χ (z j) (z (finRotate (N + 1) j)) + Ef c D χ (z j) (z ((finRotate (N + 1)).symm j))) * ‖embU N 1 u z‖ ^ 2 := fun j => by
    filter_upwards [bmul_ae (hj j).fn (hj j).fn_le (embU N 1 u)] with z hz
    have e2 : embU N 1 ((hj j).mulQ u) z = (rt D χ (z j) : ℂ) * embU N 1 u z := by rw [(hj j).mulQ_none]; exact hz
    rw [e2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← wV_sum hc hN]; ring
  have i1 := fun j => ((wq_int (wV_le hc j) ((hj j).mulQ u)).1.congr (e1 j)).const_mul (a j)
  have e3 : (fun z => FF c D χ a z * ‖embU N 1 u z‖ ^ 2) = fun z => ∑ j, a j * ((Ef c D χ (z j) (z (finRotate (N + 1) j)) + Ef c D χ (z j) (z ((finRotate (N + 1)).symm j))) * ‖embU N 1 u z‖ ^ 2) := funext fun z => by
    rw [FF, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]
  refine ⟨integrable_finsetSum _ fun j _ => i1 j, ?_⟩
  rw [integral_finsetSum _ fun j _ => i1 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (wq_int (wV_le hc j) ((hj j).mulQ u)).2, integral_congr_ae (e1 j)]

omit hc in
/-- The force by bonds. -/
theorem FF_bonds (a : Fin (N + 1) → ℝ) (z : Cf N) : FF c D χ a z = ∑ i, (a i * Ef c D χ (z i) (z (finRotate (N + 1) i)) + a (finRotate (N + 1) i) * Ef c D χ (z (finRotate (N + 1) i)) (z i)) := by
  rw [FF, Finset.sum_add_distrib]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (finRotate (N + 1)) fun j => a j * Ef c D χ (z j) (z ((finRotate (N + 1)).symm j))]
  simp only [Equiv.symm_apply_apply]

/-- What the force is near the wall. -/
def GG (f : ℍ → ℝ) (a : Fin (N + 1) → ℝ) (z : Cf N) : ℝ := ∑ i, (a (finRotate (N + 1) i) - a i) * (2 * (f (z (finRotate (N + 1) i)) - f (z i)))

include hx in
/-- **The force, bond by bond.** -/
theorem force_bd {η : ℂ → ℝ} {K₃ : Set ℍ} {U₃ : Set ℂ} (hη : CutW σ D η K₃ U₃) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) (e₀ : ℝ) (Sn : Set ℍ) (ϑ : Cf N → ℝ) (a : Fin (N + 1) → ℝ) (H A₁ : ℝ), 0 ≤ e₀ → 0 ≤ H → 0 ≤ A₁ →
    Sn ⊆ D → (∀ z ∈ Sn, χ (z : ℍ) = 1 ∧ η (z : ℍ) = 1 ∧ nc c z ≤ (1 + e₀) * z.im ^ 2) → (∀ p ∈ Sn, ∀ q ∈ Sn, dist p q ≤ 1) → (∀ j, |a j| ≤ H) → (∀ i, |a (finRotate (N + 1) i) - a i| ≤ A₁) →
    (∀ z, ϑ z ≠ 1 → ∃ g : W, ∀ i, (a i ≠ 0 ∨ a (finRotate (N + 1) i) ≠ 0) → g • z i ∈ Sn ∧ g • z (finRotate (N + 1) i) ∈ Sn) →
    ∀ z, |FF c D χ a z - GG (rt D fun z => η z * lgp c z) a z| ≤ A₁ * (4 * coupling z + 2 * e₀ * ∑ i, gap i z) + ϑ z ^ 2 * (H * A * coupling z + A₁ * (A * ∑ i, gap i z)) := by
  have hw := hc.wl
  have hC := hc.rm.nonneg
  obtain ⟨A, hA, pair⟩ := Ef_pair hc hx
  have sl := site_lg hw hη
  obtain ⟨Af, hAf, -, lf⟩ := lip_rt hw sl ((tsupport_mul_subset_left (f := η) (g := lgp c)).trans hη.supp)
  refine ⟨A + 2 * C + 2 * Af, by positivity, fun N e₀ Sn ϑ a H A₁ he hH hA₁ hS hS1 hS2 ha ha' near z => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = rt D fun z => η z * lgp c z := ⟨_, rfl⟩
  rw [← hf] at lf ⊢
  have g0 : ∀ i, 0 ≤ gap i z := fun i => dist_nonneg
  have G0 : 0 ≤ ∑ i, gap i z := Finset.sum_nonneg fun i _ => g0 i
  have V0 := coupling_nn z
  have split : ∀ i, a i * Ef c D χ (z i) (z (finRotate (N + 1) i)) + a (finRotate (N + 1) i) * Ef c D χ (z (finRotate (N + 1) i)) (z i) - (a (finRotate (N + 1) i) - a i) * (2 * (f (z (finRotate (N + 1) i)) - f (z i))) =
      a i * (Ef c D χ (z i) (z (finRotate (N + 1) i)) + Ef c D χ (z (finRotate (N + 1) i)) (z i)) + (a (finRotate (N + 1) i) - a i) * (Ef c D χ (z (finRotate (N + 1) i)) (z i) - 2 * (f (z (finRotate (N + 1) i)) - f (z i))) := fun i => by ring
  rw [FF_bonds, GG, ← Finset.sum_sub_distrib]
  simp only [split]
  by_cases hz : ϑ z = 1
  · have b : ∀ i, |a i * (Ef c D χ (z i) (z (finRotate (N + 1) i)) + Ef c D χ (z (finRotate (N + 1) i)) (z i)) + (a (finRotate (N + 1) i) - a i) * (Ef c D χ (z (finRotate (N + 1) i)) (z i) - 2 * (f (z (finRotate (N + 1) i)) - f (z i)))| ≤
        H * (A + 2 * C + 2 * Af) * gap i z ^ 2 + A₁ * (A + 2 * C + 2 * Af) * gap i z := fun i => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_assoc]
        refine mul_le_mul (ha i) ((pair _ _).trans ?_) (abs_nonneg _) hH
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (gap i z))
      · rw [abs_mul, mul_assoc]
        refine mul_le_mul (ha' i) ?_ (abs_nonneg _) hA₁
        have c1 := Ef_le hc hx (z (finRotate (N + 1) i)) (z i)
        have c2 := lf (z (finRotate (N + 1) i)) (z i)
        have c3 : dist (z (finRotate (N + 1) i)) (z i) = gap i z := dist_comm _ _
        rw [c3] at c1 c2
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_two]
        have := mul_nonneg hA (g0 i)
        linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => b i).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz, one_pow, one_mul]
    have p1 : 0 ≤ A₁ * (4 * coupling z + 2 * e₀ * ∑ i, gap i z) := by positivity
    have p2 : ∑ i, gap i z ^ 2 = coupling z := rfl
    rw [p2]; linarith
  · obtain ⟨g, hg⟩ := near z hz
    have b : ∀ i, |a i * (Ef c D χ (z i) (z (finRotate (N + 1) i)) + Ef c D χ (z (finRotate (N + 1) i)) (z i)) + (a (finRotate (N + 1) i) - a i) * (Ef c D χ (z (finRotate (N + 1) i)) (z i) - 2 * (f (z (finRotate (N + 1) i)) - f (z i)))| ≤
        A₁ * (4 * gap i z ^ 2 + 2 * e₀ * gap i z) := fun i => by
      by_cases h0 : a i ≠ 0 ∨ a (finRotate (N + 1) i) ≠ 0
      · obtain ⟨h1, h2⟩ := hg i h0
        have e1 : Ef c D χ (z i) (z (finRotate (N + 1) i)) + Ef c D χ (z (finRotate (N + 1) i)) (z i) = 0 := by
          rw [Ef_of hc (hS h1), Ef_of hc (hS h2), (hS1 _ h1).1, (hS1 _ h2).1, pl_anti (g • z (finRotate (N + 1) i))]; ring
        have e2 : Ef c D χ (z (finRotate (N + 1) i)) (z i) = pl c (g • z (finRotate (N + 1) i)) (g • z i) := by rw [Ef_of hc (hS h2), (hS1 _ h2).1]; ring
        have e3 : f (z i) = lgp c (g • z i : ℍ) ∧ f (z (finRotate (N + 1) i)) = lgp c (g • z (finRotate (N + 1) i) : ℍ) := by
          rw [hf]
          constructor
          · rw [rt_of hw sl (hS h1), (hS1 _ h1).2.1, one_mul]
          · rw [rt_of hw sl (hS h2), (hS1 _ h2).2.1, one_mul]
        have e4 := pl_near (c := c) he (hS1 _ h1).2.2 (hS1 _ h2).2.2 (hS2 _ h1 _ h2)
        rw [dist_smul] at e4
        rw [e1, mul_zero, zero_add, e2, e3.1, e3.2, abs_mul]
        exact mul_le_mul (ha' i) e4 (abs_nonneg _) hA₁
      · push Not at h0
        rw [h0.1, h0.2]; simp
        have := g0 i
        positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => b i).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have p2 : ∑ i, gap i z ^ 2 = coupling z := rfl
    have p3 : 0 ≤ ϑ z ^ 2 * (H * (A + 2 * C + 2 * Af) * coupling z + A₁ * ((A + 2 * C + 2 * Af) * ∑ i, gap i z)) := by positivity
    rw [p2]; linarith

end force

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.lip_rt
#print axioms RH.GravityLaw.OnTheWall.force_int
#print axioms RH.GravityLaw.OnTheWall.force_bd
