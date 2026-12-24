import Vendor.Whole.Dec24.GravityLaw.Evolution.Family
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Wheeler–DeWitt equation in the size `s` and in the time `τ = log s`

* `wdwOp Ψ = s² ∂_s² Ψ + 2 s ∂_s Ψ + hypLap Ψ`, the operator whose separated radial equation is
  `s² R'' + 2 s R' + μ R = 0`; `IsWheelerDeWitt`: twice differentiable solutions on `s > 0` that vanish on the walls.
* `schOp Φ = ∂_τ² Φ + (hypLap − ¼) Φ`; `reduce Ψ τ = e^{τ/2} Ψ(e^τ)`, `restore Φ s = e^{−(log s)/2} Φ(log s)`.
* `schOp_reduce`: `schOp (reduce Ψ) τ = e^{τ/2} wdwOp Ψ (e^τ)`; `isWheelerDeWitt_iff`: `Ψ` solves the one exactly when
  `reduce Ψ` solves the other.
* `wdwSpace`: the solutions are a linear space; `sep_isWheelerDeWitt`: `s^{−a} ψ(z)` is a solution for an eigenfunction `ψ`
  of eigenvalue `a(1 − a)`.

On the proof path: it turns the Wheeler–DeWitt equation into one with a time derivative and no first-order term, from which
the inner product and the unitary evolution are read.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Evolution

open Complex Set Filter RH.BilliardBound

open scoped Topology

open RH.Paths.Scattering (hypLap)

/-! ## 1. The Laplacian is linear -/

section Linear

variable {f g : ℂ → ℂ}

theorem hypLap_smul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) : hypLap (fun w => c * f w) z = c * hypLap f z := by
  simp only [hypLap, deriv_const_mul_field']
  ring

theorem hypLap_add (hf : ContDiffOn ℝ 2 f upper) (hg : ContDiffOn ℝ 2 g upper) {z : ℂ} (hz : z ∈ upper) :
    hypLap (fun w => f w + g w) z = hypLap f z + hypLap g z := by
  have hy : 0 < z.im := hz
  have hf1 : ContDiffOn ℝ 1 f upper := hf.of_le (by norm_num)
  have hg1 : ContDiffOn ℝ 1 g upper := hg.of_le (by norm_num)
  have ex : pxx (fun w => f w + g w) (z.re, z.im) = pxx f (z.re, z.im) + pxx g (z.re, z.im) := by
    have e : (fun x : ℝ => px (fun w => f w + g w) (x, z.im)) = fun x : ℝ => px f (x, z.im) + px g (x, z.im) :=
      funext fun x => ((hasDerivAt_px hf1 hy x).add (hasDerivAt_px hg1 hy x)).deriv
    show deriv (fun x : ℝ => px (fun w => f w + g w) (x, z.im)) z.re = _
    rw [e]
    exact ((hasDerivAt_pxx hf hy z.re).add (hasDerivAt_pxx hg hy z.re)).deriv
  have ey : pyy (fun w => f w + g w) (z.re, z.im) = pyy f (z.re, z.im) + pyy g (z.re, z.im) := by
    have e : (fun y : ℝ => py (fun w => f w + g w) (z.re, y)) =ᶠ[𝓝 z.im]
        fun y : ℝ => py f (z.re, y) + py g (z.re, y) := by
      filter_upwards [lt_mem_nhds hy] with y hy'
      exact ((hasDerivAt_py hf1 hy' z.re).add (hasDerivAt_py hg1 hy' z.re)).deriv
    show deriv (fun y : ℝ => py (fun w => f w + g w) (z.re, y)) z.im = _
    rw [e.deriv_eq]
    exact ((hasDerivAt_pyy hf hy z.re).add (hasDerivAt_pyy hg hy z.re)).deriv
  have h := fun u : ℂ → ℂ => hypLap_eq u (z.re, z.im)
  simp only [Complex.re_add_im] at h
  rw [h, h, h, ex, ey]
  ring

end Linear

/-! ## 2. The two equations -/

/-- The Wheeler–DeWitt operator `s² ∂_s² Ψ + 2 s ∂_s Ψ + hypLap Ψ`. -/
def wdwOp (Ψ : ℝ → ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  (s : ℂ) ^ 2 * deriv (fun t : ℝ => deriv (fun u : ℝ => Ψ u z) t) s + 2 * s * deriv (fun t : ℝ => Ψ t z) s +
    hypLap (Ψ s) z

/-- The reduced operator `∂_τ² Φ + (hypLap − ¼) Φ`. -/
def schOp (Φ : ℝ → ℂ → ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => deriv (fun u : ℝ => Φ u z) t) τ + (hypLap (Φ τ) z - 1 / 4 * Φ τ z)

/-- `Φ(τ, z) = e^{τ/2} Ψ(e^τ, z)`. -/
def reduce (Ψ : ℝ → ℂ → ℂ) (τ : ℝ) (z : ℂ) : ℂ := (Real.exp (τ / 2) : ℂ) * Ψ (Real.exp τ) z

/-- `Ψ(s, z) = e^{−(log s)/2} Φ(log s, z)`. -/
def restore (Φ : ℝ → ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ := (Real.exp (-(Real.log s) / 2) : ℂ) * Φ (Real.log s) z

theorem reduce_restore (Φ : ℝ → ℂ → ℂ) : reduce (restore Φ) = Φ := by
  funext τ z
  rw [reduce, restore, Real.log_exp, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
  ring_nf
  simp

theorem restore_reduce (Ψ : ℝ → ℂ → ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) : restore (reduce Ψ) s z = Ψ s z := by
  rw [restore, reduce, Real.exp_log hs, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
  ring_nf
  simp

/-- **The reduction**: `(∂_τ² + hypLap − ¼)(e^{τ/2} Ψ(e^τ)) = e^{τ/2} (s² ∂_s² Ψ + 2 s ∂_s Ψ + hypLap Ψ)` at `s = e^τ`. -/
theorem schOp_reduce {Ψ : ℝ → ℂ → ℂ} {z : ℂ} (h : ContDiffOn ℝ 2 (fun s => Ψ s z) (Ioi 0)) (τ : ℝ) :
    schOp (reduce Ψ) τ z = (Real.exp (τ / 2) : ℂ) * wdwOp Ψ (Real.exp τ) z := by
  set f : ℝ → ℂ := fun s => Ψ s z with hf
  have h1 : ∀ s : ℝ, 0 < s → HasDerivAt f (deriv f s) s := fun s hs =>
    ((h.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
  have h2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv f) (deriv (deriv f) s) s := fun s hs =>
    (((h.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hs)).hasDerivAt
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.exp (t / 2) : ℂ)) ((Real.exp (t / 2) : ℂ) * (1 / 2)) t := fun t => by
    have := (((hasDerivAt_id t).div_const 2).exp).ofReal_comp
    simpa using this
  have hc : ∀ (k : ℝ → ℂ) (k' : ℂ) (t : ℝ), HasDerivAt k k' (Real.exp t) →
      HasDerivAt (fun t => k (Real.exp t)) ((Real.exp t : ℂ) * k') t := fun k k' t hk => by
    have := hk.scomp t (Real.hasDerivAt_exp t)
    simpa [Function.comp_def] using this
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.exp t : ℂ)) (Real.exp t : ℂ) t := fun t =>
    (Real.hasDerivAt_exp t).ofReal_comp
  have d1 : (fun t : ℝ => deriv (fun u : ℝ => reduce Ψ u z) t) = fun t : ℝ =>
      (Real.exp (t / 2) : ℂ) * (1 / 2) * f (Real.exp t) +
        (Real.exp (t / 2) : ℂ) * ((Real.exp t : ℂ) * deriv f (Real.exp t)) := funext fun t =>
    ((he t).mul (hc f _ t (h1 _ (Real.exp_pos t)))).deriv
  have d2 := (((he τ).mul_const (1 / 2)).mul (hc f _ τ (h1 _ (Real.exp_pos τ)))).add
    ((he τ).mul ((hE τ).mul (hc (deriv f) _ τ (h2 _ (Real.exp_pos τ)))))
  have e2 : hypLap (reduce Ψ τ) z = (Real.exp (τ / 2) : ℂ) * hypLap (Ψ (Real.exp τ)) z := hypLap_smul _ _ _
  rw [schOp, d1, e2, wdwOp]
  erw [d2.deriv]
  simp only [reduce, hf, Pi.mul_apply]
  ring

/-- **The Wheeler–DeWitt solutions**: functions of `s > 0` and of a point of the upper half plane, twice continuously
differentiable in each, that vanish on the walls of the table and satisfy `s² ∂_s² Ψ + 2 s ∂_s Ψ + hypLap Ψ = 0`. -/
structure IsWheelerDeWitt (Ψ : ℝ → ℂ → ℂ) : Prop where
  time : ∀ z ∈ upper, ContDiffOn ℝ 2 (fun s => Ψ s z) (Ioi 0)
  space : ∀ s : ℝ, 0 < s → ContDiffOn ℝ 2 (Ψ s) upper
  walls : ∀ s : ℝ, 0 < s → Walls (Ψ s)
  eq : ∀ s : ℝ, 0 < s → ∀ z ∈ upper, wdwOp Ψ s z = 0

/-- The solutions of `∂_τ² Φ + (hypLap − ¼) Φ = 0` that vanish on the walls. -/
structure IsReduced (Φ : ℝ → ℂ → ℂ) : Prop where
  time : ∀ z ∈ upper, ContDiff ℝ 2 (fun τ => Φ τ z)
  space : ∀ τ : ℝ, ContDiffOn ℝ 2 (Φ τ) upper
  walls : ∀ τ : ℝ, Walls (Φ τ)
  eq : ∀ τ : ℝ, ∀ z ∈ upper, schOp Φ τ z = 0

/-- **In the time `τ = log s`, with `Φ = e^{τ/2} Ψ`, the Wheeler–DeWitt equation is `∂_τ² Φ + (hypLap − ¼) Φ = 0`.** -/
theorem isWheelerDeWitt_iff (Ψ : ℝ → ℂ → ℂ) : IsWheelerDeWitt Ψ ↔ IsReduced (reduce Ψ) := by
  have hne : ∀ t : ℝ, (Real.exp t : ℂ) ≠ 0 := fun t => by exact_mod_cast (Real.exp_pos t).ne'
  constructor
  · intro h
    refine ⟨fun z hz => ?_, fun τ => ?_, fun τ x y a b c d e => ?_, fun τ z hz => ?_⟩
    · have h1 : ContDiff ℝ 2 fun τ : ℝ => Ψ (Real.exp τ) z :=
        contDiffOn_univ.1 ((h.time z hz).comp Real.contDiff_exp.contDiffOn fun τ _ => Real.exp_pos τ)
      exact (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2))).mul h1
    · exact contDiffOn_const.mul (h.space _ (Real.exp_pos τ))
    · show _ * _ = _
      rw [h.walls _ (Real.exp_pos τ) x y a b c d e, mul_zero]
    · rw [schOp_reduce (h.time z hz), h.eq _ (Real.exp_pos τ) z hz, mul_zero]
  · intro h
    have ht : ∀ z ∈ upper, ContDiffOn ℝ 2 (fun s => Ψ s z) (Ioi 0) := fun z hz => by
      have hl : ContDiffOn ℝ 2 Real.log (Ioi 0) := Real.contDiffOn_log.mono fun s hs => (ne_of_gt hs : s ≠ 0)
      have h1 : ContDiffOn ℝ 2 (fun s : ℝ => reduce Ψ (Real.log s) z) (Ioi 0) := (h.time z hz).comp_contDiffOn hl
      have h2 : ContDiffOn ℝ 2 (fun s : ℝ => (Real.exp (-(Real.log s) / 2) : ℂ)) (Ioi 0) :=
        (ofRealCLM.contDiff.comp Real.contDiff_exp).comp_contDiffOn (hl.neg.div_const 2)
      exact (h2.mul h1).congr fun s hs => (restore_reduce Ψ hs z).symm
    have hR : ∀ s : ℝ, 0 < s → Ψ s = fun z => (Real.exp (-(Real.log s) / 2) : ℂ) * reduce Ψ (Real.log s) z :=
      fun s hs => funext fun z => (restore_reduce Ψ hs z).symm
    refine ⟨ht, fun s hs => ?_, fun s hs x y a b c d e => ?_, fun s hs z hz => ?_⟩
    · rw [hR s hs]
      exact contDiffOn_const.mul (h.space _)
    · rw [hR s hs]
      show _ * _ = _
      rw [h.walls _ x y a b c d e, mul_zero]
    · have h1 := h.eq (Real.log s) z hz
      rw [schOp_reduce (ht z hz), Real.exp_log hs] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hne _)

/-- `e^{−τ/2} Φ(log s)` solves the Wheeler–DeWitt equation exactly when `Φ` solves the reduced one. -/
theorem restore_isWheelerDeWitt_iff (Φ : ℝ → ℂ → ℂ) : IsWheelerDeWitt (restore Φ) ↔ IsReduced Φ := by
  rw [isWheelerDeWitt_iff, reduce_restore]

/-! ## 3. Solutions form a linear space -/

theorem wdwOp_add {Ψ Ξ : ℝ → ℂ → ℂ} (h : IsWheelerDeWitt Ψ) (h' : IsWheelerDeWitt Ξ) {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ upper) : wdwOp (Ψ + Ξ) s z = wdwOp Ψ s z + wdwOp Ξ s z := by
  have d : ∀ {Ω : ℝ → ℂ → ℂ}, IsWheelerDeWitt Ω → ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (fun u => Ω u z) t :=
    fun hΩ t ht => ((hΩ.time z hz).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds ht)
  have d2 : ∀ {Ω : ℝ → ℂ → ℂ}, IsWheelerDeWitt Ω → DifferentiableAt ℝ (deriv fun u => Ω u z) s := fun hΩ =>
    (((hΩ.time z hz).deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hs)
  have e1 : ∀ t : ℝ, 0 < t → deriv (fun u => (Ψ + Ξ) u z) t = deriv (fun u => Ψ u z) t + deriv (fun u => Ξ u z) t :=
    fun t ht => ((d h t ht).hasDerivAt.add (d h' t ht).hasDerivAt).deriv
  have e2 : deriv (fun t => deriv (fun u => (Ψ + Ξ) u z) t) s =
      deriv (fun t => deriv (fun u => Ψ u z) t) s + deriv (fun t => deriv (fun u => Ξ u z) t) s := by
    have e : (fun t => deriv (fun u => (Ψ + Ξ) u z) t) =ᶠ[𝓝 s]
        fun t => deriv (fun u => Ψ u z) t + deriv (fun u => Ξ u z) t := by
      filter_upwards [lt_mem_nhds hs] with t ht using e1 t ht
    rw [e.deriv_eq]
    exact ((d2 h).hasDerivAt.add (d2 h').hasDerivAt).deriv
  have e3 : hypLap ((Ψ + Ξ) s) z = hypLap (Ψ s) z + hypLap (Ξ s) z := hypLap_add (h.space s hs) (h'.space s hs) hz
  rw [wdwOp, e1 s hs, e2, e3, wdwOp, wdwOp]
  ring

theorem wdwOp_smul (c : ℂ) (Ψ : ℝ → ℂ → ℂ) (s : ℝ) (z : ℂ) : wdwOp (c • Ψ) s z = c * wdwOp Ψ s z := by
  have e1 : ∀ t : ℝ, deriv (fun u => (c • Ψ) u z) t = c * deriv (fun u => Ψ u z) t := fun t =>
    deriv_const_mul_field c
  have e3 : hypLap ((c • Ψ) s) z = c * hypLap (Ψ s) z := hypLap_smul c _ _
  rw [wdwOp, funext e1, e3, wdwOp, deriv_const_mul_field]
  ring

/-- The linear space of Wheeler–DeWitt solutions. -/
def wdwSpace : Submodule ℂ (ℝ → ℂ → ℂ) where
  carrier := {Ψ | IsWheelerDeWitt Ψ}
  zero_mem' := by
    refine ⟨fun z _ => contDiffOn_const, fun s _ => contDiffOn_const, fun s _ x y _ _ _ _ _ => rfl, fun s _ z _ => ?_⟩
    have := wdwOp_smul 0 0 s z
    rwa [zero_smul, zero_mul] at this
  add_mem' := fun {Ψ Ξ} h h' => by
    refine ⟨fun z hz => (h.time z hz).add (h'.time z hz), fun s hs => (h.space s hs).add (h'.space s hs),
      fun s hs x y a b c d e => ?_, fun s hs z hz => ?_⟩
    · show Ψ s _ + Ξ s _ = 0
      rw [h.walls s hs x y a b c d e, h'.walls s hs x y a b c d e, add_zero]
    · rw [wdwOp_add h h' hs hz, h.eq s hs z hz, h'.eq s hs z hz, add_zero]
  smul_mem' := fun c Ψ h => by
    refine ⟨fun z hz => contDiffOn_const.mul (h.time z hz), fun s hs => contDiffOn_const.mul (h.space s hs),
      fun s hs x y a b c' d e => ?_, fun s hs z hz => ?_⟩
    · show c * Ψ s _ = 0
      rw [h.walls s hs x y a b c' d e, mul_zero]
    · rw [wdwOp_smul, h.eq s hs z hz, mul_zero]

theorem mem_wdwSpace {Ψ : ℝ → ℂ → ℂ} : Ψ ∈ wdwSpace ↔ IsWheelerDeWitt Ψ := Iff.rfl

/-! ## 4. Separated solutions -/

/-- `d/ds s^{−a} = −a s^{−a}/s` for `s > 0`. -/
theorem hasDerivAt_pow (a : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-a)) (-a * (s : ℂ) ^ (-a) / s) s := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h := (hasDerivAt_id (s : ℂ)).cpow_const (c := -a) (Or.inl (by simpa using hs))
  have h2 := h.comp_ofReal
  simp only [id, mul_one, cpow_sub _ _ hs', cpow_one] at h2
  convert h2 using 1
  ring

theorem deriv_pow {a : ℂ} {s : ℝ} (hs : 0 < s) :
    deriv (fun t : ℝ => (t : ℂ) ^ (-a)) s = -a * (s : ℂ) ^ (-a) / s := (hasDerivAt_pow a hs).deriv

/-- `d²/ds² s^{−a} = a(a + 1) s^{−a}/s²` for `s > 0`. -/
theorem deriv_deriv_pow {a : ℂ} {s : ℝ} (hs : 0 < s) :
    deriv (fun t : ℝ => deriv (fun u : ℝ => (u : ℂ) ^ (-a)) t) s = a * (a + 1) * (s : ℂ) ^ (-a) / (s : ℂ) ^ 2 := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : (fun t : ℝ => deriv (fun u : ℝ => (u : ℂ) ^ (-a)) t) =ᶠ[𝓝 s] fun t : ℝ => -a * (t : ℂ) ^ (-a) / t := by
    filter_upwards [lt_mem_nhds hs] with t ht using deriv_pow ht
  rw [e.deriv_eq]
  have h := ((hasDerivAt_pow a hs).const_mul (-a)).div (hasDerivAt_id (s : ℂ)).comp_ofReal hs'
  refine h.deriv.trans ?_
  simp only [id]
  field_simp
  ring

/-- **The radial equation**: `R = s^{−a}` satisfies `s² R'' + 2 s R' + a(1 − a) R = 0` on `s > 0`. -/
theorem radial_equation (a : ℂ) {s : ℝ} (hs : 0 < s) :
    (s : ℂ) ^ 2 * deriv (fun t : ℝ => deriv (fun u : ℝ => (u : ℂ) ^ (-a)) t) s +
      2 * s * deriv (fun t : ℝ => (t : ℂ) ^ (-a)) s + a * (1 - a) * (s : ℂ) ^ (-a) = 0 := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [deriv_deriv_pow hs, deriv_pow hs]
  field_simp
  ring

/-- The separated function `s^{−a} ψ(z)`. -/
def sep (a : ℂ) (ψ : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ := (s : ℂ) ^ (-a) * ψ z

theorem contDiffOn_pow (a : ℂ) : ContDiffOn ℝ 2 (fun s : ℝ => (s : ℂ) ^ (-a)) (Ioi 0) := by
  have hl : ContDiffOn ℝ 2 Real.log (Ioi 0) := Real.contDiffOn_log.mono fun s hs => (ne_of_gt hs : s ≠ 0)
  have h : ContDiffOn ℝ 2 (fun s : ℝ => exp ((Real.log s : ℂ) * (-a))) (Ioi 0) :=
    ((ofRealCLM.contDiff.comp_contDiffOn hl).mul contDiffOn_const).cexp
  refine h.congr fun s hs => ?_
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs : s ≠ 0)
  rw [cpow_def_of_ne_zero hs', ofReal_log (le_of_lt hs)]

/-- **Separated solutions**: `s^{−a} ψ(z)` solves the Wheeler–DeWitt equation when `ψ` vanishes on the walls and
`hypLap ψ = a(1 − a) ψ`. -/
theorem sep_isWheelerDeWitt {a : ℂ} {ψ : ℂ → ℂ} (hψ : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ)
    (hL : ∀ z ∈ upper, hypLap ψ z = a * (1 - a) * ψ z) : IsWheelerDeWitt (sep a ψ) := by
  refine ⟨fun z _ => (contDiffOn_pow a).mul contDiffOn_const, fun s _ => contDiffOn_const.mul hψ,
    fun s _ x y p q r t u => ?_, fun s hs z hz => ?_⟩
  · show _ * _ = _
    rw [hw x y p q r t u, mul_zero]
  · have e1 : ∀ t : ℝ, deriv (fun u : ℝ => sep a ψ u z) t = deriv (fun u : ℝ => (u : ℂ) ^ (-a)) t * ψ z := fun t =>
      deriv_mul_const_field _
    have e3 : hypLap (sep a ψ s) z = (s : ℂ) ^ (-a) * hypLap ψ z := hypLap_smul _ _ _
    rw [wdwOp, funext e1, e3, hL z hz, deriv_mul_const_field]
    linear_combination ψ z * radial_equation a hs

namespace WaveFamily

variable (F : WaveFamily)

/-- Both separated solutions of a wave, `s^{−s_j} ψ_j` and `s^{s_j − 1} ψ_j`, solve the Wheeler–DeWitt equation. -/
theorem sep_wave (j : ℕ) :
    IsWheelerDeWitt (sep (F.expo j) (F.ψ j)) ∧ IsWheelerDeWitt (sep (1 - F.expo j) (F.ψ j)) := by
  have h2 : ContDiffOn ℝ 2 (F.ψ j) upper := by exact_mod_cast (F.wave j).smooth 2
  have hL : ∀ z ∈ upper, hypLap (F.ψ j) z = F.expo j * (1 - F.expo j) * F.ψ j z := fun z hz => by
    rw [(F.wave j).lap ⟨z, hz⟩]
    simp only [RH.SelbergHalf.lap, expo]
    push_cast
    norm_num
  exact ⟨sep_isWheelerDeWitt h2 (F.wave j).walls hL, sep_isWheelerDeWitt h2 (F.wave j).walls fun z hz => by
    rw [hL z hz]; ring⟩

end WaveFamily

end RH.GravityLaw.Evolution
