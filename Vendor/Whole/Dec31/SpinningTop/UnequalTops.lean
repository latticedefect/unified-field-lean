import Vendor.Whole.Dec31.SpinningTop.CoupledTops

/-!
# Two tops with unequal moments, coupled spin to spin

Tom, 2026-12-31: "do the tops with unequal moments".

`CoupledTops.lean` coupled two spherical tops. Here the tops have any moments. In angular momentum `L = I ω`, with inverse
moments `p, q, r` and `p', q', r'`, the energy is `½(p L₁² + q L₂² + r L₃²) + ½(p' M₁² + q' M₂² + r' M₃²) + λ L₃ M₃`, and
`dL/dt = L × ∇H` (`CoupledU`):
`L̇₁ = (r − q) L₂ L₃ + λ M₃ L₂`, `L̇₂ = (p − r) L₃ L₁ − λ M₃ L₁`, `L̇₃ = (q − p) L₁ L₂`, and the same for `M` with `λ L₃`.

* **`free_is_motion`**: at `λ = 0` these are the tree's Euler equations `Motion` of the two tops, with `L = (a x, b y, c z)`.
* **`energy_const`**, **`casimir_const`**: the energy, with the coupling, and the size of each spin are conserved.
* **`halfTurn_second`**: the half-turn of the second top about the third axis takes motions to motions.
* **`flip_reverses_coupling`**: the half-turn of the first top about its first axis, `(L₁, L₂, L₃) ↦ (L₁, −L₂, −L₃)`, takes a
  motion with coupling `λ` to one with coupling `−λ`. That half-turn is the racket's flip (`half_period`: off the middle level
  the body makes a half-turn about an end axis): **each flip of the first top reverses the coupling the second top feels.**
* **Tops symmetric about the coupled axis** (`p = q`, `p' = q'`): `axisym_unique`: the third spins are constant and each top
  turns about its third axis at its own precession rate plus the coupling, `(r − p) L₃ + λ M₃`; **`axisym_controlled_halfTurn`**:
  the controlled half-turn holds exactly, whatever the moments: at `λ s t = π/2` the second top is half-turned exactly when the
  first top's third spin is `−s` instead of `s`. The free precession is a common turn of both branches, a free gate.

**What it teaches.** Unequal moments do not spoil the controlled half-turn when the tops are symmetric about the coupled axis:
their own precession only adds a turn that is the same in both branches. When the first top is a racket, its own flip reverses
its third spin and with it the sign of the coupling: the racket's flip is the control, applied by the racket to itself once each
half period.

**Not here.** The motion of two coupled rackets with all moments different: no closed form is claimed; only the conservation laws
and the two symmetries are proved for it. The timing of the flip against the coupling's quarter period.

**Triviality check.** `energy_const`, `casimir_const` are derivatives that cancel by `ring`; the symmetries are sign checks. The
content is `axisym_unique` (every motion, by `rot_unique`) and the branching of `axisym_controlled_halfTurn` at arbitrary moments.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinningTop.Qubit

open Real

/-- Two tops with inverse moments `p, q, r` and `p', q', r'`, coupled by `λ L₃ M₃`, in angular momentum. -/
structure CoupledU (p q r p' q' r' l : ℝ) (L₁ L₂ L₃ M₁ M₂ M₃ : ℝ → ℝ) : Prop where
  a1 : ∀ t, HasDerivAt L₁ ((r - q) * L₂ t * L₃ t + l * M₃ t * L₂ t) t
  a2 : ∀ t, HasDerivAt L₂ ((p - r) * L₃ t * L₁ t - l * M₃ t * L₁ t) t
  a3 : ∀ t, HasDerivAt L₃ ((q - p) * L₁ t * L₂ t) t
  b1 : ∀ t, HasDerivAt M₁ ((r' - q') * M₂ t * M₃ t + l * L₃ t * M₂ t) t
  b2 : ∀ t, HasDerivAt M₂ ((p' - r') * M₃ t * M₁ t - l * L₃ t * M₁ t) t
  b3 : ∀ t, HasDerivAt M₃ ((q' - p') * M₁ t * M₂ t) t

variable {p q r p' q' r' l : ℝ} {L₁ L₂ L₃ M₁ M₂ M₃ : ℝ → ℝ}

/-- **Uncoupled, these are the tree's Euler equations** of the two tops, with `L = I ω`. -/
theorem free_is_motion {a b c a' b' c' : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (hc' : c' ≠ 0) {x y z x' y' z' : ℝ → ℝ} (h : Motion a b c x y z) (h' : Motion a' b' c' x' y' z') :
    CoupledU a⁻¹ b⁻¹ c⁻¹ a'⁻¹ b'⁻¹ c'⁻¹ 0 (fun t => a * x t) (fun t => b * y t) (fun t => c * z t)
      (fun t => a' * x' t) (fun t => b' * y' t) (fun t => c' * z' t) := by
  refine ⟨fun t => ((h.first t).const_mul a).congr_deriv ?_, fun t => ((h.second t).const_mul b).congr_deriv ?_,
    fun t => ((h.third t).const_mul c).congr_deriv ?_, fun t => ((h'.first t).const_mul a').congr_deriv ?_,
    fun t => ((h'.second t).const_mul b').congr_deriv ?_, fun t => ((h'.third t).const_mul c').congr_deriv ?_⟩ <;>
    field_simp <;> ring

/-- The energy of the coupled tops. -/
def energyU (p q r p' q' r' l : ℝ) (L₁ L₂ L₃ M₁ M₂ M₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (p * L₁ t ^ 2 + q * L₂ t ^ 2 + r * L₃ t ^ 2 + p' * M₁ t ^ 2 + q' * M₂ t ^ 2 + r' * M₃ t ^ 2) / 2 + l * (L₃ t * M₃ t)

/-- **The energy, with the coupling, is conserved.** -/
theorem energy_const (h : CoupledU p q r p' q' r' l L₁ L₂ L₃ M₁ M₂ M₃) (t : ℝ) :
    energyU p q r p' q' r' l L₁ L₂ L₃ M₁ M₂ M₃ t = energyU p q r p' q' r' l L₁ L₂ L₃ M₁ M₂ M₃ 0 := by
  refine const_of_deriv_zero (fun s => ?_) t
  have e1 := ((h.a1 s).pow 2).const_mul p
  have e2 := ((h.a2 s).pow 2).const_mul q
  have e3 := ((h.a3 s).pow 2).const_mul r
  have e4 := ((h.b1 s).pow 2).const_mul p'
  have e5 := ((h.b2 s).pow 2).const_mul q'
  have e6 := ((h.b3 s).pow 2).const_mul r'
  have e7 := ((h.a3 s).mul (h.b3 s)).const_mul l
  have e := (((((((e1.add e2).add e3).add e4).add e5).add e6).div_const 2).add e7)
  exact e.congr_deriv (by norm_num <;> ring)

/-- **The size of each spin is conserved.** -/
theorem casimir_const (h : CoupledU p q r p' q' r' l L₁ L₂ L₃ M₁ M₂ M₃) (t : ℝ) :
    L₁ t ^ 2 + L₂ t ^ 2 + L₃ t ^ 2 = L₁ 0 ^ 2 + L₂ 0 ^ 2 + L₃ 0 ^ 2 ∧
      M₁ t ^ 2 + M₂ t ^ 2 + M₃ t ^ 2 = M₁ 0 ^ 2 + M₂ 0 ^ 2 + M₃ 0 ^ 2 := by
  constructor
  · refine const_of_deriv_zero (f := fun t => L₁ t ^ 2 + L₂ t ^ 2 + L₃ t ^ 2) (fun s => ?_) t
    exact ((((h.a1 s).pow 2).add ((h.a2 s).pow 2)).add ((h.a3 s).pow 2)).congr_deriv (by norm_num <;> ring)
  · refine const_of_deriv_zero (f := fun t => M₁ t ^ 2 + M₂ t ^ 2 + M₃ t ^ 2) (fun s => ?_) t
    exact ((((h.b1 s).pow 2).add ((h.b2 s).pow 2)).add ((h.b3 s).pow 2)).congr_deriv (by norm_num <;> ring)

/-- **The half-turn of the second top about the third axis takes motions to motions.** -/
theorem halfTurn_second (h : CoupledU p q r p' q' r' l L₁ L₂ L₃ M₁ M₂ M₃) :
    CoupledU p q r p' q' r' l L₁ L₂ L₃ (fun t => -M₁ t) (fun t => -M₂ t) M₃ :=
  ⟨fun t => (h.a1 t), fun t => (h.a2 t), fun t => (h.a3 t),
    fun t => (h.b1 t).neg.congr_deriv (by ring), fun t => (h.b2 t).neg.congr_deriv (by ring),
    fun t => (h.b3 t).congr_deriv (by ring)⟩

/-- **The first top's half-turn about its first axis reverses the coupling.** -/
theorem flip_reverses_coupling (h : CoupledU p q r p' q' r' l L₁ L₂ L₃ M₁ M₂ M₃) :
    CoupledU p q r p' q' r' (-l) L₁ (fun t => -L₂ t) (fun t => -L₃ t) M₁ M₂ M₃ :=
  ⟨fun t => (h.a1 t).congr_deriv (by ring), fun t => (h.a2 t).neg.congr_deriv (by ring),
    fun t => (h.a3 t).neg.congr_deriv (by ring), fun t => (h.b1 t).congr_deriv (by ring),
    fun t => (h.b2 t).congr_deriv (by ring), fun t => (h.b3 t)⟩

/-! ## Tops symmetric about the coupled axis -/

/-- **Symmetric about the coupled axis**: each top turns about its third axis at its precession rate plus the coupling, and that
is the only motion. -/
theorem axisym_unique (hp : p = q) (hp' : p' = q') (h : CoupledU p q r p' q' r' l L₁ L₂ L₃ M₁ M₂ M₃) (t : ℝ) :
    (L₁ t = rotX (L₁ 0) (L₂ 0) ((r - p) * L₃ 0 + l * M₃ 0) t ∧ L₂ t = rotY (L₁ 0) (L₂ 0) ((r - p) * L₃ 0 + l * M₃ 0) t ∧
      L₃ t = L₃ 0) ∧
    (M₁ t = rotX (M₁ 0) (M₂ 0) ((r' - p') * M₃ 0 + l * L₃ 0) t ∧ M₂ t = rotY (M₁ 0) (M₂ 0) ((r' - p') * M₃ 0 + l * L₃ 0) t ∧
      M₃ t = M₃ 0) := by
  subst hp hp'
  have hL := const_of_deriv_zero (fun s => (h.a3 s).congr_deriv (by ring))
  have hM := const_of_deriv_zero (fun s => (h.b3 s).congr_deriv (by ring))
  have A := rot_unique ((r - p) * L₃ 0 + l * M₃ 0)
    (fun s => (h.a1 s).congr_deriv (by rw [hL s, hM s]; ring)) (fun s => (h.a2 s).congr_deriv (by rw [hL s, hM s]; ring)) t
  have B := rot_unique ((r' - p') * M₃ 0 + l * L₃ 0)
    (fun s => (h.b1 s).congr_deriv (by rw [hL s, hM s]; ring)) (fun s => (h.b2 s).congr_deriv (by rw [hL s, hM s]; ring)) t
  exact ⟨⟨A.1, A.2, hL t⟩, B.1, B.2, hM t⟩

/-- **The controlled half-turn at any moments**, for tops symmetric about the coupled axis. -/
theorem axisym_controlled_halfTurn (hp : p = q) (hp' : p' = q') {s t : ℝ} (hlt : l * s * t = π / 2)
    {L₁ L₂ L₃ M₁ M₂ M₃ K₁ K₂ K₃ N₁ N₂ N₃ : ℝ → ℝ} (h₁ : CoupledU p q r p' q' r' l L₁ L₂ L₃ M₁ M₂ M₃)
    (h₂ : CoupledU p q r p' q' r' l K₁ K₂ K₃ N₁ N₂ N₃) (hs : L₃ 0 = s) (hS : K₃ 0 = -s)
    (e1 : N₁ 0 = M₁ 0) (e2 : N₂ 0 = M₂ 0) (e3 : N₃ 0 = M₃ 0) :
    N₁ t = -M₁ t ∧ N₂ t = -M₂ t ∧ N₃ t = M₃ t := by
  obtain ⟨-, b₁x, b₁y, b₁z⟩ := axisym_unique hp hp' h₁ t
  obtain ⟨-, b₂x, b₂y, b₂z⟩ := axisym_unique hp hp' h₂ t
  set α := (r' - p') * M₃ 0 with hα
  have w1 : (α + l * s) * t = α * t + π / 2 := by rw [add_mul, hlt]
  have w2 : (α + l * -s) * t = α * t - π / 2 := by
    rw [show (α + l * -s) * t = α * t - l * s * t by ring, hlt]
  rw [b₁x, b₂x, b₁y, b₂y, b₁z, b₂z, hs, hS, e1, e2, e3, ← hα]
  simp only [rotX, rotY, w1, w2, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  refine ⟨?_, ?_, ?_⟩ <;> (try trivial) <;> ring

end RH.SpinningTop.Qubit
