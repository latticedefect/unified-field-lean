import Vendor.Nov17.LatticeClasses

/-!
# Friction from hopping: streams that exchange quanta on a network have one slow mode, and its viscosity is the network's memory

**In plain words.** Put a quantum on every room of a network. In the room `i` it runs along a line with the speed `c v_i`, and at the rate `r` it takes one step of the walk to another room. The speeds balance: their weighted sum is zero.
On a large scale nothing runs: the density only spreads, and it spreads like a shear flow in a fluid. The viscosity is `c²/r` times the walk's **memory** of the speed: how much of `v` is still there after one hop, after two, and so on,
added up. A walk that forgets slowly is a thick fluid; a walk that forgets at once has `c²/r`; two streams that swap at every hop have half of that, and no walk has less.

* `Echo w v ψ`: `ψ` has mean zero and `ψ − Pψ = v`, so `ψ = v + Pv + P²v + …`. `exists_echo`: one and only one, if the network is in one piece (`Mixes`).
* `viscosity w r c v ψ = (c²/r) ⟨v, ψ⟩ / total`.
* **`viscosity_bounds`**: if one step shrinks everything of mean zero by `ρ < 1`, the viscosity is between `(c²/r)⟨v²⟩/(1 + ρ)` and `(c²/r)⟨v²⟩/(1 − ρ)`.
* **`viscosity_eigen`**: if the speed is an eigenfunction, `Pv = μv`, it is `(c²/r)⟨v²⟩/(1 − μ)`.
* **`viscosity_least`**: never below `(c²/2r)⟨v²⟩`, for any reversible walk.
* `Gas`: the kinetic equation `ε² ∂_t f_i + ε c v_i ∂_y f_i = r (P f − f)_i`.
* **`kinetic_limit`**: for every `ε ≠ 0` there is a solution that starts as `cos ky` in every room, and it is within `C |ε| (1 + t)` of `e^{−νk²t} cos ky`, with `ν` the viscosity, in every room and at every time.

**Triviality check.** The bound needs the two-sided estimate of a quadratic form (upper by Cauchy–Schwarz, lower by completing a square). The limit is a theorem about solutions of a system of `2n` equations: two terms of an expansion in
`ε` and an energy estimate in which the streaming drops out because it is skew. The constant is not put in: it is forced by the condition that the second term of the expansion exists.

**What is classical.** The expansion is Hilbert's and Chapman–Enskog's, the formula for the constant is that of Green and Kubo. The case of two streams is `Transport.slow_branch` and `shear_limit` of github.com/emad-ii/physics, whose
`viscosity` `c²/(2r)` is `viscosity_eigen` at `μ = −1`, `⟨v²⟩ = 1`; he solves two equations by formula. A network has no such formula, so the proof here is another one.

**What it is not.** The quanta do not meet each other: the equation is linear, and there is no pressure and no Navier–Stokes nonlinearity. The rate `r` and the speed `c` are free.

Used by name: `YangMills.Walk`, `ip`, `wsum`, `total`, `step`, `Contracts`, `loss` and their lemmas (`Vendor/Nov17/{WalkEntropy, LatticeClasses}.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.Friction

open Finset YangMills Filter Topology

variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-! ## 1. Small rules -/

theorem ip_comm (a b : ι → ℝ) : w.ip a b = w.ip b a := sum_congr rfl fun i _ => by rw [mul_comm (a i)]

theorem ip_lin (a b d : ι → ℝ) (s t : ℝ) : w.ip (fun i => s * a i + t * b i) d = s * w.ip a d + t * w.ip b d := by
  unfold Walk.ip; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem step_lin (a b : ι → ℝ) (s t : ℝ) (i : ι) : w.step (fun i => s * a i + t * b i) i = s * w.step a i + t * w.step b i := by
  unfold Walk.step; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem wsum_lin (a b : ι → ℝ) (s t : ℝ) : w.wsum (fun i => s * a i + t * b i) = s * w.wsum a + t * w.wsum b := by
  unfold Walk.wsum; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

/-- What one hop takes away from the square. -/
theorem loss_ip (u : ι → ℝ) : w.loss u = w.ip u u - w.ip u (w.step u) := by
  rw [w.loss_eq_vendored]; unfold Walk.ip; congr 1; exact sum_congr rfl fun i _ => by ring

theorem loss_nonneg (u : ι → ℝ) : 0 ≤ w.loss u :=
  mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (w.c_nonneg_vendored i j) (sq_nonneg _))

/-- One hop takes away at most twice the square. -/
theorem loss_le (u : ι → ℝ) : w.loss u ≤ 2 * w.ip u u := by
  have h : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, w.c i j * (u i + u j) ^ 2 :=
    mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (w.c_nonneg_vendored i j) (sq_nonneg _))
  have h1 : ∑ i, ∑ j, w.c i j * u i ^ 2 = w.ip u u := sum_congr rfl fun i _ => by rw [← sum_mul, w.sum_c_row_vendored]; ring
  have h2 : ∑ i, ∑ j, w.c i j * u j ^ 2 = w.ip u u := by
    rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← sum_mul, w.sum_c_col_vendored]; ring
  have e : (1 / 2 : ℝ) * ∑ i, ∑ j, w.c i j * (u i + u j) ^ 2 + w.loss u = 2 * w.ip u u := by
    have h3 : 2 * w.ip u u = ∑ i, ∑ j, w.c i j * u i ^ 2 + ∑ i, ∑ j, w.c i j * u j ^ 2 := by rw [h1, h2]; ring
    rw [h3, Walk.loss, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  linarith

theorem ip_eq_zero {u : ι → ℝ} (h : w.ip u u = 0) : u = 0 := by
  funext i
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (w.π_pos i).le (mul_self_nonneg (u i))).1 h i (mem_univ i)
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (w.π_pos i).ne')

/-! ## 2. The memory of a speed -/

/-- **The echo of `v`**: `ψ = v + Pv + P²v + …`, as the solution of mean zero of `ψ − Pψ = v`. -/
def Echo (v ψ : ι → ℝ) : Prop := w.wsum ψ = 0 ∧ ∀ i, ψ i - w.step ψ i = v i

/-- **The viscosity**: speed squared over the rate, times the mean of the speed with its echo. -/
def viscosity (r c : ℝ) (v ψ : ι → ℝ) : ℝ := c ^ 2 / r * (w.ip v ψ / w.total)

/-- **The network is in one piece**: only the constants lose nothing in a hop. -/
def Mixes : Prop := ∀ u, w.wsum u = 0 → w.loss u = 0 → u = 0

theorem mixes_of_contracts {κ : ℝ} (hκ : κ < 1) (hc : w.Contracts κ) : Mixes w := fun u hu h => by
  have hY := w.ip_self_nonneg_vendored u
  have h1 : w.ip u (w.step u) = w.ip u u := by rw [loss_ip] at h; linarith
  have h2 := w.ip_sq_le_vendored u (w.step u)
  rw [h1] at h2
  refine ip_eq_zero w (le_antisymm ?_ hY)
  by_contra hn
  have hp := not_le.1 hn
  nlinarith [mul_le_mul_of_nonneg_left (hc u hu) hY, mul_pos hp hp]

/-- **In a network in one piece every speed of mean zero has one echo.** -/
theorem exists_echo [Nonempty ι] (hm : Mixes w) {v : ι → ℝ} (hv : w.wsum v = 0) : ∃! ψ, Echo w v ψ := by
  have hT := w.total_pos_vendored
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun ψ i => ψ i - w.step ψ i + w.wsum ψ
      map_add' := fun a b => by
        have h1 := step_lin w a b 1 1; have h2 := wsum_lin w a b 1 1
        simp only [one_mul] at h1 h2
        funext i
        show a i + b i - w.step (fun i => a i + b i) i + w.wsum (fun i => a i + b i) = _
        rw [h1, h2]; simp only [Pi.add_apply]; ring
      map_smul' := fun s a => by
        have h1 := step_lin w a a s 0; have h2 := wsum_lin w a a s 0
        simp only [zero_mul, add_zero] at h1 h2
        funext i
        show s * a i - w.step (fun i => s * a i) i + w.wsum (fun i => s * a i) = _
        rw [h1, h2]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL : ∀ ψ i, L ψ i = ψ i - w.step ψ i + w.wsum ψ := fun _ _ => rfl
  have hs : ∀ ψ, w.wsum (L ψ) = w.wsum ψ * w.total := fun ψ => by
    have h1 := w.wsum_add_const_vendored (fun i => 1 * ψ i + (-1) * w.step ψ i) (w.wsum ψ)
    rw [wsum_lin, w.wsum_step_vendored] at h1
    have e : L ψ = fun i => 1 * ψ i + (-1) * w.step ψ i + w.wsum ψ := by funext i; rw [hL]; ring
    rw [e, h1]; ring
  have key : ∀ {u ψ : ι → ℝ}, w.wsum u = 0 → (L ψ = u ↔ Echo w u ψ) := fun {u ψ} hu => by
    constructor
    · intro h
      have h0 : w.wsum ψ = 0 := by
        have := hs ψ; rw [h, hu] at this
        exact (mul_eq_zero.1 this.symm).resolve_right hT.ne'
      exact ⟨h0, fun i => by rw [← h, hL, h0, add_zero]⟩
    · rintro ⟨h0, h1⟩; funext i; rw [hL, h0, add_zero, h1]
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ h
    have z : w.wsum (0 : ι → ℝ) = 0 := by simp [Walk.wsum]
    obtain ⟨h0, h1⟩ := (key z).1 h
    have h2 : w.step ψ = ψ := funext fun i => by have := h1 i; rw [Pi.zero_apply] at this; linarith
    exact hm ψ h0 (by rw [loss_ip, h2, sub_self])
  obtain ⟨ψ, hψ⟩ := (LinearMap.injective_iff_surjective.1 inj) v
  exact ⟨ψ, (key hv).1 hψ, fun χ hχ => inj (((key hv).2 hχ).trans hψ.symm)⟩

section bounds

variable {w} {v ψ : ι → ℝ}

theorem Echo.eq (h : Echo w v ψ) : v = fun i => 1 * ψ i + (-1) * w.step ψ i := funext fun i => by rw [← h.2 i]; ring

/-- The memory is the loss of the echo in one hop. -/
theorem Echo.loss (h : Echo w v ψ) : w.ip v ψ = w.loss ψ := by
  have h1 := ip_lin w ψ (w.step ψ) ψ 1 (-1)
  rw [← h.eq, ip_comm w (w.step ψ)] at h1
  rw [loss_ip, h1]; ring

/-- A lower bound from any bound on one hop. -/
theorem Echo.lower (h : Echo w v ψ) {s : ℝ} (hs : 0 < s) (hl : w.loss v ≤ s * w.ip v v) : w.ip v v / s ≤ w.ip v ψ := by
  obtain ⟨a, ha⟩ : ∃ a, a = -(1 / s) := ⟨_, rfl⟩
  have h1 := loss_nonneg w (fun i => 1 * ψ i + a * v i)
  have hP : w.step (fun i => 1 * ψ i + a * v i) = fun i => 1 * w.step ψ i + a * w.step v i := funext fun i => step_lin w _ _ _ _ i
  have h2 : w.ip v (w.step ψ) = w.ip v ψ - w.ip v v := by
    have := ip_lin w ψ (w.step ψ) v 1 (-1)
    rw [← h.eq, ip_comm w ψ, ip_comm w (w.step ψ)] at this; linarith
  have h3 : w.ip ψ (w.step v) = w.ip v ψ - w.ip v v := by rw [← w.ip_step_left_vendored, ip_comm, h2]
  have h4 : w.ip ψ ψ - w.ip ψ (w.step ψ) = w.ip v ψ := by rw [h.loss, loss_ip]
  have h5 : w.loss (fun i => 1 * ψ i + a * v i) = w.ip v ψ + 2 * a * w.ip v v + a ^ 2 * w.loss v := by
    rw [loss_ip, hP, ip_lin, ip_lin, ip_comm w ψ, ip_comm w v, ip_comm w ψ, ip_comm w v, ip_lin, ip_lin, ip_lin, ip_lin,
      ip_comm w (w.step ψ) ψ, ip_comm w (w.step ψ) v, h2, ip_comm w (w.step v) ψ, h3, ip_comm w (w.step v) v, ip_comm w ψ v, loss_ip]
    linear_combination h4
  rw [h5] at h1
  have h6 : a ^ 2 * w.loss v ≤ a ^ 2 * (s * w.ip v v) := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  have h7 : a ^ 2 * (s * w.ip v v) = w.ip v v / s := by rw [ha]; field_simp
  have h8 : 2 * a * w.ip v v = -2 * (w.ip v v / s) := by rw [ha]; ring
  rw [h7] at h6
  rw [h8] at h1
  linarith

theorem Echo.upper (h : Echo w v ψ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hc : w.Contracts (ρ ^ 2)) : w.ip v ψ ≤ w.ip v v / (1 - ρ) := by
  have hY := w.ip_self_nonneg_vendored ψ
  have hX := w.ip_self_nonneg_vendored v
  have h2 : w.ip ψ (w.step ψ) ≤ ρ * w.ip ψ ψ := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg hρ0 hY))
    calc w.ip ψ (w.step ψ) ^ 2 ≤ w.ip ψ ψ * w.ip (w.step ψ) (w.step ψ) := w.ip_sq_le_vendored _ _
      _ ≤ w.ip ψ ψ * (ρ ^ 2 * w.ip ψ ψ) := mul_le_mul_of_nonneg_left (hc ψ h.1) hY
      _ = _ := by ring
  have h3 : (1 - ρ) * w.ip ψ ψ ≤ w.ip v ψ := by rw [h.loss, loss_ip]; linarith
  have h4 := w.ip_sq_le_vendored v ψ
  have hp : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ hp]
  rcases (le_trans (mul_nonneg hp.le hY) h3).eq_or_lt with h5 | h5
  · rw [← h5, zero_mul]; exact hX
  · refine le_of_mul_le_mul_left ?_ h5
    nlinarith [mul_le_mul_of_nonneg_left h3 hX]

theorem loss_le_of_contracts {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hc : w.Contracts (ρ ^ 2)) (hv : w.wsum v = 0) : w.loss v ≤ (1 + ρ) * w.ip v v := by
  have hX := w.ip_self_nonneg_vendored v
  have h2 : |w.ip v (w.step v)| ≤ ρ * w.ip v v := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hρ0 hX)
    calc w.ip v (w.step v) ^ 2 ≤ w.ip v v * w.ip (w.step v) (w.step v) := w.ip_sq_le_vendored _ _
      _ ≤ w.ip v v * (ρ ^ 2 * w.ip v v) := mul_le_mul_of_nonneg_left (hc v hv) hX
      _ = _ := by ring
  rw [loss_ip]; linarith [(abs_le.1 h2).1]

theorem Echo.mean (h : Echo w v ψ) : w.wsum v = 0 := by
  rw [h.eq, wsum_lin, w.wsum_step_vendored]; ring

/-- The mean of `v²` over the rooms. -/
def meanSq (w : Walk ι) (v : ι → ℝ) : ℝ := w.ip v v / w.total

variable [Nonempty ι] {r c : ℝ}

/-- **The viscosity is pinned by how fast the walk forgets.** -/
theorem viscosity_bounds (h : Echo w v ψ) (hr : 0 < r) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hc : w.Contracts (ρ ^ 2)) :
    c ^ 2 / r * (meanSq w v / (1 + ρ)) ≤ viscosity w r c v ψ ∧ viscosity w r c v ψ ≤ c ^ 2 / r * (meanSq w v / (1 - ρ)) := by
  have hT := w.total_pos_vendored
  have h0 : 0 ≤ c ^ 2 / r := by positivity
  unfold viscosity meanSq
  rw [div_right_comm, div_right_comm _ _ (1 - ρ)]
  exact ⟨mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.lower (by linarith) (loss_le_of_contracts hρ0 hc h.mean)) hT.le) h0,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.upper hρ0 hρ hc) hT.le) h0⟩

/-- **No reversible walk has less than half of `c²/r`.** -/
theorem viscosity_least (h : Echo w v ψ) (hr : 0 < r) : c ^ 2 / (2 * r) * meanSq w v ≤ viscosity w r c v ψ := by
  have hT := w.total_pos_vendored
  have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.lower two_pos (loss_le w v)) hT.le) (show 0 ≤ c ^ 2 / r by positivity)
  refine le_trans (le_of_eq ?_) h1
  unfold meanSq; field_simp

omit [Nonempty ι] in
theorem echo_eigen (hv : w.wsum v = 0) {μ : ℝ} (hμ : μ ≠ 1) (he : ∀ i, w.step v i = μ * v i) : Echo w v fun i => v i / (1 - μ) := by
  have h1 : 1 - μ ≠ 0 := sub_ne_zero.2 hμ.symm
  have e : (fun i => v i / (1 - μ)) = fun i => 1 / (1 - μ) * v i + 0 * v i := by funext i; ring
  refine ⟨by rw [e, wsum_lin, hv]; ring, fun i => ?_⟩
  rw [e, step_lin, he]; field_simp; ring

omit [Nonempty ι] in
/-- **For an eigenfunction the walk's eigenvalue is the viscosity.** -/
theorem viscosity_eigen {μ : ℝ} (r c : ℝ) : viscosity w r c v (fun i => v i / (1 - μ)) = c ^ 2 / r * (meanSq w v / (1 - μ)) := by
  have e : w.ip v (fun i => v i / (1 - μ)) = w.ip v v / (1 - μ) := by
    unfold Walk.ip; rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [viscosity, meanSq, e, div_right_comm]

end bounds

/-! ## 3. The kinetic equation -/

/-- **The gas**: in the room `i` the quanta run with the speed `c v_i`, and at the rate `r` they hop. Times are measured in `1/ε²`, lengths in `1/ε`. -/
def Gas (r c ε : ℝ) (v : ι → ℝ) (f : ι → ℝ → ℝ → ℝ) : Prop :=
  ∀ i t y, ∃ p q, HasDerivAt (fun s => f i s y) p t ∧ HasDerivAt (f i t) q y ∧ ε ^ 2 * p + ε * c * v i * q = r * (w.step (fun j => f j t y) i - f i t y)

/-- The two amplitudes of a wave `a cos ky + b sin ky`, with a source. -/
structure Amp (r K ε : ℝ) (v : ι → ℝ) (σ τ : ℝ → ι → ℝ) (a b : ℝ → ι → ℝ) : Prop where
  da : ∀ t i, HasDerivAt (fun s => a s i) (-(r / ε ^ 2) * (a t i - w.step (a t) i) - K / ε * v i * b t i + σ t i) t
  db : ∀ t i, HasDerivAt (fun s => b s i) (-(r / ε ^ 2) * (b t i - w.step (b t) i) + K / ε * v i * a t i + τ t i) t

variable {w}

/-- The square of the two amplitudes. -/
def sq2 (w : Walk ι) (a b : ι → ℝ) : ℝ := w.ip a a + w.ip b b

theorem sq2_nonneg (a b : ι → ℝ) : 0 ≤ sq2 w a b := add_nonneg (w.ip_self_nonneg_vendored a) (w.ip_self_nonneg_vendored b)

theorem cs2 (a b s t : ι → ℝ) : w.ip a s + w.ip b t ≤ √(sq2 w a b) * √(sq2 w s t) := by
  have h1 := w.ip_sq_le_vendored a s
  have h2 := w.ip_sq_le_vendored b t
  have a0 := w.ip_self_nonneg_vendored a; have b0 := w.ip_self_nonneg_vendored b
  have s0 := w.ip_self_nonneg_vendored s; have t0 := w.ip_self_nonneg_vendored t
  rw [← Real.sqrt_mul (sq2_nonneg a b)]
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : 2 * (w.ip a s * w.ip b t) ≤ w.ip a a * w.ip t t + w.ip b b * w.ip s s := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    nlinarith [mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg a0 s0), sq_nonneg (w.ip a a * w.ip t t - w.ip b b * w.ip s s)]
  unfold sq2; nlinarith

/-- **The streaming does no work and the hops only take away**, so the amplitudes grow at most by their source. -/
theorem Amp.bound {r K ε : ℝ} {v : ι → ℝ} {σ τ a b : ℝ → ι → ℝ} (h : Amp w r K ε v σ τ a b) (hr : 0 ≤ r) {R : ℝ} (hR : ∀ t, 0 ≤ t → √(sq2 w (σ t) (τ t)) ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    √(sq2 w (a t) (b t)) ≤ √(sq2 w (a 0) (b 0)) + R * t := by
  have hR0 : 0 ≤ R := (Real.sqrt_nonneg _).trans (hR 0 le_rfl)
  have hN : ∀ t, HasDerivAt (fun s => sq2 w (a s) (b s)) (2 * (-(r / ε ^ 2) * (w.loss (a t) + w.loss (b t)) + (w.ip (a t) (σ t) + w.ip (b t) (τ t)))) t := fun t => by
    have h1 : HasDerivAt (fun s => sq2 w (a s) (b s)) (∑ i, w.π i * (2 * a t i * (-(r / ε ^ 2) * (a t i - w.step (a t) i) - K / ε * v i * b t i + σ t i)) +
        ∑ i, w.π i * (2 * b t i * (-(r / ε ^ 2) * (b t i - w.step (b t) i) + K / ε * v i * a t i + τ t i))) t := by
      refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ => ?_) (HasDerivAt.fun_sum fun i _ => ?_)
      · exact (((h.da t i).mul (h.da t i)).const_mul _).congr_deriv (by ring)
      · exact (((h.db t i).mul (h.db t i)).const_mul _).congr_deriv (by ring)
    refine h1.congr_deriv ?_
    rw [loss_ip, loss_ip]
    unfold Walk.ip
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hle : ∀ t, 0 ≤ t → 2 * (-(r / ε ^ 2) * (w.loss (a t) + w.loss (b t)) + (w.ip (a t) (σ t) + w.ip (b t) (τ t))) ≤ 2 * (√(sq2 w (a t) (b t)) * R) := fun t ht => by
    have h1 := cs2 (w := w) (a t) (b t) (σ t) (τ t)
    have h2 := mul_le_mul_of_nonneg_left (hR t ht) (Real.sqrt_nonneg (sq2 w (a t) (b t)))
    have h3 : 0 ≤ r / ε ^ 2 * (w.loss (a t) + w.loss (b t)) := mul_nonneg (by positivity) (add_nonneg (loss_nonneg w _) (loss_nonneg w _))
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hg : ∀ t, 0 < sq2 w (a t) (b t) + δ ^ 2 := fun t => by have := sq2_nonneg (w := w) (a t) (b t); positivity
  have hd := fun t => ((hN t).add_const (δ ^ 2)).sqrt (hg t).ne'
  have hB : ∀ s, HasDerivAt (fun s => √(sq2 w (a 0) (b 0) + δ ^ 2) + R * s) R s := fun s =>
    (((hasDerivAt_id' s).const_mul R).const_add (√(sq2 w (a 0) (b 0) + δ ^ 2))).congr_deriv (mul_one R)
  have key := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t) (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    (B := fun s => √(sq2 w (a 0) (b 0) + δ ^ 2) + R * s) (by simp) (fun s _ => (hB s).continuousAt.continuousWithinAt) (fun s _ => (hB s).hasDerivWithinAt) (fun s hs => by
      rw [div_le_iff₀ (by have := Real.sqrt_pos.2 (hg s); positivity)]
      have h1 : √(sq2 w (a s) (b s)) ≤ √(sq2 w (a s) (b s) + δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith [hle s hs.1, mul_le_mul_of_nonneg_right h1 hR0]) (Set.right_mem_Icc.2 ht)
  have h1 : √(sq2 w (a t) (b t)) ≤ √(sq2 w (a t) (b t) + δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √(sq2 w (a 0) (b 0) + δ ^ 2) ≤ √(sq2 w (a 0) (b 0)) + δ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (sq2_nonneg (w := w) (a 0) (b 0)), Real.sqrt_nonneg (sq2 w (a 0) (b 0))]
  beta_reduce at key
  linarith

/-- **The amplitudes exist for every start.** -/
theorem exists_amp (w : Walk ι) (r K ε : ℝ) (v a₀ b₀ : ι → ℝ) : ∃ a b : ℝ → ι → ℝ, Amp w r K ε v 0 0 a b ∧ a 0 = a₀ ∧ b 0 = b₀ := by
  let G : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
    { toFun := fun x => (fun i => -(r / ε ^ 2) * (x.1 i - w.step x.1 i) - K / ε * v i * x.2 i, fun i => -(r / ε ^ 2) * (x.2 i - w.step x.2 i) + K / ε * v i * x.1 i)
      map_add' := fun x y => by
        have h1 := step_lin w x.1 y.1 1 1; have h2 := step_lin w x.2 y.2 1 1
        simp only [one_mul] at h1 h2
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · show -(r / ε ^ 2) * (x.1 i + y.1 i - w.step (fun i => x.1 i + y.1 i) i) - K / ε * v i * (x.2 i + y.2 i) = _
          rw [h1]; simp only [Prod.fst_add, Pi.add_apply]; ring
        · show -(r / ε ^ 2) * (x.2 i + y.2 i - w.step (fun i => x.2 i + y.2 i) i) + K / ε * v i * (x.1 i + y.1 i) = _
          rw [h2]; simp only [Prod.snd_add, Pi.add_apply]; ring
      map_smul' := fun s x => by
        have h1 := step_lin w x.1 x.1 s 0; have h2 := step_lin w x.2 x.2 s 0
        simp only [zero_mul, add_zero] at h1 h2
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · show -(r / ε ^ 2) * (s * x.1 i - w.step (fun i => s * x.1 i) i) - K / ε * v i * (s * x.2 i) = _
          rw [h1]; simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · show -(r / ε ^ 2) * (s * x.2 i - w.step (fun i => s * x.2 i) i) + K / ε * v i * (s * x.1 i) = _
          rw [h2]; simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let A := LinearMap.toContinuousLinearMap G
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) (a₀, b₀)) (G (NormedSpace.exp (t • A) (a₀, b₀))) t := fun t =>
    ((hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t (a₀, b₀))).congr_deriv (by simp [A])
  refine ⟨fun t => (NormedSpace.exp (t • A) (a₀, b₀)).1, fun t => (NormedSpace.exp (t • A) (a₀, b₀)).2, ⟨fun t i => ?_, fun t i => ?_⟩, by simp, by simp⟩
  · have h1 := (hasDerivAt_pi.1 (hd t).fst) i
    exact h1.congr_deriv (by simp [G])
  · have h1 := (hasDerivAt_pi.1 (hd t).snd) i
    exact h1.congr_deriv (by simp [G])

/-- A wave with these amplitudes is a solution for the gas. -/
theorem Amp.gas {r c k ε : ℝ} {v : ι → ℝ} {a b : ℝ → ι → ℝ} (h : Amp w r (c * k) ε v 0 0 a b) (hε : ε ≠ 0) :
    Gas w r c ε v fun i t y => a t i * Real.cos (k * y) + b t i * Real.sin (k * y) := by
  intro i t y
  have hk : HasDerivAt (fun y => k * y) k y := by simpa using (hasDerivAt_id y).const_mul k
  refine ⟨_, _, ((h.da t i).mul_const _).add ((h.db t i).mul_const _), (hk.cos.const_mul _).add (hk.sin.const_mul _), ?_⟩
  have e : w.step (fun j => a t j * Real.cos (k * y) + b t j * Real.sin (k * y)) i = Real.cos (k * y) * w.step (a t) i + Real.sin (k * y) * w.step (b t) i := by
    rw [← step_lin]; congr 1; funext j; ring
  rw [e]
  simp only [Pi.zero_apply]
  field_simp
  ring

/-! ## 4. The limit -/

/-- **The amplitudes of the gas that starts the same in every room stay close to a decaying wave**, with the viscosity as the rate. -/
theorem amp_limit [Nonempty ι] (hm : Mixes w) {r c : ℝ} (hr : 0 < r) (k : ℝ) {v ψ : ι → ℝ} (hψ : Echo w v ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, ε ≠ 0 → |ε| ≤ 1 → ∀ a b : ℝ → ι → ℝ, Amp w r (c * k) ε v 0 0 a b → a 0 = (fun _ => 1) → b 0 = 0 → ∀ t, 0 ≤ t →
      √(sq2 w (fun i => a t i - Real.exp (-(viscosity w r c v ψ * k ^ 2 * t))) (b t)) ≤ C * |ε| * (1 + t) := by
  have hT := w.total_pos_vendored
  obtain ⟨K, hK⟩ : ∃ K, K = c * k := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = viscosity w r c v ψ * k ^ 2 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγ, viscosity, hψ.loss]; have := loss_nonneg w ψ; positivity
  -- the first term of the expansion
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ι → ℝ, b₁ = fun i => K / r * ψ i + 0 * ψ i := ⟨_, rfl⟩
  have e1 : ∀ i, r * (b₁ i - w.step b₁ i) = K * v i := fun i => by
    rw [hb₁, step_lin, ← hψ.2 i]; field_simp; ring
  -- the second exists for one decay rate only
  have hg : w.wsum (fun i => 1 / r * γ + (-(K / r)) * (v i * b₁ i)) = 0 := by
    have e : w.wsum (fun i => 1 / r * γ + (-(K / r)) * (v i * b₁ i)) = γ / r * w.total - K ^ 2 / r ^ 2 * w.ip v ψ := by
      unfold Walk.wsum Walk.total Walk.ip
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hb₁]; field_simp; ring
    rw [e, hγ, hK, viscosity]; field_simp; ring
  obtain ⟨a₂, ha₂, -⟩ := exists_echo w hm hg
  have e2 : ∀ i, r * (a₂ i - w.step a₂ i) + K * v i * b₁ i = γ := fun i => by
    rw [ha₂.2 i]; field_simp; ring
  obtain ⟨S, hS⟩ : ∃ S, S = √(sq2 w (fun i => γ * a₂ i) (fun i => γ * b₁ i + K * v i * a₂ i)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = √(sq2 w a₂ b₁) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := hB ▸ Real.sqrt_nonneg _
  -- scaling of the square
  have scale : ∀ (x y x' y' : ι → ℝ) (s : ℝ), 0 ≤ s → (∀ i, |x' i| ≤ s * |x i|) → (∀ i, |y' i| ≤ s * |y i|) → √(sq2 w x' y') ≤ s * √(sq2 w x y) := fun x y x' y' s hs hx hy => by
    rw [← Real.sqrt_sq hs, ← Real.sqrt_mul (sq_nonneg s)]
    refine Real.sqrt_le_sqrt ?_
    have aux : ∀ x x' : ι → ℝ, (∀ i, |x' i| ≤ s * |x i|) → w.ip x' x' ≤ s ^ 2 * w.ip x x := fun x x' hx => by
      unfold Walk.ip; rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h1 := mul_self_le_mul_self (abs_nonneg _) (hx i)
      rw [abs_mul_abs_self] at h1
      have h2 : s * |x i| * (s * |x i|) = s ^ 2 * (x i * x i) := by rw [← abs_mul_abs_self (x i)]; ring
      rw [h2] at h1
      nlinarith [mul_le_mul_of_nonneg_left h1 (w.π_pos i).le]
    unfold sq2; rw [mul_add]; exact add_le_add (aux x x' hx) (aux y y' hy)
  have tri : ∀ x y x' y' : ι → ℝ, √(sq2 w (fun i => x i + x' i) (fun i => y i + y' i)) ≤ √(sq2 w x y) + √(sq2 w x' y') := fun x y x' y' => by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 := cs2 (w := w) x y x' y'
    have h2 := Real.sq_sqrt (sq2_nonneg (w := w) x y)
    have h3 := Real.sq_sqrt (sq2_nonneg (w := w) x' y')
    have e : sq2 w (fun i => x i + x' i) (fun i => y i + y' i) = sq2 w x y + sq2 w x' y' + 2 * (w.ip x x' + w.ip y y') := by
      unfold sq2 Walk.ip
      simp only [mul_add, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]; nlinarith
  refine ⟨2 * B + S, by positivity, fun ε hε hε1 a b hab ha0 hb0 t ht => ?_⟩
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have hεsq : ε ^ 2 ≤ |ε| := by rw [← sq_abs]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => Real.exp (-(γ * t)) := ⟨_, rfl⟩
  have hE0 : ∀ t, 0 < E t := fun t => by rw [hE]; exact Real.exp_pos _
  have hE1 : ∀ t, 0 ≤ t → E t ≤ 1 := fun t ht => by rw [hE]; exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hγ0 ht])
  have dE : ∀ t, HasDerivAt E (-γ * E t) t := fun t => by
    have h1 : HasDerivAt (fun s => -(γ * s)) (-γ) t := ((hasDerivAt_id' t).const_mul γ).fun_neg.congr_deriv (by ring)
    rw [hE]; exact h1.exp.congr_deriv (by ring)
  rw [← hK] at hab
  -- the error solves the same equations with a small source
  have err : Amp w r K ε v (fun t i => E t * ε ^ 2 * (γ * a₂ i)) (fun t i => E t * ε * (γ * b₁ i + K * v i * a₂ i))
      (fun t i => a t i - E t * (1 + ε ^ 2 * a₂ i)) (fun t i => b t i - E t * (ε * b₁ i)) := by
    have s1 : ∀ t i, w.step (fun i => a t i - E t * (1 + ε ^ 2 * a₂ i)) i = w.step (a t) i - E t * (1 + ε ^ 2 * w.step a₂ i) := fun t i => by
      have h1 := w.step_add_const_vendored (fun i => 1 * a t i + (-(E t * ε ^ 2)) * a₂ i) (-E t) i
      rw [step_lin] at h1
      have e : (fun i => a t i - E t * (1 + ε ^ 2 * a₂ i)) = fun i => 1 * a t i + (-(E t * ε ^ 2)) * a₂ i + -E t := by funext i; ring
      rw [e, h1]; ring
    have s2 : ∀ t i, w.step (fun i => b t i - E t * (ε * b₁ i)) i = w.step (b t) i - E t * (ε * w.step b₁ i) := fun t i => by
      have e : (fun i => b t i - E t * (ε * b₁ i)) = fun i => 1 * b t i + (-(E t * ε)) * b₁ i := by funext i; ring
      rw [e, step_lin]; ring
    refine ⟨fun t i => ((hab.da t i).sub ((dE t).mul_const _)).congr_deriv ?_, fun t i => ((hab.db t i).sub ((dE t).mul_const _)).congr_deriv ?_⟩
    · rw [s1]; simp only [Pi.zero_apply]
      have h := e2 i
      field_simp
      linear_combination (-(E t) * ε ^ 2) * h
    · rw [s2]; simp only [Pi.zero_apply]
      have h := e1 i
      field_simp
      linear_combination (-(E t) * ε) * h
  have b1 := err.bound hr.le (R := |ε| * S) (fun t ht => by
    rw [hS]
    refine scale _ _ _ _ _ hε0 (fun i => ?_) fun i => ?_
    · rw [abs_mul, abs_mul, abs_of_pos (hE0 t), abs_of_nonneg (sq_nonneg ε)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith [hE1 t ht, hE0 t, sq_nonneg ε]
    · rw [abs_mul, abs_mul, abs_of_pos (hE0 t)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hE1 t ht, hE0 t]) (abs_nonneg _)) ht
  have b0 : √(sq2 w (fun i => a 0 i - E 0 * (1 + ε ^ 2 * a₂ i)) (fun i => b 0 i - E 0 * (ε * b₁ i))) ≤ |ε| * B := by
    rw [hB]
    have z : E 0 = 1 := by rw [hE]; simp
    refine scale _ _ _ _ _ hε0 (fun i => ?_) fun i => ?_
    · rw [ha0, z, show (1 : ℝ) - 1 * (1 + ε ^ 2 * a₂ i) = -(ε ^ 2 * a₂ i) by ring, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_right hεsq (abs_nonneg _)
    · rw [hb0, z, show (0 : ι → ℝ) i - 1 * (ε * b₁ i) = -(ε * b₁ i) by simp, abs_neg, abs_mul]
  have b2 : √(sq2 w (fun i => E t * (ε ^ 2 * a₂ i)) (fun i => E t * (ε * b₁ i))) ≤ |ε| * B := by
    rw [hB]
    refine scale _ _ _ _ _ hε0 (fun i => ?_) fun i => ?_
    · rw [← mul_assoc, abs_mul, abs_mul, abs_of_pos (hE0 t), abs_of_nonneg (sq_nonneg ε)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith [hE1 t ht, hE0 t, sq_nonneg ε]
    · rw [← mul_assoc, abs_mul, abs_mul, abs_of_pos (hE0 t)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hE1 t ht, hE0 t]) (abs_nonneg _)
  have b3 := tri (fun i => a t i - E t * (1 + ε ^ 2 * a₂ i)) (fun i => b t i - E t * (ε * b₁ i)) (fun i => E t * (ε ^ 2 * a₂ i)) (fun i => E t * (ε * b₁ i))
  have e3 : (fun i => a t i - E t * (1 + ε ^ 2 * a₂ i) + E t * (ε ^ 2 * a₂ i)) = fun i => a t i - Real.exp (-(viscosity w r c v ψ * k ^ 2 * t)) := by
    funext i; rw [← hγ, hE]; ring
  have e4 : (fun i => b t i - E t * (ε * b₁ i) + E t * (ε * b₁ i)) = b t := by funext i; ring
  rw [e3, e4] at b3
  have h1 : 0 ≤ |ε| * B := by positivity
  have h2 : 0 ≤ |ε| * S := by positivity
  calc _ ≤ |ε| * B + |ε| * S * t + |ε| * B := by linarith
    _ ≤ (2 * B + S) * |ε| * (1 + t) := by nlinarith [mul_nonneg h1 ht]

/-- The shear wave `e^{−νk²t} cos ky`. -/
def shear (ν k t y : ℝ) : ℝ := Real.exp (-(ν * k ^ 2 * t)) * Real.cos (k * y)

/-- **The kinetic limit on any network.** For every `ε ≠ 0` there is a solution of the gas that starts as `cos ky` in every room, and it is within `C |ε| (1 + t)` of the shear wave whose viscosity is the walk's memory of the speed. -/
theorem kinetic_limit [Nonempty ι] (hmix : Mixes w) {r c : ℝ} (hr : 0 < r) (k : ℝ) {v ψ : ι → ℝ} (hψ : Echo w v ψ) :
    ∃ f : ℝ → ι → ℝ → ℝ → ℝ, (∀ ε, ε ≠ 0 → Gas w r c ε v (f ε)) ∧ (∀ ε i y, f ε i 0 y = Real.cos (k * y)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ ε, ε ≠ 0 → |ε| ≤ 1 → ∀ i t y, 0 ≤ t → |f ε i t y - shear (viscosity w r c v ψ) k t y| ≤ C * |ε| * (1 + t)) ∧
      ∀ i t y, 0 ≤ t → Tendsto (fun ε => f ε i t y) (𝓝[≠] 0) (𝓝 (shear (viscosity w r c v ψ) k t y)) := by
  choose a b hab ha hb using fun ε => exists_amp w r (c * k) ε v (fun _ => 1) 0
  obtain ⟨C, hC, h⟩ := amp_limit hmix (c := c) hr k hψ
  have hm : ∀ i, 0 < 1 / √(w.π i) := fun i => one_div_pos.2 (Real.sqrt_pos.2 (w.π_pos i))
  have hs : ∀ i, 1 / √(w.π i) ≤ ∑ j, 1 / √(w.π j) := fun i => single_le_sum (f := fun j => 1 / √(w.π j)) (fun j _ => (hm j).le) (mem_univ i)
  have one : ∀ (x y : ι → ℝ) i, |x i| ≤ 1 / √(w.π i) * √(sq2 w x y) ∧ |y i| ≤ 1 / √(w.π i) * √(sq2 w x y) := fun x y i => by
    have hp := w.π_pos i
    have aux : ∀ x : ι → ℝ, w.π i * (x i * x i) ≤ w.ip x x := fun x => single_le_sum (f := fun i => w.π i * (x i * x i)) (fun j _ => mul_nonneg (w.π_pos j).le (mul_self_nonneg _)) (mem_univ i)
    have h3 : ∀ z N : ℝ, w.π i * (z * z) ≤ N → |z| ≤ 1 / √(w.π i) * √N := fun z N hz => by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hp), ← Real.sqrt_mul_self_eq_abs, ← Real.sqrt_mul (mul_self_nonneg z)]
      exact Real.sqrt_le_sqrt (by linarith)
    exact ⟨h3 _ _ ((aux x).trans (le_add_of_nonneg_right (w.ip_self_nonneg_vendored y))), h3 _ _ ((aux y).trans (le_add_of_nonneg_left (w.ip_self_nonneg_vendored x)))⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ j, 1 / √(w.π j) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ sum_nonneg fun j _ => (hm j).le
  have main : ∀ ε, ε ≠ 0 → |ε| ≤ 1 → ∀ i t y, 0 ≤ t → |a ε t i * Real.cos (k * y) + b ε t i * Real.sin (k * y) - shear (viscosity w r c v ψ) k t y| ≤ 2 * D * C * |ε| * (1 + t) := fun ε h0 h1 i t y ht => by
    have h2 := h ε h0 h1 (a ε) (b ε) (hab ε) (ha ε) (hb ε) t ht
    obtain ⟨p, q⟩ := one (fun i => a ε t i - Real.exp (-(viscosity w r c v ψ * k ^ 2 * t))) (b ε t) i
    have h3 := mul_le_mul (hs i) h2 (Real.sqrt_nonneg _) (by rw [← hD]; exact hD0)
    rw [← hD] at h3
    have e : a ε t i * Real.cos (k * y) + b ε t i * Real.sin (k * y) - shear (viscosity w r c v ψ) k t y =
        (a ε t i - Real.exp (-(viscosity w r c v ψ * k ^ 2 * t))) * Real.cos (k * y) + b ε t i * Real.sin (k * y) := by unfold shear; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h4 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * y)) (abs_nonneg (a ε t i - Real.exp (-(viscosity w r c v ψ * k ^ 2 * t))))
    have h5 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * y)) (abs_nonneg (b ε t i))
    beta_reduce at p
    linarith
  refine ⟨fun ε i t y => a ε t i * Real.cos (k * y) + b ε t i * Real.sin (k * y), fun ε h0 => (hab ε).gas h0, fun ε i y => by simp [ha, hb], ⟨2 * D * C, by positivity, main⟩, fun i t y ht => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun ε : ℝ => 2 * D * C * |ε| * (1 + t)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => 2 * D * C * |ε| * (1 + t) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  have h2 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
    have := Metric.mem_ball.1 hε
    rw [Real.dist_0_eq_abs] at this; exact this.le
  filter_upwards [h2, self_mem_nhdsWithin] with ε h3 h4
  exact main ε h4 h3 i t y ht

/-- The shear wave solves the equation of a shear flow: `∂_t u = ν ∂_y² u`. -/
theorem shear_flow (ν k t y : ℝ) : HasDerivAt (fun s => shear ν k s y) (ν * deriv (deriv (shear ν k t)) y) t := by
  have hk : ∀ y, HasDerivAt (fun y => k * y) k y := fun y => by simpa using (hasDerivAt_id y).const_mul k
  have d1 : deriv (shear ν k t) = fun y => Real.exp (-(ν * k ^ 2 * t)) * (-Real.sin (k * y) * k) := funext fun y => ((hk y).cos.const_mul _).deriv
  have d2 : deriv (deriv (shear ν k t)) y = Real.exp (-(ν * k ^ 2 * t)) * (-(Real.cos (k * y) * k) * k) := by
    rw [d1]; exact (((hk y).sin.neg.mul_const k).const_mul _).deriv
  have h1 : HasDerivAt (fun s => -(ν * k ^ 2 * s)) (-(ν * k ^ 2)) t := ((hasDerivAt_id' t).const_mul (ν * k ^ 2)).fun_neg.congr_deriv (by ring)
  rw [d2]
  exact (h1.exp.mul_const _).congr_deriv (by ring)

end RH.Friction

#print axioms RH.Friction.exists_echo
#print axioms RH.Friction.viscosity_bounds
#print axioms RH.Friction.viscosity_least
#print axioms RH.Friction.viscosity_eigen
#print axioms RH.Friction.kinetic_limit
#print axioms RH.Friction.shear_flow
