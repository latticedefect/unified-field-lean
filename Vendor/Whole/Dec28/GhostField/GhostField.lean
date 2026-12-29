import Vendor.Whole.Dec18.TurokCmHartnollMp.TurokRecent
import Vendor.Whole.Dec25.WeakCoupling.OnePrinciple

/-!
# Turok's φ⁴ field, its Ward identity, its Krein index and its Born rule

Tom, 2026-12-28: "where is turoks krien index, ward identity, born rule, and phi^4 feild here".

Bateman and Turok (arXiv:2607.00096, as read in `literature/papers/bateman2026ghostparity.md`; its text is not on disk) and Anderson, Bateman, Herzog and
Turok (arXiv:2608.12210) study the four-derivative scalar with action `−½ (□φ + λ(∂φ)²)²`. Behind it stands a two-derivative field with two components
`Ω, Υ` and a φ⁴ interaction, `L = ∂Ω·∂Υ + ½ λ² Ω² Υ²`. The tree had one line of algebra for each piece (`RH.TurokRecent.perfect_square_line`,
`ghost_swap`, `RH.SharedLink.host_curvature`) and the Born rule for one vector (`RH.GhostParity.ZeroHost.weakGhost_nonneg`). Here, on the paper's own objects:

* **φ⁴.** `complete_square`: up to a total divergence the φ⁴ density is a square in `Υ` minus `(□Ω/Ω)²/(2λ²)`; **`phi4_is_square`**: at the value of `Υ` its own
  equation gives, with `Ω = e^{λφ}/λ`, it is Turok's perfect square. `phi4_coupling`: in `T, X` with `Ω = T + X`, `Υ = T − X` it is `(T² − X²)²`, the O(1, 1) φ⁴
  model at the coupling `g = −3λ²`.
* **Ward identity.** The shift `φ ↦ φ + c` is the boost `Ω ↦ e^s Ω`, `Υ ↦ e^{−s} Υ` (`shift_is_boost`). `current_conserved`: its current `Ω∂Υ − Υ∂Ω` is conserved
  on the equations of motion. **`ward_quartic`**: of the five φ⁴ terms the boost allows only `Ω²Υ²`. **`ward_protects_square`**: so whatever factor `Z` the
  kinetic term and `g` the φ⁴ term pick up, integrating out `Υ` gives a perfect square again, with the one coupling moved to `λ/Z`.
* **Krein index.** `krein n` is the form `2 ∑ ΩᵢΥᵢ` of `n` modes. **`krein_index`**: a subspace on which it is negative has dimension at most `n`, and there is one of
  dimension `n`: one ghost for each mode. `kappa` exchanges `Ω` and `Υ` and makes the form positive (`krein_kappa_pos`).
* **Born rule.** `Prob(A) = tr(A†A)` with the Krein adjoint `A† = κ Aᴴ κ`. **`born_total`**: for a pseudo-unitary `S` the probabilities of a complete set of outcomes add
  up to the trace of the initial projection. **`born_ghost_even`**: for `A = κAκ` the probability is `tr(AᴴA) ≥ 0`. **`born_weak`**: also for `A = B + C` with `B` ghost-even
  and `C` null and orthogonal to `B`, Bateman and Turok's weak ghost symmetry. `born_negative`: without it a probability can be negative.

**Triviality check.** `phi4_is_square` is completing a square, `ward_quartic` compares powers of `e^s`, `krein_index` is linear algebra. They are the paper's steps at a point of
space or in finite dimension. What is not here: the path integral and its measure, the renormalisation constants themselves, and that the paper's projections satisfy weak ghost
symmetry.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GhostField

open Finset Matrix
open scoped ComplexOrder

/-! ## 1. The φ⁴ field behind the perfect square -/

/-- The φ⁴ density after one integration by parts: `−Υ □Ω + ½ λ² Ω² Υ²`, with `B` for `□Ω`. -/
def phi4 (lam Ω Υ B : ℝ) : ℝ := -(Υ * B) + 1 / 2 * lam ^ 2 * Ω ^ 2 * Υ ^ 2

/-- What the equation of motion of `Υ` gives: `Υ = □Ω/(λΩ)²`. -/
def shell (lam Ω B : ℝ) : ℝ := B / (lam * Ω) ^ 2

/-- **The φ⁴ density is a square in `Υ` minus `(□Ω/Ω)²/(2λ²)`.** -/
theorem complete_square {lam Ω : ℝ} (hl : lam ≠ 0) (hΩ : Ω ≠ 0) (Υ B : ℝ) :
    phi4 lam Ω Υ B = 1 / 2 * (lam * Ω) ^ 2 * (Υ - shell lam Ω B) ^ 2 - (B / Ω) ^ 2 / (2 * lam ^ 2) := by
  unfold phi4 shell
  field_simp
  ring

/-- So `Υ = □Ω/(λΩ)²` is where the density is least. -/
theorem shell_is_min {lam Ω : ℝ} (hl : lam ≠ 0) (hΩ : Ω ≠ 0) (Υ B : ℝ) :
    phi4 lam Ω (shell lam Ω B) B ≤ phi4 lam Ω Υ B ∧ (phi4 lam Ω Υ B = phi4 lam Ω (shell lam Ω B) B ↔ Υ = shell lam Ω B) := by
  rw [complete_square hl hΩ Υ, complete_square hl hΩ (shell lam Ω B), sub_self]
  have h : 0 < (lam * Ω) ^ 2 := by positivity
  constructor
  · nlinarith [mul_nonneg h.le (sq_nonneg (Υ - shell lam Ω B))]
  · constructor
    · intro h1
      have h2 : (lam * Ω) ^ 2 * (Υ - shell lam Ω B) ^ 2 = 0 := by linarith
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h2).resolve_left h.ne'))
    · rintro rfl; ring

/-- **The φ⁴ field is Turok's perfect square.** With `Ω = e^{λφ}/λ` and `□Ω` computed from the first and second derivatives of `φ` along the directions of space-time
(signs `ε`), the φ⁴ density at the value of `Υ` given by its own equation is `−½ (□φ + λ(∂φ)²)²`. -/
theorem phi4_is_square {ι : Type*} [Fintype ι] (ε d dd : ι → ℝ) {lam : ℝ} (hl : lam ≠ 0) (φ : ℝ) :
    phi4 lam (Real.exp (lam * φ) / lam)
        (shell lam (Real.exp (lam * φ) / lam) (∑ i, ε i * (Real.exp (lam * φ) * (dd i + lam * d i ^ 2))))
        (∑ i, ε i * (Real.exp (lam * φ) * (dd i + lam * d i ^ 2))) =
      -(1 / 2) * (∑ i, ε i * dd i + lam * ∑ i, ε i * d i ^ 2) ^ 2 := by
  have he : Real.exp (lam * φ) ≠ 0 := (Real.exp_pos _).ne'
  have hB : ∑ i, ε i * (Real.exp (lam * φ) * (dd i + lam * d i ^ 2)) = Real.exp (lam * φ) * (∑ i, ε i * dd i + lam * ∑ i, ε i * d i ^ 2) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [complete_square hl (div_ne_zero he hl), sub_self, hB]
  field_simp
  ring

/-- The second derivative of `Ω = e^{λφ}/λ` along a direction, as used in `phi4_is_square`. -/
theorem omega_second {lam d dd : ℝ} (hl : lam ≠ 0) {φ dφ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt φ (dφ t) t) (h2 : HasDerivAt dφ dd 0) (h0 : dφ 0 = d) :
    (∀ t, HasDerivAt (fun t => Real.exp (lam * φ t) / lam) (dφ t * Real.exp (lam * φ t)) t) ∧
      HasDerivAt (fun t => dφ t * Real.exp (lam * φ t)) (Real.exp (lam * φ 0) * (dd + lam * d ^ 2)) 0 := by
  constructor
  · intro t
    refine (((h1 t).const_mul lam).exp.div_const lam).congr_deriv ?_
    field_simp
  · refine (h2.fun_mul ((h1 0).const_mul lam).exp).congr_deriv ?_
    rw [h0]; ring

/-- **It is the O(1, 1) φ⁴ model.** In `T, X` with `Ω = T + X`, `Υ = T − X` the interaction is `½ λ² (T² − X²)²`, which is `−(g/6)(ΩΥ)²` at `g = −3λ²`. -/
theorem phi4_coupling (lam T X : ℝ) :
    1 / 2 * lam ^ 2 * (T + X) ^ 2 * (T - X) ^ 2 = 1 / 2 * lam ^ 2 * (T ^ 2 - X ^ 2) ^ 2 ∧
      1 / 2 * lam ^ 2 * (T + X) ^ 2 * (T - X) ^ 2 = -((-3 * lam ^ 2) / 6) * ((T + X) * (T - X)) ^ 2 := by
  constructor <;> ring

/-! ## 2. The Ward identity of the shift -/

/-- **The shift is a boost of the pair**: `φ ↦ φ + s/λ` multiplies `Ω = e^{λφ}/λ` by `e^s` and `Υ = e^{−λφ} W` by `e^{−s}`, `W = □φ + λ(∂φ)²` being unchanged. -/
theorem shift_is_boost {lam : ℝ} (hl : lam ≠ 0) (φ s W : ℝ) :
    Real.exp (lam * (φ + s / lam)) / lam = Real.exp s * (Real.exp (lam * φ) / lam) ∧
      Real.exp (-(lam * (φ + s / lam))) * W = Real.exp (-s) * (Real.exp (-(lam * φ)) * W) := by
  have h : lam * (φ + s / lam) = s + lam * φ := by field_simp; ring
  rw [h, neg_add, Real.exp_add, Real.exp_add]
  constructor <;> ring

/-- **The current of the shift is conserved.** With the equations of motion `□Ω = λ²Ω²Υ`, `□Υ = λ²ΩΥ²` the divergence `∑ εᵢ ∂ᵢ(Ω ∂ᵢΥ − Υ ∂ᵢΩ)` vanishes. `dO, dU` are the first
and `ddO, ddU` the second derivatives along the directions. -/
theorem current_conserved {ι : Type*} [Fintype ι] (ε : ι → ℝ) {lam : ℝ} {O U : ι → ℝ → ℝ} {dO dU : ι → ℝ → ℝ} {ddO ddU : ι → ℝ} {Ω Υ : ℝ}
    (hO : ∀ i, O i 0 = Ω) (hU : ∀ i, U i 0 = Υ) (h1 : ∀ i, HasDerivAt (O i) (dO i 0) 0) (h2 : ∀ i, HasDerivAt (U i) (dU i 0) 0)
    (h3 : ∀ i, HasDerivAt (dO i) (ddO i) 0) (h4 : ∀ i, HasDerivAt (dU i) (ddU i) 0)
    (eO : ∑ i, ε i * ddO i = lam ^ 2 * Ω ^ 2 * Υ) (eU : ∑ i, ε i * ddU i = lam ^ 2 * Ω * Υ ^ 2) :
    ∑ i, ε i * deriv (fun t => O i t * dU i t - U i t * dO i t) 0 = 0 := by
  have h : ∀ i, deriv (fun t => O i t * dU i t - U i t * dO i t) 0 = Ω * ddU i - Υ * ddO i := fun i => by
    rw [(((h1 i).fun_mul (h4 i)).fun_sub ((h2 i).fun_mul (h3 i))).deriv, hO, hU]; ring
  simp only [h]
  have e : ∑ i, ε i * (Ω * ddU i - Υ * ddO i) = Ω * ∑ i, ε i * ddU i - Υ * ∑ i, ε i * ddO i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, eO, eU]; ring

/-- **The Ward identity picks the φ⁴ term.** Of the quartic terms `c₀Υ⁴ + c₁ΩΥ³ + c₂Ω²Υ² + c₃Ω³Υ + c₄Ω⁴` the boost `(Ω, Υ) ↦ (e^sΩ, e^{−s}Υ)` leaves the sum alone exactly when only
`Ω²Υ²` is there. -/
theorem ward_quartic (c : Fin 5 → ℝ) :
    (∀ s Ω Υ : ℝ, ∑ j : Fin 5, c j * (Real.exp s * Ω) ^ (j : ℕ) * (Real.exp (-s) * Υ) ^ (4 - (j : ℕ)) =
        ∑ j : Fin 5, c j * Ω ^ (j : ℕ) * Υ ^ (4 - (j : ℕ))) ↔ c 0 = 0 ∧ c 1 = 0 ∧ c 3 = 0 ∧ c 4 = 0 := by
  constructor
  · intro h
    -- at `s = log 2` the boost is `(2Ω, Υ/2)`
    have h2 : ∀ Ω Υ : ℝ, c 0 * (Υ / 2) ^ 4 + c 1 * (2 * Ω) * (Υ / 2) ^ 3 + c 2 * (2 * Ω) ^ 2 * (Υ / 2) ^ 2 + c 3 * (2 * Ω) ^ 3 * (Υ / 2) + c 4 * (2 * Ω) ^ 4 =
        c 0 * Υ ^ 4 + c 1 * Ω * Υ ^ 3 + c 2 * Ω ^ 2 * Υ ^ 2 + c 3 * Ω ^ 3 * Υ + c 4 * Ω ^ 4 := fun Ω Υ => by
      have h3 := h (Real.log 2) Ω Υ
      rw [Real.exp_neg, Real.exp_log two_pos] at h3
      simp only [Fin.sum_univ_five] at h3
      norm_num at h3
      linear_combination h3
    have a := h2 0 1
    have b := h2 1 0
    have p := h2 1 1
    have q := h2 1 (-1)
    norm_num at a b p q
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · have r := h2 2 1
      norm_num at r
      linarith
    · have r := h2 2 1
      norm_num at r
      linarith
  · rintro ⟨h0, h1, h3, h4⟩ s Ω Υ
    have e : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [Fin.sum_univ_five, h0, h1, h3, h4]
    norm_num
    linear_combination (c 2 * Ω ^ 2 * Υ ^ 2 * (Real.exp s * Real.exp (-s) + 1)) * e

/-- **The Ward identity protects the square.** Let the kinetic term pick up a factor `Z` and the φ⁴ term keep a coupling `λ²`, the two terms the symmetry allows. Integrating out `Υ` with
`Ω = e^{μφ}`, `μ = λ/Z`, gives a perfect square again, `−½ (□φ + μ(∂φ)²)²`: the one coupling moves from `λ` to `λ/Z`. -/
theorem ward_protects_square {ι : Type*} [Fintype ι] (ε d dd : ι → ℝ) {lam Z : ℝ} (hl : lam ≠ 0) (hZ : Z ≠ 0) (φ : ℝ) :
    let μ := lam / Z
    let Ω := Real.exp (μ * φ)
    let B := ∑ i, ε i * (μ * Ω * (dd i + μ * d i ^ 2))
    phi4 lam Ω (shell lam Ω (Z * B)) (Z * B) = -(1 / 2) * (∑ i, ε i * dd i + μ * ∑ i, ε i * d i ^ 2) ^ 2 := by
  intro μ Ω B
  have he : Ω ≠ 0 := (Real.exp_pos _).ne'
  have hB : B = μ * Ω * (∑ i, ε i * dd i + μ * ∑ i, ε i * d i ^ 2) := by
    show ∑ i, ε i * (μ * Ω * (dd i + μ * d i ^ 2)) = _
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hZμ : Z * μ = lam := mul_div_cancel₀ _ hZ
  rw [complete_square hl he, sub_self, hB]
  generalize ∑ i, ε i * dd i + μ * ∑ i, ε i * d i ^ 2 = W
  rw [show Z * (μ * Ω * W) / Ω = Z * μ * W by field_simp, hZμ]
  field_simp
  ring

/-! ## 3. The Krein index -/

/-- The form of `n` modes of the pair `(Ω, Υ)`: `2 ∑ ΩᵢΥᵢ`, that is `2 ∑ (Tᵢ² − Xᵢ²)`. -/
def krein (n : ℕ) (u : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ := 2 * ∑ i, u.1 i * u.2 i

/-- The ghost parity: `Ω ↔ Υ`. -/
def kappa {n : ℕ} (u : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) := (u.2, u.1)

/-- Pairing with the ghost parity makes the form positive: `∑ Ωᵢ² + Υᵢ²`. -/
theorem krein_kappa_pos {n : ℕ} (u : (Fin n → ℝ) × (Fin n → ℝ)) (hu : u ≠ 0) : 0 < ∑ i, (u.1 i * (kappa u).2 i + u.2 i * (kappa u).1 i) := by
  have h : ∃ i, u.1 i ≠ 0 ∨ u.2 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2))
  obtain ⟨i, hi⟩ := h
  refine sum_pos' (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) ⟨i, mem_univ i, ?_⟩
  show 0 < u.1 i * u.1 i + u.2 i * u.2 i
  rcases hi with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (u.2 i)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (u.1 i)]

/-- **The Krein index of `n` modes is `n`**: a subspace on which the form is negative has dimension at most `n`, and the ghosts `Υ = −Ω` are one of dimension `n`. -/
theorem krein_index (n : ℕ) :
    (∀ N : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)), (∀ u ∈ N, u ≠ 0 → krein n u < 0) → Module.finrank ℝ N ≤ n) ∧
      ∃ N : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)), (∀ u ∈ N, u ≠ 0 → krein n u < 0) ∧ Module.finrank ℝ N = n := by
  -- the graphs of `±1`
  have hgr : ∀ f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), Module.finrank ℝ f.graph = n := fun f => by
    rw [(LinearEquiv.ofBijective ((LinearMap.id.prod f).codRestrict f.graph fun x => by simp)
      ⟨fun x y h => by simpa using congrArg (fun z => z.1.1) h, fun ⟨⟨x, y⟩, h⟩ => ⟨x, by
        have := (LinearMap.mem_graph_iff f _).1 h
        exact Subtype.ext (Prod.ext rfl this.symm)⟩⟩).symm.finrank_eq, Module.finrank_fin_fun]
  constructor
  · intro N hN
    set P := (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).graph with hP
    have hdis : N ⊓ P = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      by_contra h
      have h1 := hN u hu.1 h
      have h2 : u.2 = u.1 := (LinearMap.mem_graph_iff LinearMap.id _).1 hu.2
      unfold krein at h1
      rw [h2] at h1
      have h3 : 0 ≤ ∑ i, u.1 i * u.1 i := sum_nonneg fun i _ => mul_self_nonneg _
      linarith
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq N P
    rw [hdis, finrank_bot, add_zero, hgr] at h1
    have h2 := Submodule.finrank_le (N ⊔ P)
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h2
    omega
  · refine ⟨(-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).graph, fun u hu h => ?_, hgr _⟩
    have h2 : u.2 = -u.1 := (LinearMap.mem_graph_iff (-LinearMap.id) _).1 hu
    have h3 : ∃ i, u.1 i ≠ 0 := by
      by_contra h3
      push Not at h3
      have h4 : u.1 = 0 := funext h3
      exact h (Prod.ext h4 (by rw [h2, h4, neg_zero]; rfl))
    obtain ⟨i, hi⟩ := h3
    have h4 : 0 < ∑ i, u.1 i * u.1 i := sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, mem_univ i, mul_self_pos.2 hi⟩
    have h5 : krein n u = -(2 * ∑ i, u.1 i * u.1 i) := by
      unfold krein
      rw [h2, ← mul_neg, ← sum_neg_distrib]
      exact congrArg _ (sum_congr rfl fun i _ => by simp)
    rw [h5]; linarith

/-! ## 4. The Born rule -/

section Born

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : Matrix ι ι ℂ)

/-- The adjoint of the Krein space with ghost parity `κ`. -/
def dag (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := κ * Aᴴ * κ

/-- **Bateman and Turok's Born rule**: `Prob(A) = tr(A† A)`, with the Krein adjoint. -/
def prob (A : Matrix ι ι ℂ) : ℂ := (dag κ A * A).trace

/-- **The probabilities add up.** For a pseudo-unitary `S`, `S†S = 1`, a Krein projection `P` for the state before and a complete set of Krein projections `Q` after, the probabilities
`Prob(Q S P)` add up to `tr P`. -/
theorem born_total {o : Type*} [Fintype o] {S P : Matrix ι ι ℂ} {Q : o → Matrix ι ι ℂ} (hκ : κ * κ = 1) (hS : dag κ S * S = 1) (hP : dag κ P = P) (hPP : P * P = P)
    (hQ : ∀ i, dag κ (Q i) = Q i) (hQQ : ∀ i, Q i * Q i = Q i) (hsum : ∑ i, Q i = 1) : ∑ i, prob κ (Q i * S * P) = P.trace := by
  have hmul : ∀ A B : Matrix ι ι ℂ, dag κ (A * B) = dag κ B * dag κ A := fun A B => by
    unfold dag
    rw [conjTranspose_mul]
    calc κ * (Bᴴ * Aᴴ) * κ = κ * Bᴴ * (1 : Matrix ι ι ℂ) * Aᴴ * κ := by simp only [mul_one, Matrix.mul_assoc]
      _ = κ * Bᴴ * κ * (κ * Aᴴ * κ) := by rw [← hκ]; simp only [Matrix.mul_assoc]
  have h : ∀ i, prob κ (Q i * S * P) = (P * dag κ S * Q i * S * P).trace := fun i => by
    unfold prob
    rw [hmul, hmul, hP, hQ]
    congr 1
    calc P * (dag κ S * Q i) * (Q i * S * P) = P * dag κ S * (Q i * Q i) * S * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQQ]
  simp only [h]
  rw [← trace_sum]
  congr 1
  calc ∑ i, P * dag κ S * Q i * S * P = P * dag κ S * (∑ i, Q i) * S * P := by
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
    _ = P * (dag κ S * S) * P := by rw [hsum, Matrix.mul_one, Matrix.mul_assoc P]
    _ = P := by rw [hS, Matrix.mul_one, hPP]

/-- **A ghost-symmetric process has a probability**: if `κAκ = A` then `Prob(A) = tr(AᴴA) ≥ 0`. -/
theorem born_ghost_even {A : Matrix ι ι ℂ} (hκh : κᴴ = κ) (hA : κ * A * κ = A) :
    prob κ A = (Aᴴ * A).trace ∧ 0 ≤ (prob κ A).re := by
  have h : dag κ A = Aᴴ := by
    have := congrArg conjTranspose hA
    rwa [conjTranspose_mul, conjTranspose_mul, hκh, ← Matrix.mul_assoc] at this
  have h2 : prob κ A = (Aᴴ * A).trace := by rw [prob, h]
  refine ⟨h2, ?_⟩
  rw [h2]
  exact (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self A).trace_nonneg).1

/-- **Weak ghost symmetry is enough**: if `A = B + C` with `B` ghost-even and `C` null and orthogonal to `B`, then `Prob(A) = tr(BᴴB) ≥ 0`. -/
theorem born_weak {A B C : Matrix ι ι ℂ} (hκh : κᴴ = κ) (hA : A = B + C) (hB : κ * B * κ = B) (hC : prob κ C = 0)
    (hBC : (dag κ B * C).trace = 0) (hCB : (dag κ C * B).trace = 0) : prob κ A = (Bᴴ * B).trace ∧ 0 ≤ (prob κ A).re := by
  obtain ⟨h1, h2⟩ := born_ghost_even κ hκh hB
  have h3 : prob κ A = prob κ B := by
    have e : dag κ (B + C) = dag κ B + dag κ C := by unfold dag; rw [conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
    rw [hA, prob, e, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add, hBC, hCB]
    unfold prob at hC ⊢
    rw [hC]; ring
  rw [h3]
  exact ⟨h1, h2⟩

end Born

/-- **Without it a probability can be negative**: one mode, the transition from the even state to its ghost. -/
theorem born_negative : prob !![1, 0; 0, -1] !![0, 0; 1, 0] = -1 := by
  have h : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  unfold prob dag
  rw [h]
  simp [Matrix.trace_fin_two]

end RH.GhostField
