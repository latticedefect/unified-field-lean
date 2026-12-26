import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Vacuum

/-!
# The Ricci flow of the closed universe is Halphen's system, and Halphen's system is Ramanujan's

Tom, 2026-12-25: "and then chase this there is a lot here".

For the closed universe with the sides `e^{bᵢ}` let `p, q, r` be the products `e^{2(b₁+b₂)}, e^{2(b₂+b₀)}, e^{2(b₀+b₁)}`, the squares of the areas
of its three faces. The Ricci flow in the time of the billiard is `bᵢ' = wallForce b i` (`ClosedUniverse.still_gauge_iff`).

* **`halphen_of_force`**, **`force_of_halphen`**: that is the Darboux–Halphen system `p' = 2(qr − pq − pr)` and its cyclic images (known:
  F. Bourliot, J. Estes, P. M. Petropoulos, Ph. Spindel, arXiv:0906.4558).
* **`ramanujan_of_halphen`**: with `e₂ = −8(p + q + r)`, `e₄ = 32 Σ(p − q)²`, `e₆ = 256 (p + q − 2r)(q + r − 2p)(r + p − 2q)` it gives Ramanujan's
  three identities `e₂' = (e₂² − e₄)/12`, `e₄' = (e₂e₄ − e₆)/3`, `e₆' = (e₂e₆ − e₄²)/2`; with `δ = (32 (p − q)(q − r)(r − p))²`,
  `δ' = e₂ δ` and `e₄³ − e₆² = 1728 δ`.
* `e4_eq_zero_iff`: `e₄ = 0` exactly for the round universe. `delta_eq_zero_iff`: `δ = 0` exactly when two sides are equal. So `E₄` is the
  unevenness of a universe and `Δ` says whether it has an axis.
* **`mobius_halphen`**: a solution moved by a Möbius map of the time, with `c/(2(ct + d))` added to each function, is a solution. The added
  function is itself the round universe (`round_halphen`): the term that keeps `E₂` from being modular is a round universe.

**Triviality check.** All are identities checked by the kernel; the first three are classical. What the tree gains is that they sit on
its own metric and its own `wallForce`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open RH.GravityLaw.BianchiNine
open Real (exp log)

/-- Halphen's system at the time `t`. -/
def Halphen (p q r : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt p (2 * (q t * r t - p t * q t - p t * r t)) t ∧ HasDerivAt q (2 * (r t * p t - q t * r t - q t * p t)) t ∧
    HasDerivAt r (2 * (p t * q t - r t * p t - r t * q t)) t

/-! ## 1. The faces of the universe -/

/-- The square of the area of the face across from the side `i`. -/
def face (c : Fin 3 → ℝ) (i : Fin 3) : ℝ := exp (2 * c (i + 1)) * exp (2 * c (i + 2))

/-- **The Ricci flow of the closed universe is Halphen's system on its faces.** -/
theorem halphen_of_force {c : ℝ → Fin 3 → ℝ} {t : ℝ} (h : ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) :
    Halphen (fun s => face (c s) 0) (fun s => face (c s) 1) (fun s => face (c s) 2) t := by
  have hA : ∀ i, HasDerivAt (fun s => exp (2 * c s i)) (exp (2 * c t i) * (2 * wallForce (c t) i)) t := fun i =>
    ((h i).const_mul 2).exp
  refine ⟨((hA 1).fun_mul (hA 2)).congr_deriv ?_, ((hA 2).fun_mul (hA 0)).congr_deriv ?_,
    ((hA 0).fun_mul (hA 1)).congr_deriv ?_⟩ <;>
  · simp only [wallForce_zero, wallForce_one, wallForce_two, face]
    show _ = 2 * _
    simp only [Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    ring

/-- The universe with the faces `p, q, r`. -/
def ofFaces (p q r : ℝ) : Fin 3 → ℝ :=
  ![(log q + log r - log p) / 4, (log r + log p - log q) / 4, (log p + log q - log r) / 4]

theorem face_ofFaces {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    face (ofFaces p q r) 0 = p ∧ face (ofFaces p q r) 1 = q ∧ face (ofFaces p q r) 2 = r := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold face <;> rw [← Real.exp_add]
  · conv_rhs => rw [← Real.exp_log hp]
    congr 1
    show 2 * ((log r + log p - log q) / 4) + 2 * ((log p + log q - log r) / 4) = log p
    ring
  · conv_rhs => rw [← Real.exp_log hq]
    congr 1
    show 2 * ((log p + log q - log r) / 4) + 2 * ((log q + log r - log p) / 4) = log q
    ring
  · conv_rhs => rw [← Real.exp_log hr]
    congr 1
    show 2 * ((log q + log r - log p) / 4) + 2 * ((log r + log p - log q) / 4) = log r
    ring

/-- **A positive solution of Halphen's system is a closed universe under the Ricci flow.** -/
theorem force_of_halphen {p q r : ℝ → ℝ} {t : ℝ} (hp : 0 < p t) (hq : 0 < q t) (hr : 0 < r t) (h : Halphen p q r t) (i : Fin 3) :
    HasDerivAt (fun s => ofFaces (p s) (q s) (r s) i) (wallForce (ofFaces (p t) (q t) (r t)) i) t := by
  obtain ⟨h1, h2, h3⟩ := h
  have l1 := h1.log hp.ne'
  have l2 := h2.log hq.ne'
  have l3 := h3.log hr.ne'
  have sq : ∀ a b d : ℝ, 0 < a → 0 < b → 0 < d → exp (2 * ((log a + log b - log d) / 4)) ^ 2 = a * b / d := by
    intro a b d ha hb hd
    rw [← Real.exp_nat_mul, ← Real.exp_log (div_pos (mul_pos ha hb) hd), Real.log_div (mul_pos ha hb).ne' hd.ne',
      Real.log_mul ha.ne' hb.ne']
    congr 1
    push_cast
    ring
  obtain ⟨f0, f1, f2⟩ := face_ofFaces hp hq hr
  have g0 : exp (2 * ofFaces (p t) (q t) (r t) 1) * exp (2 * ofFaces (p t) (q t) (r t) 2) = p t := f0
  have g1 : exp (2 * ofFaces (p t) (q t) (r t) 2) * exp (2 * ofFaces (p t) (q t) (r t) 0) = q t := f1
  have g2 : exp (2 * ofFaces (p t) (q t) (r t) 0) * exp (2 * ofFaces (p t) (q t) (r t) 1) = r t := f2
  have s0 : exp (2 * ofFaces (p t) (q t) (r t) 0) ^ 2 = q t * r t / p t := sq _ _ _ hq hr hp
  have s1 : exp (2 * ofFaces (p t) (q t) (r t) 1) ^ 2 = r t * p t / q t := sq _ _ _ hr hp hq
  have s2 : exp (2 * ofFaces (p t) (q t) (r t) 2) ^ 2 = p t * q t / r t := sq _ _ _ hp hq hr
  have hp' := hp.ne'
  have hq' := hq.ne'
  have hr' := hr.ne'
  fin_cases i
  · refine (((l2.add l3).sub l1).div_const 4).congr_deriv ?_
    show _ = wallForce _ 0
    rw [wallForce_zero]
    have : (exp (2 * ofFaces (p t) (q t) (r t) 1) - exp (2 * ofFaces (p t) (q t) (r t) 2)) ^ 2 =
        r t * p t / q t + p t * q t / r t - 2 * p t := by linear_combination s1 + s2 - 2 * g0
    rw [this, s0]
    field_simp
    ring
  · refine (((l3.add l1).sub l2).div_const 4).congr_deriv ?_
    show _ = wallForce _ 1
    rw [wallForce_one]
    have : (exp (2 * ofFaces (p t) (q t) (r t) 2) - exp (2 * ofFaces (p t) (q t) (r t) 0)) ^ 2 =
        p t * q t / r t + q t * r t / p t - 2 * q t := by linear_combination s2 + s0 - 2 * g1
    rw [this, s1]
    field_simp
    ring
  · refine (((l1.add l2).sub l3).div_const 4).congr_deriv ?_
    show _ = wallForce _ 2
    rw [wallForce_two]
    have : (exp (2 * ofFaces (p t) (q t) (r t) 0) - exp (2 * ofFaces (p t) (q t) (r t) 1)) ^ 2 =
        q t * r t / p t + r t * p t / q t - 2 * r t := by linear_combination s0 + s1 - 2 * g2
    rw [this, s2]
    field_simp
    ring

/-! ## 2. Ramanujan's identities -/

def e2 (p q r : ℝ) : ℝ := -8 * (p + q + r)
def e4 (p q r : ℝ) : ℝ := 32 * ((p - q) ^ 2 + (q - r) ^ 2 + (r - p) ^ 2)
def e6 (p q r : ℝ) : ℝ := 256 * ((p + q - 2 * r) * (q + r - 2 * p) * (r + p - 2 * q))
def delta (p q r : ℝ) : ℝ := (32 * ((p - q) * (q - r) * (r - p))) ^ 2

theorem e4_cube_sub (p q r : ℝ) : e4 p q r ^ 3 - e6 p q r ^ 2 = 1728 * delta p q r := by
  unfold e4 e6 delta; ring

/-- **Ramanujan's identities hold on every closed universe under the Ricci flow.** -/
theorem ramanujan_of_halphen {p q r : ℝ → ℝ} {t : ℝ} (h : Halphen p q r t) :
    HasDerivAt (fun s => e2 (p s) (q s) (r s)) ((e2 (p t) (q t) (r t) ^ 2 - e4 (p t) (q t) (r t)) / 12) t ∧
    HasDerivAt (fun s => e4 (p s) (q s) (r s))
      ((e2 (p t) (q t) (r t) * e4 (p t) (q t) (r t) - e6 (p t) (q t) (r t)) / 3) t ∧
    HasDerivAt (fun s => e6 (p s) (q s) (r s))
      ((e2 (p t) (q t) (r t) * e6 (p t) (q t) (r t) - e4 (p t) (q t) (r t) ^ 2) / 2) t ∧
    HasDerivAt (fun s => delta (p s) (q s) (r s)) (e2 (p t) (q t) (r t) * delta (p t) (q t) (r t)) t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(((h1.fun_add h2).fun_add h3).const_mul (-8)).congr_deriv ?_,
    (((((h1.fun_sub h2).fun_pow 2).fun_add ((h2.fun_sub h3).fun_pow 2)).fun_add ((h3.fun_sub h1).fun_pow 2)).const_mul 32).congr_deriv ?_,
    (((((h1.fun_add h2).fun_sub (h3.const_mul 2)).fun_mul ((h2.fun_add h3).fun_sub (h1.const_mul 2))).fun_mul
      ((h3.fun_add h1).fun_sub (h2.const_mul 2))).const_mul 256).congr_deriv ?_,
    ((((h1.fun_sub h2).fun_mul (h2.fun_sub h3)).fun_mul (h3.fun_sub h1)).const_mul 32).fun_pow 2 |>.congr_deriv ?_⟩ <;>
  · simp only [e2, e4, e6, delta]
    push_cast
    ring

/-- **`e₄` is the unevenness**: it vanishes exactly on the round universe. -/
theorem e4_eq_zero_iff (p q r : ℝ) : e4 p q r = 0 ↔ p = q ∧ q = r := by
  unfold e4
  constructor
  · intro h
    have h1 := sq_nonneg (p - q)
    have h2 := sq_nonneg (q - r)
    have h3 := sq_nonneg (r - p)
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)), sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- **`δ` vanishes exactly when two sides are equal**, when the universe has an axis. -/
theorem delta_eq_zero_iff (p q r : ℝ) : delta p q r = 0 ↔ p = q ∨ q = r ∨ r = p := by
  unfold delta
  rw [pow_eq_zero_iff two_ne_zero, mul_eq_zero, or_iff_right (by norm_num : (32 : ℝ) ≠ 0), mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero, or_assoc]

/-! ## 3. Möbius maps of the time -/

/-- The round universe: `c/(2(ct + d))` three times. -/
theorem round_halphen {c d t : ℝ} (h : c * t + d ≠ 0) :
    Halphen (fun s => c / (2 * (c * s + d))) (fun s => c / (2 * (c * s + d))) (fun s => c / (2 * (c * s + d))) t := by
  have h1 : HasDerivAt (fun s => c / (2 * (c * s + d))) (2 * (c / (2 * (c * t + d)) * (c / (2 * (c * t + d))) -
      c / (2 * (c * t + d)) * (c / (2 * (c * t + d))) - c / (2 * (c * t + d)) * (c / (2 * (c * t + d))))) t := by
    have h2 : HasDerivAt (fun s : ℝ => 2 * (c * s + d)) (2 * (c * 1)) t := (((hasDerivAt_id' t).const_mul c).add_const d).const_mul 2
    refine ((hasDerivAt_const t c).fun_div h2 (mul_ne_zero two_ne_zero h)).congr_deriv ?_
    field_simp
    ring
  exact ⟨h1, h1, h1⟩

/-- **Halphen's system is carried by the Möbius maps of the time**, with a round universe added. -/
theorem mobius_halphen {p q r : ℝ → ℝ} {a b c d t : ℝ} (h0 : c * t + d ≠ 0) (h : Halphen p q r ((a * t + b) / (c * t + d))) :
    Halphen (fun s => (a * d - b * c) / (c * s + d) ^ 2 * p ((a * s + b) / (c * s + d)) + c / (2 * (c * s + d)))
      (fun s => (a * d - b * c) / (c * s + d) ^ 2 * q ((a * s + b) / (c * s + d)) + c / (2 * (c * s + d)))
      (fun s => (a * d - b * c) / (c * s + d) ^ 2 * r ((a * s + b) / (c * s + d)) + c / (2 * (c * s + d))) t := by
  have hl : HasDerivAt (fun s : ℝ => c * s + d) (c * 1) t := ((hasDerivAt_id' t).const_mul c).add_const d
  have hm : HasDerivAt (fun s : ℝ => (a * s + b) / (c * s + d)) ((a * d - b * c) / (c * t + d) ^ 2) t := by
    refine ((((hasDerivAt_id' t).const_mul a).add_const b).fun_div hl h0).congr_deriv ?_
    field_simp
    ring
  have hw : HasDerivAt (fun s : ℝ => (a * d - b * c) / (c * s + d) ^ 2) (-2 * c * (a * d - b * c) / (c * t + d) ^ 3) t := by
    refine ((hasDerivAt_const t (a * d - b * c)).fun_div (hl.fun_pow 2) (pow_ne_zero 2 h0)).congr_deriv ?_
    field_simp
    push_cast
    ring
  have hr := (round_halphen h0).1
  have key : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' ((a * t + b) / (c * t + d)) →
      HasDerivAt (fun s => (a * d - b * c) / (c * s + d) ^ 2 * f ((a * s + b) / (c * s + d)) + c / (2 * (c * s + d)))
        (-2 * c * (a * d - b * c) / (c * t + d) ^ 3 * f ((a * t + b) / (c * t + d)) + (a * d - b * c) / (c * t + d) ^ 2 *
          (f' * ((a * d - b * c) / (c * t + d) ^ 2)) - c ^ 2 / (2 * (c * t + d) ^ 2)) t := fun hf => by
    refine ((hw.fun_mul (hf.comp t hm)).fun_add hr).congr_deriv ?_
    simp only [Function.comp]
    field_simp
    ring
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(key h1).congr_deriv ?_, (key h2).congr_deriv ?_, (key h3).congr_deriv ?_⟩ <;>
  · beta_reduce
    generalize p ((a * t + b) / (c * t + d)) = P
    generalize q ((a * t + b) / (c * t + d)) = Q
    generalize r ((a * t + b) / (c * t + d)) = R
    generalize a * d - b * c = D
    field_simp
    ring

end RH.HalphenFlow

#print axioms RH.HalphenFlow.halphen_of_force
#print axioms RH.HalphenFlow.force_of_halphen
#print axioms RH.HalphenFlow.ramanujan_of_halphen
#print axioms RH.HalphenFlow.e4_eq_zero_iff
#print axioms RH.HalphenFlow.delta_eq_zero_iff
#print axioms RH.HalphenFlow.mobius_halphen
