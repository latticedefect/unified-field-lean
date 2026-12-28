import Mathlib

/-!
# The algebra of the count

Tom, 2026-12-27: "Prove the count. All of it in Lean for even D, on horizonFn and kap; the flow link stays cited".

`form r a κ m j` is the second derivative of the free energy of a hole with the spins `a` at the horizon `r` with the surface gravity `κ`, in the direction `m` of the mass and `j` of the angular momenta (`Second.lean`), up to the factor `1/μ`. Here it is taken apart, for `κ r + ½ = ∑ r²/(r² + aᵢ²)`.

* **`form_split`**: the direction of a change of size, `((2n-1), 2n a)`, has the value `-n(2n-1)`, and it is orthogonal to every change of the spins at fixed mass.
* **`form_apart`**: spins of a block of planes with the same spin `b`, pulled apart at fixed sum: `(r² - b²)/(r² + b²)² ∑ xᵢ²`.
* `form_equal`: all spins equal: that, and a positive multiple of the square of the sum. `form_one`: one spin.
* **`sigNeg_split`**: the number of negative directions of a form on `ℝ × F` that splits in this way is one more than on `F`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleDirections

open Finset

variable {n : ℕ}

/-- The first derivative of the area in the direction `(m, j)`. -/
def slope (r : ℝ) (a : Fin n → ℝ) (κ m : ℝ) (j : Fin n → ℝ) : ℝ := (n * m - ∑ i, a i / (r ^ 2 + a i ^ 2) * j i) / κ

/-- The second derivative of the free energy, over `1/μ`. -/
def form (r : ℝ) (a : Fin n → ℝ) (κ m : ℝ) (j : Fin n → ℝ) : ℝ :=
  n * m ^ 2 + ∑ i, ((slope r a κ m j ^ 2 + j i ^ 2) / (r ^ 2 + a i ^ 2) - 2 * (r * slope r a κ m j + a i * j i) ^ 2 / (r ^ 2 + a i ^ 2) ^ 2) + slope r a κ m j ^ 2 / (2 * r ^ 2)

variable {r κ : ℝ} {a : Fin n → ℝ}

theorem kap_sum (hr : 0 < r) (h : κ * r + 1 / 2 = ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2)) : r * ∑ i, 1 / (r ^ 2 + a i ^ 2) = κ + 1 / (2 * r) := by
  have h1 : ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2) = r ^ 2 * ∑ i, 1 / (r ^ 2 + a i ^ 2) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h1] at h
  have h2 : r * (r * ∑ i, 1 / (r ^ 2 + a i ^ 2)) = r * (κ + 1 / (2 * r)) := by
    have : r * (κ + 1 / (2 * r)) = κ * r + 1 / 2 := by field_simp
    rw [this, h]; ring
  exact mul_left_cancel₀ hr.ne' h2

/-- **A change of size is a negative direction, and orthogonal to every change of the spins at fixed mass.** -/
theorem form_split (hr : 0 < r) (hκ : 0 < κ) (h : κ * r + 1 / 2 = ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2)) (l : ℝ) (x : Fin n → ℝ) :
    form r a κ (l * (2 * n - 1)) (fun i => l * (2 * n * a i) + x i) = -(l ^ 2 * (n * (2 * n - 1))) + form r a κ 0 x := by
  have hD : ∀ i, r ^ 2 + a i ^ 2 ≠ 0 := fun i => by positivity
  have hW := kap_sum hr h
  set W := ∑ i, 1 / (r ^ 2 + a i ^ 2) with hWd
  set X := ∑ i, a i / (r ^ 2 + a i ^ 2) * x i with hX
  set y := slope r a κ 0 x with hy
  have hyX : κ * y = -X := by rw [hy, slope, ← hX]; field_simp; ring
  -- the slope of a change of size
  have hA : ∑ i, a i / (r ^ 2 + a i ^ 2) * a i = n - r ^ 2 * W := by
    have e : ∀ i, a i / (r ^ 2 + a i ^ 2) * a i = 1 - r ^ 2 * (1 / (r ^ 2 + a i ^ 2)) := fun i => by have := hD i; field_simp; ring
    simp only [e]
    rw [sum_sub_distrib, ← mul_sum, ← hWd]; simp
  have hs : slope r a κ (l * (2 * n - 1)) (fun i => l * (2 * n * a i) + x i) = l * (2 * n * r) + y := by
    have e : ∑ i, a i / (r ^ 2 + a i ^ 2) * (l * (2 * n * a i) + x i) = l * (2 * n) * (n - r ^ 2 * W) + X := by
      rw [← hA, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [slope, e, div_eq_iff hκ.ne']
    have e2 : r ^ 2 * W = κ * r + 1 / 2 := by rw [pow_two, mul_assoc, hW]; field_simp
    rw [e2]; linear_combination -hyX
  unfold form
  rw [hs, ← hy]
  have t : ∀ i, (((l * (2 * n * r) + y) ^ 2 + (l * (2 * n * a i) + x i) ^ 2) / (r ^ 2 + a i ^ 2) - 2 * (r * (l * (2 * n * r) + y) + a i * (l * (2 * n * a i) + x i)) ^ 2 / (r ^ 2 + a i ^ 2) ^ 2) =
      -(4 * n ^ 2 * l ^ 2) + -(4 * n * l * r * y) * (1 / (r ^ 2 + a i ^ 2)) + -(4 * n * l) * (a i / (r ^ 2 + a i ^ 2) * x i) +
        ((y ^ 2 + x i ^ 2) / (r ^ 2 + a i ^ 2) - 2 * (r * y + a i * x i) ^ 2 / (r ^ 2 + a i ^ 2) ^ 2) := fun i => by have := hD i; field_simp; ring
  simp only [t]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← hWd, ← hX]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  generalize ∑ i, ((y ^ 2 + x i ^ 2) / (r ^ 2 + a i ^ 2) - 2 * (r * y + a i * x i) ^ 2 / (r ^ 2 + a i ^ 2) ^ 2) = T
  have e3 : -(4 * n * l * r * y) * W = -(4 * n * l * y) * (κ + 1 / (2 * r)) := by rw [← hW]; ring
  have e4 : X = -(κ * y) := by linarith
  rw [e3, e4]
  field_simp
  ring

/-- **Equal spins pulled apart.** In a block of planes with the same spin `b`, whatever the other spins are, a change of the spins with sum zero. -/
theorem form_apart {b : ℝ} {x : Fin n → ℝ} (hr : 0 < r) (hb : ∀ i, x i ≠ 0 → a i = b) (hx : ∑ i, x i = 0) :
    form r a κ 0 x = (r ^ 2 - b ^ 2) / (r ^ 2 + b ^ 2) ^ 2 * ∑ i, x i ^ 2 := by
  have e : ∑ i, a i / (r ^ 2 + a i ^ 2) * x i = 0 := by
    have : ∀ i, a i / (r ^ 2 + a i ^ 2) * x i = b / (r ^ 2 + b ^ 2) * x i := fun i => by
      by_cases h : x i = 0
      · simp [h]
      · rw [hb i h]
    simp only [this]; rw [← mul_sum, hx, mul_zero]
  have hs : slope r a κ 0 x = 0 := by rw [slope, e]; simp
  unfold form
  rw [hs, mul_sum]
  simp only [zero_pow two_ne_zero, mul_zero, zero_add, zero_div, add_zero]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x i = 0
  · simp [h]
  · rw [hb i h]
    have : r ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp; ring

/-- **All spins equal**: the pulled-apart part, and the sum with a positive weight. -/
theorem form_equal (hn : 0 < n) {b : ℝ} (hr : 0 < r) (hκ : 0 < κ) (h : κ * r + 1 / 2 = n * (r ^ 2 / (r ^ 2 + b ^ 2))) (x : Fin n → ℝ) :
    form r (fun _ => b) κ 0 x = (r ^ 2 - b ^ 2) / (r ^ 2 + b ^ 2) ^ 2 * (∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / n) +
      (2 * n - 1) * (b ^ 2 + (2 * n - 1) * r ^ 2) / (4 * n * κ ^ 2 * r ^ 2 * (r ^ 2 + b ^ 2) ^ 2) * (∑ i, x i) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : r ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hk : (n : ℝ) = (r ^ 2 + b ^ 2) * (2 * κ * r + 1) / (2 * r ^ 2) := by
    rw [eq_div_iff (by positivity)]; field_simp at h; linarith
  unfold form
  set y := slope r (fun _ : Fin n => b) κ 0 x with hy
  have hyx : y = -(b / (r ^ 2 + b ^ 2) * ∑ i, x i) / κ := by rw [hy, slope, ← mul_sum]; simp
  have t : ∀ i, ((y ^ 2 + x i ^ 2) / (r ^ 2 + b ^ 2) - 2 * (r * y + b * x i) ^ 2 / (r ^ 2 + b ^ 2) ^ 2) =
      (b ^ 2 - r ^ 2) / (r ^ 2 + b ^ 2) ^ 2 * y ^ 2 + -(4 * r * b * y) / (r ^ 2 + b ^ 2) ^ 2 * x i + (r ^ 2 - b ^ 2) / (r ^ 2 + b ^ 2) ^ 2 * x i ^ 2 := fun i => by field_simp; ring
  simp only [t]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hyx]
  generalize ∑ i, x i = X
  generalize ∑ i, x i ^ 2 = Y
  generalize (n : ℝ) = N at *
  subst hk
  have hk1 : 2 * κ * r + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **One spin**, in the plane `i₀`: its own direction turns over at `(2n-3) b² = (2n-1) r²`, the others do not. -/
theorem form_one (i₀ : Fin n) {b : ℝ} (hr : 0 < r) (hκ : 0 < κ) (h : κ * r + 1 / 2 = r ^ 2 / (r ^ 2 + b ^ 2) + (n - 1)) (x : Fin n → ℝ) :
    form r (Pi.single i₀ b) κ 0 x = (2 * n - 1) * ((2 * n - 1) * r ^ 2 - (2 * n - 3) * b ^ 2) / (4 * κ ^ 2 * r ^ 2 * (r ^ 2 + b ^ 2) ^ 2) * x i₀ ^ 2 +
      1 / r ^ 2 * ∑ i ∈ univ.erase i₀, x i ^ 2 := by
  have hD : r ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hcard : ((univ.erase i₀).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by have := i₀.isLt; omega)]; simp
  have off : ∀ i ∈ univ.erase i₀, (Pi.single i₀ b : Fin n → ℝ) i = 0 := fun i hi => Pi.single_eq_of_ne (ne_of_mem_erase hi) _
  have on : (Pi.single i₀ b : Fin n → ℝ) i₀ = b := Pi.single_eq_same _ _
  set y := slope r (Pi.single i₀ b) κ 0 x with hy
  have hyx : y = -(b / (r ^ 2 + b ^ 2) * x i₀) / κ := by
    rw [hy, slope, ← add_sum_erase _ _ (mem_univ i₀), on, sum_eq_zero fun i hi => by rw [off i hi]; simp]; simp
  unfold form
  rw [← hy, ← add_sum_erase _ _ (mem_univ i₀), on]
  have t : ∑ i ∈ univ.erase i₀, ((y ^ 2 + x i ^ 2) / (r ^ 2 + (Pi.single i₀ b : Fin n → ℝ) i ^ 2) - 2 * (r * y + (Pi.single i₀ b : Fin n → ℝ) i * x i) ^ 2 / (r ^ 2 + (Pi.single i₀ b : Fin n → ℝ) i ^ 2) ^ 2) =
      -((n - 1) * (y ^ 2 / r ^ 2)) + 1 / r ^ 2 * ∑ i ∈ univ.erase i₀, x i ^ 2 := by
    rw [← hcard, mul_sum, ← nsmul_eq_mul, ← smul_neg, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [off i hi]; field_simp; ring
  rw [t, hyx]
  generalize ∑ i ∈ univ.erase i₀, x i ^ 2 = Y
  have hk : (n : ℝ) = κ * r + 3 / 2 - r ^ 2 / (r ^ 2 + b ^ 2) := by linarith
  rw [hk]
  field_simp
  ring

/-! ### Counting negative directions -/

section count

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- **One more negative direction.** If `Q` on `ℝ × F` is negative at `V`, which has a part along `ℝ`, and splits along `V` and `F`, then it has one negative direction more than on `F`. -/
theorem sigNeg_split (Q : QuadraticForm ℝ (ℝ × F)) (V : ℝ × F) (h1 : V.1 ≠ 0) (hV : Q V < 0) (h : ∀ (l : ℝ) (x : F), Q (l • V + (0, x)) = l ^ 2 * Q V + Q (0, x)) :
    sigNeg Q = 1 + sigNeg (Q.comp (LinearMap.inr ℝ ℝ F)) := by
  apply le_antisymm
  · obtain ⟨N, hN, hd⟩ := exists_finrank_eq_sigNeg_and_negDef Q
    set P := N.comap (LinearMap.inr ℝ ℝ F) with hP
    have hPd : ((-(Q.comp (LinearMap.inr ℝ ℝ F))).restrict P).PosDef := fun x hx => by
      have := hd ⟨(0, x.1), x.2⟩ (fun h0 => hx (Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h0))))
      simpa using this
    have h2 := le_sigNeg_of_negDef _ hPd
    let f : N →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ F).comp N.subtype
    let g : LinearMap.ker f →ₗ[ℝ] P := LinearMap.codRestrict P ((LinearMap.snd ℝ ℝ F).comp (N.subtype.comp (LinearMap.ker f).subtype)) fun x => by
      show ((0 : ℝ), x.1.1.2) ∈ N
      have hx : x.1.1.1 = 0 := x.2
      have : ((0 : ℝ), x.1.1.2) = x.1.1 := Prod.ext hx.symm rfl
      rw [this]; exact x.1.2
    have hg : Function.Injective g := fun x y hxy => by
      have hx : x.1.1.1 = 0 := x.2
      have hy : y.1.1.1 = 0 := y.2
      have h3 : x.1.1.2 = y.1.1.2 := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext (Prod.ext (hx.trans hy.symm) h3))
    have h3 := LinearMap.finrank_le_finrank_of_injective hg
    have h4 := LinearMap.finrank_range_add_finrank_ker f
    have h5 : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by simpa using (LinearMap.range f).finrank_le
    omega
  · obtain ⟨P, hP, hd⟩ := exists_finrank_eq_sigNeg_and_negDef (Q.comp (LinearMap.inr ℝ ℝ F))
    let g : ℝ × P →ₗ[ℝ] ℝ × F := (LinearMap.toSpanSingleton ℝ (ℝ × F) V).coprod ((LinearMap.inr ℝ ℝ F).comp P.subtype)
    have hg : ∀ p, g p = p.1 • V + (0, (p.2 : F)) := fun p => rfl
    have hi : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      rw [hg] at hp
      have e1 : p.1 * V.1 = 0 := by simpa using congrArg Prod.fst hp
      have e2 : p.1 = 0 := (mul_eq_zero.1 e1).resolve_right h1
      have e3 : (p.2 : F) = 0 := by simpa [e2] using congrArg Prod.snd hp
      exact Prod.ext e2 (Subtype.ext e3)
    have hr := LinearMap.finrank_range_of_inj hi
    rw [Module.finrank_prod, Module.finrank_self, hP] at hr
    rw [← hr]
    refine le_sigNeg_of_negDef Q ?_
    rintro ⟨u, p, rfl⟩ hu
    have hp : p ≠ 0 := fun h0 => hu (Subtype.ext (by simp [h0]))
    show 0 < (-Q) (g p)
    rw [neg_apply, hg, h]
    have q1 : p.2 ≠ 0 → Q (0, (p.2 : F)) < 0 := fun h2 => by have := hd p.2 h2; simpa using this
    by_cases h2 : p.2 = 0
    · have h3 : p.1 ≠ 0 := fun h3 => hp (Prod.ext h3 h2)
      have h4 : Q (0, ((p.2 : P) : F)) = 0 := by rw [h2]; exact QuadraticMap.map_zero Q
      rw [h4]; nlinarith [mul_pos_of_neg_of_neg hV (neg_lt_zero.2 (pow_pos (abs_pos.2 h3) 2)), sq_abs p.1]
    · nlinarith [q1 h2, mul_nonneg (sq_nonneg p.1) (neg_pos.2 hV).le]

/-- A form that is nowhere negative has no negative direction. -/
theorem sigNeg_zero (Q : QuadraticForm ℝ F) (h : ∀ x, 0 ≤ Q x) : sigNeg Q = 0 := by
  have h1 := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := ⊤) fun x _ => by simpa using h x
  rw [sigPos_neg, finrank_top] at h1; omega

/-- A form that is not negative on a subspace has no more negative directions than the codimension. -/
theorem sigNeg_le (Q : QuadraticForm ℝ F) (V : Submodule ℝ F) (h : ∀ x ∈ V, 0 ≤ Q x) : sigNeg Q + Module.finrank ℝ V ≤ Module.finrank ℝ F := by
  have h1 := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := V) fun x hx => by simpa using h x hx
  rwa [sigPos_neg] at h1

/-- A form that is negative on a subspace has at least its dimension of negative directions. -/
theorem le_sigNeg (Q : QuadraticForm ℝ F) (V : Submodule ℝ F) (h : ∀ x ∈ V, x ≠ 0 → Q x < 0) : Module.finrank ℝ V ≤ sigNeg Q :=
  le_sigNeg_of_negDef Q fun x hx => by have := h x.1 x.2 fun h0 => hx (Subtype.ext h0); simpa using this

end count

end RH.HoleDirections

end
