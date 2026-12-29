import Vendor.Whole.Dec29.DeuringCount.Upper

/-!
# Reduction of positive definite binary quadratic forms, as an orbit count

Tom, 2026-12-29: "Prove TowerShape". The Hurwitz relation at `p²` is a double count over `SL₂(ℤ)`-orbits of forms; this
file supplies the orbit count for the tree's reduced forms (`RH.DeuringCount.IsReducedForm`, the convention of
`RH.Gross23.hurwitz12`) and their weights `24/formAut`.

* `act f M`: the form `(x, y) ↦ f(αx + βy, γx + δy)` of `f = (a, b, c)` and an integer matrix `M = (α β; γ δ)`;
  `act_mul`, `disc_act` (`disc (f ∘ M) = det M² · disc f`);
* `le_val_of_ne`, `three_mul_le_four_val`: for a reduced form, `f(x, y) ≥ c` when `y ≠ 0`, and
  `4 f(x, y) ≥ 3a·max(x², y²)`;
* **`exists_reduced`**: every positive definite form is `SL₂(ℤ)`-equivalent to a reduced one (descent on `a`);
* **`eq_of_reduced`**: two reduced forms in one `SL₂(ℤ)`-orbit are equal;
* **`card_stab`**: the stabilizer of a reduced form in `SL₂(ℤ)` has `formAut f` elements (`4` for `(a, 0, a)`, `6` for
  `(a, a, a)`, else `2`);
* **`orbit_sum`**: for every positive definite `h` of discriminant `−D`,
  `Σ_{g ∈ reducedForms D} (24/formAut g) · #{γ ∈ SL₂(ℤ) : h ∘ γ = g} = 24`; and `finite_fiber`.
-/

set_option autoImplicit false

open scoped MatrixGroups

namespace RH.HurwitzP2

open RH.DeuringCount

/-! ## The action -/

/-- `f(x, y) = a x² + b x y + c y²`. -/
def val (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- The discriminant `b² − 4ac`. -/
def disc (f : ℤ × ℤ × ℤ) : ℤ := f.2.1 ^ 2 - 4 * f.1 * f.2.2

/-- `f ∘ M` for `M = (α β; γ δ)`: the form `(x, y) ↦ f(αx + βy, γx + δy)`. -/
def act (f : ℤ × ℤ × ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ × ℤ × ℤ :=
  (val f (M 0 0) (M 1 0),
    2 * f.1 * M 0 0 * M 0 1 + f.2.1 * (M 0 0 * M 1 1 + M 0 1 * M 1 0) + 2 * f.2.2 * M 1 0 * M 1 1,
    val f (M 0 1) (M 1 1))

theorem val_act (f : ℤ × ℤ × ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) :
    val (act f M) x y = val f (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) := by
  simp only [val, act]; ring

theorem act_mul (f : ℤ × ℤ × ℤ) (M N : Matrix (Fin 2) (Fin 2) ℤ) : act (act f M) N = act f (M * N) := by
  simp only [act, val, Matrix.mul_apply, Fin.sum_univ_two]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem act_one (f : ℤ × ℤ × ℤ) : act f 1 = f := by
  obtain ⟨a, b, c⟩ := f
  simp [act, val]

theorem disc_act (f : ℤ × ℤ × ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : disc (act f M) = M.det ^ 2 * disc f := by
  rw [Matrix.det_fin_two]; simp only [disc, act, val]; ring

/-- The action of `γ ∈ SL₂(ℤ)`. -/
def actS (f : ℤ × ℤ × ℤ) (γ : SL(2, ℤ)) : ℤ × ℤ × ℤ := act f γ

theorem actS_mul (f : ℤ × ℤ × ℤ) (γ δ : SL(2, ℤ)) : actS (actS f γ) δ = actS f (γ * δ) := by
  simp only [actS, Matrix.SpecialLinearGroup.coe_mul, act_mul]

theorem actS_one (f : ℤ × ℤ × ℤ) : actS f 1 = f := by
  simp only [actS, Matrix.SpecialLinearGroup.coe_one, act_one]

theorem disc_actS (f : ℤ × ℤ × ℤ) (γ : SL(2, ℤ)) : disc (actS f γ) = disc f := by
  rw [actS, disc_act, γ.det_coe]; ring

theorem actS_inv_actS (f : ℤ × ℤ × ℤ) (γ : SL(2, ℤ)) : actS (actS f γ) γ⁻¹ = f := by
  rw [actS_mul, mul_inv_cancel, actS_one]

theorem det_SL (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.det_coe
  rwa [Matrix.det_fin_two] at this

/-! ## Values of a reduced form -/

/-- **A reduced form takes values `≥ c` off the line `y = 0`.** -/
theorem le_val_of_ne {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) {x y : ℤ} (hy : y ≠ 0) :
    f.2.2 ≤ val f x y := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨ha, hb1, hb2, hac, -, -⟩ := hf
  simp only at ha hb1 hb2 hac ⊢
  unfold val; simp only
  have hX : 0 ≤ |x| := abs_nonneg x
  have hY : 1 ≤ |y| := Int.one_le_abs hy
  have hxy : -(a * (|x| * |y|)) ≤ b * x * y := by
    have h1 : |b * x * y| ≤ a * (|x| * |y|) := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, hb2⟩) (by positivity)
    linarith [neg_abs_le (b * x * y)]
  rw [← sq_abs x, ← sq_abs y]
  rcases le_or_gt |y| |x| with h | h
  · have hY2 : 0 ≤ |y| ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ a) hX) (sub_nonneg.2 h),
      mul_nonneg (by linarith : (0 : ℤ) ≤ c) hY2]
  · have h1 : 1 ≤ |y| * (|y| - |x|) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hac) (mul_nonneg hX (by linarith : (0 : ℤ) ≤ |y|)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ c) (by linarith : (0 : ℤ) ≤ |y| * (|y| - |x|) - 1)]

/-- **A reduced form takes values `≥ a` at every nonzero vector.** -/
theorem le_val {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    f.1 ≤ val f x y := by
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    have : 1 ≤ x ^ 2 := by have := Int.one_le_abs hx; nlinarith [sq_abs x]
    simp only [val]; nlinarith [hf.1]
  · exact le_trans hf.2.2.2.1 (le_val_of_ne hf hy)

/-- **`4 f(x, y) ≥ 3a x²` and `4 f(x, y) ≥ 3a y²`** for a reduced form. -/
theorem three_mul_le_four_val {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) (x y : ℤ) :
    3 * f.1 * x ^ 2 ≤ 4 * val f x y ∧ 3 * f.1 * y ^ 2 ≤ 4 * val f x y := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨ha, hb1, hb2, hac, -, -⟩ := hf
  simp only at ha hb1 hb2 hac ⊢
  unfold val; simp only
  have hab : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
  constructor
  · nlinarith [sq_nonneg (a * x + 2 * b * y), mul_nonneg hab (sq_nonneg y),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ a) (sub_nonneg.2 hac)) (sq_nonneg y)]
  · nlinarith [sq_nonneg (2 * a * x + b * y), mul_nonneg hab (sq_nonneg y),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ a) (sub_nonneg.2 hac)) (sq_nonneg y)]

theorem sq_le_one_of_val {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) {x y : ℤ} (h : val f x y = f.1) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  obtain ⟨h1, h2⟩ := three_mul_le_four_val hf x y
  rw [h] at h1 h2
  have ha := hf.1
  have hx : x ^ 2 ≤ 1 := by nlinarith
  have hy : y ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ## Existence of a reduced form -/

/-- `T^k = (1 k; 0 1)`. -/
def Tk (k : ℤ) : SL(2, ℤ) := ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- `S = (0 −1; 1 0)`. -/
def S0 : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem actS_Tk (f : ℤ × ℤ × ℤ) (k : ℤ) :
    actS f (Tk k) = (f.1, 2 * f.1 * k + f.2.1, f.1 * k ^ 2 + f.2.1 * k + f.2.2) := by
  simp only [actS, act, val, Tk]
  simp

theorem actS_S0 (f : ℤ × ℤ × ℤ) : actS f S0 = (f.2.2, -f.2.1, f.1) := by
  simp [actS, act, val, S0]

theorem exists_reduced_aux (n : ℕ) : ∀ f : ℤ × ℤ × ℤ, f.1 ≤ n → 0 < f.1 → disc f < 0 →
    ∃ γ : SL(2, ℤ), IsReducedForm (-disc f) (actS f γ) := by
  induction n with
  | zero => intro f hn h1 _; push_cast at hn; omega
  | succ n ih =>
    intro f hn h1 hd
    obtain ⟨a, b, c⟩ := f
    simp only at hn h1
    push_cast at hn
    set k : ℤ := -((b + a - 1) / (2 * a)) with hk
    have hr := Int.emod_add_mul_ediv (b + a - 1) (2 * a)
    have hr0 := Int.emod_nonneg (b + a - 1) (by omega : (2 * a) ≠ 0)
    have hr1 := Int.emod_lt_of_pos (b + a - 1) (by omega : 0 < 2 * a)
    have hd₁ : disc (actS (a, b, c) (Tk k)) = disc (a, b, c) := disc_actS _ _
    have hf₁ := actS_Tk (a, b, c) k
    simp only at hf₁
    set b' := 2 * a * k + b with hb'
    set c' := a * k ^ 2 + b * k + c with hc'
    have hb'1 : -a < b' := by rw [hb', hk]; linarith
    have hb'2 : b' ≤ a := by rw [hb', hk]; linarith
    have hdisc' : disc (a, b, c) = b' ^ 2 - 4 * a * c' := by rw [← hd₁, hf₁]; rfl
    have hc'0 : 0 < c' := by
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg b']
    have red : ∀ γ : SL(2, ℤ), (1 ≤ (actS (a, b, c) γ).1 ∧ -(actS (a, b, c) γ).1 < (actS (a, b, c) γ).2.1 ∧
        (actS (a, b, c) γ).2.1 ≤ (actS (a, b, c) γ).1 ∧ (actS (a, b, c) γ).1 ≤ (actS (a, b, c) γ).2.2 ∧
        ((actS (a, b, c) γ).1 = (actS (a, b, c) γ).2.2 → 0 ≤ (actS (a, b, c) γ).2.1)) →
        IsReducedForm (-disc (a, b, c)) (actS (a, b, c) γ) := by
      intro γ hγ
      refine ⟨hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2.1, hγ.2.2.2.2, ?_⟩
      have := disc_actS (a, b, c) γ
      unfold disc at this ⊢
      linarith
    rcases lt_trichotomy a c' with h | h | h
    · exact ⟨Tk k, red _ (by rw [hf₁]; exact ⟨by omega, hb'1, hb'2, h.le, fun h' => absurd h' h.ne⟩)⟩
    · by_cases hb0 : 0 ≤ b'
      · exact ⟨Tk k, red _ (by rw [hf₁]; exact ⟨by omega, hb'1, hb'2, h.le, fun _ => hb0⟩)⟩
      · refine ⟨Tk k * S0, red _ ?_⟩
        rw [← actS_mul, hf₁, actS_S0]
        simp only
        refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega⟩
    · have hf₂ := actS_S0 (actS (a, b, c) (Tk k))
      rw [hf₁] at hf₂
      simp only at hf₂
      obtain ⟨γ', hγ'⟩ := ih (actS (actS (a, b, c) (Tk k)) S0) (by rw [hf₁, hf₂]; simp only; omega)
        (by rw [hf₁, hf₂]; exact hc'0) (by rw [disc_actS, hd₁]; exact hd)
      refine ⟨Tk k * S0 * γ', ?_⟩
      rw [← actS_mul, ← actS_mul]
      rwa [disc_actS, hd₁] at hγ'

/-- **Every positive definite form is `SL₂(ℤ)`-equivalent to a reduced form.** -/
theorem exists_reduced (f : ℤ × ℤ × ℤ) (h1 : 0 < f.1) (hd : disc f < 0) :
    ∃ γ : SL(2, ℤ), IsReducedForm (-disc f) (actS f γ) :=
  exists_reduced_aux f.1.toNat f (by omega) h1 hd

/-! ## Uniqueness -/

/-- **Two reduced forms in one `SL₂(ℤ)`-orbit are equal.** -/
theorem eq_of_reduced {D : ℤ} {f : ℤ × ℤ × ℤ} {γ : SL(2, ℤ)} (hf : IsReducedForm D f)
    (hg : IsReducedForm D (actS f γ)) : actS f γ = f := by
  have hdet := det_SL γ
  have hg1 : (actS f γ).1 = val f (γ 0 0) (γ 1 0) := rfl
  have hg2 : (actS f γ).2.1 = 2 * f.1 * γ 0 0 * γ 0 1 + f.2.1 * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) +
      2 * f.2.2 * γ 1 0 * γ 1 1 := rfl
  have hg3 : (actS f γ).2.2 = val f (γ 0 1) (γ 1 1) := rfl
  have hback : val (actS f γ) (γ 1 1) (-γ 1 0) = f.1 := by
    rw [actS, val_act]
    have e1 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * γ 1 1 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * -γ 1 0 = 1 := by
      have : γ 0 0 * γ 1 1 + γ 0 1 * -γ 1 0 = 1 := by linarith
      exact this
    have e2 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * γ 1 1 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * -γ 1 0 = 0 := by
      ring
    rw [e1, e2]; simp [val]
  set g := actS f γ with hgdef
  have hv1 : γ 0 0 ≠ 0 ∨ γ 1 0 ≠ 0 := by
    by_contra hc; push Not at hc; rw [hc.1, hc.2] at hdet; simp at hdet
  have hv2 : γ 1 1 ≠ 0 ∨ -γ 1 0 ≠ 0 := by
    by_contra hc; push Not at hc
    have h10 : γ 1 0 = 0 := by linarith [hc.2]
    rw [hc.1, h10] at hdet; simp at hdet
  have hA1 : f.1 ≤ g.1 := hg1 ▸ le_val hf hv1
  have hA2 : g.1 ≤ f.1 := hback ▸ le_val hg hv2
  obtain ⟨ha, hb1, hb2, hac, hab, hdf⟩ := hf
  obtain ⟨ha', hb1', hb2', hac', hab', hdg⟩ := hg
  have hA : g.1 = f.1 := le_antisymm hA2 hA1
  by_cases h10 : γ 1 0 = 0
  · have h01 : γ 0 0 * γ 1 1 = 1 := by rw [h10] at hdet; linarith
    rw [h10] at hg2
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h01 with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1] at hg2
      rw [e1] at hg3
      have hβ : γ 0 1 = 0 := by
        have : g.2.1 - f.2.1 = 2 * f.1 * γ 0 1 := by rw [hg2]; ring
        rcases lt_trichotomy (γ 0 1) 0 with hn | hn | hn
        · nlinarith
        · exact hn
        · nlinarith
      rw [hβ] at hg2 hg3
      exact Prod.ext hA (Prod.ext (by rw [hg2]; ring) (by rw [hg3]; simp [val]))
    · rw [e0, e1] at hg2
      rw [e1] at hg3
      have hβ : γ 0 1 = 0 := by
        have : g.2.1 - f.2.1 = -2 * f.1 * γ 0 1 := by rw [hg2]; ring
        rcases lt_trichotomy (γ 0 1) 0 with hn | hn | hn
        · nlinarith
        · exact hn
        · nlinarith
      rw [hβ] at hg2 hg3
      exact Prod.ext hA (Prod.ext (by rw [hg2]; ring) (by rw [hg3]; simp [val]))
  · have hca : f.2.2 ≤ g.1 := hg1 ▸ le_val_of_ne ⟨ha, hb1, hb2, hac, hab, hdf⟩ h10
    have hc'a : g.2.2 ≤ f.1 := hback ▸ le_val_of_ne ⟨ha', hb1', hb2', hac', hab', hdg⟩ (neg_ne_zero.2 h10)
    have hc1 : f.2.2 = f.1 := by linarith
    have hc2 : g.2.2 = g.1 := by linarith
    have hb0 : 0 ≤ f.2.1 := hab hc1.symm
    have hb0' : 0 ≤ g.2.1 := hab' hc2.symm
    have hsq : g.2.1 ^ 2 = f.2.1 ^ 2 := by
      have : g.2.1 ^ 2 - 4 * g.1 * g.2.2 = f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by rw [hdg, hdf]
      rw [hc1, hc2, hA] at this; linarith
    have hb : g.2.1 = f.2.1 := by
      have := (sq_eq_sq₀ hb0' hb0).1 hsq
      exact this
    exact Prod.ext hA (Prod.ext hb (by rw [hc2, hA, hc1]))

/-! ## The stabilizer -/

/-- The entries `(α, β, γ, δ)` of `γ ∈ SL₂(ℤ)`. -/
def ent (γ : SL(2, ℤ)) : ℤ × ℤ × ℤ × ℤ := (γ 0 0, γ 0 1, γ 1 0, γ 1 1)

theorem ent_injective : Function.Injective ent := by
  intro γ δ h
  simp only [ent, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- The entries of the stabilizer of a reduced form: `±1`, `±S` for `(a, 0, a)`; `±1`, `±U`, `±U²` for `(a, a, a)`
(`U = (0 −1; 1 1)`); `±1` otherwise. -/
def stabTuples (f : ℤ × ℤ × ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  if f.2.1 = 0 ∧ f.1 = f.2.2 then {(1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 0), (0, 1, -1, 0)}
  else if f.2.1 = f.1 ∧ f.1 = f.2.2 then
    {(1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 1), (0, 1, -1, -1), (-1, -1, 1, 0), (1, 1, -1, 0)}
  else {(1, 0, 0, 1), (-1, 0, 0, -1)}

theorem card_stabTuples (f : ℤ × ℤ × ℤ) : (stabTuples f).card = formAut f := by
  unfold stabTuples formAut
  split_ifs <;> decide

/-- The tuples of `stabTuples f` are matrices of determinant `1` fixing `f`. -/
theorem stabTuples_spec (f : ℤ × ℤ × ℤ) {x y z w : ℤ} (ht : (x, y, z, w) ∈ stabTuples f) :
    x * w - y * z = 1 ∧ val f x z = f.1 ∧
      2 * f.1 * x * y + f.2.1 * (x * w + y * z) + 2 * f.2.2 * z * w = f.2.1 ∧ val f y w = f.2.2 := by
  obtain ⟨a, b, c⟩ := f
  unfold stabTuples at ht
  simp only at ht ⊢
  split_ifs at ht with H1 H2
  · obtain ⟨rfl, rfl⟩ := H1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [val] <;> refine ⟨by norm_num, by ring, by ring, by ring⟩
  · obtain ⟨rfl, rfl⟩ := H2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [val] <;> refine ⟨by norm_num, by ring, by ring, by ring⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [val] <;> refine ⟨by norm_num, by ring, by ring, by ring⟩

/-- **A matrix fixing a reduced form is in `stabTuples`.** -/
theorem mem_stabTuples {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) {x y z w : ℤ} (hdet : x * w - y * z = 1)
    (e1 : val f x z = f.1) (e2 : 2 * f.1 * x * y + f.2.1 * (x * w + y * z) + 2 * f.2.2 * z * w = f.2.1)
    (e3 : val f y w = f.2.2) : (x, y, z, w) ∈ stabTuples f := by
  obtain ⟨hx1, hx2, hz1, hz2⟩ := sq_le_one_of_val hf e1
  have hyw : -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ w ∧ w ≤ 1 := by
    by_cases hz : z = 0
    · subst hz
      have hxw : x * w = 1 := by linarith
      have hy : y = 0 := by
        have h2 : 2 * f.1 * (x * y) = 0 := by
          have : 2 * f.1 * x * y + f.2.1 * (x * w + y * 0) + 2 * f.2.2 * 0 * w = 2 * f.1 * (x * y) + f.2.1 * (x * w) := by
            ring
          rw [this, hxw] at e2; linarith
        have hxy : x * y = 0 := by
          rcases mul_eq_zero.1 h2 with h | h
          · have := hf.1; omega
          · exact h
        rcases mul_eq_zero.1 hxy with h | h
        · rw [h] at hxw; simp at hxw
        · exact h
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hxw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · have hca : f.2.2 ≤ f.1 := e1 ▸ le_val_of_ne hf hz
      have e3' : val f y w = f.1 := by rw [e3]; linarith [hf.2.2.2.1]
      exact sq_le_one_of_val hf e3'
  obtain ⟨hy1, hy2, hw1, hw2⟩ := hyw
  obtain ⟨a, b, c⟩ := f
  obtain ⟨ha, hb1, hb2, hac, hab, -⟩ := hf
  simp only [val] at e1 e2 e3 ha hb1 hb2 hac hab ⊢
  have e1' : a * x * x + b * x * z + c * z * z = a := by linear_combination e1
  have e3' : a * y * y + b * y * w + c * w * w = c := by linear_combination e3
  clear e1 e3
  unfold stabTuples
  simp only
  split_ifs with H1 H2 <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
    interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega

/-- **The stabilizer of a reduced form in `SL₂(ℤ)` has `formAut f` elements.** -/
theorem card_stab {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) :
    Nat.card {γ : SL(2, ℤ) // actS f γ = f} = formAut f := by
  have himg : ent '' {γ : SL(2, ℤ) | actS f γ = f} = ↑(stabTuples f) := by
    ext ⟨x, y, z, w⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨γ, hγ, he⟩
      simp only [ent, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact mem_stabTuples hf (det_SL γ) (congrArg Prod.fst hγ) (congrArg (fun t => t.2.1) hγ)
        (congrArg (fun t => t.2.2) hγ)
    · intro ht
      obtain ⟨hdet, e1, e2, e3⟩ := stabTuples_spec f ht
      refine ⟨⟨!![x, y; z, w], by rw [Matrix.det_fin_two_of]; exact hdet⟩, ?_, ?_⟩
      · simp only [actS, act]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        exact Prod.ext e1 (Prod.ext e2 e3)
      · simp [ent]
  rw [← card_stabTuples f, ← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ ent_injective]
  rfl

theorem finite_stab {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) : Finite {γ : SL(2, ℤ) // actS f γ = f} :=
  Nat.finite_of_card_ne_zero (by rw [card_stab hf]; exact (formAut_pos f).ne')

/-! ## The orbit count -/

/-- `γ ↦ γ₀⁻¹γ`: the fibre of `h` over `g` is the fibre of `h ∘ γ₀` over `g`. -/
def fiberEquiv (h g : ℤ × ℤ × ℤ) (γ₀ : SL(2, ℤ)) :
    {γ : SL(2, ℤ) // actS h γ = g} ≃ {σ : SL(2, ℤ) // actS (actS h γ₀) σ = g} where
  toFun γ := ⟨γ₀⁻¹ * γ.1, by rw [actS_mul, ← mul_assoc, mul_inv_cancel, one_mul]; exact γ.2⟩
  invFun σ := ⟨γ₀ * σ.1, by rw [← actS_mul]; exact σ.2⟩
  left_inv γ := Subtype.ext (by simp only [mul_inv_cancel_left])
  right_inv σ := Subtype.ext (by simp only [inv_mul_cancel_left])

/-- `γ ↦ γδ`: the fibre of `h` over `g` is its fibre over `g ∘ δ`. -/
def rightEquiv (h g : ℤ × ℤ × ℤ) (δ : SL(2, ℤ)) :
    {γ : SL(2, ℤ) // actS h γ = g} ≃ {γ : SL(2, ℤ) // actS h γ = actS g δ} where
  toFun γ := ⟨γ.1 * δ, by rw [← actS_mul, γ.2]⟩
  invFun γ := ⟨γ.1 * δ⁻¹, by rw [← actS_mul, γ.2, actS_inv_actS]⟩
  left_inv γ := Subtype.ext (by simp only [mul_inv_cancel_right])
  right_inv γ := Subtype.ext (by simp only [inv_mul_cancel_right])

/-- **Every fibre of `γ ↦ h ∘ γ` is finite**, for `h` positive definite. -/
theorem finite_fiber (h g : ℤ × ℤ × ℤ) (h1 : 0 < h.1) (hd : disc h < 0) :
    Finite {γ : SL(2, ℤ) // actS h γ = g} := by
  obtain ⟨γ₀, hγ₀⟩ := exists_reduced h h1 hd
  rw [(fiberEquiv h g γ₀).finite_iff]
  by_cases hne : ∃ σ₁, actS (actS h γ₀) σ₁ = g
  · obtain ⟨σ₁, hσ₁⟩ := hne
    have e : actS g σ₁⁻¹ = actS h γ₀ := by rw [← hσ₁, actS_inv_actS]
    rw [(rightEquiv (actS h γ₀) g σ₁⁻¹).finite_iff]
    rw [e]
    exact finite_stab hγ₀
  · push Not at hne
    have : IsEmpty {σ : SL(2, ℤ) // actS (actS h γ₀) σ = g} := ⟨fun ⟨σ, hσ⟩ => hne σ hσ⟩
    infer_instance

/-- **The reduced forms of `reducedForms D` are reduced.** -/
theorem isReducedForm_of_mem {D : ℕ} {f : ℤ × ℤ × ℤ} (hf : f ∈ reducedForms D) : IsReducedForm (D : ℤ) f := by
  obtain ⟨⟨a, j⟩, hx, rfl⟩ := Finset.mem_image.1 hf
  rw [Finset.mem_filter] at hx
  obtain ⟨hidx, hdvd, hle, hpos⟩ := hx
  simp only [idxH, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hidx
  simp only [formAt, bAt] at hdvd hle hpos ⊢
  have ha : (1 : ℤ) ≤ a := by exact_mod_cast hidx.1.1
  have hj : (j : ℤ) < 2 * a := by exact_mod_cast hidx.2
  have hq := Int.mul_ediv_cancel' hdvd
  refine ⟨ha, by simp only; omega, by simp only; omega, hle, hpos, by simp only; linarith⟩

/-- **The orbit count.** For `h` positive definite of discriminant `−D`,
`Σ_{g ∈ reducedForms D} (24/formAut g) · #{γ ∈ SL₂(ℤ) : h ∘ γ = g} = 24`: exactly one reduced `g` is hit, by
`#Stab(g) = formAut g` matrices. -/
theorem orbit_sum (D : ℕ) (hD : 0 < D) (h : ℤ × ℤ × ℤ) (h1 : 0 < h.1) (hd : disc h = -D) :
    ∑ g ∈ reducedForms D, 24 / formAut g * Nat.card {γ : SL(2, ℤ) // actS h γ = g} = 24 := by
  obtain ⟨γ₀, hγ₀⟩ := exists_reduced h h1 (by rw [hd]; omega)
  rw [hd, neg_neg] at hγ₀
  have hmem : actS h γ₀ ∈ reducedForms D := mem_reducedForms hγ₀
  rw [Finset.sum_eq_single_of_mem (actS h γ₀) hmem]
  · rw [Nat.card_congr (fiberEquiv h (actS h γ₀) γ₀), card_stab hγ₀, Nat.div_mul_cancel (formAut_dvd _)]
  · intro g hg hne
    have h0 : Nat.card {γ : SL(2, ℤ) // actS h γ = g} = 0 := by
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨γ, hγ⟩ => hne ?_⟩
      have e : actS (actS h γ₀) (γ₀⁻¹ * γ) = g := by
        rw [actS_mul, ← mul_assoc, mul_inv_cancel, one_mul, hγ]
      rw [← e]
      exact eq_of_reduced hγ₀ (e ▸ isReducedForm_of_mem hg)
    rw [h0, mul_zero]

end RH.HurwitzP2
