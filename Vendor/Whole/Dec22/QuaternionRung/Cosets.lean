import Vendor.Whole.Dec22.QuaternionRung.HeckeOperator

/-!
# The Hecke cosets: every coset has a small upper-triangular member

For a subring `O` of Hamilton's quaternions, closed under conjugation, with left division with remainder (`LeftEuclid`),
integral norms (`IntNorm`) and finitely many elements of bounded norm (`FiniteBalls`):

* `upper_gam`, `swap2_gam`, `diag2_gam`: `[[1, x], [0, 1]]`, `[[0, 1], [1, 0]]` and `[[u, 0], [0, v]]` (`|u| |v| = 1`) are in
  `Γ`, the generators of Feingold–Kleinschmidt–Nicolai's Prop. 8 (arXiv:0805.3018).
* `exists_upper`: for every matrix `S` over `O` some `g ∈ Γ` has `(g S)₁₀ = 0`, by Euclid on the first column.
* `delta_upperTri`: an upper-triangular `U` has `δ(U U†) = |U₀₀|² |U₁₁|²`.
* `exists_smallTri`: every `S` with `δ(S S†) = n > 0` has a `Γ`-translate in `smallTri O n`, the upper-triangular members
  of `Hk O n` with every entry of norm at most `n`; `smallTri_finite`: that set is finite.
* `exists_isReps`: **the left cosets `Γ \ Hk O n` have a finite set of representatives**, so the Hecke operator `T_n` of
  `RH.QuaternionRung.heckeOp` exists at every `n > 0`.

On the proof path: these give the Hecke operators of the quaternionic modular group on `ℍ⁵` a definite finite form, as the
`p + 1` matrices `rmat p k` do in `RH.BilliardBound` for `ℍ²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QuaternionRung

open Matrix Quaternion
open scoped Quaternion Matrix Classical

variable {O : Subring ℍ[ℝ]}

/-! ## 1. Elementary members of `Γ` -/

theorem delta_self_of_scales {S : M2} (h : Scales S 1) : delta (S * Sᴴ) = 1 := by
  have := h 1 isHermitian_one
  rwa [Matrix.mul_one, delta_one, mul_one] at this

theorem inO_upper {x : ℍ[ℝ]} (hx : x ∈ O) : InO O (upper x) := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [upper, hx, O.one_mem, O.zero_mem]

theorem inO_swap2 : InO O swap2 := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [swap2, O.one_mem, O.zero_mem]

theorem inO_diag2 {u v : ℍ[ℝ]} (hu : u ∈ O) (hv : v ∈ O) : InO O (diag2 u v) := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [diag2, hu, hv, O.zero_mem]

theorem upper_gam (hO : ∀ x ∈ O, star x ∈ O) {x : ℍ[ℝ]} (hx : x ∈ O) : ∃ g ∈ Gam O, (g : M2) = upper x :=
  (mem_gam_iff hO _).2 ⟨inO_upper hx, delta_self_of_scales (scales_upper x)⟩

theorem swap2_gam (hO : ∀ x ∈ O, star x ∈ O) : ∃ g ∈ Gam O, (g : M2) = swap2 :=
  (mem_gam_iff hO _).2 ⟨inO_swap2, delta_self_of_scales scales_swap2⟩

theorem diag2_gam (hO : ∀ x ∈ O, star x ∈ O) {u v : ℍ[ℝ]} (hu : u ∈ O) (hv : v ∈ O)
    (h : normSq u * normSq v = 1) : ∃ g ∈ Gam O, (g : M2) = diag2 u v := by
  have := scales_diag2 u v 1 isHermitian_one
  rw [Matrix.mul_one, delta_one, mul_one, h] at this
  exact (mem_gam_iff hO _).2 ⟨inO_diag2 hu hv, this⟩

/-! ## 2. The hypotheses on `O` -/

variable (O)

/-- **Left division with remainder**: `a = q c + r` with `|r| < |c|`. -/
def LeftEuclid : Prop := ∀ a ∈ O, ∀ c ∈ O, c ≠ 0 → ∃ q ∈ O, normSq (a - q * c) < normSq c

/-- **Integral norms.** -/
def IntNorm : Prop := ∀ x ∈ O, ∃ m : ℕ, normSq x = m

/-- **Finitely many elements of bounded norm.** -/
def FiniteBalls : Prop := ∀ m : ℝ, {x | x ∈ O ∧ normSq x ≤ m}.Finite

variable {O}

/-! ## 3. Upper-triangular form -/

theorem upper_mul_00 (x : ℍ[ℝ]) (U : M2) : (upper x * U) 0 0 = U 0 0 + x * U 1 0 := by
  simp [upper, mul_apply, Fin.sum_univ_two]

theorem upper_mul_01 (x : ℍ[ℝ]) (U : M2) : (upper x * U) 0 1 = U 0 1 + x * U 1 1 := by
  simp [upper, mul_apply, Fin.sum_univ_two]

theorem upper_mul_10 (x : ℍ[ℝ]) (U : M2) : (upper x * U) 1 0 = U 1 0 := by
  simp [upper, mul_apply, Fin.sum_univ_two]

theorem upper_mul_11 (x : ℍ[ℝ]) (U : M2) : (upper x * U) 1 1 = U 1 1 := by
  simp [upper, mul_apply, Fin.sum_univ_two]

theorem swap2_mul_10 (U : M2) : (swap2 * U) 1 0 = U 0 0 := by
  simp [swap2, mul_apply, Fin.sum_univ_two]

theorem swap_upper_10 (q : ℍ[ℝ]) (S : M2) : (swap2 * (upper (-q) * S)) 1 0 = S 0 0 - q * S 1 0 := by
  rw [swap2_mul_10, upper_mul_00, neg_mul, ← sub_eq_add_neg]

/-- **Euclid on the first column**: some `g ∈ Γ` makes `g S` upper-triangular. -/
theorem exists_upper (hO : ∀ x ∈ O, star x ∈ O) (hE : LeftEuclid O) (hN : IntNorm O) :
    ∀ (m : ℕ) (S : M2), InO O S → normSq (S 1 0) = m → ∃ g ∈ Gam O, ((g : M2) * S) 1 0 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hS hm
    by_cases hc : S 1 0 = 0
    · exact ⟨1, one_mem _, by simpa using hc⟩
    · obtain ⟨q, hq, hlt⟩ := hE _ (hS 0 0) _ (hS 1 0) hc
      obtain ⟨u, hu, hu'⟩ := upper_gam hO (O.neg_mem hq)
      obtain ⟨w, hw, hw'⟩ := swap2_gam hO
      have hS' : InO O ((w : M2) * ((u : M2) * S)) := hw.1.mul (hu.1.mul hS)
      have h10 : ((w : M2) * ((u : M2) * S)) 1 0 = S 0 0 - q * S 1 0 := by
        rw [hw', hu']
        exact swap_upper_10 q S
      obtain ⟨m', hm'⟩ := hN _ (hS' 1 0)
      have hlt' : m' < m := by
        rw [h10] at hm'
        have : (m' : ℝ) < m := by rw [← hm', ← hm]; exact hlt
        exact_mod_cast this
      obtain ⟨g, hg, h0⟩ := ih m' hlt' _ hS' hm'
      refine ⟨g * (w * u), mul_mem hg (mul_mem hw hu), ?_⟩
      rw [Units.val_mul, Units.val_mul]
      simpa only [Matrix.mul_assoc] using h0

theorem delta_upperTri {U : M2} (h : U 1 0 = 0) : delta (U * Uᴴ) = normSq (U 0 0) * normSq (U 1 1) := by
  simp only [delta, mul_apply, Fin.sum_univ_two, conjTranspose_apply, h, star_zero, mul_zero, zero_add, add_zero,
    re_add, self_mul_star, re_coe, map_mul, normSq_star, map_zero]
  ring

variable (O)

/-- The upper-triangular members of `Hk O n` with every entry of norm at most `n`. -/
def smallTri (n : ℝ) : Set M2 :=
  {U | U ∈ Hk O n ∧ U 1 0 = 0 ∧ normSq (U 0 0) ≤ n ∧ normSq (U 0 1) ≤ n ∧ normSq (U 1 1) ≤ n}

variable {O}

theorem one_le_normSq (hN : IntNorm O) {x : ℍ[ℝ]} (hx : x ∈ O) (h : x ≠ 0) : 1 ≤ normSq x := by
  obtain ⟨m, hm⟩ := hN x hx
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact h (normSq_eq_zero.1 (by rw [hm]; simp))
  rw [hm]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0

/-- **Every coset of `Hk O n` has a small upper-triangular member.** -/
theorem exists_smallTri (hO : ∀ x ∈ O, star x ∈ O) (hE : LeftEuclid O) (hN : IntNorm O) {n : ℝ} (hn : 0 < n)
    {S : M2} (hS : S ∈ Hk O n) : ∃ g ∈ Gam O, (g : M2) * S ∈ smallTri O n := by
  obtain ⟨m, hm⟩ := hN _ (hS.1 1 0)
  obtain ⟨g, hg, h0⟩ := exists_upper hO hE hN m S hS.1 hm
  have hU : (g : M2) * S ∈ Hk O n := gam_mul_mem_hk hg hS
  have hd := delta_upperTri h0
  rw [hU.2] at hd
  have h11 : ((g : M2) * S) 1 1 ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hd
    linarith
  have h00 : ((g : M2) * S) 0 0 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hd
    linarith
  have ha := one_le_normSq hN (hU.1 0 0) h00
  have hb := one_le_normSq hN (hU.1 1 1) h11
  obtain ⟨q, hq, hlt⟩ := hE _ (hU.1 0 1) _ (hU.1 1 1) h11
  obtain ⟨u, hu, hu'⟩ := upper_gam hO (O.neg_mem hq)
  have hV : (u : M2) * ((g : M2) * S) ∈ Hk O n := gam_mul_mem_hk hu hU
  refine ⟨u * g, mul_mem hu hg, ?_⟩
  rw [Units.val_mul, Matrix.mul_assoc]
  have e00 : ((u : M2) * ((g : M2) * S)) 0 0 = ((g : M2) * S) 0 0 := by
    rw [hu', upper_mul_00, h0, mul_zero, add_zero]
  have e01 : ((u : M2) * ((g : M2) * S)) 0 1 = ((g : M2) * S) 0 1 - q * ((g : M2) * S) 1 1 := by
    rw [hu', upper_mul_01, neg_mul, ← sub_eq_add_neg]
  have e10 : ((u : M2) * ((g : M2) * S)) 1 0 = 0 := by
    rw [hu', upper_mul_10, h0]
  have e11 : ((u : M2) * ((g : M2) * S)) 1 1 = ((g : M2) * S) 1 1 := by
    rw [hu', upper_mul_11]
  refine ⟨hV, e10, ?_, ?_, ?_⟩
  · rw [e00]
    nlinarith
  · rw [e01]
    nlinarith
  · rw [e11]
    nlinarith

theorem smallTri_finite (hF : FiniteBalls O) (n : ℝ) : (smallTri O n).Finite := by
  have hB := hF n
  refine ((hB.prod (hB.prod hB)).image (fun p : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] => !![p.1, p.2.1; 0, p.2.2])).subset ?_
  rintro U ⟨hU, h10, h00, h01, h11⟩
  refine ⟨(U 0 0, U 0 1, U 1 1), ⟨⟨hU.1 0 0, h00⟩, ⟨hU.1 0 1, h01⟩, ⟨hU.1 1 1, h11⟩⟩, ?_⟩
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [h10]

/-! ## 4. A finite set of representatives -/

variable (O)

/-- `V ∈ Γ U`. -/
def Rel (U V : M2) : Prop := ∃ g ∈ Gam O, V = (g : M2) * U

/-- A chosen member of `Γ U` inside `T`. -/
def pick (T : Set M2) (U : M2) : M2 := Classical.epsilon fun V => V ∈ T ∧ Rel O U V

variable {O}

theorem pick_spec {T : Set M2} {U : M2} (hU : U ∈ T) : pick O T U ∈ T ∧ Rel O U (pick O T U) :=
  Classical.epsilon_spec (p := fun V => V ∈ T ∧ Rel O U V) ⟨U, hU, 1, one_mem _, by simp⟩

theorem pick_congr (T : Set M2) {U U' : M2} {h : M2ˣ} (hh : h ∈ Gam O) (e : U' = (h : M2) * U) :
    pick O T U' = pick O T U := by
  have : (fun V => V ∈ T ∧ Rel O U' V) = (fun V => V ∈ T ∧ Rel O U V) := by
    funext V
    apply propext
    constructor
    · rintro ⟨hV, g, hg, rfl⟩
      exact ⟨hV, g * h, mul_mem hg hh, by rw [e, Units.val_mul, Matrix.mul_assoc]⟩
    · rintro ⟨hV, g, hg, rfl⟩
      refine ⟨hV, g * h⁻¹, mul_mem hg (inv_mem hh), ?_⟩
      rw [e, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((h⁻¹ : M2ˣ) : M2), Units.inv_mul, Matrix.one_mul]
  unfold pick
  rw [this]

/-- **The Hecke cosets have a finite set of representatives**: `T_n` exists at every `n > 0`. -/
theorem exists_isReps (hO : ∀ x ∈ O, star x ∈ O) (hE : LeftEuclid O) (hN : IntNorm O) (hF : FiniteBalls O)
    {n : ℝ} (hn : 0 < n) : ∃ R : Finset M2, IsReps O n R := by
  have hT := smallTri_finite hF n
  refine ⟨hT.toFinset.image (pick O (smallTri O n)), ⟨?_, ?_, ?_⟩⟩
  · intro r hr
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hr
    exact (pick_spec (hT.mem_toFinset.1 hU)).1.1
  · intro S hS
    obtain ⟨g, hg, hgS⟩ := exists_smallTri hO hE hN hn hS
    obtain ⟨-, h, hh, e⟩ := pick_spec hgS
    refine ⟨pick O (smallTri O n) ((g : M2) * S), Finset.mem_image.2 ⟨_, hT.mem_toFinset.2 hgS, rfl⟩,
      (h * g)⁻¹, inv_mem (mul_mem hh hg), ?_⟩
    calc S = (((h * g)⁻¹ * (h * g) : M2ˣ) : M2) * S := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = (((h * g)⁻¹ : M2ˣ) : M2) * ((h : M2) * ((g : M2) * S)) := by
          rw [Units.val_mul, Units.val_mul]
          simp only [Matrix.mul_assoc]
      _ = (((h * g)⁻¹ : M2ˣ) : M2) * pick O (smallTri O n) ((g : M2) * S) := by rw [← e]
  · intro r hr r' hr' g hg e
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨U', hU', rfl⟩ := Finset.mem_image.1 hr'
    obtain ⟨-, h, hh, eh⟩ := pick_spec (hT.mem_toFinset.1 hU)
    obtain ⟨-, h', hh', eh'⟩ := pick_spec (hT.mem_toFinset.1 hU')
    refine pick_congr _ (mul_mem (mul_mem (inv_mem hh') hg) hh) ?_
    calc U' = ((h'⁻¹ * h' : M2ˣ) : M2) * U' := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = ((h'⁻¹ : M2ˣ) : M2) * pick O (smallTri O n) U' := by rw [eh', Units.val_mul, Matrix.mul_assoc]
      _ = ((h'⁻¹ : M2ˣ) : M2) * ((g : M2) * ((h : M2) * U)) := by rw [e, eh]
      _ = ((h'⁻¹ * g * h : M2ˣ) : M2) * U := by
          rw [Units.val_mul, Units.val_mul]
          simp only [Matrix.mul_assoc]

end RH.QuaternionRung
