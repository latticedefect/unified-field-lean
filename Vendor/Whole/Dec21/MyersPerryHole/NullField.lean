import Vendor.Whole.Dec21.MyersPerryHole.Oblate

/-!
# The null field of the equal-spin metric

`J` is a complex structure on `ℝ^n` (`IsRot J`: skew, `J² = −1`): the rotation by a quarter turn in every one of the `n/2`
planes at once. The null field is
`k = dt + (z/r) dz + Σ_i ((r w_i + a (Jw)_i)/(r² + a²)) dw_i`.

* `hasPD_kk`: its derivatives, `∂_α k_i = M_{αi} + ∂_α r · A_i` with `A_i = (w_i − 2 r k_i)/P`.
* `kk_null`, `kk_geo`, `kk_optical`: `k` is null, geodesic, and `2r Σ ε ∂_α k_μ ∂_α k_ν = ∂_μ k_ν + ∂_ν k_μ`.
* `sum_kk_dr`, `sum_kk_dc`: along `k`, `r` grows at unit rate and `c` is constant.
* `sum_dkk`: `∂·k = (N − 2) r/P + 2 r/S`, `N = dim w`.

On the proof path: the field `k` of `RH.MPHole.mp_vacuumData`.
-/

set_option autoImplicit false

namespace RH.MPHole

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `J` is skew with `J² = −1`. -/
structure IsRot (J : Matrix n n ℝ) : Prop where
  skew : ∀ i j, J i j = -J j i
  sq : ∀ i j, ∑ l, J i l * J l j = if i = j then -1 else 0

/-- `(J w)_i`. -/
def jw (J : Matrix n n ℝ) (x : Ix n → ℝ) (i : n) : ℝ := ∑ j, J i j * x (Sum.inr j)

/-- The null field `k_μ`. -/
noncomputable def kk (a : ℝ) (J : Matrix n n ℝ) : Ix n → (Ix n → ℝ) → ℝ
  | Sum.inl 0 => fun _ => 1
  | Sum.inl 1 => cc a
  | Sum.inr i => fun x => (rr a x * x (Sum.inr i) + a * jw J x i) / PP a x

/-- `A_i = (w_i − 2 r k_i)/P`, the derivative of `k_i` in `r`. -/
noncomputable def AA (a : ℝ) (J : Matrix n n ℝ) (i : n) (x : Ix n → ℝ) : ℝ :=
  (x (Sum.inr i) - 2 * rr a x * kk a J (Sum.inr i) x) / PP a x

/-- `M_{αi}`: the derivative of `k_i` in `w` at fixed `r`. -/
noncomputable def MM (a : ℝ) (J : Matrix n n ℝ) (x : Ix n → ℝ) : Ix n → n → ℝ
  | Sum.inl _, _ => 0
  | Sum.inr l, i => ((if l = i then rr a x else 0) + a * J i l) / PP a x

/-- The derivatives `∂_α k_μ`. -/
noncomputable def DK (a : ℝ) (J : Matrix n n ℝ) (x : Ix n → ℝ) (α : Ix n) : Ix n → ℝ
  | Sum.inl 0 => 0
  | Sum.inl 1 => Dc a x α
  | Sum.inr i => MM a J x α i + Dr a x α * AA a J i x

theorem forall_ix {p : Ix n → Prop} (h0 : p (Sum.inl 0)) (h1 : p (Sum.inl 1)) (h2 : ∀ i, p (Sum.inr i)) : ∀ α, p α := by
  rintro (i | i)
  · fin_cases i
    · exact h0
    · exact h1
  · exact h2 i

variable {a : ℝ} {J : Matrix n n ℝ} {x : Ix n → ℝ}

theorem hasPD_jw (i : n) : HasPD (fun y => jw J y i) (fun α => Sum.elim (fun _ => 0) (fun l => J i l) α) x := by
  have h : HasPD (fun y : Ix n → ℝ => ∑ j, J i j * y (Sum.inr j))
      (fun α => ∑ j, J i j * (if α = Sum.inr j then 1 else 0)) x :=
    HasPD.sum fun j _ => (hasPD_coord (Sum.inr j)).const_mul (J i j)
  refine h.congr_d ?_
  rintro (α | l) <;> simp

theorem hasPD_kk (hx : x ∈ dom a) : ∀ μ, HasPD (kk a J μ) (fun α => DK a J x α μ) x := by
  have hP := (PP_pos hx).ne'
  refine forall_ix (hasPD_const 1) (hasPD_cc hx) fun i => ?_
  have h := (((hasPD_rr hx).mul (hasPD_coord (Sum.inr i))).add ((hasPD_jw (J := J) i).const_mul a)).div (hasPD_PP hx) hP
  refine h.congr_d ?_
  rintro (α | l)
  · simp only [DK, MM, AA, kk, Sum.elim_inl, reduceCtorEq, if_false]
    field_simp
    ring
  · simp only [DK, MM, AA, kk, Sum.elim_inr, Sum.inr.injEq]
    split_ifs <;> (field_simp; ring)

/-! ## Sums with `J` -/

section Rot

variable (hJ : IsRot J)
include hJ

theorem sum_J_jw (i : n) : ∑ l, J i l * jw J x l = -x (Sum.inr i) := by
  unfold jw
  have : ∑ l, J i l * ∑ j, J l j * x (Sum.inr j) = ∑ j, (∑ l, J i l * J l j) * x (Sum.inr j) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [this, Finset.sum_congr rfl fun j _ => by rw [hJ.sq]]
  simp

theorem sum_w_jw : ∑ i, x (Sum.inr i) * jw J x i = 0 := by
  have h1 : ∑ i, x (Sum.inr i) * jw J x i = ∑ i, ∑ j, J i j * (x (Sum.inr i) * x (Sum.inr j)) := by
    unfold jw; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, J i j * (x (Sum.inr i) * x (Sum.inr j)) = -∑ i, ∑ j, J i j * (x (Sum.inr i) * x (Sum.inr j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hJ.skew j i]; ring
  linarith

theorem sum_jw_sq : ∑ i, jw J x i ^ 2 = ∑ i, x (Sum.inr i) ^ 2 := by
  have h1 : ∑ i, jw J x i ^ 2 = ∑ i, ∑ j, J i j * x (Sum.inr j) * jw J x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sq]; rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : ∑ i, J i j * x (Sum.inr j) * jw J x i = -x (Sum.inr j) * ∑ i, J j i * jw J x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hJ.skew i j]; ring
  rw [h2, sum_J_jw hJ]; ring

variable (hx : x ∈ dom a)
include hx

theorem sum_w_kk : ∑ i, x (Sum.inr i) * kk a J (Sum.inr i) x = rr a x * (1 - cc a x ^ 2) := by
  have hP := PP_pos hx
  have h : ∑ i, x (Sum.inr i) * kk a J (Sum.inr i) x
      = rr a x / PP a x * (∑ i, x (Sum.inr i) ^ 2) + a / PP a x * ∑ i, x (Sum.inr i) * jw J x i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [kk]; ring
  rw [h, sum_w_jw hJ, wsq_eq hx]; field_simp; ring

theorem sum_kk_kk : ∑ i, kk a J (Sum.inr i) x ^ 2 = 1 - cc a x ^ 2 := by
  have hP := PP_pos hx
  have h : ∑ i, kk a J (Sum.inr i) x ^ 2
      = rr a x ^ 2 / PP a x ^ 2 * (∑ i, x (Sum.inr i) ^ 2) + a ^ 2 / PP a x ^ 2 * (∑ i, jw J x i ^ 2)
        + 2 * rr a x * a / PP a x ^ 2 * ∑ i, x (Sum.inr i) * jw J x i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [kk]; ring
  rw [h, sum_w_jw hJ, sum_jw_sq hJ, wsq_eq hx]; field_simp; unfold PP; ring

theorem kk_null : ∑ α, sgn α * kk a J α x * kk a J α x = 0 := by
  have h := sum_ix fun α => kk a J α x * kk a J α x
  have h2 := sum_kk_kk hJ hx
  simp only [← mul_assoc] at h
  rw [h]
  simp only [← sq, h2]
  simp only [kk]; ring

theorem sum_kk_dr : ∑ α, sgn α * (kk a J α x * Dr a x α) = 1 := by
  have hS := SS_pos hx
  rw [sum_ix]
  have : ∑ l, kk a J (Sum.inr l) x * Dr a x (Sum.inr l)
      = rr a x / SS a x * ∑ l, x (Sum.inr l) * kk a J (Sum.inr l) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by simp only [Dr]; ring
  rw [this, sum_w_kk hJ hx]; simp only [Dr, kk]; field_simp; unfold SS PP; ring

theorem sum_kk_dc : ∑ α, sgn α * (kk a J α x * Dc a x α) = 0 := by
  have hS := SS_pos hx
  rw [sum_ix]
  have : ∑ l, kk a J (Sum.inr l) x * Dc a x (Sum.inr l)
      = -(cc a x / SS a x) * ∑ l, x (Sum.inr l) * kk a J (Sum.inr l) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by simp only [Dc]; ring
  rw [this, sum_w_kk hJ hx]; simp only [Dc, kk]; field_simp; ring

theorem sum_kk_MM (i : n) : ∑ α, sgn α * (kk a J α x * MM a J x α i) = -AA a J i x := by
  have hP := PP_pos hx
  rw [sum_ix]
  have h : ∑ l, kk a J (Sum.inr l) x * MM a J x (Sum.inr l) i
      = rr a x / PP a x * (∑ l, if l = i then kk a J (Sum.inr l) x else 0)
        + a * rr a x / PP a x ^ 2 * (∑ l, J i l * x (Sum.inr l)) + a ^ 2 / PP a x ^ 2 * ∑ l, J i l * jw J x l := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [MM, kk]
    split_ifs <;> ring
  rw [h, sum_J_jw hJ, show ∑ l, J i l * x (Sum.inr l) = jw J x i from rfl]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, MM, AA, kk]
  field_simp; unfold PP; ring

theorem kk_geo : ∀ μ, ∑ α, sgn α * kk a J α x * DK a J x α μ = 0 := by
  refine forall_ix ?_ ?_ fun i => ?_
  · simp [DK]
  · simpa only [mul_assoc, DK] using sum_kk_dc hJ hx
  · have : ∑ α, sgn α * kk a J α x * DK a J x α (Sum.inr i)
        = (∑ α, sgn α * (kk a J α x * MM a J x α i)) + (∑ α, sgn α * (kk a J α x * Dr a x α)) * AA a J i x := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by simp only [DK]; ring
    rw [this, sum_kk_MM hJ hx, sum_kk_dr hJ hx]; ring

theorem sum_MM_MM (i j : n) : ∑ α, sgn α * (MM a J x α i * MM a J x α j) = if i = j then 1 / PP a x else 0 := by
  have hP := PP_pos hx
  rw [sum_ix]
  have h : ∑ l, MM a J x (Sum.inr l) i * MM a J x (Sum.inr l) j
      = 1 / PP a x ^ 2 * ((∑ l, if l = i then (if l = j then rr a x ^ 2 else 0) else 0)
        + a * rr a x * (∑ l, if l = i then J j l else 0) + a * rr a x * (∑ l, if l = j then J i l else 0)
        - a ^ 2 * ∑ l, J i l * J l j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [MM]
    rw [hJ.skew l j]
    split_ifs <;> ring
  rw [h, hJ.sq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, MM]
  rw [hJ.skew j i]
  split_ifs
  · field_simp; unfold PP; ring
  · ring

omit hJ in
theorem sum_MM_dr (i : n) : ∑ α, sgn α * (MM a J x α i * Dr a x α) = rr a x * kk a J (Sum.inr i) x / SS a x := by
  have hP := PP_pos hx
  have hS := SS_pos hx
  rw [sum_ix]
  have h : ∑ l, MM a J x (Sum.inr l) i * Dr a x (Sum.inr l)
      = rr a x / (PP a x * SS a x) * ((∑ l, if l = i then rr a x * x (Sum.inr l) else 0)
        + a * ∑ l, J i l * x (Sum.inr l)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [MM, Dr]
    split_ifs <;> (field_simp; try ring)
  rw [h, show ∑ l, J i l * x (Sum.inr l) = jw J x i from rfl]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, MM, kk]
  field_simp; ring

omit hJ in
theorem sum_MM_dc (i : n) : ∑ α, sgn α * (MM a J x α i * Dc a x α) = -(cc a x * kk a J (Sum.inr i) x / SS a x) := by
  have hP := PP_pos hx
  have hS := SS_pos hx
  rw [sum_ix]
  have h : ∑ l, MM a J x (Sum.inr l) i * Dc a x (Sum.inr l)
      = -(cc a x / (PP a x * SS a x)) * ((∑ l, if l = i then rr a x * x (Sum.inr l) else 0)
        + a * ∑ l, J i l * x (Sum.inr l)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [MM, Dc]
    split_ifs <;> (field_simp; try ring)
  rw [h, show ∑ l, J i l * x (Sum.inr l) = jw J x i from rfl]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, MM, kk]
  field_simp; ring

/-- `∂·k = (N − 2) r/P + 2 r/S`. -/
theorem sum_dkk : ∑ α, sgn α * DK a J x α α = (Fintype.card n - 2) * rr a x / PP a x + 2 * rr a x / SS a x := by
  have hP := PP_pos hx
  have hS := SS_pos hx
  rw [sum_ix]
  have h : ∑ l, DK a J x (Sum.inr l) (Sum.inr l)
      = Fintype.card n * (rr a x / PP a x) + rr a x / (SS a x * PP a x) * (∑ l, x (Sum.inr l) ^ 2)
        - 2 * rr a x ^ 2 / (SS a x * PP a x) * ∑ l, x (Sum.inr l) * kk a J (Sum.inr l) x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h0 : J l l = 0 := by have := hJ.skew l l; linarith
    simp only [DK, MM, AA, Dr, if_true, h0]
    field_simp; ring
  rw [h, wsq_eq hx, sum_w_kk hJ hx]
  simp only [DK, Dc]
  field_simp; unfold SS PP; ring

/-- The optical equation `2 r Σ ε ∂_α k_μ ∂_α k_ν = ∂_μ k_ν + ∂_ν k_μ`. -/
theorem kk_optical : ∀ μ ν, 2 * rr a x * ∑ α, sgn α * (DK a J x α μ * DK a J x α ν) = DK a J x μ ν + DK a J x ν μ := by
  have hP := PP_pos hx
  have hS := SS_pos hx
  have hz : ∀ i : n, ∑ α, sgn α * (Dc a x α * (MM a J x α i + Dr a x α * AA a J i x))
      = -(cc a x * kk a J (Sum.inr i) x / SS a x) := by
    intro i
    rw [← sum_MM_dc hx i, ← add_zero (∑ α, sgn α * (MM a J x α i * Dc a x α)),
      show (0 : ℝ) = (∑ α, sgn α * (Dr a x α * Dc a x α)) * AA a J i x by rw [sum_rr_cc hx, zero_mul], Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  refine forall_ix ?_ ?_ fun i => ?_
  · refine forall_ix ?_ ?_ fun j => ?_
    · simp [DK]
    · simp [DK, Dc]
    · simp [DK, MM, Dr]
  · refine forall_ix ?_ ?_ fun j => ?_
    · simp [DK, Dc]
    · simp only [DK]; rw [sum_cc_cc hx]; simp only [Dc]; field_simp; ring
    · simp only [DK]; rw [hz]; simp only [MM, Dr, Dc, AA, kk]; field_simp; ring
  · refine forall_ix ?_ ?_ fun j => ?_
    · simp [DK, MM, Dr]
    · simp only [DK]
      rw [show ∑ α, sgn α * ((MM a J x α i + Dr a x α * AA a J i x) * Dc a x α)
          = ∑ α, sgn α * (Dc a x α * (MM a J x α i + Dr a x α * AA a J i x)) from
        Finset.sum_congr rfl fun α _ => by ring, hz]
      simp only [MM, Dr, Dc, AA, kk]; field_simp; ring
    · simp only [DK]
      have h : ∑ α, sgn α * ((MM a J x α i + Dr a x α * AA a J i x) * (MM a J x α j + Dr a x α * AA a J j x))
          = (∑ α, sgn α * (MM a J x α i * MM a J x α j)) + (∑ α, sgn α * (MM a J x α i * Dr a x α)) * AA a J j x
            + (∑ α, sgn α * (MM a J x α j * Dr a x α)) * AA a J i x
            + (∑ α, sgn α * (Dr a x α * Dr a x α)) * (AA a J i x * AA a J j x) := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ => by ring
      rw [h, sum_MM_MM hJ hx, sum_MM_dr hx, sum_MM_dr hx, sum_rr_rr hx]
      have hi : x (Sum.inr i) = PP a x * AA a J i x + 2 * rr a x * kk a J (Sum.inr i) x := by unfold AA; field_simp; ring
      have hj : x (Sum.inr j) = PP a x * AA a J j x + 2 * rr a x * kk a J (Sum.inr j) x := by unfold AA; field_simp; ring
      simp only [MM, Dr]
      rw [hi, hj, hJ.skew j i]
      by_cases hij : i = j
      · subst hij; simp only [if_true]; field_simp; ring
      · rw [if_neg hij, if_neg hij, if_neg (Ne.symm hij)]; field_simp; ring

end Rot

end RH.MPHole
