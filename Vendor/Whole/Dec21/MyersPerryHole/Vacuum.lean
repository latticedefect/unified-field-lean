import Vendor.Whole.Dec21.MyersPerryHole.NullField
import Vendor.Whole.Dec21.MyersPerryHole.KerrSchildRicci

/-!
# The equal-spin Myers–Perry metric is Ricci-flat in every even dimension

Spacetime dimension `d = 2m + 4`: the coordinates are `(t, z, w)` with `w ∈ ℝ^{2(m+1)}`, so there are `m + 1` rotation planes.
The metric is `mp m μ a J = diag(−1, 1, …, 1) + H k k` with `H = μ r/((r² + a²)^m (r² + a² c²))` and the null field `k` of
`RH.MPHole.kk`. At `m = 0` it is Kerr's metric in `d = 4` (`μ = 2M`), at `m = 2` the three-plane metric in `d = 8`.

* `mp_vacuumData`: `H`, `ψ = H/r` and `k` satisfy the flat-space equations of `VacuumData`.
* `mp_ricci`: **every component of the Ricci tensor vanishes** at every point with `r > 0`, for every mass and spin.

On the proof path: Einstein's vacuum equation in `RH.MPHole.mp_isVacuumBlackHole`.
-/

set_option autoImplicit false

namespace RH.MPHole

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `ψ = μ/((r² + a²)^m (r² + a² c²))`. -/
noncomputable def psi (m : ℕ) (μ a : ℝ) (x : Ix n → ℝ) : ℝ := μ / (PP a x ^ m * SS a x)

/-- `H = r ψ`. -/
noncomputable def HH (m : ℕ) (μ a : ℝ) (x : Ix n → ℝ) : ℝ := rr a x * psi m μ a x

/-- The metric of the equal-spin Myers–Perry hole in dimension `2m + 4`, mass parameter `μ`, spin `a` in every plane. -/
noncomputable def mp (m : ℕ) (μ a : ℝ) (J : Matrix n n ℝ) : (Ix n → ℝ) → Matrix (Ix n) (Ix n) ℝ :=
  ks sgn (HH m μ a) (kk a J)

/-- `∂H/∂r`. -/
noncomputable def U1 (m : ℕ) (μ a : ℝ) (x : Ix n → ℝ) : ℝ :=
  psi m μ a x * (1 - 2 * m * rr a x ^ 2 / PP a x - 2 * rr a x ^ 2 / SS a x)

/-- `∂H/∂c`. -/
noncomputable def U2 (m : ℕ) (μ a : ℝ) (x : Ix n → ℝ) : ℝ := -(2 * a ^ 2) * (rr a x * cc a x * psi m μ a x / SS a x)

variable {m : ℕ} {μ a : ℝ} {J : Matrix n n ℝ} {x : Ix n → ℝ}

theorem hasPD_psi (hx : x ∈ dom a) :
    HasPD (psi m μ a) (fun α => -(psi m μ a x) *
      ((2 * m * rr a x / PP a x + 2 * rr a x / SS a x) * Dr a x α + 2 * a ^ 2 * cc a x / SS a x * Dc a x α)) x := by
  have hP := (PP_pos hx).ne'
  have hS := (SS_pos hx).ne'
  have h := (hasPD_const μ).div (((hasPD_PP hx).pow m).mul (hasPD_SS hx)) (mul_ne_zero (pow_ne_zero m hP) hS)
  refine h.congr_d fun α => ?_
  have hm : (m : ℝ) * PP a x ^ (m - 1) = m * PP a x ^ m / PP a x := by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rw [show (m : ℝ) * PP a x ^ (m - 1) * (2 * rr a x * Dr a x α)
    = (m * PP a x ^ m / PP a x) * (2 * rr a x * Dr a x α) by rw [hm]]
  unfold psi
  have hQ : PP a x ^ m ≠ 0 := pow_ne_zero m hP
  generalize PP a x ^ m = Q at hQ ⊢
  field_simp
  ring

theorem hasPD_HH (hx : x ∈ dom a) :
    HasPD (HH m μ a) (fun α => U1 m μ a x * Dr a x α + U2 m μ a x * Dc a x α) x :=
  ((hasPD_rr hx).mul (hasPD_psi hx)).congr_d fun α => by unfold U1 U2; ring

theorem hasPD_U1 (hx : x ∈ dom a) : ∃ e : ℝ, HasPD (U1 m μ a) (fun α =>
    psi m μ a x * (-(2 * m * rr a x / PP a x + 2 * rr a x / SS a x)
        * (1 - 2 * m * rr a x ^ 2 / PP a x - 2 * rr a x ^ 2 / SS a x)
      - 4 * m * rr a x / PP a x + 4 * m * rr a x ^ 3 / PP a x ^ 2 - 4 * rr a x / SS a x + 4 * rr a x ^ 3 / SS a x ^ 2)
        * Dr a x α + e * Dc a x α) x := by
  have hP := (PP_pos hx).ne'
  have hS := (SS_pos hx).ne'
  refine ⟨psi m μ a x * (-(2 * a ^ 2 * cc a x / SS a x) * (1 - 2 * m * rr a x ^ 2 / PP a x - 2 * rr a x ^ 2 / SS a x)
    + 4 * a ^ 2 * cc a x * rr a x ^ 2 / SS a x ^ 2), ?_⟩
  have h := (hasPD_psi (m := m) (μ := μ) hx).mul (((hasPD_const 1).sub
    ((((hasPD_rr hx).pow 2).const_mul (2 * m)).div (hasPD_PP hx) hP)).sub
      ((((hasPD_rr hx).pow 2).const_mul 2).div (hasPD_SS hx) hS))
  refine h.congr_d fun α => ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

theorem hasPD_U2 (hx : x ∈ dom a) : ∃ e : ℝ, HasPD (U2 m μ a) (fun α => e * Dr a x α +
    -(2 * a ^ 2 * rr a x * psi m μ a x) * (1 / SS a x - 4 * a ^ 2 * cc a x ^ 2 / SS a x ^ 2) * Dc a x α) x := by
  have hP := (PP_pos hx).ne'
  have hS := (SS_pos hx).ne'
  refine ⟨-(2 * a ^ 2 * cc a x * psi m μ a x) * (1 / SS a x
    - rr a x * (2 * m * rr a x / PP a x + 2 * rr a x / SS a x) / SS a x - 2 * rr a x ^ 2 / SS a x ^ 2), ?_⟩
  have h := ((((hasPD_rr hx).mul (hasPD_cc hx)).mul (hasPD_psi (m := m) (μ := μ) hx)).div (hasPD_SS hx) hS).const_mul
    (-(2 * a ^ 2))
  refine h.congr_d fun α => ?_
  field_simp
  ring

/-- `H` is harmonic. -/
theorem HH_harmonic (hcard : Fintype.card n = 2 * (m + 1)) (hx : x ∈ dom a) :
    ∑ α, sgn α * pd α (pd α (HH m μ a)) x = 0 := by
  have hP := (PP_pos hx).ne'
  have hS := (SS_pos hx).ne'
  obtain ⟨e1, h1⟩ := hasPD_U1 (m := m) (μ := μ) hx
  obtain ⟨e2, h2⟩ := hasPD_U2 (m := m) (μ := μ) hx
  set E1 := psi m μ a x * (-(2 * m * rr a x / PP a x + 2 * rr a x / SS a x)
        * (1 - 2 * m * rr a x ^ 2 / PP a x - 2 * rr a x ^ 2 / SS a x)
      - 4 * m * rr a x / PP a x + 4 * m * rr a x ^ 3 / PP a x ^ 2 - 4 * rr a x / SS a x + 4 * rr a x ^ 3 / SS a x ^ 2)
    with hE1
  set E2 := -(2 * a ^ 2 * rr a x * psi m μ a x) * (1 / SS a x - 4 * a ^ 2 * cc a x ^ 2 / SS a x ^ 2) with hE2
  have key : ∀ α, pd α (pd α (HH m μ a)) x
      = E1 * (Dr a x α * Dr a x α) + (e1 + e2) * (Dr a x α * Dc a x α) + E2 * (Dc a x α * Dc a x α)
        + U1 m μ a x * DDr a x α + U2 m μ a x * DDc a x α := by
    intro α
    obtain ⟨d1, hd1, hd1'⟩ := hasPD_Dr hx α
    obtain ⟨d2, hd2, hd2'⟩ := hasPD_Dc hx α
    have hloc : pd α (HH m μ a) =ᶠ[nhds x] fun y => U1 m μ a y * Dr a y α + U2 m μ a y * Dc a y α := by
      filter_upwards [isOpen_dom.mem_nhds hx] with y hy
      exact (hasPD_HH hy).pd α
    rw [pd_congr hloc, ((h1.mul hd1).add (h2.mul hd2)).pd α, hd1', hd2']
    ring
  have hsum : ∑ α, sgn α * pd α (pd α (HH m μ a)) x
      = E1 * (∑ α, sgn α * (Dr a x α * Dr a x α)) + (e1 + e2) * (∑ α, sgn α * (Dr a x α * Dc a x α))
        + E2 * (∑ α, sgn α * (Dc a x α * Dc a x α)) + U1 m μ a x * (∑ α, sgn α * DDr a x α)
        + U2 m μ a x * ∑ α, sgn α * DDc a x α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [key]; ring
  rw [hsum, sum_rr_rr hx, sum_rr_cc hx, sum_cc_cc hx, sum_ddr hx, sum_ddc hx, hcard, hE1, hE2]
  unfold U1 U2
  push_cast
  generalize psi m μ a x = ψ
  field_simp
  unfold SS PP
  ring

/-! ## The transport equation -/

theorem hasPD_MM (hx : x ∈ dom a) (α : Ix n) (i : n) : ∃ d, HasPD (fun y => MM a J y α i) d x ∧
    d α = ((if α = Sum.inr i then Dr a x α else 0) - 2 * rr a x * Dr a x α * MM a J x α i) / PP a x := by
  have hP := (PP_pos hx).ne'
  rcases α with α | l
  · exact ⟨_, hasPD_const 0, by simp [MM]⟩
  · by_cases hl : l = i
    · subst hl
      refine ⟨_, ((hasPD_rr hx).add (hasPD_const (a * J l l))).div (hasPD_PP hx) hP |>.congr_f
        (Filter.Eventually.of_forall fun y => by simp only [MM, if_true]), ?_⟩
      simp only [MM, if_true]
      field_simp
      ring
    · refine ⟨_, ((hasPD_const (0 + a * J i l)).div (hasPD_PP hx) hP).congr_f
        (Filter.Eventually.of_forall fun y => by simp only [MM, if_neg hl]), ?_⟩
      simp only [MM, if_neg hl, Sum.inr.injEq]
      field_simp

theorem hasPD_AA (hx : x ∈ dom a) (i : n) :
    HasPD (AA a J i) (fun β => ((if β = Sum.inr i then 1 else 0)
      - 2 * (Dr a x β * kk a J (Sum.inr i) x + rr a x * DK a J x β (Sum.inr i)) - 2 * rr a x * Dr a x β * AA a J i x)
        / PP a x) x := by
  have hP := (PP_pos hx).ne'
  have h := ((hasPD_coord (Sum.inr i)).sub (((hasPD_rr hx).const_mul 2).mul (hasPD_kk (J := J) hx (Sum.inr i)))).div
    (hasPD_PP hx) hP
  refine h.congr_d fun β => ?_
  unfold AA
  generalize DK a J x β (Sum.inr i) = q
  field_simp

/-- `2 ∂H·∂k_μ + H □k_μ = ∂_μ ψ`. -/
theorem kk_transport (hcard : Fintype.card n = 2 * (m + 1)) (hx : x ∈ dom a) : ∀ μ',
    ∑ α, sgn α * (2 * (pd α (HH m μ a) x * pd α (kk a J μ') x) + HH m μ a x * pd α (pd α (kk a J μ')) x)
      = pd μ' (psi m μ a) x := by
  have hP := (PP_pos hx).ne'
  have hS := (SS_pos hx).ne'
  have hcast : (Fintype.card n : ℝ) = 2 * (m + 1) := by rw [hcard]; push_cast; ring
  refine forall_ix ?_ ?_ fun i => ?_
  · have h0 : ∀ α, pd α (kk a J (Sum.inl 0)) = fun _ => 0 := fun α => funext fun y => (hasPD_const 1).pd α
    have h00 : ∀ α : Ix n, pd α (fun _ : Ix n → ℝ => (0 : ℝ)) x = 0 := fun α => (hasPD_const 0).pd α
    rw [(hasPD_psi hx).pd]
    simp only [h0, h00, Dr, Dc]
    simp
  · have key : ∀ α, 2 * (pd α (HH m μ a) x * pd α (kk a J (Sum.inl 1)) x)
        + HH m μ a x * pd α (pd α (kk a J (Sum.inl 1))) x
        = 2 * U1 m μ a x * (Dr a x α * Dc a x α) + 2 * U2 m μ a x * (Dc a x α * Dc a x α) + HH m μ a x * DDc a x α := by
      intro α
      obtain ⟨d2, hd2, hd2'⟩ := hasPD_Dc hx α
      have hloc : pd α (kk a J (Sum.inl 1)) =ᶠ[nhds x] fun y => Dc a y α := by
        filter_upwards [isOpen_dom.mem_nhds hx] with y hy
        exact (hasPD_cc hy).pd α
      rw [pd_congr hloc, hd2.pd, hd2', hloc.eq_of_nhds, (hasPD_HH hx).pd]
      ring
    have hsum : ∑ α, sgn α * (2 * (pd α (HH m μ a) x * pd α (kk a J (Sum.inl 1)) x)
        + HH m μ a x * pd α (pd α (kk a J (Sum.inl 1))) x)
        = 2 * U1 m μ a x * (∑ α, sgn α * (Dr a x α * Dc a x α)) + 2 * U2 m μ a x * (∑ α, sgn α * (Dc a x α * Dc a x α))
          + HH m μ a x * ∑ α, sgn α * DDc a x α := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by rw [key]; ring
    rw [hsum, sum_rr_cc hx, sum_cc_cc hx, sum_ddc hx, (hasPD_psi hx).pd, hcast]
    simp only [Dr, Dc]
    unfold U2 HH
    generalize psi m μ a x = ψ
    field_simp
    unfold SS PP
    ring
  · set A := AA a J i x with hA
    set K := kk a J (Sum.inr i) x with hK
    have key : ∀ α, 2 * (pd α (HH m μ a) x * pd α (kk a J (Sum.inr i)) x)
        + HH m μ a x * pd α (pd α (kk a J (Sum.inr i))) x
        = 2 * U1 m μ a x * (MM a J x α i * Dr a x α) + 2 * U1 m μ a x * A * (Dr a x α * Dr a x α)
          + 2 * U2 m μ a x * (MM a J x α i * Dc a x α) + 2 * U2 m μ a x * A * (Dr a x α * Dc a x α)
          + HH m μ a x * (2 / PP a x * (if α = Sum.inr i then Dr a x α else 0)
            - 4 * rr a x / PP a x * (MM a J x α i * Dr a x α) + A * DDr a x α
            - (2 * K / PP a x + 4 * rr a x * A / PP a x) * (Dr a x α * Dr a x α)) := by
      intro α
      obtain ⟨d1, hd1, hd1'⟩ := hasPD_Dr hx α
      obtain ⟨d3, hd3, hd3'⟩ := hasPD_MM (J := J) hx α i
      have hloc : pd α (kk a J (Sum.inr i)) =ᶠ[nhds x] fun y => MM a J y α i + Dr a y α * AA a J i y := by
        filter_upwards [isOpen_dom.mem_nhds hx] with y hy
        exact (hasPD_kk hy (Sum.inr i)).pd α
      rw [pd_congr hloc, (hd3.add (hd1.mul (hasPD_AA hx i))).pd, hd1', hd3', hloc.eq_of_nhds, (hasPD_HH hx).pd]
      simp only [DK, ← hA, ← hK]
      split_ifs <;> ring
    have hsum : ∑ α, sgn α * (2 * (pd α (HH m μ a) x * pd α (kk a J (Sum.inr i)) x)
        + HH m μ a x * pd α (pd α (kk a J (Sum.inr i))) x)
        = 2 * U1 m μ a x * (∑ α, sgn α * (MM a J x α i * Dr a x α))
          + 2 * U1 m μ a x * A * (∑ α, sgn α * (Dr a x α * Dr a x α))
          + 2 * U2 m μ a x * (∑ α, sgn α * (MM a J x α i * Dc a x α))
          + 2 * U2 m μ a x * A * (∑ α, sgn α * (Dr a x α * Dc a x α))
          + HH m μ a x * (2 / PP a x * (∑ α, sgn α * (if α = Sum.inr i then Dr a x α else 0))
            - 4 * rr a x / PP a x * (∑ α, sgn α * (MM a J x α i * Dr a x α)) + A * (∑ α, sgn α * DDr a x α)
            - (2 * K / PP a x + 4 * rr a x * A / PP a x) * ∑ α, sgn α * (Dr a x α * Dr a x α)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ => by rw [key]; ring
    have hite : ∑ α, sgn α * (if α = Sum.inr i then Dr a x α else 0) = Dr a x (Sum.inr i) := by
      simp [sgn]
    have hw : x (Sum.inr i) = PP a x * A + 2 * rr a x * K := by rw [hA, hK]; unfold AA; field_simp; ring
    rw [hsum, hite, sum_MM_dr hx, sum_MM_dc hx, sum_rr_rr hx, sum_rr_cc hx, sum_ddr hx, (hasPD_psi hx).pd, hcast]
    simp only [Dr, Dc, ← hK]
    rw [hw]
    unfold U1 U2 HH
    generalize psi m μ a x = ψ
    field_simp
    unfold SS PP
    ring

theorem contDiffAt_psi {N : WithTop ℕ∞} (hx : x ∈ dom a) : ContDiffAt ℝ N (psi m μ a) x :=
  contDiffAt_const.div (((contDiffAt_PP hx).pow m).mul (contDiffAt_SS hx))
    (mul_ne_zero (pow_ne_zero m (PP_pos hx).ne') (SS_pos hx).ne')

theorem contDiffAt_HH {N : WithTop ℕ∞} (hx : x ∈ dom a) : ContDiffAt ℝ N (HH m μ a) x :=
  (contDiffAt_rr hx).mul (contDiffAt_psi hx)

theorem contDiffAt_kk {N : WithTop ℕ∞} (hx : x ∈ dom a) : ∀ i, ContDiffAt ℝ N (kk a J i) x := by
  refine forall_ix contDiffAt_const (contDiffAt_cc hx) fun i => ?_
  refine ContDiffAt.div (((contDiffAt_rr hx).mul (by fun_prop)).add (contDiffAt_const.mul ?_)) (contDiffAt_PP hx)
    (PP_pos hx).ne'
  unfold jw; fun_prop

theorem sgn_sq (i : Ix n) : sgn i * sgn i = 1 := by
  revert i; exact forall_ix (by simp [sgn]) (by simp [sgn]) fun i => by simp [sgn]

/-- The equal-spin metric satisfies the flat-space equations of a vacuum Kerr–Schild metric. -/
theorem mp_vacuumData (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (μ a : ℝ) :
    VacuumData sgn (dom a) (HH m μ a) (psi m μ a) (kk a J) where
  isOpen := isOpen_dom
  sq := sgn_sq
  cH _ hx := contDiffAt_HH hx
  cψ _ hx := (contDiffAt_psi (N := 1) hx).differentiableAt (by norm_num)
  ck i _ hx := contDiffAt_kk hx i
  null _ hx := kk_null hJ hx
  geo x hx μ' := by
    rw [← kk_geo hJ hx μ']
    exact Finset.sum_congr rfl fun α _ => by rw [(hasPD_kk hx μ').pd]
  optical x hx μ' ν := by
    have h := kk_optical hJ hx μ' ν
    have h2 : ∑ α, sgn α * (pd α (kk a J μ') x * pd α (kk a J ν) x) = ∑ α, sgn α * (DK a J x α μ' * DK a J x α ν) :=
      Finset.sum_congr rfl fun α _ => by rw [(hasPD_kk hx μ').pd, (hasPD_kk hx ν).pd]
    rw [h2, (hasPD_kk hx μ').pd, (hasPD_kk hx ν).pd, ← h]
    unfold HH; ring
  harmonic _ hx := HH_harmonic hcard hx
  transport _ hx := kk_transport hcard hx
  divergence x hx := by
    have h1 : ∑ α, sgn α * kk a J α x * pd α (HH m μ a) x
        = U1 m μ a x * (∑ α, sgn α * (kk a J α x * Dr a x α)) + U2 m μ a x * ∑ α, sgn α * (kk a J α x * Dc a x α) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by rw [(hasPD_HH hx).pd]; ring
    have h2 : ∑ α, sgn α * pd α (kk a J α) x = ∑ α, sgn α * DK a J x α α :=
      Finset.sum_congr rfl fun α _ => by rw [(hasPD_kk hx α).pd]
    rw [h1, h2, sum_kk_dr hJ hx, sum_kk_dc hJ hx, sum_dkk hJ hx, hcard]
    unfold U1 HH; push_cast; ring
  conserved x hx := by
    have h1 : ∑ α, sgn α * kk a J α x * pd α (psi m μ a) x
        = -(psi m μ a x) * ((2 * m * rr a x / PP a x + 2 * rr a x / SS a x) * (∑ α, sgn α * (kk a J α x * Dr a x α))
          + 2 * a ^ 2 * cc a x / SS a x * ∑ α, sgn α * (kk a J α x * Dc a x α)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by rw [(hasPD_psi hx).pd]; ring
    have h2 : ∑ α, sgn α * pd α (kk a J α) x = ∑ α, sgn α * DK a J x α α :=
      Finset.sum_congr rfl fun α _ => by rw [(hasPD_kk hx α).pd]
    rw [h1, h2, sum_kk_dr hJ hx, sum_kk_dc hJ hx, sum_dkk hJ hx, hcard]
    push_cast; ring

/-- **Einstein's vacuum equation for the equal-spin Myers–Perry metric, in every even dimension `d = 2m + 4`**: every
component of the Ricci tensor vanishes wherever `r > 0`, for every mass parameter `μ` and spin `a`. -/
theorem mp_ricci (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (μ a : ℝ) {x : Ix n → ℝ} (hx : x ∈ dom a)
    (σ ν : Ix n) : ricci (mp m μ a J) σ ν x = 0 :=
  ricci_kerrSchild (mp_vacuumData hcard hJ μ a) hx σ ν

end RH.MPHole
