import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Vacuum
import Vendor.Whole.Dec21.BilliardBound.ReflectionGroup

/-!
# The table of Bianchi IX

The logarithms of the scale factors are `b = −β`, `β = (β₁, β₂, β₃) s x y` in the coordinates of `RH.Vesica`.

* `curvWall i` is the wall `2βᵢ` of the term `e^(4 bᵢ)`; `curvWall 0` is `RH.WallLattice.wall3 0`, the wall `β₁ = 0` of the tree's table.
* `wallPot_tendsto_zero`, `wallPot_tendsto_atTop`: as `s → ∞` the potential tends to `0` where all `βᵢ > 0` and to `+∞` where one
  is negative: three sharp walls, the sides of `bigTable`, the ideal triangle with vertices `0, 1, ∞`.
* `beta_wallRefl`, `beta_halfRefl`, `beta_unitRefl`: the reflections of the DeWitt form in the three walls, and the permutations of
  the axes, are maps of the half-plane in `RH.BilliardBound.W`.
* `closure_eq_W`: together they generate `W`. `exists_unique_relabel`: off the symmetry walls exactly one relabelling of the axes
  carries a point of the big table into `RH.BilliardBound.tile`.
* `mixmaster_relabel`: relabelling the axes carries vacuum solutions to vacuum solutions.

On the proof path: the record's table is the configuration space of vacuum Bianchi IX modulo relabelling of the axes, and its
group is the one of Einstein's walls.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt chamber betaVec_mem_chamber)
open RH.WallLattice (betaVec reflect3 wall3 on3 pairD)
open RH.BilliardBound (W rho JZ tile toR toSL J_re J_im)
open Real (exp)
open UpperHalfPlane Filter
open scoped BigOperators Topology MatrixGroups Modular

/-! ## 1. Relabelling the axes -/

/-- `wallPot = ∑ e² − ½ (∑ e)²`, `eᵢ = e^(2 bᵢ)`. -/
theorem wallPot_symm (b : Fin 3 → ℝ) :
    wallPot b = ∑ i, exp (2 * b i) ^ 2 - 1 / 2 * (∑ i, exp (2 * b i)) ^ 2 := by
  rw [wallPot_eq, Fin.sum_univ_three, Fin.sum_univ_three]; ring

/-- `wallForce i = wallPot − 2 eᵢ² + eᵢ ∑ e`. -/
theorem wallForce_symm (b : Fin 3 → ℝ) (i : Fin 3) :
    wallForce b i = wallPot b - 2 * exp (2 * b i) ^ 2 + exp (2 * b i) * ∑ j, exp (2 * b j) := by
  rw [wallPot_eq, Fin.sum_univ_three]
  fin_cases i
  · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, wallForce_zero]; ring
  · rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, wallForce_one]; ring
  · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, wallForce_two]; ring

theorem wallPot_relabel (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℝ) : wallPot (fun i => b (σ i)) = wallPot b := by
  rw [wallPot_symm, wallPot_symm, Equiv.sum_comp σ fun i => exp (2 * b i) ^ 2, Equiv.sum_comp σ fun i => exp (2 * b i)]

theorem wallForce_relabel (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℝ) (i : Fin 3) :
    wallForce (fun i => b (σ i)) i = wallForce b (σ i) := by
  rw [wallForce_symm, wallForce_symm, wallPot_relabel, Equiv.sum_comp σ fun i => exp (2 * b i)]

theorem dewitt_relabel (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) : dewitt (fun i => v (σ i)) = dewitt v := by
  rw [dewitt, dewitt, Equiv.sum_comp σ fun i => v i ^ 2, Equiv.sum_comp σ v]

/-- **Relabelling the axes keeps the mixmaster system.** -/
theorem mixmaster_relabel (σ : Equiv.Perm (Fin 3)) {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (h : IsMixmaster b I) :
    IsMixmaster (fun i => b (σ i)) I := fun t ht => by
  obtain ⟨h1, h2⟩ := h t ht
  refine ⟨?_, fun j => ?_⟩
  · rw [dewitt_relabel σ fun i => deriv (b i) t, wallPot_relabel σ fun k => b k t]; exact h1
  · rw [wallForce_relabel σ fun k => b k t]; exact h2 (σ j)

/-- **Relabelling the axes keeps the vacuum equations.** -/
theorem isVacuum_relabel (σ : Equiv.Perm (Fin 3)) {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) (h : IsVacuum (mixmasterMetric b) (eulerSlab I)) :
    IsVacuum (mixmasterMetric fun i => b (σ i)) (eulerSlab I) :=
  (bianchiNine_gauge_isVacuum_iff hI fun i => hb (σ i)).2
    (mixmaster_relabel σ ((bianchiNine_gauge_isVacuum_iff hI hb).1 h))

/-! ## 2. The three curvature walls -/

/-- The wall `2βᵢ` of the term `e^(4 bᵢ)`, `b = −β`. -/
def curvWall (i : Fin 3) : Fin 3 → ℚ := fun j => if j = i then 2 else 0

theorem curvWall_zero : curvWall 0 = wall3 0 := by
  funext j; fin_cases j <;> simp [curvWall, wall3]

/-- The images of the first wall under the permutations of the axes. -/
theorem curvWall_relabel (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : (fun j => curvWall (σ i) (σ j)) = curvWall i := by
  funext j; simp [curvWall]

theorem on3_curvWall (i : Fin 3) (v : Fin 3 → ℝ) : on3 (curvWall i) v = 2 * v i := by
  simp only [on3, Fin.sum_univ_three]
  fin_cases i <;> simp [curvWall]

/-- The term of the potential is the exponential of its wall: `e^(4 bᵢ) = e^(−2 w(β))`. -/
theorem exp_curvWall (i : Fin 3) (v : Fin 3 → ℝ) : exp (4 * (-v) i) = exp (-2 * on3 (curvWall i) v) := by
  rw [on3_curvWall, Pi.neg_apply]; ring_nf

/-- **The reflection in the wall `βᵢ = 0`** for the DeWitt form: `βᵢ ↦ −βᵢ`, `βⱼ ↦ βⱼ + 2βᵢ`. -/
theorem reflect_curvWall (i : Fin 3) (v : Fin 3 → ℝ) :
    reflect3 (curvWall i) v = fun j => if j = i then -v i else v j + 2 * v i := by
  have hn : (pairD 3 (curvWall i) (curvWall i) : ℝ) = 2 := by
    have : pairD 3 (curvWall i) (curvWall i) = 2 := by
      fin_cases i <;> simp [pairD, curvWall] <;> norm_num
    rw [this]; norm_num
  funext j
  unfold reflect3
  rw [hn, on3_curvWall]
  simp only [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [curvWall] <;> ring1

/-- The point of the scale factors: `(β₁, β₂, β₃)` at `s` and `z = x + iy`. -/
def betaOf (s : ℝ) (z : ℍ) : Fin 3 → ℝ := betaVec s z.re z.im

theorem betaOf_smul (s : ℝ) (z : ℍ) (i : Fin 3) : betaOf s z i = s * betaOf 1 z i := by
  fin_cases i <;> simp [betaOf, betaVec, RH.Vesica.β₁, RH.Vesica.β₂, RH.Vesica.β₃] <;> ring

/-- The sides: `β₁ = 0`, `β₂ = 0`, `β₃ = 0` are `x = 0`, `x = 1`, `x² + y² = x`. -/
theorem walls_betaOf {s : ℝ} (hs : s ≠ 0) (z : ℍ) :
    (betaOf s z 0 = 0 ↔ z.re = 0) ∧ (betaOf s z 1 = 0 ↔ z.re = 1) ∧
      (betaOf s z 2 = 0 ↔ z.re ^ 2 + z.im ^ 2 = z.re) := by
  have hy := z.im_pos.ne'
  refine ⟨RH.Vesica.β₁_eq_zero_iff hs hy, ?_, ?_⟩
  · show s * (1 - z.re) / z.im = 0 ↔ _
    simp only [div_eq_zero_iff, mul_eq_zero, hs, hy, false_or, or_false, sub_eq_zero]
    exact eq_comm
  · show s * (z.re * (z.re - 1) + z.im ^ 2) / z.im = 0 ↔ _
    simp only [div_eq_zero_iff, mul_eq_zero, hs, hy, false_or, or_false]
    constructor <;> intro h <;> linarith

/-- The big table: the ideal triangle `0 < x < 1`, `x² + y² > x`, with vertices `0, 1, ∞`. -/
def bigTable : Set ℍ := {z | 0 < z.re ∧ z.re < 1 ∧ z.re < z.re ^ 2 + z.im ^ 2}

theorem mem_bigTable_iff {s : ℝ} (hs : 0 < s) (z : ℍ) : z ∈ bigTable ↔ ∀ i, 0 < betaOf s z i := by
  have hc : 0 < s / z.im := div_pos hs z.im_pos
  have e0 : betaOf s z 0 = s / z.im * z.re := by show s * z.re / z.im = _; ring
  have e1 : betaOf s z 1 = s / z.im * (1 - z.re) := by show s * (1 - z.re) / z.im = _; ring
  have e2 : betaOf s z 2 = s / z.im * (z.re ^ 2 + z.im ^ 2 - z.re) := by
    show s * (z.re * (z.re - 1) + z.im ^ 2) / z.im = _; ring
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  rw [e0, e1, e2, mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_left hc]
  simp only [bigTable, Set.mem_ofPred_eq, sub_pos]

/-- The tile lies in the big table. -/
theorem tile_subset_bigTable : tile ⊆ bigTable := by
  rintro z ⟨h0, h1, h2⟩
  rw [Complex.normSq_apply] at h2
  have h2' : 1 < z.re * z.re + z.im * z.im := h2
  exact ⟨h0, by linarith, by nlinarith⟩

/-- Two of the scale factors' exponents have a positive sum. -/
theorem betaOf_pair_pos (z : ℍ) :
    0 < betaOf 1 z 0 + betaOf 1 z 1 ∧ 0 < betaOf 1 z 1 + betaOf 1 z 2 ∧ 0 < betaOf 1 z 2 + betaOf 1 z 0 := by
  have hy := z.im_pos
  have e01 : betaOf 1 z 0 + betaOf 1 z 1 = 1 / z.im := by
    show 1 * z.re / z.im + 1 * (1 - z.re) / z.im = _; ring
  have e12 : betaOf 1 z 1 + betaOf 1 z 2 = ((z.re - 1) ^ 2 + z.im ^ 2) / z.im := by
    show 1 * (1 - z.re) / z.im + 1 * (z.re * (z.re - 1) + z.im ^ 2) / z.im = _; ring
  have e20 : betaOf 1 z 2 + betaOf 1 z 0 = (z.re ^ 2 + z.im ^ 2) / z.im := by
    show 1 * (z.re * (z.re - 1) + z.im ^ 2) / z.im + 1 * z.re / z.im = _; ring
  rw [e01, e12, e20]
  refine ⟨?_, ?_, ?_⟩ <;> positivity

theorem tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) : Tendsto (fun s : ℝ => exp (-(c * s))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)

theorem wallPot_neg_betaOf (s : ℝ) (z : ℍ) : wallPot (-betaOf s z) =
    1 / 2 * (exp (-(4 * betaOf 1 z 0 * s)) + exp (-(4 * betaOf 1 z 1 * s)) + exp (-(4 * betaOf 1 z 2 * s))) -
      (exp (-(2 * (betaOf 1 z 0 + betaOf 1 z 1) * s)) + exp (-(2 * (betaOf 1 z 1 + betaOf 1 z 2) * s)) +
        exp (-(2 * (betaOf 1 z 2 + betaOf 1 z 0) * s))) := by
  have h : ∀ i, betaOf s z i = s * betaOf 1 z i := betaOf_smul s z
  simp only [wallPot, Fin.sum_univ_three, Pi.neg_apply, h]
  ring_nf

theorem tendsto_pairs (z : ℍ) : Tendsto (fun s : ℝ => exp (-(2 * (betaOf 1 z 0 + betaOf 1 z 1) * s)) +
    exp (-(2 * (betaOf 1 z 1 + betaOf 1 z 2) * s)) + exp (-(2 * (betaOf 1 z 2 + betaOf 1 z 0) * s))) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := betaOf_pair_pos z
  simpa using ((tendsto_exp_neg_mul (mul_pos two_pos h1)).add (tendsto_exp_neg_mul (mul_pos two_pos h2))).add
    (tendsto_exp_neg_mul (mul_pos two_pos h3))

/-- **Inside the big table the potential vanishes toward the singularity.** -/
theorem wallPot_tendsto_zero {z : ℍ} (hz : z ∈ bigTable) :
    Tendsto (fun s => wallPot (-betaOf s z)) atTop (𝓝 0) := by
  have h := (mem_bigTable_iff one_pos z).1 hz
  have h4 := fun i => tendsto_exp_neg_mul (mul_pos four_pos (h i))
  have e : (0 : ℝ) = 1 / 2 * (0 + 0 + 0) - 0 := by norm_num
  simp only [wallPot_neg_betaOf]
  rw [e]
  exact ((((h4 0).add (h4 1)).add (h4 2)).const_mul (1 / 2)).sub (tendsto_pairs z)

/-- **Beyond a wall it grows without bound**: if some `βᵢ < 0` at `z`, the potential tends to `+∞`. -/
theorem wallPot_tendsto_atTop {z : ℍ} {i : Fin 3} (hz : betaOf 1 z i < 0) :
    Tendsto (fun s => wallPot (-betaOf s z)) atTop atTop := by
  have h1 : Tendsto (fun s : ℝ => 1 / 2 * exp (-(4 * betaOf 1 z i * s))) atTop atTop := by
    have h : Tendsto (fun s : ℝ => (-(4 * betaOf 1 z i)) * s) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    simpa [Function.comp_def] using (Real.tendsto_exp_atTop.comp h).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine tendsto_atTop_mono (fun s => ?_) (h1.atTop_add (tendsto_pairs z).neg)
  rw [wallPot_neg_betaOf]
  have := fun k => (Real.exp_pos (-(4 * betaOf 1 z k * s))).le
  have h0 := this 0
  have h1 := this 1
  have h2 := this 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-! ## 3. The maps of the half-plane -/

/-- An element of `SL₂(ℤ)` as an integer matrix. -/
abbrev glZ (s : SL(2, ℤ)) : GL (Fin 2) ℤ := Matrix.SpecialLinearGroup.toGL s

theorem rho_glZ (s : SL(2, ℤ)) (z : ℍ) : rho (glZ s) z = s • z :=
  RH.BilliardBound.rho_of_det_one (A := glZ s) s.2 z

/-- `z ↦ −z̄`, the reflection in the wall `β₁ = 0`. -/
def zeroRefl : Equiv.Perm ℍ := rho JZ

/-- `z ↦ 1 − z̄`, the reflection in `β₁ = β₂`. -/
def halfRefl : Equiv.Perm ℍ := rho (glZ ModularGroup.T * JZ)

/-- `z ↦ 1/z̄`, the reflection in `β₂ = β₃`. -/
def unitRefl : Equiv.Perm ℍ := rho (glZ ModularGroup.S * JZ)

/-- The reflections in the three curvature walls: the first is `z ↦ −z̄`, the others its images under the relabellings. -/
def wallRefl : Fin 3 → Equiv.Perm ℍ :=
  ![zeroRefl, halfRefl * zeroRefl * halfRefl, unitRefl * (halfRefl * zeroRefl * halfRefl) * unitRefl]

theorem zeroRefl_apply (z : ℍ) : zeroRefl z = J • z := by
  rw [zeroRefl, RH.BilliardBound.rho_apply, RH.BilliardBound.toR_JZ]

theorem halfRefl_apply (z : ℍ) : halfRefl z = ModularGroup.T • (J • z) := by
  rw [halfRefl, map_mul, Equiv.Perm.mul_apply, rho_glZ, ← zeroRefl_apply]; rfl

theorem unitRefl_apply (z : ℍ) : unitRefl z = ModularGroup.S • (J • z) := by
  rw [unitRefl, map_mul, Equiv.Perm.mul_apply, rho_glZ, ← zeroRefl_apply]; rfl

theorem halfRefl_re (z : ℍ) : (halfRefl z).re = 1 - z.re := by
  rw [halfRefl_apply, modular_T_smul, vadd_re, J_re]; ring

theorem halfRefl_im (z : ℍ) : (halfRefl z).im = z.im := by
  rw [halfRefl_apply, modular_T_smul, vadd_im, J_im]

theorem unitRefl_coe (z : ℍ) : ((unitRefl z : ℍ) : ℂ) = (starRingEnd ℂ (z : ℂ))⁻¹ := by
  rw [unitRefl_apply, modular_S_smul]
  show (-((J • z : ℍ) : ℂ))⁻¹ = _
  rw [coe_J_smul, neg_neg]

theorem unitRefl_re (z : ℍ) : (unitRefl z).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
  rw [← coe_re, unitRefl_coe, Complex.inv_re, Complex.normSq_conj, Complex.conj_re, Complex.normSq_apply]
  simp only [coe_re, coe_im, sq]

theorem unitRefl_im (z : ℍ) : (unitRefl z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
  rw [← coe_im, unitRefl_coe, Complex.inv_im, Complex.normSq_conj, Complex.conj_im, Complex.normSq_apply, neg_neg]
  simp only [coe_re, coe_im, sq]

/-- **`z ↦ 1 − z̄` exchanges the first two axes.** -/
theorem beta_halfRefl (s : ℝ) (z : ℍ) : betaOf s (halfRefl z) = fun i => betaOf s z (Equiv.swap 0 1 i) := by
  obtain ⟨h1, h2, h3⟩ := RH.Vesica.reflect_half s z.re z.im
  funext i
  unfold betaOf
  rw [halfRefl_re, halfRefl_im]
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

/-- **`z ↦ 1/z̄` exchanges the last two axes.** -/
theorem beta_unitRefl (s : ℝ) (z : ℍ) : betaOf s (unitRefl z) = fun i => betaOf s z (Equiv.swap 1 2 i) := by
  obtain ⟨h1, h2, h3⟩ := RH.Vesica.reflect_unit s z.re z.im z.im_pos.ne'
  funext i
  unfold betaOf
  rw [unitRefl_re, unitRefl_im]
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

theorem beta_zeroRefl (s : ℝ) (z : ℍ) : betaOf s (zeroRefl z) = reflect3 (curvWall 0) (betaOf s z) := by
  rw [curvWall_zero, betaOf, betaOf, RH.WallLattice.reflect_curv, zeroRefl_apply, J_re, J_im]

/-- **The reflection of the scale factors in the `i`-th curvature wall is the map `wallRefl i` of the half-plane.** -/
theorem beta_wallRefl (i : Fin 3) (s : ℝ) (z : ℍ) :
    betaOf s (wallRefl i z) = reflect3 (curvWall i) (betaOf s z) := by
  have h0 := fun z => (beta_zeroRefl s z).trans (reflect_curvWall 0 _)
  have h1 : ∀ z, betaOf s ((halfRefl * zeroRefl * halfRefl) z) = reflect3 (curvWall 1) (betaOf s z) := fun z => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, beta_halfRefl, h0, beta_halfRefl, reflect_curvWall]
    funext j; fin_cases j <;> simp [Equiv.swap_apply_def]
  fin_cases i
  · exact beta_zeroRefl s z
  · exact h1 z
  · show betaOf s ((unitRefl * (halfRefl * zeroRefl * halfRefl) * unitRefl) z) = _
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, beta_unitRefl, h1, beta_unitRefl, reflect_curvWall,
      reflect_curvWall]
    funext j; fin_cases j <;> simp [Equiv.swap_apply_def]

/-! ## 4. The group -/

/-- The three wall reflections and the two transpositions of the axes. -/
def gens : Set (Equiv.Perm ℍ) := Set.range wallRefl ∪ {halfRefl, unitRefl}

theorem zeroRefl_mem : zeroRefl ∈ Subgroup.closure gens := Subgroup.subset_closure (Or.inl ⟨0, rfl⟩)

theorem halfRefl_mem : halfRefl ∈ Subgroup.closure gens := Subgroup.subset_closure (Or.inr (Or.inl rfl))

theorem unitRefl_mem : unitRefl ∈ Subgroup.closure gens := Subgroup.subset_closure (Or.inr (Or.inr rfl))

theorem rho_JZ_sq : rho JZ * rho JZ = 1 := by rw [← map_mul, RH.BilliardBound.JZ_sq, map_one]

theorem rho_SL_mem (s : SL(2, ℤ)) : rho (glZ s) ∈ Subgroup.closure gens := by
  have hs : s ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have e : rho (glZ ModularGroup.S) = unitRefl * zeroRefl := by
        rw [unitRefl, zeroRefl, map_mul, mul_assoc, rho_JZ_sq, mul_one]
      rw [e]; exact mul_mem unitRefl_mem zeroRefl_mem
    · have e : rho (glZ ModularGroup.T) = halfRefl * zeroRefl := by
        rw [halfRefl, zeroRefl, map_mul, mul_assoc, rho_JZ_sq, mul_one]
      rw [e]; exact mul_mem halfRefl_mem zeroRefl_mem
  | one => rw [show glZ 1 = 1 from map_one _, map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [show glZ (x * y) = glZ x * glZ y from map_mul _ _ _, map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [show glZ x⁻¹ = (glZ x)⁻¹ from map_inv _ _, map_inv]; exact inv_mem hx

/-- **The walls of Bianchi IX and the relabellings of its axes generate the reflection group `W` of the record's table**
(`RH.BilliardBound.W`). -/
theorem closure_eq_W : Subgroup.closure gens = W := by
  have r : ∀ A, rho A ∈ W := fun A => ⟨A, rfl⟩
  have z0 : zeroRefl ∈ W := r _
  have hh : halfRefl ∈ W := r _
  have hu : unitRefl ∈ W := r _
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (⟨i, rfl⟩ | rfl | rfl)
    · fin_cases i
      · exact z0
      · exact mul_mem (mul_mem hh z0) hh
      · exact mul_mem (mul_mem hu (mul_mem (mul_mem hh z0) hh)) hu
    · exact hh
    · exact hu
  · have h1 : ∀ A : GL (Fin 2) ℤ, A.val.det = 1 → rho A ∈ Subgroup.closure gens := fun A h => by
      have e : A = glZ (toSL A h) := by ext i j; rfl
      rw [e]; exact rho_SL_mem _
    rintro _ ⟨A, rfl⟩
    rcases RH.BilliardBound.det_cases A with h | h
    · exact h1 A h
    · have e : rho A = zeroRefl * rho (JZ * A) := by
        rw [zeroRefl, map_mul, ← mul_assoc, rho_JZ_sq, one_mul]
      rw [e]; exact mul_mem zeroRefl_mem (h1 _ (RH.BilliardBound.det_JZ_mul' h))

/-- **The record's tile is a fundamental domain of the group generated by the curvature walls of Bianchi IX and the
relabellings of its axes.** -/
theorem isFundamentalDomain_gens :
    MeasureTheory.IsFundamentalDomain W tile (MeasureTheory.volume : MeasureTheory.Measure ℍ) ∧
      Subgroup.closure gens = W :=
  ⟨RH.BilliardBound.isFundamentalDomain_tile, closure_eq_W⟩

/-! ## 5. The table is the big table modulo relabelling -/

/-- The group of the relabellings, as maps of the half-plane. -/
def relabelGroup : Subgroup (Equiv.Perm ℍ) := Subgroup.closure {halfRefl, unitRefl}

theorem relabelGroup_le : relabelGroup ≤ W := by
  rw [← closure_eq_W]
  exact Subgroup.closure_mono Set.subset_union_right

/-- Every permutation of the axes is a map of the half-plane in `relabelGroup`. -/
theorem exists_relabel (σ : Equiv.Perm (Fin 3)) :
    ∃ g ∈ relabelGroup, ∀ (s : ℝ) (z : ℍ), betaOf s (g z) = fun i => betaOf s z (σ i) := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 2 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact ⟨halfRefl, Subgroup.subset_closure (Or.inl rfl), beta_halfRefl⟩
    · exact ⟨unitRefl, Subgroup.subset_closure (Or.inr rfl), beta_unitRefl⟩
  | one => exact ⟨1, one_mem _, fun _ _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg, h1⟩ := hx
    obtain ⟨k, hk, h2⟩ := hy
    refine ⟨k * g, mul_mem hk hg, fun s z => ?_⟩
    rw [Equiv.Perm.mul_apply, h2, h1]
    rfl

theorem mem_tile_iff {s : ℝ} (hs : 0 < s) (z : ℍ) : z ∈ tile ↔ betaOf s z ∈ chamber := by
  rw [betaOf, betaVec_mem_chamber hs z.im_pos]
  simp only [tile, RH.BilliardBound.table, Set.mem_ofPred_eq, Complex.normSq_apply, coe_re, coe_im, z.im_pos, true_and,
    sq]

/-- **The record's table is the configuration space of Bianchi IX modulo relabelling**: a point of the big table off the
symmetry walls `βᵢ = βⱼ` is carried into the tile by exactly one element of the relabelling group. -/
theorem exists_unique_relabel {z : ℍ} (hz : z ∈ bigTable) (hne : Function.Injective (betaOf 1 z)) :
    ∃! g : Equiv.Perm ℍ, g ∈ relabelGroup ∧ g z ∈ tile := by
  have hpos := (mem_bigTable_iff one_pos z).1 hz
  set σ := Tuple.sort (betaOf 1 z) with hσ
  have hm : StrictMono (betaOf 1 z ∘ σ) :=
    (Tuple.monotone_sort (betaOf 1 z)).strictMono_of_injective (hne.comp σ.injective)
  obtain ⟨g, hg, h⟩ := exists_relabel σ
  have hgt : g z ∈ tile := by
    rw [mem_tile_iff one_pos, h]
    exact ⟨hpos _, hm (by decide : (0 : Fin 3) < 1), hm (by decide : (1 : Fin 3) < 2)⟩
  refine ⟨g, ⟨hg, hgt⟩, ?_⟩
  rintro k ⟨hk, hkt⟩
  have hkg : k * g⁻¹ ∈ W := mul_mem (relabelGroup_le hk) (inv_mem (relabelGroup_le hg))
  have e : (⟨k * g⁻¹, hkg⟩ : W) = 1 := by
    refine RH.BilliardBound.eq_one_of_mem_tile hgt ?_
    show (k * g⁻¹) (g z) ∈ tile
    rwa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have e' : k * g⁻¹ = 1 := congrArg Subtype.val e
  exact mul_inv_eq_one.1 e'

/-- The relabellings keep the big table. -/
theorem relabel_bigTable {g : Equiv.Perm ℍ} (hg : g ∈ relabelGroup) (z : ℍ) : g z ∈ bigTable ↔ z ∈ bigTable := by
  induction hg using Subgroup.closure_induction generalizing z with
  | mem x hx =>
    rw [mem_bigTable_iff one_pos, mem_bigTable_iff one_pos]
    rcases hx with rfl | rfl
    · rw [beta_halfRefl]
      exact ((Equiv.swap (0 : Fin 3) 1).surjective.forall (p := fun i => 0 < betaOf 1 z i)).symm
    · rw [beta_unitRefl]
      exact ((Equiv.swap (1 : Fin 3) 2).surjective.forall (p := fun i => 0 < betaOf 1 z i)).symm
  | one => rfl
  | mul x y _ _ hx hy => rw [Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx => rw [← hx, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

end RH.GravityLaw.BianchiNine
