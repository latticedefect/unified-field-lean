import Vendor.Whole.Dec29.TwistedTorus.Box
import Vendor.Whole.Dec29.TwistedTorus.Gauss
import Vendor.Whole.Dec29.TwistedTorus.CircleDet
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The twisted box at weak coupling is one over a determinant

In the coordinates `1, i, j, k` the covariant shifts of the flat twisted field are shifts with signs, so its Laplacian is one matrix `Dm c` for each colour `c`. The limit itself is in `Limit.lean`.

* `gauss_blocks`: the Gaussian integrals of a family of matrices.
* `q1_blocks`, `q0_blocks`: the two quadratic forms of `weak_limit`, through one matrix `Dm c` for each colour `c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 MeasureTheory Matrix Filter Topology
open scoped Quaternion

/-! ## Coordinates -/

/-- The four coordinates of a quaternion. -/
def comp (v : ℍ[ℝ]) : Fin 4 → ℝ := ![v.re, v.imI, v.imJ, v.imK]

theorem mp_comp : MeasurePreserving comp (volume : Measure ℍ[ℝ]) volume :=
  (PiLp.volume_preserving_ofLp (Fin 4)).comp Quaternion.linearIsometryEquivTuple.measurePreserving

theorem continuous_comp : Continuous comp := (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).comp Quaternion.linearIsometryEquivTuple.continuous

theorem norm_sq_comp (v : ℍ[ℝ]) : ‖v‖ ^ 2 = ∑ c, comp v c ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_four]; rfl

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Reading a double array as one array keeps the volume. -/
theorem mp_uncurry {κ A : Type} [Fintype κ] [MeasureSpace A] [SigmaFinite (volume : Measure A)] : MeasurePreserving (fun (f : X → κ → A) (p : X × κ) => f p.1 p.2) volume volume := by
  have hm : Measurable fun (f : X → κ → A) (p : X × κ) => f p.1 p.2 := measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun (f : X → κ → A) (p : X × κ) => f p.1 p.2) ⁻¹' Set.univ.pi s = Set.univ.pi fun x => Set.univ.pi fun k => s (x, k) := by
    ext f; simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [h, volume_pi, Measure.pi_pi]
  simp only [volume_pi, Measure.pi_pi]
  rw [← Fintype.prod_prod_type']

/-- The coordinates of a field on the sites. -/
def cS (y : QS X) : X × Fin 4 → ℝ := fun p => comp (y p.1) p.2

/-- The coordinates of a field on the links. -/
def cL (h : QL X) : X × (Fin 4 × Fin 4) → ℝ := fun p => comp (h p.1 p.2.1) p.2.2

theorem mp_cS : MeasurePreserving (cS (X := X)) volume volume :=
  (mp_uncurry (X := X) (κ := Fin 4) (A := ℝ)).comp (volume_preserving_pi (f := fun (_ : X) => comp) fun _ => mp_comp)

theorem mp_cL : MeasurePreserving (cL (X := X)) volume volume := by
  have h1 : MeasurePreserving (fun (h : Fin 4 → ℍ[ℝ]) (p : Fin 4 × Fin 4) => comp (h p.1) p.2) volume volume := mp_cS (X := Fin 4)
  exact (mp_uncurry (X := X) (κ := Fin 4 × Fin 4) (A := ℝ)).comp (volume_preserving_pi (f := fun (_ : X) (h : Fin 4 → ℍ[ℝ]) (p : Fin 4 × Fin 4) => comp (h p.1) p.2) fun _ => h1)

/-! ## A family of matrices -/

variable {J : Type} [Fintype J] [DecidableEq J] {M : J → Matrix X X ℝ}

theorem block_mulVec (M : J → Matrix X X ℝ) (y : X × J → ℝ) (x : X) (j : J) : (blockDiagonal M *ᵥ y) (x, j) = (M j *ᵥ fun z => y (z, j)) x := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg (Ne.symm hk), zero_mul]) (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]

theorem block_form (M : J → Matrix X X ℝ) (y : X × J → ℝ) : y ⬝ᵥ blockDiagonal M *ᵥ y = ∑ j, (fun z => y (z, j)) ⬝ᵥ M j *ᵥ fun z => y (z, j) := by
  simp only [dotProduct, Fintype.sum_prod_type, block_mulVec]
  exact Finset.sum_comm

theorem block_pos (hM : ∀ j, (M j).PosDef) : (blockDiagonal M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_
  · have h : (blockDiagonal M)ᴴ = blockDiagonal M := by
      rw [blockDiagonal_conjTranspose]; congr 1; funext j; exact (hM j).isHermitian
    exact h
  · rw [star_trivial, block_form]
    obtain ⟨⟨x, j⟩, hxj⟩ := Function.ne_iff.1 hy
    have hn : ∀ j, 0 ≤ (fun z => y (z, j)) ⬝ᵥ M j *ᵥ fun z => y (z, j) := fun j => by
      have := (hM j).posSemidef.dotProduct_mulVec_nonneg fun z => y (z, j)
      rwa [star_trivial] at this
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ j))
    have := (hM j).dotProduct_mulVec_pos (x := fun z => y (z, j)) (Function.ne_iff.2 ⟨x, hxj⟩)
    rwa [star_trivial] at this

theorem gauss_blocks (hM : ∀ j, (M j).PosDef) :
    ∫ y : X × J → ℝ, exp (-(1 / 2 * ∑ j, (fun z => y (z, j)) ⬝ᵥ M j *ᵥ fun z => y (z, j))) = √(2 * π) ^ (Fintype.card X * Fintype.card J) / √(∏ j, (M j).det) := by
  have h := gauss_form (block_pos hM)
  rw [det_blockDiagonal, Fintype.card_prod] at h
  rw [← h]
  simp only [block_form]

theorem gauss_blocks_sq (hM : ∀ j, (M j).PosDef) :
    ∫ y : X × J → ℝ, exp (-(1 / 2 * ∑ x, ∑ j, ((M j *ᵥ fun z => y (z, j)) x) ^ 2)) = √(2 * π) ^ (Fintype.card X * Fintype.card J) / ∏ j, (M j).det := by
  have h := gauss_sq (block_pos hM).det_pos
  rw [det_blockDiagonal, Fintype.card_prod] at h
  rw [← h]
  simp only [Fintype.sum_prod_type, block_mulVec]

/-! ## The colours of the flat twisted field -/

/-- One coordinate, as a linear function. -/
def cl (c : Fin 4) : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun v := comp v c
  map_add' u v := by fin_cases c <;> rfl
  map_smul' r v := by fin_cases c <;> rfl

theorem cl_apply (c : Fin 4) (v : ℍ[ℝ]) : cl c v = comp v c := rfl

theorem inner_comp (u v : ℍ[ℝ]) : inner ℝ u v = ∑ c, comp u c * comp v c := by
  rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Fin.sum_univ_four]
  show _ = u.re * v.re + u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK
  ring

theorem comp_im (v : ℍ[ℝ]) (c : Fin 4) : comp v.im c = if c = 0 then 0 else comp v c := by fin_cases c <;> rfl

theorem qI : (qu eI).re = 0 ∧ (qu eI).imI = 1 ∧ (qu eI).imJ = 0 ∧ (qu eI).imK = 0 :=
  ⟨cI.1, cI.2.1, cI.2.2.1, by show -RH.SharedLink.c3 eI = 0; rw [cI.2.2.2, neg_zero]⟩
theorem qJ : (qu eJ).re = 0 ∧ (qu eJ).imI = 0 ∧ (qu eJ).imJ = 1 ∧ (qu eJ).imK = 0 :=
  ⟨cJ.1, cJ.2.1, cJ.2.2.1, by show -RH.SharedLink.c3 eJ = 0; rw [cJ.2.2.2, neg_zero]⟩

/-- The signs of the colours under the turns by `i` and by `j`. -/
def sI : Fin 4 → ℝ := ![1, 1, -1, -1]
/-- The signs of the colours under the turn by `j`. -/
def sJ : Fin 4 → ℝ := ![1, -1, 1, -1]

theorem comp_eI (v : ℍ[ℝ]) (c : Fin 4) : comp (qu eI * v * star (qu eI)) c = sI c * comp v c ∧ comp (star (qu eI) * v * qu eI) c = sI c * comp v c := by
  obtain ⟨a0, a1, a2, a3⟩ := qI
  constructor <;> fin_cases c
  · show (qu eI * v * star (qu eI)).re = 1 * v.re
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (qu eI * v * star (qu eI)).imI = 1 * v.imI
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (qu eI * v * star (qu eI)).imJ = -1 * v.imJ
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (qu eI * v * star (qu eI)).imK = -1 * v.imK
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (star (qu eI) * v * qu eI).re = 1 * v.re
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (star (qu eI) * v * qu eI).imI = 1 * v.imI
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (star (qu eI) * v * qu eI).imJ = -1 * v.imJ
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (star (qu eI) * v * qu eI).imK = -1 * v.imK
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring

theorem comp_eJ (v : ℍ[ℝ]) (c : Fin 4) : comp (qu eJ * v * star (qu eJ)) c = sJ c * comp v c ∧ comp (star (qu eJ) * v * qu eJ) c = sJ c * comp v c := by
  obtain ⟨a0, a1, a2, a3⟩ := qJ
  constructor <;> fin_cases c
  · show (qu eJ * v * star (qu eJ)).re = 1 * v.re
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (qu eJ * v * star (qu eJ)).imI = -1 * v.imI
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (qu eJ * v * star (qu eJ)).imJ = 1 * v.imJ
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (qu eJ * v * star (qu eJ)).imK = -1 * v.imK
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (star (qu eJ) * v * qu eJ).re = 1 * v.re
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (star (qu eJ) * v * qu eJ).imI = -1 * v.imI
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (star (qu eJ) * v * qu eJ).imJ = 1 * v.imJ
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring
  · show (star (qu eJ) * v * qu eJ).imK = -1 * v.imK
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a0, a1, a2, a3]; ring

variable {t a l : ℕ}

/-- The sign of the colour `c` on a link of the direction `μ`. -/
def eps (c μ : Fin 4) (x : BX t a l) : ℝ := if wall μ x then (![fun _ => 1, fun _ => 1, sI, sJ] : Fin 4 → Fin 4 → ℝ) μ c else 1

theorem comp_bW (μ : Fin 4) (x : BX t a l) (v : ℍ[ℝ]) (c : Fin 4) :
    comp (qu (bW μ x) * v * star (qu (bW μ x))) c = eps c μ x * comp v c ∧ comp (star (qu (bW μ x)) * v * qu (bW μ x)) c = eps c μ x * comp v c := by
  have triv : comp (qu 1 * v * star (qu 1)) c = 1 * comp v c ∧ comp (star (qu 1) * v * qu 1) c = 1 * comp v c := by
    rw [qu_one, star_one, one_mul, mul_one, one_mul]; exact ⟨rfl, rfl⟩
  by_cases h : wall μ x
  · unfold eps
    rw [bW_on h, if_pos h]
    fin_cases μ
    · exact triv
    · exact triv
    · exact comp_eI v c
    · exact comp_eJ v c
  · unfold eps
    rw [bW_off h, if_neg h]
    exact triv

/-- One step in the direction `μ`, for the colour `c`. -/
def Sm (c μ : Fin 4) : Matrix (BX t a l) (BX t a l) ℝ := fun x y => if y = shf t a l μ x then eps c μ x else 0

theorem Sm_mulVec (c μ : Fin 4) (g : BX t a l → ℝ) (x : BX t a l) : (Sm c μ *ᵥ g) x = eps c μ x * g (shf t a l μ x) := by
  simp [Sm, mulVec, dotProduct]

theorem SmT_mulVec (c μ : Fin 4) (g : BX t a l → ℝ) (x : BX t a l) : ((Sm c μ)ᵀ *ᵥ g) x = eps c μ ((shf t a l μ).symm x) * g ((shf t a l μ).symm x) := by
  simp only [Sm, mulVec, dotProduct, transpose_apply]
  rw [Finset.sum_eq_single ((shf t a l μ).symm x)]
  · rw [if_pos (Equiv.apply_symm_apply _ _).symm]
  · intro y _ hy
    rw [if_neg, zero_mul]
    intro h; exact hy (by rw [h, Equiv.symm_apply_apply])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Laplacian for the colour `c`. -/
def Dc (c : Fin 4) : Matrix (BX t a l) (BX t a l) ℝ := ∑ μ, ((2 : ℝ) • 1 - Sm c μ - (Sm c μ)ᵀ)

theorem comp_Lap (f : QS (BX t a l)) (c : Fin 4) (x : BX t a l) : comp ((bg t a l).Lap f x) c = (Dc c *ᵥ fun z => comp (f z) c) x := by
  have h : ∀ μ, cl c (((2 : ℝ) • f - (bg t a l).TL μ f - (bg t a l).TL' μ f) x) = (((2 : ℝ) • (1 : Matrix (BX t a l) (BX t a l) ℝ) - Sm c μ - (Sm c μ)ᵀ) *ᵥ fun z => comp (f z) c) x := fun μ => by
    rw [sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
    rw [Sm_mulVec, SmT_mulVec]
    congr 1
    · congr 1
      exact (comp_bW μ x (f (shf t a l μ x)) c).1
    · exact (comp_bW μ ((shf t a l μ).symm x) (f ((shf t a l μ).symm x)) c).2
  rw [← cl_apply, Bg.Lap_apply, Finset.sum_apply, map_sum]
  simp only [h]
  unfold Dc
  rw [Matrix.sum_mulVec, Finset.sum_apply]

/-- The matrix of the colour `c`; the lengths have the matrix `1`. -/
def Dm (c : Fin 4) : Matrix (BX t a l) (BX t a l) ℝ := if c = 0 then 1 else Dc c

theorem ip_comp (f g : QS (BX t a l)) : Bg.ip f g = ∑ c, (fun z => comp (f z) c) ⬝ᵥ fun z => comp (g z) c := by
  rw [Bg.ip_apply]
  simp only [inner_comp, dotProduct]
  exact Finset.sum_comm

theorem sum_four {β : Type*} [AddCommMonoid β] (F : Fin 4 → β) : ∑ c, F c = F 0 + ∑ c : Fin 3, F c.succ := Fin.sum_univ_succ F

theorem comp_im_succ (v : ℍ[ℝ]) (c : Fin 3) : comp v.im c.succ = comp v c.succ := by rw [comp_im, if_neg (Fin.succ_ne_zero c)]

/-- **The quadratic form on the links, colour by colour.** -/
theorem q1_blocks (h : QL (BX t a l)) : (bg t a l).q1 h = 1 / 2 * ∑ j : Fin 4 × Fin 4, (fun z => cL h (z, j)) ⬝ᵥ Dm j.2 *ᵥ fun z => cL h (z, j) := by
  have hs : ∑ x, ∑ μ, (h x μ).re ^ 2 = ∑ μ, ∑ x, (h x μ).re ^ 2 := Finset.sum_comm
  have hj : ∑ j : Fin 4 × Fin 4, (fun z => cL h (z, j)) ⬝ᵥ Dm j.2 *ᵥ (fun z => cL h (z, j)) = ∑ ν, ∑ c, (fun z => cL h (z, (ν, c))) ⬝ᵥ Dm c *ᵥ fun z => cL h (z, (ν, c)) := Fintype.sum_prod_type _
  unfold Bg.q1
  rw [Bg.L1_sq, hs, hj, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [ip_comp, sum_four, sum_four]
  have e0 : (fun z => comp (Bg.aL ν h z) 0) ⬝ᵥ (fun z => comp ((bg t a l).Lap (Bg.aL ν h) z) 0) = 0 := by
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [show comp (Bg.aL ν h z) 0 = 0 from rfl, zero_mul]
  have e1 : (fun z => cL h (z, (ν, 0))) ⬝ᵥ Dm 0 *ᵥ (fun z => cL h (z, (ν, 0))) = ∑ x, (h x ν).re ^ 2 := by
    rw [show Dm (0 : Fin 4) = (1 : Matrix (BX t a l) (BX t a l) ℝ) from if_pos rfl, one_mulVec]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun x _ => by show (h x ν).re * (h x ν).re = _; ring
  rw [e0, zero_add, e1, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have e2 : (fun z => comp (Bg.aL ν h z) c.succ) = fun z => cL h (z, (ν, c.succ)) := funext fun z => comp_im_succ _ c
  rw [show Dm c.succ = (Dc c.succ : Matrix (BX t a l) (BX t a l) ℝ) from if_neg (Fin.succ_ne_zero c), ← e2]
  congr 1
  funext z
  exact comp_Lap _ _ _

/-- **The quadratic form on the sites, colour by colour.** -/
theorem q0_blocks (y : QS (BX t a l)) : (bg t a l).q0 y = 1 / 2 * ∑ x, ∑ c, ((Dm c *ᵥ fun z => cS y (z, c)) x) ^ 2 := by
  unfold Bg.q0
  rw [Bg.L0_sq, Bg.ip_self, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_sq_comp, sum_four, sum_four]
  have e0 : comp ((bg t a l).Lap (fun y_1 => (y y_1).im) x) 0 = 0 := (bg t a l).Lap_re (fun z => Quaternion.re_im _) x
  have e1 : (Dm 0 *ᵥ fun z => cS y (z, 0)) x = (y x).re := by
    rw [show Dm (0 : Fin 4) = (1 : Matrix (BX t a l) (BX t a l) ℝ) from if_pos rfl, one_mulVec]; rfl
  rw [e0, e1, zero_pow two_ne_zero, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [comp_Lap, show Dm c.succ = (Dc c.succ : Matrix (BX t a l) (BX t a l) ℝ) from if_neg (Fin.succ_ne_zero c)]
  have e2 : (fun z => comp (y z).im c.succ) = fun z => cS y (z, c.succ) := funext fun z => comp_im_succ _ c
  rw [e2]

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.q1_blocks
#print axioms RH.TwistedTorus.q0_blocks
