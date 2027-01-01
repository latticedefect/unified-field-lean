import Vendor.Whole.Dec29.TwistedTorus.Laplace
import Vendor.Whole.Dec29.TwistedTorus.Quat
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar measure of `SU(3)` from pairs of columns

A matrix of `SU(3)` is fixed by its first two columns. So a pair of vectors `x = (a, b)` of `ℂ³` gives one: make `a` a unit vector, take from `b` its part along `a` and make the rest a unit vector, and take
the conjugate of their cross product as the third column (`fm`, `rt`).

* `fm_smul`: this commutes with `SU(3)` acting on both vectors, because the conjugate of the cross product does.
* `wt`: a weight that only sees the lengths and the angle, so it is the same for `x` and `g x`.
* **`map_rad`**: Lebesgue measure with that weight goes to a multiple of Haar measure.

Why it is here: Laplace's method on `SU(3)` near `1` then becomes Laplace's method on `ℝ¹²`, with four directions that only the weight sees.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory StatementsV3 Matrix Real
open scoped ENNReal ComplexConjugate

abbrev V3 := Fin 3 → ℂ

local instance : MeasurableSpace (Matrix (Fin 3) (Fin 3) ℂ) := inferInstanceAs (MeasurableSpace (Fin 3 → Fin 3 → ℂ))
local instance : BorelSpace (Matrix (Fin 3) (Fin 3) ℂ) := inferInstanceAs (BorelSpace (Fin 3 → Fin 3 → ℂ))

/-- Pairs of vectors. -/
abbrev Pr := V3 × V3

instance : (volume : Measure Pr).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure V3) (volume : Measure V3)
instance : NeZero (volume : Measure Pr) := ⟨fun h => by
  have h1 := isOpen_univ.measure_pos (volume : Measure Pr) ⟨0, trivial⟩
  rw [h] at h1; simp at h1⟩

/-- The square of the length. -/
def nq (a : V3) : ℝ := ∑ i, ‖a i‖ ^ 2

/-- The product of two vectors. -/
def ip (a b : V3) : ℂ := ∑ i, conj (a i) * b i

theorem ip_self (a : V3) : ip a a = nq a := by
  unfold ip nq; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem nq_nonneg (a : V3) : 0 ≤ nq a := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nq_eq_zero {a : V3} (h : nq a = 0) : a = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h i (Finset.mem_univ i)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem ip_mulVec (g : SUN 3) (a b : V3) : ip ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ a) ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ b) = ip a b := by
  have h : ∀ a b : V3, ip a b = star a ⬝ᵥ b := fun a b => rfl
  have hg : (star (g : Matrix (Fin 3) (Fin 3) ℂ)) * (g : Matrix (Fin 3) (Fin 3) ℂ) = 1 := (Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1)
  rw [h, h, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hg, vecMul_one]

theorem nq_mulVec (g : SUN 3) (a : V3) : nq ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ a) = nq a := by
  have h := ip_mulVec g a a
  rw [ip_self, ip_self] at h
  exact_mod_cast h

/-- The vector made a unit vector. -/
def un (a : V3) : V3 := ((√(nq a))⁻¹ : ℝ) • a

theorem nq_smul (t : ℝ) (a : V3) : nq (t • a) = t ^ 2 * nq a := by
  unfold nq; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem nq_un {a : V3} (h : nq a ≠ 0) : nq (un a) = 1 := by
  unfold un; rw [nq_smul, inv_pow, sq_sqrt (nq_nonneg a), inv_mul_cancel₀ h]

theorem un_mulVec (g : SUN 3) (a : V3) : un ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ a) = (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ un a := by
  unfold un; rw [nq_mulVec, mulVec_smul]

/-- The part of `b` across `a`. -/
def ac (x : Pr) : V3 := x.2 - ip (un x.1) x.2 • un x.1

/-- The pair moved by a matrix. -/
def mv2 (g : SUN 3) (x : Pr) : Pr := ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.1, (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.2)

theorem ac_mv2 (g : SUN 3) (x : Pr) : ac (mv2 g x) = (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ac x := by
  unfold ac mv2; simp only; rw [un_mulVec, ip_mulVec, mulVec_sub, mulVec_smul]

/-- The conjugate of the cross product. -/
def cr (a b : V3) : V3 := fun i => conj (a (i + 1) * b (i + 2) - a (i + 2) * b (i + 1))

/-- **The conjugate of the cross product moves with `SU(3)`.** -/
theorem cr_mulVec (g : SUN 3) (a b : V3) : cr ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ a) ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ b) = (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ cr a b := by
  set G : Matrix (Fin 3) (Fin 3) ℂ := (g : Matrix (Fin 3) (Fin 3) ℂ) with hG
  have hu : G * star G = 1 := (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1)
  have hd : G.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2
  have hadj : G.adjugate = star G := by
    have h1 : star G * (G * G.adjugate) = star G := by rw [mul_adjugate, hd, one_smul, mul_one]
    have h2 : star G * G = 1 := mul_eq_one_comm.1 hu
    rw [← mul_assoc, h2, one_mul] at h1
    exact h1
  have e : ∀ i j, conj (G.adjugate j i) = G i j := fun i j => by rw [hadj, star_apply, Complex.star_def, Complex.conj_conj]
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (2 : Fin 3) + 1 = 0 := rfl
  have a3 : (1 : Fin 3) + 2 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  funext i
  have key : cr (G *ᵥ a) (G *ᵥ b) i = ∑ j, conj (G.adjugate j i) * cr a b j := by
    have h0 : ∀ v : V3, ∀ i, (G *ᵥ v) i = G i 0 * v 0 + G i 1 * v 1 + G i 2 * v 2 := fun v i => by rw [mulVec, dotProduct, Fin.sum_univ_three]
    rw [Fin.sum_univ_three]
    unfold cr
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, adjugate_fin_three]
    congr 1
    fin_cases i <;> simp [h0, a1, a2, a3, a4] <;> ring
  rw [key, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [e]

/-- The matrix of a pair. -/
def fm (x : Pr) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![un x.1, un (ac x), cr (un x.1) (un (ac x))] : Fin 3 → V3) j i

theorem fm_apply (x : Pr) (i j : Fin 3) : fm x i j = (![un x.1, un (ac x), cr (un x.1) (un (ac x))] : Fin 3 → V3) j i := rfl

theorem fm_mv2 (g : SUN 3) (x : Pr) : fm (mv2 g x) = (g : Matrix (Fin 3) (Fin 3) ℂ) * fm x := by
  have h1 : un (mv2 g x).1 = (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ un x.1 := un_mulVec g x.1
  have h2 : un (ac (mv2 g x)) = (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ un (ac x) := by rw [ac_mv2, un_mulVec]
  ext i j
  rw [Matrix.mul_apply, fm_apply, h1, h2, cr_mulVec]
  fin_cases j <;> rfl

/-- The pairs that give a matrix: neither vector is lost. -/
def Good (x : Pr) : Prop := nq x.1 ≠ 0 ∧ nq (ac x) ≠ 0

theorem ip_smul (z : ℂ) (a b : V3) : ip a (z • b) = z * ip a b := by
  unfold ip; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem ip_rsmul (t : ℝ) (a b : V3) : ip a (t • b) = t * ip a b := by
  have : t • b = (t : ℂ) • b := by ext i; simp
  rw [this, ip_smul]

theorem ip_sub (a b c : V3) : ip a (b - c) = ip a b - ip a c := by
  unfold ip; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring

theorem ip_conj (a b : V3) : conj (ip a b) = ip b a := by
  unfold ip; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_conj]; ring

theorem ip_un_ac {x : Pr} (h : nq x.1 ≠ 0) : ip (un x.1) (ac x) = 0 := by
  unfold ac; rw [ip_sub, ip_smul, ip_self, nq_un h]; push_cast; ring

/-- Two unit vectors at a right angle and the conjugate of their cross product make a matrix of `SU(3)`. -/
theorem mem_of_orth {u v : V3} (hu : ip u u = 1) (hv : ip v v = 1) (huv : ip u v = 0) :
    (Matrix.of fun i j => (![u, v, cr u v] : Fin 3 → V3) j i) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hvu : ip v u = 0 := by rw [← ip_conj, huv, map_zero]
  unfold ip at hu hv huv hvu
  simp only [Fin.sum_univ_three] at hu hv huv hvu
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (2 : Fin 3) + 1 = 0 := rfl
  have a3 : (1 : Fin 3) + 2 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [cr, star_apply, a1, a2, a3, a4]
    · exact hu
    · exact huv
    · ring
    · exact hvu
    · exact hv
    · ring
    · ring
    · ring
    · linear_combination (conj (v 0) * v 0 + conj (v 1) * v 1 + conj (v 2) * v 2) * hu + hv - (conj (v 0) * u 0 + conj (v 1) * u 1 + conj (v 2) * u 2) * huv
  · rw [det_fin_three]
    simp [cr, a1, a2, a3, a4]
    linear_combination (conj (v 0) * v 0 + conj (v 1) * v 1 + conj (v 2) * v 2) * hu + hv - (conj (v 0) * u 0 + conj (v 1) * u 1 + conj (v 2) * u 2) * huv

theorem fm_mem {x : Pr} (h : Good x) : fm x ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  refine mem_of_orth ?_ ?_ ?_
  · rw [ip_self, nq_un h.1]; norm_num
  · rw [ip_self, nq_un h.2]; norm_num
  · have : un (ac x) = ((√(nq (ac x)))⁻¹ : ℝ) • ac x := rfl
    rw [this, ip_rsmul, ip_un_ac h.1, mul_zero]

theorem good_mv2 (g : SUN 3) (x : Pr) : Good (mv2 g x) ↔ Good x := by
  unfold Good; rw [ac_mv2, nq_mulVec]; show nq ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.1) ≠ 0 ∧ _ ↔ _; rw [nq_mulVec]

open Classical in
/-- **The element of `SU(3)` of a pair of vectors.** -/
def rt (x : Pr) : SUN 3 := if h : Good x then ⟨fm x, fm_mem h⟩ else 1

theorem coe_rt {x : Pr} (h : Good x) : ((rt x : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) = fm x := by unfold rt; rw [dif_pos h]

theorem rt_mv2 (g : SUN 3) {x : Pr} (h : Good x) : rt (mv2 g x) = g * rt x := by
  apply Subtype.ext
  rw [coe_rt ((good_mv2 g x).2 h), fm_mv2, coe_mul_SUN, coe_rt h]

/-! ## Measurability and the lost pairs -/

theorem continuous_nq : Continuous nq := by unfold nq; fun_prop
theorem measurable_un : Measurable un := by
  unfold un
  exact ((continuous_nq.measurable.sqrt).inv).smul measurable_id
theorem measurable_ac : Measurable ac := by
  have h1 : Measurable fun x : Pr => un x.1 := measurable_un.comp measurable_fst
  have h2 : Measurable fun x : Pr => ip (un x.1) x.2 := by
    unfold ip
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp h1)).mul ((measurable_pi_apply i).comp measurable_snd)
  exact measurable_snd.sub (h2.smul h1)

theorem measurable_fm (i j : Fin 3) : Measurable fun x => fm x i j := by
  have h1 : Measurable fun x : Pr => un x.1 := measurable_un.comp measurable_fst
  have h2 : Measurable fun x : Pr => un (ac x) := measurable_un.comp measurable_ac
  have g1 : ∀ k, Measurable fun x : Pr => un x.1 k := fun k => (measurable_pi_apply k).comp h1
  have g2 : ∀ k, Measurable fun x : Pr => un (ac x) k := fun k => (measurable_pi_apply k).comp h2
  fin_cases j
  · exact g1 i
  · exact g2 i
  · exact Complex.continuous_conj.measurable.comp (((g1 _).mul (g2 _)).sub ((g1 _).mul (g2 _)))

theorem measurableSet_good : MeasurableSet {x | Good x} := by
  have h1 : Measurable fun x : Pr => nq x.1 := continuous_nq.measurable.comp measurable_fst
  have h2 : Measurable fun x : Pr => nq (ac x) := continuous_nq.measurable.comp measurable_ac
  exact ((h1 (measurableSet_singleton 0)).compl).inter ((h2 (measurableSet_singleton 0)).compl)

theorem measurable_rt : Measurable rt := by
  have hemb : MeasurableEmbedding (Subtype.val : SUN 3 → Matrix (Fin 3) (Fin 3) ℂ) := by
    have hcl : IsClosed (Set.range (Subtype.val : SUN 3 → Matrix (Fin 3) (Fin 3) ℂ)) := (isCompact_range continuous_subtype_val).isClosed
    exact (Topology.IsClosedEmbedding.mk Topology.IsEmbedding.subtypeVal hcl).measurableEmbedding
  refine hemb.measurable_comp_iff.1 ?_
  classical
  have e : (Subtype.val ∘ rt : Pr → Matrix (Fin 3) (Fin 3) ℂ) = fun x => if Good x then fm x else 1 := by
    funext x
    by_cases h : Good x
    · rw [if_pos h]; exact coe_rt h
    · rw [if_neg h]; show ((rt x : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) = 1; unfold rt; rw [dif_neg h]; rfl
  rw [e]
  refine Measurable.ite measurableSet_good ?_ measurable_const
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_fm i j

/-- If the first two rows of a pair are independent no vector is lost. -/
theorem good_of_minor {x : Pr} (h : x.1 0 * x.2 1 ≠ x.1 1 * x.2 0) : Good x := by
  have h1 : nq x.1 ≠ 0 := fun h0 => by
    have := nq_eq_zero h0
    rw [this] at h; simp at h
  refine ⟨h1, fun h0 => h ?_⟩
  have h2 : x.2 = ip (un x.1) x.2 • un x.1 := sub_eq_zero.1 (nq_eq_zero h0)
  have h3 : ∀ i, x.2 i = ip (un x.1) x.2 * (((√(nq x.1))⁻¹ : ℝ) * x.1 i) := fun i => by
    have := congrFun h2 i
    rw [this]; simp [un]
  rw [h3 0, h3 1]; ring

theorem ae_good : ∀ᵐ x : Pr, Good x := by
  have hsub : {x : Pr | ¬ Good x} ⊆ {x : Pr | x.1 0 * x.2 1 = x.1 1 * x.2 0} := fun x hx => by
    by_contra h; exact hx (good_of_minor h)
  refine measure_mono_null hsub ?_
  have hm : MeasurableSet {x : Pr | x.1 0 * x.2 1 = x.1 1 * x.2 0} := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  have h0 : ∀ᵐ a : V3, a 0 ≠ 0 := by
    let p : Submodule ℝ V3 := LinearMap.ker ((LinearMap.proj 0 : V3 →ₗ[ℂ] ℂ).restrictScalars ℝ)
    have hp : p ≠ ⊤ := fun h => by
      have : (Pi.single 0 1 : V3) ∈ p := h ▸ Submodule.mem_top
      have h2 : (Pi.single 0 1 : V3) 0 = 0 := this
      simp at h2
    have := Measure.addHaar_submodule (volume : Measure V3) p hp
    refine measure_mono_null (fun a ha => ?_) this
    exact not_not.1 ha
  filter_upwards [h0] with a ha
  let q : Submodule ℝ V3 := LinearMap.ker ((a 0 • (LinearMap.proj 1 : V3 →ₗ[ℂ] ℂ) - a 1 • (LinearMap.proj 0 : V3 →ₗ[ℂ] ℂ)).restrictScalars ℝ)
  have hq : q ≠ ⊤ := fun h => by
    have : (Pi.single 1 1 : V3) ∈ q := h ▸ Submodule.mem_top
    have h2 : a 0 * (Pi.single 1 1 : V3) 1 - a 1 * (Pi.single 1 1 : V3) 0 = 0 := this
    simp at h2
    exact ha h2
  have := Measure.addHaar_submodule (volume : Measure V3) q hq
  refine measure_mono_null (fun b hb => ?_) this
  show a 0 * b 1 - a 1 * b 0 = 0
  have hb' : a 0 * b 1 = a 1 * b 0 := hb
  rw [hb', sub_self]

/-! ## The weight -/

/-- What the weight sees: the two lengths less one, and the two parts of the angle. -/
def wc (x : Pr) : Fin 4 → ℝ := ![√(nq x.1) - 1, √(nq (ac x)) - 1, (ip (un x.1) x.2).re, (ip (un x.1) x.2).im]

/-- Half the sum of its squares. -/
def wq (x : Pr) : ℝ := 1 / 2 * ∑ k, wc x k ^ 2

theorem wq_nonneg (x : Pr) : 0 ≤ wq x := by unfold wq; positivity

theorem wc_mv2 (g : SUN 3) (x : Pr) : wc (mv2 g x) = wc x := by
  unfold wc; rw [ac_mv2, nq_mulVec]
  have h1 : (mv2 g x).1 = (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.1 := rfl
  have h2 : (mv2 g x).2 = (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.2 := rfl
  rw [h1, h2, nq_mulVec, un_mulVec, ip_mulVec]

theorem wq_mv2 (g : SUN 3) (x : Pr) : wq (mv2 g x) = wq x := by unfold wq; rw [wc_mv2]

theorem measurable_wc (k : Fin 4) : Measurable fun x => wc x k := by
  have h1 : Measurable fun x : Pr => un x.1 := measurable_un.comp measurable_fst
  have h2 : Measurable fun x : Pr => ip (un x.1) x.2 := by
    unfold ip
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp h1)).mul ((measurable_pi_apply i).comp measurable_snd)
  fin_cases k
  · exact ((continuous_nq.measurable.comp measurable_fst).sqrt).sub_const 1
  · exact ((continuous_nq.measurable.comp measurable_ac).sqrt).sub_const 1
  · exact Complex.measurable_re.comp h2
  · exact Complex.measurable_im.comp h2

theorem measurable_wq : Measurable wq := by
  unfold wq; exact measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => (measurable_wc k).pow_const 2)

/-- The length of `b` from its two parts. -/
theorem nq_split (x : Pr) : nq x.2 = ‖ip (un x.1) x.2‖ ^ 2 + nq (ac x) := by
  by_cases h : nq x.1 = 0
  · have : x.1 = 0 := nq_eq_zero h
    have h1 : un x.1 = 0 := by rw [this]; simp [un]
    have h2 : ip (un x.1) x.2 = 0 := by rw [h1]; simp [ip]
    have h3 : ac x = x.2 := by unfold ac; rw [h2, zero_smul, sub_zero]
    rw [h2, h3]; simp
  · have h1 := ip_un_ac h
    set z := ip (un x.1) x.2 with hz
    set u := un x.1 with hu
    have h2 : x.2 = ac x + z • u := by unfold ac; abel
    have h3 : ip u u = 1 := by rw [ip_self, nq_un h]; norm_num
    have h4 : ip (ac x) u = 0 := by rw [← ip_conj, h1, map_zero]
    have h5 : ip x.2 x.2 = ip (ac x) (ac x) + z * ip (ac x) u + conj z * ip u (ac x) + z * conj z * ip u u := by
      nth_rewrite 1 2 [h2]
      unfold ip
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]; ring
    rw [h4, h1, h3, ip_self, ip_self, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h5
    have h6 : (nq x.2 : ℂ) = ((‖z‖ ^ 2 + nq (ac x) : ℝ) : ℂ) := by rw [h5]; push_cast; ring
    exact_mod_cast h6

theorem wq_low (x : Pr) : 1 / 4 * (nq x.1 + nq x.2) - 1 ≤ wq x := by
  have h1 := sq_sqrt (nq_nonneg x.1)
  have h2 := sq_sqrt (nq_nonneg (ac x))
  have h3 := nq_split x
  have h4 : ‖ip (un x.1) x.2‖ ^ 2 = (ip (un x.1) x.2).re ^ 2 + (ip (un x.1) x.2).im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  unfold wq
  rw [Fin.sum_univ_four]
  simp only [wc, Matrix.cons_val]
  nlinarith [sq_nonneg (√(nq x.1) - 2), sq_nonneg (√(nq (ac x)) - 2), sq_nonneg (ip (un x.1) x.2).re, sq_nonneg (ip (un x.1) x.2).im]

theorem norm_sq_le (x : Pr) : ‖x‖ ^ 2 ≤ nq x.1 + nq x.2 := by
  have h : ∀ a : V3, ‖a‖ ^ 2 ≤ nq a := fun a => by
    have h1 : ‖a‖ ≤ √(nq a) := (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i =>
      le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
    calc ‖a‖ ^ 2 ≤ (√(nq a)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = nq a := sq_sqrt (nq_nonneg a)
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h1 | h1
  · rw [max_eq_right h1]; linarith [h x.2, nq_nonneg x.1]
  · rw [max_eq_left h1]; linarith [h x.1, nq_nonneg x.2]

/-- The weight at the inverse coupling `β`. -/
def wt (β : ℝ) (x : Pr) : ℝ := exp (-(β * wq x))

theorem wt_pos (β : ℝ) (x : Pr) : 0 < wt β x := exp_pos _

theorem measurable_wt (β : ℝ) : Measurable (wt β) := by have := measurable_wq; unfold wt; fun_prop

theorem integrable_wt {β : ℝ} (hβ : 0 < β) : Integrable (wt β) := by
  have h := (RH.TwistedTorus.integrable_exp_norm_sq (volume : Measure Pr) (c := β / 4) (by positivity)).const_mul (exp β)
  refine h.mono' (measurable_wt β).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (wt_pos β x), ← exp_add, wt, exp_le_exp]
  have h1 := wq_low x
  have h2 := norm_sq_le x
  nlinarith

/-- The mass of the weight. -/
def gm (β : ℝ) : ℝ := ∫ x, wt β x

theorem gm_pos {β : ℝ} (hβ : 0 < β) : 0 < gm β := integral_exp_pos (integrable_wt hβ)

theorem gm_le {β : ℝ} (hβ : 1 ≤ β) : gm β ≤ gm 1 := by
  refine integral_mono (integrable_wt (by linarith)) (integrable_wt one_pos) fun x => ?_
  unfold wt; rw [exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hβ (wq_nonneg x)

def rad (β : ℝ) : Measure Pr := volume.withDensity fun x => ENNReal.ofReal (wt β x)

theorem rad_univ {β : ℝ} (hβ : 0 < β) : rad β Set.univ = ENNReal.ofReal (gm β) := by
  rw [rad, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, gm,
    ofReal_integral_eq_lintegral_ofReal (integrable_wt hβ) (Filter.Eventually.of_forall fun x => (wt_pos β x).le)]

theorem isFinite_rad {β : ℝ} (hβ : 0 < β) : IsFiniteMeasure (rad β) := ⟨by rw [rad_univ hβ]; exact ENNReal.ofReal_lt_top⟩

/-- A matrix of `SU(3)` keeps Lebesgue measure on `ℂ³`. -/
theorem mp_mulVec (g : SUN 3) : MeasurePreserving (fun a : V3 => (g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ a) volume volume := by
  let L : V3 →ₗ[ℝ] V3 := (Matrix.toLin' (g : Matrix (Fin 3) (Fin 3) ℂ)).restrictScalars ℝ
  have hdet : LinearMap.det L = 1 := by
    have h1 := LinearMap.det_restrictScalars (R := ℝ) (S := ℂ) (A := V3) (f := Matrix.toLin' (g : Matrix (Fin 3) (Fin 3) ℂ))
    rw [LinearMap.det_toLin', (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2, map_one] at h1
    exact h1
  have h2 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V3) (f := L) (by rw [hdet]; exact one_ne_zero)
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h2
  exact ⟨(Continuous.matrix_mulVec continuous_const continuous_id).measurable, h2⟩

theorem rad_left (β : ℝ) (g : SUN 3) : MeasurePreserving (mv2 g) (rad β) (rad β) := by
  have h1 : MeasurePreserving (mv2 g) (volume : Measure Pr) volume := (mp_mulVec g).prod (mp_mulVec g)
  refine ⟨h1.measurable, Measure.ext fun s hs => ?_⟩
  have hm : Measurable fun x => ENNReal.ofReal (wt β x) := (measurable_wt β).ennreal_ofReal
  have hw : ∀ x, wt β (mv2 g x) = wt β x := fun x => by unfold wt; rw [wq_mv2]
  rw [Measure.map_apply h1.measurable hs, rad, withDensity_apply _ (h1.measurable hs), withDensity_apply _ hs, ← h1.setLIntegral_comp_preimage hs hm]
  simp only [hw]

/-- **Lebesgue measure on pairs of vectors, with the weight, goes to a multiple of Haar measure on `SU(3)`.** -/
theorem map_rad {β : ℝ} (hβ : 0 < β) : (rad β).map rt = ENNReal.ofReal (gm β) • sunHaar 3 := by
  have := isFinite_rad hβ
  have h0 : ∀ᵐ x ∂rad β, Good x := (withDensity_absolutelyContinuous _ _).ae_le ae_good
  have hinv : ((rad β).map rt).IsMulLeftInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_const_mul g) measurable_rt]
    have e : (fun x => g * rt x) =ᵐ[rad β] fun x => rt (mv2 g x) := h0.mono fun x hx => (rt_mv2 g hx).symm
    rw [show ((fun x => g * x) ∘ rt) = fun x => g * rt x from rfl, Measure.map_congr e,
      show (fun x => rt (mv2 g x)) = rt ∘ mv2 g from rfl, ← Measure.map_map measurable_rt (rad_left β g).measurable, (rad_left β g).map_eq]⟩
  have hfin : IsFiniteMeasure ((rad β).map rt) := inferInstance
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace ((rad β).map rt) (sunHaar 3)
  have h1 := congrArg (fun m : Measure (SUN 3) => m Set.univ) h
  simp only [Measure.map_apply measurable_rt MeasurableSet.univ, Set.preimage_univ, rad_univ hβ, Measure.smul_apply, measure_univ] at h1
  rw [h]
  refine Measure.ext fun s _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [h1, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one]

end RH.CrystalStep
