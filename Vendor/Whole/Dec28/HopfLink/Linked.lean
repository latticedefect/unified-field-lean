import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Two circles of Hopf's fibration cannot be pulled apart

Tom, 2026-12-28: "Prove the Hopf circles are linked once".

`M` is an antisymmetric 4 × 4 matrix with `M² = −1`; `hline M x t = cos t · x + sin t · M x` is the circle through the point `x` of the three-sphere, a line of the lowest light
(`RH.RadiationEntropy.hopf_light`, `hopf_circle`).

* `zc M w v = v·w + i v·(M w)`: for `w` at right angles to the first circle it is zero on that circle only (`on_circle_of_zc`), and along any other circle it turns once: `zc_hline`, `zc = e^{iu} · zc`.
* **`hopf_linked`**: one circle cannot be shrunk to a point in the three-sphere without crossing the other.
* **`hopf_disc_once`**: the first circle is the edge of a disc, half of a great sphere (`disc_edge`), and every other circle passes through the disc exactly once.

The number itself, Gauss's integral, is `GaussLink.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Matrix Complex

/-- A unit of Hopf's fibration: antisymmetric with square `−1`. -/
structure IsHopf (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  anti : Mᵀ = -M
  sq : M * M = -1

/-- The circle through `x`. -/
def hline (M : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ := Real.cos t • x + Real.sin t • (M *ᵥ x)

variable {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsHopf M)
include hM

theorem IsHopf.mm (v : Fin 4 → ℝ) : M *ᵥ (M *ᵥ v) = -v := by rw [mulVec_mulVec, hM.sq, neg_mulVec, one_mulVec]

theorem IsHopf.skew (v w : Fin 4 → ℝ) : (M *ᵥ v) ⬝ᵥ w = -(v ⬝ᵥ (M *ᵥ w)) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM.anti, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem IsHopf.iso (v w : Fin 4 → ℝ) : (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ w := by rw [hM.skew, hM.mm, dotProduct_neg, neg_neg]

theorem IsHopf.self (v : Fin 4 → ℝ) : v ⬝ᵥ (M *ᵥ v) = 0 := by
  have h := hM.skew v v
  rw [dotProduct_comm] at h; linarith

theorem hline_unit {x : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (t : ℝ) : hline M x t ⬝ᵥ hline M x t = 1 := by
  have h2 : (M *ᵥ x) ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hM.self x
  simp only [hline, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hM.iso, hM.self, h2, hx]
  linear_combination Real.sin_sq_add_cos_sq t

omit hM in
/-- The two coordinates of a point across the first circle. -/
def zc (M : Matrix (Fin 4) (Fin 4) ℝ) (w v : Fin 4 → ℝ) : ℂ := ⟨v ⬝ᵥ w, v ⬝ᵥ (M *ᵥ w)⟩

/-- **Along a circle they turn once.** -/
theorem zc_hline (w y : Fin 4 → ℝ) (u : ℝ) : zc M w (hline M y u) = exp (u * I) * zc M w y := by
  have e : exp (u * I) = ⟨Real.cos u, Real.sin u⟩ := by
    apply Complex.ext <;> simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rw [e]
  apply Complex.ext
  · simp only [zc, hline, add_dotProduct, smul_dotProduct, smul_eq_mul, hM.skew, mul_re]; ring
  · simp only [zc, hline, add_dotProduct, smul_dotProduct, smul_eq_mul, hM.iso, mul_im]

/-- A frame: `x, M x, w, M w`. -/
theorem frame {x w : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hw : w ⬝ᵥ w = 1) (h1 : w ⬝ᵥ x = 0) (h2 : w ⬝ᵥ (M *ᵥ x) = 0) (v : Fin 4 → ℝ) :
    v = (v ⬝ᵥ x) • x + (v ⬝ᵥ (M *ᵥ x)) • (M *ᵥ x) + (v ⬝ᵥ w) • w + (v ⬝ᵥ (M *ᵥ w)) • (M *ᵥ w) := by
  let O : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![x, M *ᵥ x, w, M *ᵥ w]
  have h3 : x ⬝ᵥ (M *ᵥ w) = 0 := by have := hM.skew x w; rw [dotProduct_comm, h2] at this; linarith
  have h1' : x ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact h1
  have h2' : (M *ᵥ x) ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact h2
  have h3' : (M *ᵥ w) ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact h3
  have s : ∀ u, (M *ᵥ u) ⬝ᵥ u = 0 := fun u => by rw [dotProduct_comm]; exact hM.self u
  have g : ∀ i j, (![x, M *ᵥ x, w, M *ᵥ w] i) ⬝ᵥ (![x, M *ᵥ x, w, M *ᵥ w] j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hx, hw, h1, h2, h3, h1', h2', h3', hM.iso, hM.self, s]
  have hO : O * Oᵀ = 1 := by
    ext i j
    exact g i j
  have hO2 : Oᵀ * O = 1 := mul_eq_one_comm.1 hO
  have e : v = Oᵀ *ᵥ (O *ᵥ v) := by rw [mulVec_mulVec, hO2, one_mulVec]
  conv_lhs => rw [e]
  funext i
  simp only [mulVec, dotProduct, Fin.sum_univ_four, O, transpose_apply, of_apply, cons_val_zero, cons_val_one, cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit hM in
theorem exists_angle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ t : ℝ, Real.cos t = a ∧ Real.sin t = b := by
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, normSq_mk, show a * a + b * b = 1 by linarith, Real.sqrt_one]
  have h0 : (⟨a, b⟩ : ℂ) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; exact zero_ne_one hz
  exact ⟨arg ⟨a, b⟩, by rw [cos_arg h0, hz, div_one], by rw [sin_arg, hz, div_one]⟩

/-- **They vanish on the first circle only.** -/
theorem on_circle_of_zc {x w v : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hw : w ⬝ᵥ w = 1) (h1 : w ⬝ᵥ x = 0) (h2 : w ⬝ᵥ (M *ᵥ x) = 0) (hv : v ⬝ᵥ v = 1) (h : zc M w v = 0) : ∃ t, v = hline M x t := by
  have a : v ⬝ᵥ w = 0 := congrArg re h
  have b : v ⬝ᵥ (M *ᵥ w) = 0 := congrArg im h
  have e := frame hM hx hw h1 h2 v
  rw [a, b, zero_smul, zero_smul, add_zero, add_zero] at e
  have n : (v ⬝ᵥ x) ^ 2 + (v ⬝ᵥ (M *ᵥ x)) ^ 2 = 1 := by
    have k := hv
    nth_rewrite 1 [e] at k
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm x v, dotProduct_comm _ v] at k
    simpa [pow_two] using k
  obtain ⟨t, c, s⟩ := exists_angle n
  exact ⟨t, by rw [hline, c, s]; exact e⟩

/-- A direction at right angles to the first circle, from a point off it. -/
theorem exists_across {x y : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (h : ∀ t, y ≠ hline M x t) : ∃ w : Fin 4 → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ x = 0 ∧ w ⬝ᵥ (M *ᵥ x) = 0 := by
  have hs : (M *ᵥ x) ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hM.self x
  set z := y - (y ⬝ᵥ x) • x - (y ⬝ᵥ (M *ᵥ x)) • (M *ᵥ x) with hz
  have z1 : z ⬝ᵥ x = 0 := by rw [hz]; simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hx, hs]; ring
  have z2 : z ⬝ᵥ (M *ᵥ x) = 0 := by rw [hz]; simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hM.iso, hM.self, hx]; ring
  have z0 : z ≠ 0 := fun h0 => by
    have e : y = (y ⬝ᵥ x) • x + (y ⬝ᵥ (M *ᵥ x)) • (M *ᵥ x) := by
      have := sub_eq_zero.1 (hz.symm.trans h0); rw [← this]; abel
    have n : (y ⬝ᵥ x) ^ 2 + (y ⬝ᵥ (M *ᵥ x)) ^ 2 = 1 := by
      have k := hy
      nth_rewrite 1 [e] at k
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm x y, dotProduct_comm _ y] at k
      simpa [pow_two] using k
    obtain ⟨t, c, s⟩ := exists_angle n
    exact h t (by rw [hline, c, s]; exact e)
  have hp : 0 < z ⬝ᵥ z := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)) fun h0 => z0 (dotProduct_self_eq_zero.1 h0.symm)
  have hq := Real.sqrt_pos.2 hp
  refine ⟨(√(z ⬝ᵥ z))⁻¹ • z, ?_, by rw [smul_dotProduct, z1, smul_zero], by rw [smul_dotProduct, z2, smul_zero]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-! ## It cannot be pulled off -/

/-- The unit interval. -/
local notation "J" => unitInterval

omit hM in
theorem exp_ne (z : ℂ) : exp z ≠ 0 := exp_ne_zero z

omit hM in
/-- Two continuous logarithms of the same function on a connected space that agree at a point are equal. -/
theorem log_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f g : A → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ a, exp (f a) = exp (g a)) (a₀ : A) (h0 : f a₀ = g a₀) : f = g :=
  isCoveringMap_exp.eq_of_comp_eq hf hg (funext fun a => Subtype.ext (h a)) a₀ h0

/-- **The circles are linked**: a circle of the fibration cannot be moved to a point through the three-sphere, as a closed curve, without crossing another circle of the fibration. -/
theorem hopf_linked {x y : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : ∀ t, y ≠ hline M x t) :
    ¬ ∃ H : C(J × J, Fin 4 → ℝ), (∀ t : J, H (0, t) = hline M y (2 * Real.pi * t)) ∧ (∀ s : J, H (s, 0) = H (s, 1)) ∧ (∃ p, ∀ t : J, H (1, t) = p) ∧
      ∀ q, H q ⬝ᵥ H q = 1 ∧ ∀ t, H q ≠ hline M x t := by
  rintro ⟨H, h0, hc, ⟨p, h1⟩, hav⟩
  obtain ⟨w, hw, w1, w2⟩ := exists_across hM hx hy hxy
  have hz : ∀ q, zc M w (H q) ≠ 0 := fun q h => by
    obtain ⟨t, ht⟩ := on_circle_of_zc hM hx hw w1 w2 (hav q).1 h
    exact (hav q).2 t ht
  have cz : Continuous fun v : Fin 4 → ℝ => zc M w v := by
    have : (fun v : Fin 4 → ℝ => zc M w v) = fun v => ((v ⬝ᵥ w : ℝ) : ℂ) + ((v ⬝ᵥ (M *ᵥ w) : ℝ) : ℂ) * I := funext fun v => by
      apply Complex.ext <;> simp [zc]
    have hd : ∀ c : Fin 4 → ℝ, Continuous fun v : Fin 4 → ℝ => v ⬝ᵥ c := fun c => by unfold dotProduct; fun_prop
    rw [this]
    exact (continuous_ofReal.comp (hd w)).add ((continuous_ofReal.comp (hd _)).mul continuous_const)
  let F : C(J × J, {z : ℂ // z ≠ 0}) := ⟨fun q => ⟨zc M w (H q), hz q⟩, (cz.comp H.continuous).subtype_mk _⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℂ, exp e₀ = zc M w y := ⟨log (zc M w y), exp_log (by have := hz (0, 0); rw [h0, zc_hline hM] at this; exact right_ne_zero_of_mul this)⟩
  let f : C(J, ℂ) := ⟨fun t => e₀ + (2 * Real.pi * (t : ℝ) : ℝ) * I, by fun_prop⟩
  have hf : ∀ t : J, F (0, t) = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (f t) := fun t => Subtype.ext (by
    show zc M w (H (0, t)) = exp (e₀ + (2 * Real.pi * (t : ℝ) : ℝ) * I)
    rw [h0, zc_hline hM, exp_add, he₀, mul_comm])
  let L := isCoveringMap_exp.liftHomotopy F f hf
  have hL : (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ L = F := isCoveringMap_exp.liftHomotopy_lifts F f hf
  have hL' : ∀ q, exp (L q) = zc M w (H q) := fun q => congrArg Subtype.val (congrFun hL q)
  -- the change of the logarithm round the closed curve does not depend on `s`
  have d : (fun s : J => L (s, 1) - L (s, 0)) = fun _ => L (0, 1) - L (0, 0) :=
    log_unique (by fun_prop) continuous_const (fun s => by rw [exp_sub, exp_sub, hL', hL', hL', hL', hc s, hc 0, div_self (hz _), div_self (hz _)]) 0 rfl
  -- at the end the curve is a point
  have e1 : (fun t : J => L (1, t)) = fun _ => L (1, 0) := log_unique (by fun_prop) continuous_const (fun t => by rw [hL', hL', h1, h1]) 0 rfl
  -- at the beginning it turns once
  have e0 : ∀ t : J, L (0, t) = e₀ + (2 * Real.pi * (t : ℝ) : ℝ) * I := fun t => isCoveringMap_exp.liftHomotopy_zero F f hf t
  have a := congrFun d 1
  have b := congrFun e1 1
  have c := e0 1
  have c0 := e0 0
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, ofReal_zero, zero_mul, add_zero] at a b c c0
  rw [b, sub_self, c, c0, add_sub_cancel_left] at a
  have := mul_eq_zero.1 a.symm
  simp [Real.pi_ne_zero] at this

/-! ## It passes once through a disc -/

omit hM in
/-- Half of the great sphere through the first circle and `w`. -/
def disc (M : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ) : Set (Fin 4 → ℝ) := {v | v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (M *ᵥ w) = 0 ∧ 0 ≤ v ⬝ᵥ w}

/-- **Its edge is the first circle.** -/
theorem disc_edge {x w v : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hw : w ⬝ᵥ w = 1) (h1 : w ⬝ᵥ x = 0) (h2 : w ⬝ᵥ (M *ᵥ x) = 0) : (v ∈ disc M w ∧ v ⬝ᵥ w = 0) ↔ ∃ t, v = hline M x t := by
  constructor
  · rintro ⟨⟨a, b, -⟩, c⟩
    exact on_circle_of_zc hM hx hw h1 h2 a (Complex.ext c b)
  · rintro ⟨t, rfl⟩
    have z : zc M w (hline M x t) = 0 := by
      rw [zc_hline hM]
      have : zc M w x = 0 := Complex.ext (by rw [zc, dotProduct_comm]; exact h1) (by
        have := hM.skew x w; rw [dotProduct_comm, h2] at this; simp only [zc, zero_im]; linarith)
      rw [this, mul_zero]
    have a : hline M x t ⬝ᵥ w = 0 := congrArg re z
    exact ⟨⟨hline_unit hM hx t, congrArg im z, a.ge⟩, a⟩

/-- **Every other circle passes through the disc exactly once.** -/
theorem hopf_disc_once {x y w : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : ∀ t, y ≠ hline M x t) (hw : w ⬝ᵥ w = 1) (h1 : w ⬝ᵥ x = 0) (h2 : w ⬝ᵥ (M *ᵥ x) = 0) :
    ∃! u : ℝ, u ∈ Set.Ico 0 (2 * Real.pi) ∧ hline M y u ∈ disc M w := by
  have z0 : zc M w y ≠ 0 := fun h => by
    obtain ⟨t, ht⟩ := on_circle_of_zc hM hx hw h1 h2 hy h
    exact hxy t ht
  have key : ∀ u : ℝ, hline M y u ∈ disc M w ↔ exp (u * I) * zc M w y = ‖zc M w y‖ := fun u => by
    rw [← zc_hline hM]
    have n : ‖zc M w (hline M y u)‖ = ‖zc M w y‖ := by rw [zc_hline hM, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    constructor
    · rintro ⟨-, b, c⟩
      rw [← n]
      have e : zc M w (hline M y u) = ((hline M y u ⬝ᵥ w : ℝ) : ℂ) := Complex.ext rfl b
      rw [e, norm_real, Real.norm_of_nonneg c]
    · intro h
      have a := congrArg re h
      have b := congrArg im h
      exact ⟨hline_unit hM hy u, by simpa [zc] using b, by
        have : hline M y u ⬝ᵥ w = ‖zc M w y‖ := by simpa [zc] using a
        rw [this]; exact norm_nonneg _⟩
  have hn : (‖zc M w y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 z0).ne'
  have base : exp ((-(arg (zc M w y)) : ℝ) * I) * zc M w y = ‖zc M w y‖ := by
    nth_rewrite 2 [← norm_mul_exp_arg_mul_I (zc M w y)]
    rw [mul_left_comm, ← exp_add]; push_cast; rw [neg_mul, neg_add_cancel, exp_zero, mul_one]
  have hp := Real.two_pi_pos
  refine ⟨toIcoMod hp 0 (-(arg (zc M w y))), ⟨by simpa using toIcoMod_mem_Ico hp 0 (-(arg (zc M w y))), (key _).2 ?_⟩, ?_⟩
  · have e := self_sub_toIcoDiv_zsmul hp 0 (-(arg (zc M w y)))
    rw [← e]
    have : exp (((-(arg (zc M w y)) - toIcoDiv hp 0 (-(arg (zc M w y))) • (2 * Real.pi) : ℝ) : ℂ) * I) = exp ((-(arg (zc M w y)) : ℝ) * I) := by
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨-toIcoDiv hp 0 (-(arg (zc M w y))), by push_cast; simp only [zsmul_eq_mul]; ring⟩
    rw [this, base]
  · rintro u ⟨hu, hd⟩
    set u' := toIcoMod hp 0 (-(arg (zc M w y)))
    have hu' : u' ∈ Set.Ico 0 (2 * Real.pi) := by simpa using toIcoMod_mem_Ico hp 0 (-(arg (zc M w y)))
    have b2 : exp (u' * I) * zc M w y = ‖zc M w y‖ := by
      have e := self_sub_toIcoDiv_zsmul hp 0 (-(arg (zc M w y)))
      have : exp ((u' : ℂ) * I) = exp ((-(arg (zc M w y)) : ℝ) * I) := by
        rw [show (u' : ℂ) = ((-(arg (zc M w y)) - toIcoDiv hp 0 (-(arg (zc M w y))) • (2 * Real.pi) : ℝ) : ℂ) by rw [e], exp_eq_exp_iff_exists_int]
        exact ⟨-toIcoDiv hp 0 (-(arg (zc M w y))), by push_cast; simp only [zsmul_eq_mul]; ring⟩
      rw [this, base]
    have e := mul_right_cancel₀ z0 (((key u).1 hd).trans b2.symm)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
    have h3 : u = u' + n * (2 * Real.pi) := by
      have h4 : ((u : ℂ) - (u' + n * (2 * Real.pi))) * I = 0 := by linear_combination hn
      have h5 := (mul_eq_zero.1 h4).resolve_right I_ne_zero
      exact_mod_cast sub_eq_zero.1 h5
    have n0 : n = 0 := by
      have l1 : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hu.2, hu'.1]
      have l2 : (-1 : ℝ) * (2 * Real.pi) < n * (2 * Real.pi) := by linarith [hu.1, hu'.2]
      have l3 := lt_of_mul_lt_mul_right l1 hp.le
      have l4 := lt_of_mul_lt_mul_right l2 hp.le
      have : n < 1 := by exact_mod_cast l3
      have : -1 < n := by exact_mod_cast l4
      omega
    rw [h3, n0]; simp

end RH.HopfLink
