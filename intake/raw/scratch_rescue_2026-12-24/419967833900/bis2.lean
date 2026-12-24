import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8HarmonicTheta
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka

/-!
# The jitterbug on `E8` with a harmonic weight is the Hecke operator `T(p²)`
-/

namespace RH.E8Jitterbug

open RH.AbsoluteShtuka

/-! ## The roots of a Kneser neighbour -/

section Neighbour

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} (K : KneserData B)

theorem zsmul_cancel {x y : V} (h : (K.p : ℤ) • x = (K.p : ℤ) • y) : x = y := by
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h
  exact smul_right_injective V (by exact_mod_cast K.p_ne_zero) h

/-- **The roots of a Kneser neighbour.** A vector `w` with `B(w, w) = 2` lies in the neighbour `L'` iff it is an old
root (`w ∈ L` with `B(w, v) ∈ pℤ`) or a new root: `w ∉ L` and `pw ∈ pL + ℤv`. -/
theorem mem_L'_root_iff {w : V} (hw : B w w = 2) :
    w ∈ K.L' ↔ (w ∈ K.L ∧ ∃ z : ℤ, B w K.v = K.p * z) ∨
      (w ∉ K.L ∧ ∃ m ∈ K.L, ∃ k : ℤ, (K.p : ℤ) • w = (K.p : ℤ) • m + k • K.v) := by
  constructor
  · intro hw'
    by_cases hL : w ∈ K.L
    · left
      have hM : w ∈ K.M := by rw [← K.inf_eq]; exact AddSubgroup.mem_inf.mpr ⟨hL, hw'⟩
      exact ⟨hL, hM.2⟩
    · right
      obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.mp hw'
      refine ⟨hL, m, K.M_le_L hm, k, ?_⟩
      rw [smul_add, smul_smul, K.zsmul_w]
  · rintro (⟨hL, z, hz⟩ | ⟨hL, m, hm, k, hk⟩)
    · exact K.M_le_L' ⟨hL, z, hz⟩
    · have hwk : w = m + k • K.w := by
        refine zsmul_cancel K ?_
        rw [hk, smul_add, smul_smul, K.zsmul_w]
      have hq : (K.p : ℚ) • w = (K.p : ℚ) • m + (k : ℚ) • K.v := by
        rw [hwk, KneserData.w, ← Int.cast_smul_eq_zsmul ℚ, smul_add, smul_smul, smul_smul,
          mul_comm (K.p : ℚ) (k : ℚ), mul_assoc, mul_inv_cancel₀ K.p_ne_zero, mul_one]
      obtain ⟨z1, hz1⟩ := K.even m hm
      obtain ⟨z0, hz0⟩ := K.hvv
      obtain ⟨z2, hz2⟩ := K.integral m hm K.v K.hv
      have hB := congrArg (fun x ↦ B x x) hq
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw, hz1, hz2,
        hz0, K.symm K.v m] at hB
      have hp0 : (K.p : ℚ) ≠ 0 := K.p_ne_zero
      have hkey : ((k * z2 : ℤ) : ℚ) = ((K.p * (1 - z1 - k ^ 2 * z0) : ℤ) : ℚ) := by
        push_cast
        have : (K.p : ℚ) * (2 * (k * z2 - K.p * (1 - z1 - k ^ 2 * z0))) = 0 := by linear_combination -hB
        have h2 := (mul_eq_zero.mp this).resolve_left hp0
        linear_combination h2 / 2
      have hdiv : (K.p : ℤ) ∣ k * z2 := ⟨_, by exact_mod_cast hkey⟩
      rcases (Int.Prime.dvd_mul' K.hp hdiv) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact absurd (by rw [hwk, hj, K.zsmul_w]; exact K.L.add_mem hm (K.L.zsmul_mem K.hv j)) hL
      · have hmM : m ∈ K.M := ⟨hm, j, by rw [hz2, hj]; push_cast; ring⟩
        exact K.mem_L'_iff.mpr ⟨m, hmM, k, hwk.symm⟩

end Neighbour

/-! ## Isotropic vectors orthogonal to an anisotropic vector, over `𝔽_p` -/

section Count

variable {p : ℕ} [Fact p.Prime]

/-- The hyperbolic space `H² ⊕ H²` over `𝔽_p`: two pairs `(u, v)`, `Q = u·v`. -/
abbrev Hyp (p : ℕ) := ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) × ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))

/-- `Q(z) = u₁·v₁ + u₂·v₂`. -/
def hq (z : Hyp p) : ZMod p := z.1.1 ⬝ᵥ z.1.2 + z.2.1 ⬝ᵥ z.2.2

/-- The polar form `B(z, z') = Q(z + z') − Q(z) − Q(z')`. -/
def hB (z z' : Hyp p) : ZMod p := z.1.1 ⬝ᵥ z'.1.2 + z'.1.1 ⬝ᵥ z.1.2 + z.2.1 ⬝ᵥ z'.2.2 + z'.2.1 ⬝ᵥ z.2.2

theorem hB_symm (z z' : Hyp p) : hB z z' = hB z' z := by unfold hB; ring

theorem hB_self (z : Hyp p) : hB z z = 2 * hq z := by unfold hB hq; ring

theorem hq_add (z z' : Hyp p) : hq (z + z') = hq z + hq z' + hB z z' := by
  simp only [hq, hB, dotProduct, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem hq_smul (t : ZMod p) (z : Hyp p) : hq (t • z) = t ^ 2 * hq z := by
  simp only [hq, dotProduct, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

theorem hq_neg (z : Hyp p) : hq (-z) = hq z := by
  simp only [hq, dotProduct, Fin.sum_univ_two, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]; ring

theorem hB_add_left (z z' z'' : Hyp p) : hB (z + z') z'' = hB z z'' + hB z' z'' := by
  simp only [hB, dotProduct, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem hB_smul_left (t : ZMod p) (z z' : Hyp p) : hB (t • z) z' = t * hB z z' := by
  simp only [hB, dotProduct, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

theorem hB_neg_right (z z' : Hyp p) : hB z (-z') = -hB z z' := by
  simp only [hB, dotProduct, Fin.sum_univ_two, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]; ring

theorem hB_sub_left (z z' z'' : Hyp p) : hB (z - z') z'' = hB z z'' - hB z' z'' := by
  simp only [hB, dotProduct, Fin.sum_univ_two, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring

theorem hB_add_right (z z' z'' : Hyp p) : hB z (z' + z'') = hB z z' + hB z z'' := by
  simp only [hB, dotProduct, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem hB_smul_right (t : ZMod p) (z z' : Hyp p) : hB z (t • z') = t * hB z z' := by
  simp only [hB, dotProduct, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

theorem hB_sub_right (z z' z'' : Hyp p) : hB z (z' - z'') = hB z z' - hB z z'' := by
  simp only [hB, dotProduct, Fin.sum_univ_two, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring

/-- The reflection in `w`: `z ↦ z − (B(z, w)/Q(w)) w`. -/
noncomputable def refl (w z : Hyp p) : Hyp p := z - (hB z w / hq w) • w

theorem hB_refl_w {w : Hyp p} (hw : hq w ≠ 0) (z : Hyp p) : hB (refl w z) w = -hB z w := by
  rw [refl, hB_sub_left, hB_smul_left, hB_self]
  field_simp
  ring

theorem hq_refl {w : Hyp p} (hw : hq w ≠ 0) (z : Hyp p) : hq (refl w z) = hq z := by
  rw [refl, sub_eq_add_neg, hq_add, hq_neg, hq_smul, hB_neg_right, hB_smul_right]
  field_simp
  ring

theorem hB_refl {w : Hyp p} (hw : hq w ≠ 0) (z z' : Hyp p) : hB (refl w z) (refl w z') = hB z z' := by
  simp only [refl, hB_sub_left, hB_sub_right, hB_smul_left, hB_smul_right, hB_self]
  rw [hB_symm w z']
  field_simp
  ring

theorem refl_refl {w : Hyp p} (hw : hq w ≠ 0) (z : Hyp p) : refl w (refl w z) = z := by
  rw [refl, hB_refl_w hw, refl, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- `N(a)`: the vectors `z` with `Q(z) = 0` and `B(z, a) = 0`. -/
def N (a : Hyp p) : ℕ := (Finset.univ.filter fun z : Hyp p ↦ hq z = 0 ∧ hB z a = 0).card

theorem N_refl {w : Hyp p} (hw : hq w ≠ 0) (a : Hyp p) : N (refl w a) = N a := by
  unfold N
  refine Finset.card_bij' (fun z _ ↦ refl w z) (fun z _ ↦ refl w z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine ⟨by rw [hq_refl hw]; exact hz.1, ?_⟩
    rw [← refl_refl hw a, hB_refl hw]
    exact hz.2
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨by rw [hq_refl hw]; exact hz.1, by rw [hB_refl hw]; exact hz.2⟩
  · intro z _; exact refl_refl hw z
  · intro z _; exact refl_refl hw z

theorem N_neg (a : Hyp p) : N (-a) = N a := by
  unfold N
  congr 1
  ext z
  simp [hB_neg_right]

/-- Any two vectors with the same nonzero `Q` have the same count (reflections, Witt). -/
theorem N_eq_of_hq_eq (hp2 : p ≠ 2) {a b : Hyp p} (hab : hq a = hq b) (ha : hq a ≠ 0) : N a = N b := by
  have h2 : (2 : ZMod p) ≠ 0 := RH.HurwitzShtuka.two_ne_zero_zmod hp2
  by_cases hd : hq (a - b) = 0
  · have hs : hq (a + b) = 4 * hq a := by
      have e1 := hq_add a b
      have e2 := hq_add a (-b)
      rw [hq_neg, hB_neg_right, ← sub_eq_add_neg, hd] at e2
      linear_combination e1 + e2 - 2 * hab
    have h4 : hq (a + b) ≠ 0 := by
      rw [hs]; exact mul_ne_zero (by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) ha
    have href : refl (a + b) a = -b := by
      have hcoef : hB a (a + b) / hq (a + b) = 1 := by
        rw [div_eq_one_iff_eq h4, hB_add_right, hB_self, hq_add, hab]; ring
      rw [refl, hcoef, one_smul]; abel
    rw [← N_refl h4 a, href, N_neg]
  · have href : refl (a - b) a = b := by
      have e : hq (a - b) = hq a + hq b - hB a b := by
        rw [sub_eq_add_neg, hq_add, hq_neg, hB_neg_right]; ring
      have hcoef : hB a (a - b) / hq (a - b) = 1 := by
        rw [div_eq_one_iff_eq hd, hB_sub_right, hB_self, e, hab]; ring
      rw [refl, hcoef, one_smul]; abel
    rw [← N_refl hd a, href]

/-- `b* = ((e₀, c e₀), 0)`, with `Q(b*) = c`. -/
def bstar (c : ZMod p) : Hyp p := ((Pi.single 0 1, Pi.single 0 c), (0, 0))

theorem hq_bstar (c : ZMod p) : hq (bstar c) = c := by
  simp [hq, bstar, dotProduct, Fin.sum_univ_two]

theorem hB_bstar (c : ZMod p) (z : Hyp p) : hB z (bstar c) = c * z.1.1 0 + z.1.2 0 := by
  simp [hB, bstar, dotProduct, Fin.sum_univ_two]; ring

/-- `∑_a W₃(c a²) = p⁶` for `c ≠ 0`: `W₃(0) = p⁵ + p³ − p²` once and `W₃(d ≠ 0) = p⁵ − p²` `p − 1` times. -/
theorem sum_W3 {c : ZMod p} (hc : c ≠ 0) :
    ∑ a : ZMod p, RH.ShtukaFamily.W (ZMod p) 3 (c * a ^ 2) = (p : ℤ) ^ 6 := by
  have hZ := (RH.ShtukaFamily.zvSeq_succ (p : ℤ) 2).1
  have hV := (RH.ShtukaFamily.zvSeq_succ (p : ℤ) 2).2
  simp only [RH.ShtukaFamily.W_eq, ZMod.card]
  rw [Fintype.sum_eq_add_sum_compl 0]
  have hrest : ∀ a ∈ ({0}ᶜ : Finset (ZMod p)),
      (if c * a ^ 2 = 0 then (RH.ShtukaFamily.zvSeq (p : ℤ) 3).1 else (RH.ShtukaFamily.zvSeq (p : ℤ) 3).2) =
        (RH.ShtukaFamily.zvSeq (p : ℤ) 3).2 := by
    intro a ha
    have ha0 : a ≠ 0 := by simpa using ha
    rw [if_neg (mul_ne_zero hc (pow_ne_zero 2 ha0))]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_compl, Finset.card_singleton, ZMod.card,
    nsmul_eq_mul]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, ↓reduceIte]
  rw [show (2 * 2 + 1) = 5 from rfl] at hZ hV
  rw [hZ, hV, Nat.cast_sub (Fact.out : p.Prime).one_le]
  push_cast
  ring

/-- **The count at `b*`**: `#{z : Q(z) = 0, B(z, b*) = 0} = p⁶` for `Q(b*) = c ≠ 0`. -/
theorem N_bstar {c : ZMod p} (hc : c ≠ 0) : (N (bstar c) : ℤ) = (p : ℤ) ^ 6 := by
  have hN : (N (bstar c) : ℤ) = ∑ z : Hyp p, if hq z = 0 ∧ hB z (bstar c) = 0 then (1 : ℤ) else 0 := by
    rw [N, Finset.card_filter]; push_cast; rfl
  rw [hN, Fintype.sum_prod_type]
  have inner : ∀ z1 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p),
      (∑ z2 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p),
          if hq (z1, z2) = 0 ∧ hB (z1, z2) (bstar c) = 0 then (1 : ℤ) else 0) =
        if c * z1.1 0 + z1.2 0 = 0 then RH.ShtukaFamily.W (ZMod p) 2 (-(z1.1 ⬝ᵥ z1.2)) else 0 := by
    intro z1
    simp only [hB_bstar]
    split_ifs with h
    · simp only [h, and_true, RH.ShtukaFamily.W, hq]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1
      exact propext ⟨fun h' ↦ by linear_combination h', fun h' ↦ by linear_combination h'⟩
    · simp [h]
  simp only [inner]
  rw [Fintype.sum_prod_type]
  rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply]
  have hv : ∀ (a0 a1 : ZMod p), (∑ v : Fin 2 → ZMod p,
      if c * (![a0, a1] : Fin 2 → ZMod p) 0 + v 0 = 0 then
        RH.ShtukaFamily.W (ZMod p) 2 (-((![a0, a1] : Fin 2 → ZMod p) ⬝ᵥ v)) else 0) =
      ∑ b1 : ZMod p, RH.ShtukaFamily.W (ZMod p) 2 (c * a0 ^ 2 - a1 * b1) := by
    intro a0 a1
    rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp]
    simp only [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Finset.sum_comm]
    have hcond : ∀ b0 : ZMod p, (c * a0 + b0 = 0) ↔ (b0 = -(c * a0)) := fun b0 ↦
      ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]; ring⟩
    simp only [hcond]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun b1 _ ↦ ?_
    congr 1
    ring
  simp only [hv]
  rw [← sum_W3 hc]
  refine Finset.sum_congr rfl fun a0 _ ↦ ?_
  rw [show (3 : ℕ) = 2 + 1 from rfl, RH.ShtukaFamily.W_succ]

/-- `𝔽_p⁸ = 𝔽_p⁴ × 𝔽_p⁴`. -/
def blocks : (Fin 8 → ZMod p) ≃ (Fin 4 → ZMod p) × (Fin 4 → ZMod p) where
  toFun x := (![x 0, x 1, x 2, x 3], ![x 4, x 5, x 6, x 7])
  invFun ab := ![ab.1 0, ab.1 1, ab.1 2, ab.1 3, ab.2 0, ab.2 1, ab.2 2, ab.2 3]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv ab := by ext i <;> fin_cases i <;> rfl

/-- **The isometry `(𝔽_p⁸, Σ xᵢ²) ≅ H² ⊕ H²`**: `RH.HurwitzShtuka.hypEquiv` on each block of four (`α² + β² = −1`). -/
noncomputable def toH (hp2 : p ≠ 2) {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) : (Fin 8 → ZMod p) ≃ Hyp p :=
  blocks.trans ((RH.HurwitzShtuka.hypEquiv hp2 h).prodCongr (RH.HurwitzShtuka.hypEquiv hp2 h))

theorem toH_apply (hp2 : p ≠ 2) {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) (x : Fin 8 → ZMod p) :
    toH hp2 h x = (RH.HurwitzShtuka.toHyp α β ![x 0, x 1, x 2, x 3],
      RH.HurwitzShtuka.toHyp α β ![x 4, x 5, x 6, x 7]) := rfl

theorem hq_toH (hp2 : p ≠ 2) {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) (x : Fin 8 → ZMod p) :
    hq (toH hp2 h x) = x ⬝ᵥ x := by
  rw [toH_apply, hq, RH.HurwitzShtuka.toHyp_dot h, RH.HurwitzShtuka.toHyp_dot h]
  simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_eight]
  ring

theorem toH_add (hp2 : p ≠ 2) {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) (x y : Fin 8 → ZMod p) :
    toH hp2 h (x + y) = toH hp2 h x + toH hp2 h y := by
  simp only [toH_apply, RH.HurwitzShtuka.toHyp]
  ext i <;> fin_cases i <;> simp <;> ring

theorem hB_toH (hp2 : p ≠ 2) {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) (x y : Fin 8 → ZMod p) :
    hB (toH hp2 h x) (toH hp2 h y) = 2 * (x ⬝ᵥ y) := by
  have e := hq_add (toH hp2 h x) (toH hp2 h y)
  rw [← toH_add, hq_toH, hq_toH, hq_toH] at e
  have hxy : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + y ⬝ᵥ y + 2 * (x ⬝ᵥ y) := by
    simp only [dotProduct, Pi.add_apply, Fin.sum_univ_eight]; ring
  linear_combination -e + hxy

/-- **Isotropic vectors orthogonal to an anisotropic vector**: in `(𝔽_p⁸, Σ xᵢ²)`, `p` odd,
`#{x : x·x = 0, x·r = 0} = p⁶` whenever `r·r ≠ 0`. -/
theorem card_iso_orth (hp2 : p ≠ 2) {r : Fin 8 → ZMod p} (hr : r ⬝ᵥ r ≠ 0) :
    (Finset.univ.filter fun x : Fin 8 → ZMod p ↦ x ⬝ᵥ x = 0 ∧ x ⬝ᵥ r = 0).card = p ^ 6 := by
  obtain ⟨α, β, h⟩ := ZMod.sq_add_sq p (-1)
  have h2 : (2 : ZMod p) ≠ 0 := RH.HurwitzShtuka.two_ne_zero_zmod hp2
  have hcard : (Finset.univ.filter fun x : Fin 8 → ZMod p ↦ x ⬝ᵥ x = 0 ∧ x ⬝ᵥ r = 0).card =
      N (toH hp2 h r) := by
    unfold N
    refine Finset.card_equiv (toH hp2 h) fun x ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq_toH, hB_toH]
    exact and_congr_right fun _ ↦ ⟨fun e ↦ by rw [e, mul_zero], fun e ↦ (mul_eq_zero.mp e).resolve_left h2⟩
  have hqr : hq (toH hp2 h r) = r ⬝ᵥ r := hq_toH hp2 h r
  rw [hcard, N_eq_of_hq_eq hp2 (b := bstar (r ⬝ᵥ r)) (by rw [hqr, hq_bstar]) (by rw [hqr]; exact hr)]
  exact_mod_cast N_bstar hr

end Count
end RH.E8Jitterbug
