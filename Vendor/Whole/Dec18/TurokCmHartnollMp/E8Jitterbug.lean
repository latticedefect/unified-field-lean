import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8HarmonicTheta
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka

/-!
# The jitterbug on `E8` with a harmonic weight is the Hecke operator `T(p²)`

* `mem_L'_root_iff`: the roots of any Kneser neighbour (`RH.AbsoluteShtuka.KneserData`) are the old roots, `w ∈ L` with
  `B(w, v) ∈ pℤ`, and the new roots, `w ∉ L` with `pw ∈ pL + ℤv`.
* `card_iso_orth`: over `𝔽_p`, `p` odd, the isotropic vectors of `Σ xᵢ²` orthogonal to an anisotropic `r` number `p⁶`
  (through `RH.HurwitzShtuka.hypEquiv` to the hyperbolic space `H² ⊕ H²`, reflections, and `RH.ShtukaFamily.W`).
* `neighbour_roots`: for every Kneser step of `E8` at an odd `p` (doubled coordinates, form `¼ x · y`, `v = v₀`), the
  roots of the neighbour are `oldRoots (v₀ mod p)` and `newRoots (v₀ mod p) / p`.
* `jitter_eq`: the weight `(w·u)⁸` (`u = (1, i, 0, …, 0)`) summed over those roots, for every nonzero isotropic
  `x̄ ∈ 𝔽_p⁸`, is `30720 (p − 1)(1 + p + ⋯ + p⁵ + (τ(p²) − p⁸)/p⁸)`: the old roots give the quadric count `p⁶ − 1`
  per root (`old_part`), the new roots the shell `|z|² = 2p²` of `E8` off `pE8` (`new_part`, `shell_div_part`), which is
  `τ(p²)` through `RH.E8Harmonic.harmCoeff_eq`.

On the path: the Kneser moves (the jitterbug) of the rank-8 rung, weighted by a harmonic polynomial, are the Hecke
operator `T(p²)` on `Δ`; with Hecke's `τ(p²) = τ(p)² − p¹¹` (`RH.HeckeTau.tau_sq`) the per-line value is
`p⁵ + p⁴ + p² + p + τ(p)²/p⁸` (`RH.HeckeTau.jitter_eq_sym2`), and Ramanujan at `p` is the statement that the new-root
part stays within `4p³`.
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

/-! ## The jitterbug sum on `E8` (doubled coordinates `x = 2v`) -/

section E8

open RH.Thesis.PackingE8 RH.E8Harmonic

variable {p : ℕ} [Fact p.Prime]

/-- Reduction mod `p`. -/
def red (p : ℕ) (z : Fin 8 → ℤ) : Fin 8 → ZMod p := fun i ↦ (z i : ZMod p)

theorem red_dot (z z' : Fin 8 → ℤ) : red p z ⬝ᵥ red p z' = ((z ⬝ᵥ z' : ℤ) : ZMod p) := by
  simp [red, dotProduct]

/-- The shell `{x ∈ E8 : |x/2|² = 2n}` in doubled coordinates, as a finite set. -/
noncomputable def shell (n : ℕ) : Finset (Fin 8 → ℤ) :=
  (Fintype.piFinset fun _ ↦ Finset.Icc (-(8 * n : ℤ)) (8 * n)).filter fun x ↦ InE8 x ∧ ∑ i, x i ^ 2 = 8 * n

theorem mem_shell {n : ℕ} {x : Fin 8 → ℤ} : x ∈ shell n ↔ InE8 x ∧ ∑ i, x i ^ 2 = 8 * n := by
  simp only [shell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨-, h⟩ i
  have hi : x i ^ 2 ≤ 8 * n := h ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (x i)
  have h2 := Int.le_self_sq (-x i)
  rw [neg_sq] at h2
  constructor <;> linarith

/-- The harmonic shell sum `a(n) = ∑_{|v|² = 2n} (x·u)⁸` (`x = 2v`). -/
noncomputable def shellSum (n : ℕ) : ℂ := ∑ x ∈ shell n, dotU x ^ 8

/-- `a(n) = 30720 τ(n)` (`= 2⁸ · 120 τ(n)`), from `RH.E8Harmonic.harmCoeff_eq`. -/
theorem shellSum_eq (n : ℕ) :
    shellSum n = 30720 * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ModularForm.discriminant) := by
  have hset : {x : Fin 8 → ℤ | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} = ↑(shell n) := by
    ext x; simp [mem_shell]
  have h := harmCoeff_eq n
  rw [harmCoeff, hset, Finset.tsum_subtype' (shell n) (fun x ↦ (dotU x / 2) ^ 8)] at h
  simp only [div_pow, ← Finset.sum_div] at h
  rw [shellSum]
  linear_combination 256 * h

/-- The nonzero isotropic vectors of `E8/pE8 = 𝔽_p⁸` (for odd `p`, with the form `Σ xᵢ²` up to the unit `4`). -/
def iso (p : ℕ) [Fact p.Prime] : Finset (Fin 8 → ZMod p) :=
  Finset.univ.filter fun x ↦ x ≠ 0 ∧ x ⬝ᵥ x = 0

/-- The old roots of the neighbour at the line `x̄`: roots of `E8` orthogonal to `x̄` mod `p`. -/
noncomputable def oldRoots (x : Fin 8 → ZMod p) : Finset (Fin 8 → ℤ) := (shell 1).filter fun r ↦ red p r ⬝ᵥ x = 0

/-- The new roots of the neighbour at the line `x̄`, times `p`: the vectors `z` of `E8` of norm `2p²` with
`z mod p ∈ x̄ ∖ 0`. -/
noncomputable def newRoots (x : Fin 8 → ZMod p) : Finset (Fin 8 → ℤ) :=
  (shell (p ^ 2)).filter fun z ↦ red p z ≠ 0 ∧ ∃ c : ZMod p, red p z = c • x

/-- **The jitterbug sum**: over every nonzero isotropic `x̄`, the weight `(w·u)⁸` summed over the roots `w` of the
neighbour at `x̄` (old roots `r`, new roots `z/p`). -/
noncomputable def jitter (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ x ∈ iso p, (∑ r ∈ oldRoots x, dotU r ^ 8 + (∑ z ∈ newRoots x, dotU z ^ 8) / (p : ℂ) ^ 8)

theorem eight_ne_zero_zmod (hp2 : p ≠ 2) : (8 : ZMod p) ≠ 0 := by
  have h2 := RH.HurwitzShtuka.two_ne_zero_zmod (p := p) hp2
  rw [show (8 : ZMod p) = 2 ^ 3 by norm_num]
  exact pow_ne_zero 3 h2

/-- The old part: every root has `p⁶ − 1` isotropic lines' worth of vectors orthogonal to it. -/
theorem old_part (hp2 : p ≠ 2) :
    ∑ x ∈ iso p, ∑ r ∈ oldRoots x, dotU r ^ 8 = ((p : ℂ) ^ 6 - 1) * shellSum 1 := by
  simp only [oldRoots, Finset.sum_filter]
  rw [Finset.sum_comm, shellSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrr : red p r ⬝ᵥ red p r ≠ 0 := by
    rw [red_dot, show r ⬝ᵥ r = ∑ i, r i ^ 2 by simp [dotProduct, sq], (mem_shell.mp hr).2]
    push_cast
    exact eight_ne_zero_zmod hp2
  have hcard : ((iso p).filter fun x ↦ red p r ⬝ᵥ x = 0).card = p ^ 6 - 1 := by
    have hc := card_iso_orth hp2 hrr
    have hsplit : (Finset.univ.filter fun x : Fin 8 → ZMod p ↦ x ⬝ᵥ x = 0 ∧ x ⬝ᵥ red p r = 0) =
        insert 0 ((iso p).filter fun x ↦ red p r ⬝ᵥ x = 0) := by
      ext x
      simp only [iso, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, dotProduct_comm x]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    rw [hsplit, Finset.card_insert_of_notMem (by simp [iso])] at hc
    omega
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
  push_cast [Nat.one_le_pow _ _ (Fact.out : p.Prime).pos]
  ring

theorem red_ne_zero_isotropic (z : Fin 8 → ℤ) (hz : z ∈ shell (p ^ 2)) : red p z ⬝ᵥ red p z = 0 := by
  rw [red_dot, show z ⬝ᵥ z = ∑ i, z i ^ 2 by simp [dotProduct, sq], (mem_shell.mp hz).2]
  push_cast
  simp

/-- A nonzero isotropic vector lies on exactly one line: `p − 1` vectors `x̄` with `z̄ ∈ 𝔽_p x̄`. -/
theorem card_lines (z : Fin 8 → ZMod p) (hz : z ≠ 0) (hzz : z ⬝ᵥ z = 0) :
    ((iso p).filter fun x ↦ z ≠ 0 ∧ ∃ c : ZMod p, z = c • x).card = p - 1 := by
  have heq : ((iso p).filter fun x ↦ z ≠ 0 ∧ ∃ c : ZMod p, z = c • x) =
      (Finset.univ.filter fun d : ZMod p ↦ d ≠ 0).image fun d ↦ d • z := by
    ext x
    simp only [iso, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx0, -⟩, -, c, rfl⟩
      have hc : c ≠ 0 := by rintro rfl; exact hz (zero_smul _ _)
      exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    · rintro ⟨d, hd, rfl⟩
      refine ⟨⟨smul_ne_zero hd hz, by rw [dotProduct_smul, smul_dotProduct, hzz, smul_zero, smul_zero]⟩, hz,
        d⁻¹, by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]⟩
  rw [heq, Finset.card_image_of_injective _ (smul_left_injective (ZMod p) hz)]
  rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- The new part: each vector of the shell `2p²` off `pE8` sits on one line, `p − 1` times. -/
theorem new_part :
    ∑ x ∈ iso p, ∑ z ∈ newRoots x, dotU z ^ 8 =
      ((p : ℂ) - 1) * ∑ z ∈ (shell (p ^ 2)).filter (fun z ↦ red p z ≠ 0), dotU z ^ 8 := by
  simp only [newRoots, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  by_cases hz0 : red p z = 0
  · simp [hz0]
  · rw [if_pos hz0, ← Finset.sum_filter, Finset.sum_const, card_lines _ hz0 (red_ne_zero_isotropic z hz),
      nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le, mul_comm]
    push_cast
    ring

theorem int_odd_of_ne_two (hp2 : p ≠ 2) : (p : ℤ) % 2 = 1 := by
  have h := (Fact.out : p.Prime).odd_of_ne_two hp2
  rcases h with ⟨k, hk⟩
  rw [hk]; push_cast; omega

theorem mul_emod_two (hp2 : p ≠ 2) (y : ℤ) : ((p : ℤ) * y) % 2 = y % 2 := by
  rw [Int.mul_emod, int_odd_of_ne_two hp2, one_mul, Int.emod_emod]

theorem isCoprime_four (hp2 : p ≠ 2) : IsCoprime (4 : ℤ) (p : ℤ) := by
  rw [show (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) by norm_num, Nat.isCoprime_iff_coprime]
  exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two Fact.out).mpr (Ne.symm hp2))

/-- `E8 ∩ pℤ⁸ = pE8` for odd `p` (doubled coordinates). -/
theorem inE8_of_mul (hp2 : p ≠ 2) {y : Fin 8 → ℤ} (h : InE8 fun i ↦ (p : ℤ) * y i) : InE8 y := by
  obtain ⟨hpar, hsum⟩ := h
  refine ⟨fun i ↦ ?_, ?_⟩
  · have := hpar i
    rwa [mul_emod_two hp2, mul_emod_two hp2] at this
  · rw [← Finset.mul_sum] at hsum
    have h4 : (4 : ℤ) ∣ (p : ℤ) * ∑ i, y i := Int.dvd_of_emod_eq_zero hsum
    exact Int.emod_eq_zero_of_dvd ((isCoprime_four hp2).dvd_of_dvd_mul_left h4)

theorem inE8_mul {y : Fin 8 → ℤ} (h : InE8 y) (hp2 : p ≠ 2) : InE8 fun i ↦ (p : ℤ) * y i := by
  obtain ⟨hpar, hsum⟩ := h
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [mul_emod_two hp2, mul_emod_two hp2]; exact hpar i
  · rw [← Finset.mul_sum]
    exact Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero hsum) _)

theorem dotU_mul (c : ℤ) (y : Fin 8 → ℤ) : dotU (fun i ↦ c * y i) = c * dotU y := by
  simp only [dotU]; push_cast; ring

/-- The part of the shell `2p²` in `pE8` is `p` times the roots: it contributes `p⁸ a(1)`. -/
theorem shell_div_part (hp2 : p ≠ 2) :
    ∑ z ∈ (shell (p ^ 2)).filter (fun z ↦ red p z = 0), dotU z ^ 8 = (p : ℂ) ^ 8 * shellSum 1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [shellSum, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun y i ↦ (p : ℤ) * y i) (fun z i ↦ z i / p) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hE, hn⟩ := mem_shell.mp hy
    simp only [Finset.mem_filter, mem_shell]
    refine ⟨⟨inE8_mul hE hp2, ?_⟩, ?_⟩
    · simp only [mul_pow, ← Finset.mul_sum, hn]; push_cast; ring
    · funext i; simp [red]
  · intro z hz
    simp only [Finset.mem_filter, mem_shell] at hz
    obtain ⟨⟨hE, hn⟩, hred⟩ := hz
    have hdvd : ∀ i, (p : ℤ) ∣ z i := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hred i)
    have hz' : (fun i ↦ (p : ℤ) * (z i / p)) = z := funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
    rw [mem_shell]
    refine ⟨inE8_of_mul hp2 (by rw [hz']; exact hE), ?_⟩
    have : (p : ℤ) ^ 2 * ∑ i, (z i / p) ^ 2 = (p : ℤ) ^ 2 * 8 := by
      rw [Finset.mul_sum]
      calc ∑ i, (p : ℤ) ^ 2 * (z i / p) ^ 2 = ∑ i, z i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_pow, Int.mul_ediv_cancel' (hdvd i)]
        _ = (p : ℤ) ^ 2 * 8 := by rw [hn]; push_cast; ring
    have := mul_left_cancel₀ (pow_ne_zero 2 hp0) this
    rw [this]; norm_num
  · intro y _; funext i; exact Int.mul_ediv_cancel_left _ hp0
  · intro z hz
    simp only [Finset.mem_filter] at hz
    funext i
    exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz.2 i))
  · intro y _
    rw [dotU_mul, mul_pow]
    push_cast; ring

/-- The split of a sum over the isotropic vectors, for any root sets. (Stated for arbitrary `A`, `B` and then applied:
unifying the split directly against `oldRoots`, built on the concrete shell `shell 1`, made the elaborator unfold it.) -/
theorem split_gen (A B : (Fin 8 → ZMod p) → Finset (Fin 8 → ℤ)) :
    ∑ x ∈ iso p, (∑ r ∈ A x, dotU r ^ 8 + (∑ z ∈ B x, dotU z ^ 8) / (p : ℂ) ^ 8) =
      (∑ x ∈ iso p, ∑ r ∈ A x, dotU r ^ 8) + (∑ x ∈ iso p, ∑ z ∈ B x, dotU z ^ 8) / (p : ℂ) ^ 8 := by
  rw [Finset.sum_add_distrib, Finset.sum_div]

theorem jitter_split :
    jitter p = (∑ x ∈ iso p, ∑ r ∈ oldRoots x, dotU r ^ 8) +
      (∑ x ∈ iso p, ∑ z ∈ newRoots x, dotU z ^ 8) / (p : ℂ) ^ 8 :=
  split_gen oldRoots newRoots

/-- **The jitterbug on `E8` with the harmonic weight `(w·u)⁸` is the Hecke operator `T(p²)`.** Summing the weight over
the roots of the neighbour at every nonzero isotropic `x̄ ∈ 𝔽_p⁸` (`p` odd):
`jitter p = 30720 (p − 1) (1 + p + ⋯ + p⁵ + (τ(p²) − p⁸)/p⁸)`, `τ(n)` the coefficients of `Δ`. -/
theorem jitter_eq (hp2 : p ≠ 2) :
    jitter p = 30720 * ((p : ℂ) - 1) * (∑ j ∈ Finset.range 6, (p : ℂ) ^ j +
      (PowerSeries.coeff (p ^ 2) (UpperHalfPlane.qExpansion 1 ModularForm.discriminant) - (p : ℂ) ^ 8) /
        (p : ℂ) ^ 8) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (shell (p ^ 2)) (fun z ↦ red p z = 0)
    (fun z ↦ dotU z ^ 8)
  rw [shell_div_part hp2] at hsplit
  have h1 := shellSum_eq 1
  rw [ModularForm.discriminant_qExpansion_coeff_one, mul_one] at h1
  have hp2' := shellSum_eq (p ^ 2)
  rw [shellSum] at hp2'
  have hnot : ∑ z ∈ (shell (p ^ 2)).filter (fun z ↦ red p z ≠ 0), dotU z ^ 8 =
      30720 * PowerSeries.coeff (p ^ 2) (UpperHalfPlane.qExpansion 1 ModularForm.discriminant) -
        (p : ℂ) ^ 8 * 30720 := by
    linear_combination hsplit + hp2' - (p : ℂ) ^ 8 * h1
  rw [jitter_split, old_part hp2, new_part, hnot, h1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

end E8

/-! ## The neighbours: `oldRoots` and `newRoots` are the roots of every Kneser step of `E8` -/

section Link

open RH.Thesis.PackingE8

/-- `¼ x · y` on `ℚ⁸`: the form of `E8` in doubled coordinates `x = 2v`. -/
def quarterDot : LinearMap.BilinForm ℚ (Fin 8 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (x ⬝ᵥ y) / 4)
    (fun x x' y => by rw [add_dotProduct, add_div])
    (fun c x y => by rw [smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_div_assoc])
    (fun x y y' => by rw [dotProduct_add, add_div])
    (fun c x y => by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_div_assoc])

theorem quarterDot_apply (x y : Fin 8 → ℚ) : quarterDot x y = (x ⬝ᵥ y) / 4 := rfl

/-- `E8` in doubled coordinates, a subgroup of `ℤ⁸`. -/
def e8Int : AddSubgroup (Fin 8 → ℤ) where
  carrier := {x | InE8 x}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := hx1 i; have := hy1 i; simp only [Pi.add_apply]; omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
  zero_mem' := ⟨fun i ↦ by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := hx1 i; simp only [Pi.neg_apply]; omega
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega

/-- `E8` in `ℚ⁸` (doubled coordinates). -/
def e8Q : AddSubgroup (Fin 8 → ℚ) := e8Int.map (castVec 8)

theorem castVec_injective : Function.Injective (castVec 8) := by
  intro a b h
  funext i
  have := congrFun h i
  simpa [castVec] using this

theorem mem_e8Q_cast {y : Fin 8 → ℤ} : castVec 8 y ∈ e8Q ↔ InE8 y := by
  constructor
  · rintro ⟨y', hy', h⟩
    rwa [castVec_injective h] at hy'
  · exact fun h ↦ ⟨y, h, rfl⟩

theorem castVec_apply (a : Fin 8 → ℤ) (i : Fin 8) : castVec 8 a i = (a i : ℚ) := rfl

theorem quarterDot_cast (a b : Fin 8 → ℤ) : quarterDot (castVec 8 a) (castVec 8 b) = ((a ⬝ᵥ b : ℤ) : ℚ) / 4 := by
  rw [quarterDot_apply, castVec_dot]

theorem dot_self_eq (a : Fin 8 → ℤ) : a ⬝ᵥ a = ∑ i, a i ^ 2 := by simp [dotProduct, sq]

/-- **The roots of a Kneser step of `E8` are `oldRoots` and `newRoots / p`.** For any Kneser datum at an odd prime `p`
on `E8` (doubled coordinates, form `¼ x · y`) with `v = v₀`, a vector `w` of norm `2` lies in the neighbour iff it is a
root `r` of `E8` with `r ⊥ v₀` mod `p`, or `w = z/p` with `z ∈ E8` of norm `2p²`, `z ≢ 0`, `z ∈ 𝔽_p v₀` mod `p`. -/
theorem neighbour_roots {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (K : KneserData quarterDot) (hL : K.L = e8Q)
    (hKp : K.p = p) {v0 : Fin 8 → ℤ} (hv : K.v = castVec 8 v0) {w : Fin 8 → ℚ} (hw : quarterDot w w = 2) :
    w ∈ K.L' ↔ (∃ r ∈ oldRoots (red p v0), w = castVec 8 r) ∨
      (∃ z ∈ newRoots (red p v0), w = (p : ℚ)⁻¹ • castVec 8 z) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv0 : InE8 v0 := by
    have := K.hv; rw [hL, hv] at this; exact mem_e8Q_cast.mp this
  have hint : ∀ r, InE8 r → ∃ t : ℤ, ((r ⬝ᵥ v0 : ℤ) : ℚ) / 4 = t := fun r hr ↦ by
    obtain ⟨t, ht⟩ := K.integral (castVec 8 r) (by rw [hL]; exact mem_e8Q_cast.mpr hr) K.v K.hv
    rw [hv, quarterDot_cast] at ht
    exact ⟨t, ht⟩
  have hww : w ⬝ᵥ w = 8 := by rw [quarterDot_apply] at hw; linarith
  rw [mem_L'_root_iff K hw, hL, hKp, hv]
  constructor
  · rintro (⟨hwL, t, ht⟩ | ⟨hnL, m, hm, k, hk⟩)
    · obtain ⟨r, hr, rfl⟩ := AddSubgroup.mem_map.mp hwL
      refine Or.inl ⟨r, ?_, rfl⟩
      simp only [oldRoots, Finset.mem_filter, mem_shell]
      rw [quarterDot_cast] at ht hw
      refine ⟨⟨hr, ?_⟩, ?_⟩
      · rw [← dot_self_eq]; push_cast; exact_mod_cast (by linarith : ((r ⬝ᵥ r : ℤ) : ℚ) = 8)
      · rw [red_dot]
        have : r ⬝ᵥ v0 = 4 * p * t := by exact_mod_cast (by linarith : ((r ⬝ᵥ v0 : ℤ) : ℚ) = 4 * p * t)
        rw [this]; push_cast; simp
    · obtain ⟨m0, hm0, rfl⟩ := AddSubgroup.mem_map.mp hm
      set z : Fin 8 → ℤ := fun i ↦ (p : ℤ) * m0 i + k * v0 i with hzdef
      have hcz : castVec 8 z = (p : ℚ) • w := by
        have hk' : (p : ℚ) • w = (p : ℚ) • castVec 8 m0 + (k : ℚ) • castVec 8 v0 := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hk
          exact_mod_cast hk
        rw [hk']; funext i; simp [z, castVec]
      have hzE : InE8 z := by
        have : z ∈ e8Int := e8Int.add_mem (e8Int.zsmul_mem hm0 p) (e8Int.zsmul_mem hv0 k)
        exact this
      refine Or.inr ⟨z, ?_, ?_⟩
      · simp only [newRoots, Finset.mem_filter, mem_shell]
        refine ⟨⟨hzE, ?_⟩, ?_, (k : ZMod p), ?_⟩
        · have : ((z ⬝ᵥ z : ℤ) : ℚ) = (p : ℚ) ^ 2 * 8 := by
            rw [← castVec_dot, hcz, smul_dotProduct, dotProduct_smul, hww, smul_eq_mul, smul_eq_mul]; ring
          have h' : z ⬝ᵥ z = 8 * (p : ℤ) ^ 2 := by
            exact_mod_cast (show ((z ⬝ᵥ z : ℤ) : ℚ) = ((8 * (p : ℤ) ^ 2 : ℤ) : ℚ) by rw [this]; push_cast; ring)
          rw [← dot_self_eq, h']; push_cast; ring
        · intro h0
          have hdvd : ∀ i, (p : ℤ) ∣ z i := fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i)
          set y : Fin 8 → ℤ := fun i ↦ z i / p
          have hzy : (fun i ↦ (p : ℤ) * y i) = z := funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
          have hy : InE8 y := inE8_of_mul hp2 (by rw [hzy]; exact hzE)
          apply hnL
          have : w = castVec 8 y := by
            funext i
            have h1 := congrFun hcz i
            have h2 := congrFun hzy i
            simp only [castVec, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
              Pi.smul_apply, smul_eq_mul] at h1 ⊢
            rw [← h2] at h1
            push_cast at h1
            field_simp at h1 ⊢
            linarith
          rw [this]; exact mem_e8Q_cast.mpr hy
        · funext i; simp [red, z]
      · rw [hcz, smul_smul, inv_mul_cancel₀ hp0, one_smul]
  · rintro (⟨r, hr, rfl⟩ | ⟨z, hz, rfl⟩)
    · simp only [oldRoots, Finset.mem_filter, mem_shell] at hr
      obtain ⟨⟨hrE, -⟩, hrv⟩ := hr
      refine Or.inl ⟨mem_e8Q_cast.mpr hrE, ?_⟩
      obtain ⟨t, ht⟩ := hint r hrE
      rw [red_dot, ZMod.intCast_zmod_eq_zero_iff_dvd] at hrv
      have h4t : r ⬝ᵥ v0 = 4 * t := by exact_mod_cast (by linarith : ((r ⬝ᵥ v0 : ℤ) : ℚ) = 4 * t)
      rw [h4t] at hrv
      obtain ⟨t', ht'⟩ := (isCoprime_four hp2).symm.dvd_of_dvd_mul_left hrv
      exact ⟨t', by rw [quarterDot_cast, ht, ht']; push_cast; ring⟩
    · simp only [newRoots, Finset.mem_filter, mem_shell] at hz
      obtain ⟨⟨hzE, hzn⟩, hz0, c, hc⟩ := hz
      set k : ℤ := (c.val : ℤ)
      have hkc : ((k : ℤ) : ZMod p) = c := by simp [k]
      have hdvd : ∀ i, (p : ℤ) ∣ z i - k * v0 i := fun i ↦ by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := congrFun hc i
        simp only [red, Pi.smul_apply, smul_eq_mul] at this
        push_cast; rw [this, hkc]; ring
      set m0 : Fin 8 → ℤ := fun i ↦ (z i - k * v0 i) / p
      have hpm : (fun i ↦ (p : ℤ) * m0 i) = fun i ↦ z i - k * v0 i :=
        funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
      have hm0 : InE8 m0 := by
        refine inE8_of_mul hp2 ?_
        rw [hpm]
        have : (fun i ↦ z i - k * v0 i) ∈ e8Int := e8Int.sub_mem hzE (e8Int.zsmul_mem hv0 k)
        exact this
      refine Or.inr ⟨fun hmem ↦ ?_, castVec 8 m0, mem_e8Q_cast.mpr hm0, k, ?_⟩
      · obtain ⟨y, hy, hyw⟩ := AddSubgroup.mem_map.mp hmem
        apply hz0
        funext i
        have h1 := congrFun hyw i
        simp only [castVec, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
          Pi.smul_apply, smul_eq_mul] at h1
        have h2 : z i = p * y i := by
          have : (z i : ℚ) = p * y i := by rw [h1]; field_simp
          exact_mod_cast this
        simp [red, h2]
      · funext i
        have h2 := congrFun hpm i
        have h3 : (z i : ℚ) = p * m0 i + k * v0 i := by
          have : z i = p * m0 i + k * v0 i := by linarith
          exact_mod_cast this
        simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
          castVec_apply]
        rw [h3]; push_cast; field_simp

end Link

end RH.E8Jitterbug
