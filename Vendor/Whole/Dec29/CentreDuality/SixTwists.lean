import Vendor.Whole.Dec29.CentreDuality.Duality
import Vendor.Whole.Dec25.ToricCode.SheetHole
import Vendor.Whole.Dec29.ThroatLattice.CodeDuality

/-!
# The six twists as the Fourier transform of the wrapped flux

`RH.CubeGlue.flux_sum` writes the `SU(2)` partition function of `(ℤ/L)⁴` as a sum over flux patterns `k` (a spin on every
face), and `RH.CubeGlue.wrap q` is the flux of a pattern through the plane `q`: on the patterns that contribute
(`flux_codeword`) it is the class of the pattern in `faceCode / cubes ≅ ℤ₂⁶` (`codeword_decomp`, `faceCode_eq`), its
't Hooft magnetic flux. `RH.CentreFlux.fluxZ_eq_oddWrap` read one plane of it: the electric flux of the box through the
plane `x₁ = 0` is the weight of odd wrapped flux through `(0, 1)`. Here are all six planes.

* **`twisted_flux`**: for every twist class `n ∈ ℤ₂⁶`, Seth's `twistedZ L β n` is the flux sum with each pattern signed by
  `(−1)^{n · w(k)}`, `w(k) ∈ ℤ₂⁶` the wrapped flux of `k` (`wrapTw`).
* **`sector_flux`**: so the weight of the patterns with wrapped flux `w` is `2^{−6} ∑_n (−1)^{n·w} Z[n]`: the 64 twisted
  partition functions and the 64 magnetic sectors are one Fourier transform of `ℤ₂⁶` (`RH.ThroatLattice.sum_sg2`).
* **`ze_flux`**: Tom's `Z_e[m_s, e]` is `8` times the weight of the patterns whose temporal flux is `e`, each signed by
  `(−1)^{m_s · (spatial flux)}`. **`flux_sector_nonneg`**: with `RH.CentreDuality.duality` these signed sums are `≥ 0`, for
  every `m_s`, `e`, `L ≥ 2`, `β > 0`. In the expansion nothing makes them so: `fluxAmp` has no sign and `m_s` signs the
  terms. Their positivity is the transfer operator's.
* With one plane the tree had it already, for every `β`, by a translation of the lattice and not by the expansion:
  `RH.YmChainJoins.seamZ_eq_twistedZ` (the seam of `RH.CentreFlux` is the class `(01)`), `boxZ_eq_twistedZ` (the class
  `0` is the box) and `fluxZ_eq_fourier` (the box's electric flux is `(Z[0] − Z[(01)])/2`, the transform over
  `{0, (01)}`). The expansion starts from `RH.ToricCode.twistedZ_eq_wordZ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CentreDuality

open MeasureTheory StatementsV3 RH.TransferOperator RH.OneBox RH.CubeGlue YMCentre.Toy2D RH.ThroatLattice
open YMCentre.Compactified (halfReTr)
open YMCentre.Twist.ElectricRP (cs cs_zero cs_one twBit twistedZ twistedAction sgnAction rtr rtr_cs_mul)

local notation "Tw" => YMCentre.Twist.Tw

/-! ## The six planes -/

/-- The plane `i` of Seth's numbering as a pair of directions. -/
def pairOf (i : Fin 6) : Pair := ⟨YMCentre.Twist.ends i, by fin_cases i <;> decide⟩

/-- Seth's numbering of the planes. -/
def pairEquiv : Fin 6 ≃ Pair where
  toFun := pairOf
  invFun q := YMCentre.Twist.plane q.1.1 q.1.2
  left_inv := by decide
  right_inv := by decide

theorem pairOf_zero : pairOf 0 = ⟨(0, 1), by decide⟩ := rfl

variable {L : ℕ} [NeZero L]

/-- **The wrapped flux of a pattern through the six planes.** -/
def wrapTw (k : Face L → ℕ) : Tw := fun i => wrap (pairOf i) (fun p => (k p : ZMod 2))

/-- The weight of a pattern in the character expansion. -/
def fw (β : ℝ) (k : Face L → ℕ) : ℝ := (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k

/-- The constant of the expansion. -/
def cZ (L : ℕ) [NeZero L] (β : ℝ) : ℝ := (Real.exp (-β) * Zβ β) ^ Fintype.card (Face L)

theorem cZ_pos (β : ℝ) : 0 < cZ L β := pow_pos (mul_pos (Real.exp_pos _) (Zβ_pos β)) _

/-! ## The sign of a pattern -/

theorem sg2_natCast (m : ℕ) : sg2 (m : ZMod 2) = (-1 : ℝ) ^ m := by
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow, sg2, if_pos (ZMod.natCast_eq_zero_iff_even.2 he)]
  · rw [ho.neg_one_pow, sg2, if_neg fun h => (Nat.not_even_iff_odd.2 ho) (ZMod.natCast_eq_zero_iff_even.1 h)]

theorem chiK_cs (m : ℕ) (b : ZMod 2) (g : SUN 2) : chiK m (cs b * g) = sg2 (b * (m : ZMod 2)) * chiK m g := by
  rcases YMCentre.Twist.zmod2_cases b with rfl | rfl
  · rw [cs_zero, one_mul, zero_mul]; simp [sg2]
  · rw [cs_one, chiK_negOne_mul, one_mul, sg2_natCast]

/-- The sheet of `n` paired with a word on the faces is `n` paired with the word's wrapped flux. -/
theorem sheet_dot (n : Tw) (c : Face L → ZMod 2) :
    ∑ p : Face L, twBit n p.1 p.2.1.1 p.2.1.2 * c p = n ⬝ᵥ fun i => wrap (pairOf i) c := by
  have hR : (n ⬝ᵥ fun i => wrap (pairOf i) c) = ∑ q : Pair, n (YMCentre.Twist.plane q.1.1 q.1.2) * wrap q c := by
    unfold dotProduct
    rw [← Equiv.sum_comp pairEquiv (fun q => n (YMCentre.Twist.plane q.1.1 q.1.2) * wrap q c)]
    refine Finset.sum_congr rfl fun i _ => ?_
    show n i * wrap (pairOf i) c = n (YMCentre.Twist.plane (pairOf i).1.1 (pairOf i).1.2) * wrap (pairOf i) c
    rw [show YMCentre.Twist.plane (pairOf i).1.1 (pairOf i).1.2 = i from YMCentre.Twist.plane_ends i]
  rw [hR, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [wrap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold twBit
  split_ifs <;> simp

/-! ## The expansion of the twisted partition functions -/

/-- **The twisted partition function of the class `n` is the flux sum signed by `(−1)^{n · w(k)}`.** -/
theorem twisted_flux (n : Tw) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun k : Face L → ℕ => sg2 (n ⬝ᵥ wrapTw k) * fw β k) (twistedZ L β n / cZ L β) := by
  have h := RH.CentreFlux.flux_sum_gen (L := L) hβ (fun (p : Face L) (U : LatticeConfig 2 L) => cs (twBit n p.1 p.2.1.1 p.2.1.2) * hol U p)
    fun p => continuous_const.mul (continuous_face p)
  have hZ : twistedZ L β n = Real.exp (-β) ^ Fintype.card (Face L) *
      ∫ U, ∏ p, plaqWeight β (cs (twBit n p.1 p.2.1.1 p.2.1.2) * hol U p) ∂latticeHaar 2 L :=
    RH.ToricCode.twistedZ_eq_wordZ n β
  have hne : Zβ β ^ Fintype.card (Face L) ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  have hne' : Real.exp (-β) ^ Fintype.card (Face L) ≠ 0 := pow_ne_zero _ (Real.exp_pos _).ne'
  have h' := h.div_const (Zβ β ^ Fintype.card (Face L))
  rw [hZ, cZ, mul_pow, mul_div_mul_left _ _ hne']
  refine h'.congr_fun fun k => ?_
  have e1 : ∫ U, ∏ p, chiK (k p) (cs (twBit n p.1 p.2.1.1 p.2.1.2) * hol U p) ∂latticeHaar 2 L =
      sg2 (n ⬝ᵥ wrapTw k) * fluxAmp k := by
    rw [fluxAmp, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [chiK_cs]
    rw [Finset.prod_mul_distrib, ← sg2_sum, sheet_dot]
    rfl
  have e2 : ∏ p, aW β (k p) = (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * Zβ β ^ Fintype.card (Face L) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [aW_eq_kappa]; ring
  rw [e1, e2, fw]
  field_simp

/-! ## The 64 sectors -/

theorem z2_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide

/-- **The magnetic sectors are the Fourier transform of the 64 twisted partition functions.** -/
theorem sector_flux (w : Tw) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun k : Face L → ℕ => if wrapTw k = w then fw β k else 0)
      ((∑ n : Tw, sg2 (n ⬝ᵥ w) * (twistedZ L β n / cZ L β)) / 64) := by
  have h := hasSum_sum (s := Finset.univ) fun n _ => (twisted_flux (L := L) n hβ).mul_left (sg2 (n ⬝ᵥ w))
  refine (h.div_const 64).congr_fun fun k => ?_
  have hs : ∑ n : Tw, sg2 (n ⬝ᵥ w) * (sg2 (n ⬝ᵥ wrapTw k) * fw β k) =
      (∑ n : Tw, sg2 (n ⬝ᵥ (w + wrapTw k))) * fw β k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [dotProduct_add, sg2_add]
    ring
  show _ = (∑ n : Tw, sg2 (n ⬝ᵥ w) * (sg2 (n ⬝ᵥ wrapTw k) * fw β k)) / 64
  rw [hs, sum_sg2, Fintype.card_fin]
  by_cases hk : wrapTw k = w
  · rw [if_pos hk, if_pos (by rw [hk]; funext i; exact CharTwo.add_self_eq_zero (w i))]
    ring
  · rw [if_neg hk, if_neg (show ¬(w + wrapTw k = 0) from fun h =>
      hk (funext fun i => z2_add_eq_zero (w i) (wrapTw k i) (congrFun h i)))]
    simp

/-! ## Tom's `Z_e` in the expansion -/

/-- The temporal flux `(w₀₁, w₀₂, w₀₃)`. -/
def tPart (w : Tw) : Fin 3 → ZMod 2 := ![w 0, w 1, w 2]

/-- The spatial flux `(w₁₂, w₁₃, w₂₃)`. -/
def sPart (w : Tw) : Fin 3 → ZMod 2 := ![w 3, w 4, w 5]

theorem tw_dot (mt ms : Fin 3 → ZMod 2) (w : Tw) :
    YMCentre.Twist.tw mt ms ⬝ᵥ w = mt ⬝ᵥ tPart w + ms ⬝ᵥ sPart w := by
  simp only [dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, YMCentre.Twist.tw, tPart, sPart]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val]
  ring

theorem pow_val_sg2 (a : ZMod 2) : (-1 : ℝ) ^ a.val = sg2 a := by
  rcases YMCentre.Twist.zmod2_cases a with rfl | rfl
  · simp [sg2]
  · rw [YMCentre.Twist.ElectricRP.val_one_two, sg2, if_neg (by decide)]
    norm_num

theorem dot_eq (e m : Fin 3 → ZMod 2) : YMCentre.Twist.dot e m = m ⬝ᵥ e := by
  simp only [YMCentre.Twist.dot, dotProduct, Fin.sum_univ_three]
  ring

/-- **`Z_e[m_s, e]` is eight times the weight of the patterns with temporal flux `e`, signed by the spatial flux.** -/
theorem ze_flux (ms e : Fin 3 → ZMod 2) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun k : Face L → ℕ => if tPart (wrapTw k) = e then sg2 (ms ⬝ᵥ sPart (wrapTw k)) * fw β k else 0)
      (YMCentre.Twist.Ze (twistedZ L β) ms e / (8 * cZ L β)) := by
  have h := hasSum_sum (s := Finset.univ) fun mt _ =>
    (twisted_flux (L := L) (YMCentre.Twist.tw mt ms) hβ).mul_left ((-1 : ℝ) ^ (YMCentre.Twist.dot e mt).val)
  have hv : YMCentre.Twist.Ze (twistedZ L β) ms e / (8 * cZ L β) =
      (∑ mt : Fin 3 → ZMod 2, (-1 : ℝ) ^ (YMCentre.Twist.dot e mt).val *
        (twistedZ L β (YMCentre.Twist.tw mt ms) / cZ L β)) / 8 := by
    unfold YMCentre.Twist.Ze
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun mt _ => ?_
    field_simp
  rw [hv]
  refine (h.div_const 8).congr_fun fun k => ?_
  have hs : ∑ mt : Fin 3 → ZMod 2, (-1 : ℝ) ^ (YMCentre.Twist.dot e mt).val *
      (sg2 (YMCentre.Twist.tw mt ms ⬝ᵥ wrapTw k) * fw β k) =
      (∑ mt : Fin 3 → ZMod 2, sg2 (mt ⬝ᵥ (e + tPart (wrapTw k)))) * (sg2 (ms ⬝ᵥ sPart (wrapTw k)) * fw β k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun mt _ => ?_
    rw [pow_val_sg2, dot_eq, tw_dot, sg2_add, dotProduct_add, sg2_add]
    ring
  show _ = (∑ mt : Fin 3 → ZMod 2, (-1 : ℝ) ^ (YMCentre.Twist.dot e mt).val *
      (sg2 (YMCentre.Twist.tw mt ms ⬝ᵥ wrapTw k) * fw β k)) / 8
  rw [hs, sum_sg2, Fintype.card_fin]
  by_cases hk : tPart (wrapTw k) = e
  · rw [if_pos hk, if_pos (by rw [hk]; funext i; exact CharTwo.add_self_eq_zero (e i))]
    ring
  · rw [if_neg hk, if_neg (show ¬(e + tPart (wrapTw k) = 0) from fun h =>
      hk (funext fun i => z2_add_eq_zero (e i) (tPart (wrapTw k) i) (congrFun h i)))]
    simp

/-- **The signed flux sectors are nonnegative**: for every spatial twist `m_s` and temporal flux `e`, the weight of the
patterns with temporal wrapped flux `e`, each signed by `(−1)^{m_s · (spatial wrapped flux)}`, is `≥ 0`. -/
theorem flux_sector_nonneg (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β) (ms e : Fin 3 → ZMod 2) :
    0 ≤ ∑' k : Face L → ℕ, if tPart (wrapTw k) = e then sg2 (ms ⬝ᵥ sPart (wrapTw k)) * fw β k else 0 := by
  rw [(ze_flux ms e hβ).tsum_eq]
  exact div_nonneg (duality L hL hβ.le ms e) (mul_nonneg (by norm_num) (cZ_pos β).le)

end RH.CentreDuality

end
