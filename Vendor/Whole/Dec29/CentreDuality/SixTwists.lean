import Vendor.Whole.Dec29.CentreDuality.Duality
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
* `twistedZ_zero`, **`twistedZ_seam`**: the class `0` is Wilson's partition function, and the class of the plane `(01)`
  is `RH.CentreFlux.seamZ`, whose seam stands at `x₀ = −1` where Seth's sheet stands at `x₀ = 0`. **`fluxZ_twisted`**:
  the electric flux of the box `L⁴` is `(1 − Z[(01)]/Z[0])/2`.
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

theorem halfReTr_cs (b : ZMod 2) (P : SUN 2) : halfReTr (cs b * P) = (-1 : ℝ) ^ b.val * (rtr P / 2) := by
  rw [← mul_div_assoc, ← rtr_cs_mul]
  rfl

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

theorem twisted_weight (n : Tw) (β : ℝ) (U : LatticeConfig 2 L) :
    Real.exp (-(β * twistedAction n U)) =
      Real.exp (-β) ^ Fintype.card (Face L) * ∏ p : Face L, plaqWeight β (cs (twBit n p.1 p.2.1.1 p.2.1.2) * hol U p) := by
  have h1 : twistedAction n U = ∑ p : Face L, (1 - halfReTr (cs (twBit n p.1 p.2.1.1 p.2.1.2) * hol U p)) := by
    unfold twistedAction sgnAction
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2)
      (p := fun p => p.1 < p.2) (by simp)
      fun p => 1 - halfReTr (cs (twBit n x p.1 p.2) * plaquetteHolonomy U x p.1 p.2)
    rw [Finset.sum_filter, Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    simp only [Finset.sum_filter]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [halfReTr_cs]
  unfold plaqWeight
  rw [h1, ← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-! ## The expansion of the twisted partition functions -/

/-- **The twisted partition function of the class `n` is the flux sum signed by `(−1)^{n · w(k)}`.** -/
theorem twisted_flux (n : Tw) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun k : Face L → ℕ => sg2 (n ⬝ᵥ wrapTw k) * fw β k) (twistedZ L β n / cZ L β) := by
  have h := RH.CentreFlux.flux_sum_gen (L := L) hβ (fun (p : Face L) (U : LatticeConfig 2 L) => cs (twBit n p.1 p.2.1.1 p.2.1.2) * hol U p)
    fun p => continuous_const.mul (continuous_face p)
  have hZ : twistedZ L β n = Real.exp (-β) ^ Fintype.card (Face L) *
      ∫ U, ∏ p, plaqWeight β (cs (twBit n p.1 p.2.1.1 p.2.1.2) * hol U p) ∂latticeHaar 2 L := by
    rw [twistedZ, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => twisted_weight n β U)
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

/-- The class `0` is Wilson's partition function. -/
theorem twistedZ_zero {β : ℝ} (hβ : 0 < β) : twistedZ L β 0 = wilsonPartitionFunction 2 L β := by
  have h1 := twisted_flux (L := L) 0 hβ
  simp only [zero_dotProduct, sg2, if_true, one_mul] at h1
  have h2 := h1.unique (flux_sum (L := L) hβ)
  rw [← cZ] at h2
  exact (div_left_inj' (cZ_pos β).ne').1 h2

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

/-! ## One plane: the seam and the electric flux of the box -/

theorem sg2_eq_ite (a : ZMod 2) : sg2 a = if a = 1 then -1 else 1 := by
  rcases YMCentre.Twist.zmod2_cases a with rfl | rfl <;> simp [sg2]

/-- **The class of the plane `(01)` is the partition function with the seam of `RH.CentreFlux`**, although the seam
stands one step of time before Seth's sheet. -/
theorem twistedZ_seam {β : ℝ} (hβ : 0 < β) :
    twistedZ L β (Pi.single 0 1) = RH.CentreFlux.seamZ 2 L RH.OneBox.negOne β := by
  have h1 := twisted_flux (L := L) (Pi.single 0 1) hβ
  have h2 := RH.CentreFlux.twisted_flux_sum (L := L) hβ
  have h3 : HasSum (fun k : Face L → ℕ => sg2 (Pi.single 0 1 ⬝ᵥ wrapTw k) * fw β k)
      (RH.CentreFlux.seamZ 2 L RH.OneBox.negOne β / cZ L β) := by
    refine h2.congr_fun fun k => ?_
    rw [single_dotProduct, one_mul, fw]
    by_cases hk : fluxAmp k = 0
    · simp [hk]
    · have hw : wrapTw k 0 = wrap RH.CentreFlux.q01 (fun p => (k p : ZMod 2)) := rfl
      rw [RH.CentreFlux.seamSign_eq hk, sg2_eq_ite, hw]
      split_ifs <;> ring
  exact (div_left_inj' (cZ_pos β).ne').1 (h1.unique h3)

/-- **The electric flux of the box `L⁴` through the plane `x₁ = 0` in Seth's twisted partition functions.** -/
theorem fluxZ_twisted {β : ℝ} (hβ : 0 < β) :
    RH.OneBox.fluxZ 2 RH.OneBox.negOne_central RH.OneBox.negOne_sq β L L L L / RH.OneBox.boxZ 2 β L L L L =
      (1 - twistedZ L β (Pi.single 0 1) / twistedZ L β 0) / 2 := by
  rw [RH.CentreFlux.fluxZ_eq_oddWrap L hβ]
  have hodd : HasSum (fun k : Face L → ℕ => if wrap ⟨(0, 1), by decide⟩ (fun p => (k p : ZMod 2)) = 1 then
      (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k else 0)
      ((twistedZ L β 0 / cZ L β - twistedZ L β (Pi.single 0 1) / cZ L β) / 2) := by
    refine (((twisted_flux (L := L) 0 hβ).sub (twisted_flux (L := L) (Pi.single 0 1) hβ)).div_const 2).congr_fun
      fun k => ?_
    rw [zero_dotProduct, single_dotProduct, one_mul, sg2_eq_ite (wrapTw k 0), fw]
    show _ = (sg2 0 * _ - (if wrap (pairOf 0) (fun p => (k p : ZMod 2)) = 1 then -1 else 1) * _) / 2
    rw [pairOf_zero]
    split_ifs <;> simp [sg2]
  have htot := twisted_flux (L := L) 0 hβ
  simp only [zero_dotProduct, sg2, if_true, one_mul] at htot
  have htot' : HasSum (fun k : Face L → ℕ => (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k)
      (twistedZ L β 0 / cZ L β) := htot
  rw [hodd.tsum_eq, htot'.tsum_eq]
  have h0 : 0 < twistedZ L β 0 := by
    rw [twistedZ_zero hβ, ← RH.OneBox.boxZ_wilson]
    exact siteZ_pos _ β
  field_simp [(cZ_pos (L := L) β).ne', h0.ne']

end RH.CentreDuality

end
