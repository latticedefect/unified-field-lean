import Mathlib
import Vendor.Nov01.BrandtGolden
import Vendor.Whole.Jan01.ThesisCh11.QM
import Vendor.Whole.Jan01.ThesisCh11.Gaussian
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 11 (September text): three items closed after the first pass

Work list `dag/plans/2027-01-01_thesis_ch11_lean_todo.md`, items 2, 3, 47, 215, 217.

* **The flip evolution is unitary** (§11.1, §11.2.4(b)). For any `B` with real entries and a Hermitian invertible `W` with
  `WB = BᵀW`, `U(t) = exp(−itB)` satisfies `U†WU = W` (`weighted_unitary`), so `∑ⱼ wⱼ|U_{ji}|² = wᵢ` (`weighted_born`). On `B₂(167)`
  with the mass weights, by detailed balance, for every `t` (`flip_unitary`, `flip_born`): the chapter's unitarity of `e^{−iB₂t}` in
  the Brandt pairing, as a theorem, not a floating-point check.
* **The marginal variance** (§11.6.8f). For `ε > 0`, `H² + εI` is invertible (`sq_add_invertible`, from detailed balance), and
  `(83/6)·oᵀ(H² + εI)⁻¹o → 31100/3267` as `ε → 0⁺` for `o = φ₁ − φ₂` (`marginal_variance`): integrating out the shed fields.
* **The negative control** (§11.6.8f). Moving `1/10` of the edge `(3, 4)` onto the diagonal keeps row sums `3`, non-negativity and
  detailed balance (`control_keeps`), but `B'² + B' − I` becomes invertible (`control_invertible`), so no eigenvalue of `B'` is a root
  of `x² + x − 1` (`control_no_golden`): row-sum conservation does not protect the golden sector.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh11.Closes

open Matrix NormedSpace Filter Topology

local notation "Bm" => RH.Connect.BrandtGolden.brandt167

/-! ## The flip evolution is unitary in the mass pairing -/

section Unitary

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem weighted_unitary (B W : Matrix n n ℂ) (hB : Bᴴ = Bᵀ) (hW : IsUnit W) (hWh : Wᴴ = W) (hWB : W * B = Bᵀ * W)
    (t : ℝ) :
    (exp ((-(t : ℂ) * Complex.I) • B))ᴴ * W * exp ((-(t : ℂ) * Complex.I) • B) = W := by
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hT : Bᵀ = W * B * W⁻¹ := by
    rw [hWB, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hs : star (-(t : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  have hU : (exp ((-(t : ℂ) * Complex.I) • B))ᴴ = exp (((t : ℂ) * Complex.I) • Bᵀ) := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hs, hB]
  have hconj : ∀ c : ℂ, exp (c • Bᵀ) = W * exp (c • B) * W⁻¹ := by
    intro c
    rw [hT, ← Matrix.exp_conj W (c • B) hW, Matrix.mul_smul, Matrix.smul_mul]
  have hWU : W * exp ((-(t : ℂ) * Complex.I) • B) = exp ((-(t : ℂ) * Complex.I) • Bᵀ) * W := by
    rw [hconj, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [hU, Matrix.mul_assoc, hWU, ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute]
  · rw [← add_smul, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul]
  · exact ((Commute.refl Bᵀ).smul_left _).smul_right _

theorem weighted_born (U : Matrix n n ℂ) (w : n → ℝ) (h : Uᴴ * diagonal (fun i => (w i : ℂ)) * U = diagonal (fun i => (w i : ℂ)))
    (i : n) : ∑ j, (w j : ℂ) * (Complex.normSq (U j i) : ℂ) = w i := by
  have hii := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hii
  rw [← hii]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  simp [Complex.star_def]
  ring

end Unitary

/-- `B₂(167)` over `ℂ`, and the mass weights. -/
noncomputable def Bc : Matrix (Fin 15) (Fin 15) ℂ := Matrix.map Bm (Int.castRingHom ℂ)
def wR : Fin 15 → ℝ := fun i => (RH.Connect.BrandtGolden.mass167 i : ℝ)
noncomputable def Wc : Matrix (Fin 15) (Fin 15) ℂ := diagonal fun i => ((wR i : ℝ) : ℂ)

theorem mass_pos : ∀ i, 0 < RH.Connect.BrandtGolden.mass167 i := by
  intro i; fin_cases i <;> norm_num [RH.Connect.BrandtGolden.mass167]

theorem mass_ne_zero : ∀ i, RH.Connect.BrandtGolden.mass167 i ≠ 0 := fun i => (mass_pos i).ne'

/-- **`e^{−iB₂(167)t}` is unitary in the mass pairing** for every `t`. -/
theorem flip_unitary (t : ℝ) :
    (exp ((-(t : ℂ) * Complex.I) • Bc))ᴴ * Wc * exp ((-(t : ℂ) * Complex.I) • Bc) = Wc := by
  apply weighted_unitary
  · ext i j; simp [Bc, Matrix.conjTranspose_apply]
  · rw [Matrix.isUnit_iff_isUnit_det, Wc, det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    simp [wR, mass_ne_zero i]
  · rw [Wc, diagonal_conjTranspose]; congr 1; funext i; simp
  · ext i j
    simp only [Wc, Bc, diagonal_mul, mul_diagonal, Matrix.map_apply, Matrix.transpose_apply, wR, eq_intCast]
    have := RH.ThesisCh11.detailed_balance i j
    rw [mul_comm ((Bm j i : ℤ) : ℂ)]
    exact_mod_cast this

/-- **The weighted Born rule at 167**: `∑ⱼ wⱼ|⟨j|U(t)|i⟩|² = wᵢ`. -/
theorem flip_born (t : ℝ) (i : Fin 15) :
    ∑ j, (wR j : ℂ) * (Complex.normSq (exp ((-(t : ℂ) * Complex.I) • Bc) j i) : ℂ) = wR i :=
  weighted_born _ wR (flip_unitary t) i

/-! ## The marginal variance -/

open RH.ThesisCh11.Gaussian in
noncomputable def H2 : Matrix (Fin 15) (Fin 15) ℝ := (H * H).map (Int.castRingHom ℝ)

def oI : Fin 15 → ℤ := fun i => if i = 1 then 1 else if i = 2 then -1 else 0
noncomputable def oR : Fin 15 → ℝ := fun i => (oI i : ℝ)

open RH.ThesisCh11.Gaussian in
/-- The integer kernel `M = 83H² + 𝟏wᵀ`, i.e. `83(H² + 𝟏πᵀ)`. -/
def Mk : Matrix (Fin 15) (Fin 15) ℤ := 83 • (H * H) + vecMulVec (fun _ => 1) RH.Connect.BrandtGolden.mass167

def MargAdj : Matrix (Fin 15) (Fin 15) ℤ := !![659122061, 829020376, 583797540, 206741654, -133264028, -182090604, -133264028, -344409554, -344409554, 152021414, -172884410, 208894934, 76079900, -409593770, -373085888; 414510188, 639881470, 511964526, 177875333, -93247238, -128660931, -93247238, -271428899, -271428899, 167485808, -115135334, 187451303, 114050657, -326155613, -291239090; 291898770, 511964526, 812543382, -26619735, -275332389, -225281148, -275332389, -451778022, -451778022, 530093220, -13772580, 318183192, 638294676, -458846634, -301560804; 103370827, 177875333, -26619735, 273265075, 186381920, 105741942, 186381920, 105355826, 105355826, -171234785, -65757223, -15113600, -318787454, 34343516, -57883345; -66632014, -93247238, -275332389, 186381920, 332546746, 217833774, 245063335, 280743790, 316766371, -289325110, -4120427, -107035519, -461430175, 239491960, 100971019; -91045302, -128660931, -225281148, 105741942, 217833774, 262291147, 217833774, 205456565, 205456565, -168358503, 90461310, -89139308, -291813450, 178995418, 132904190; -66632014, -93247238, -275332389, 186381920, 245063335, 217833774, 332546746, 316766371, 280743790, -289325110, -4120427, -107035519, -461430175, 239491960, 100971019; -172204777, -271428899, -451778022, 105355826, 280743790, 205456565, 316766371, 541970105, 490509275, -401289703, 4775596, -171079481, -601584556, 485142246, 261321707; -172204777, -271428899, -451778022, 105355826, 316766371, 205456565, 280743790, 490509275, 541970105, -401289703, 4775596, -171079481, -601584556, 485142246, 261321707; 76010707, 167485808, 530093220, -171234785, -289325110, -168358503, -289325110, -401289703, -401289703, 693416470, 152016932, 192054400, 1023271501, -357972169, -132877912; -86442205, -115135334, -13772580, -65757223, -4120427, 90461310, -4120427, 4775596, 4775596, 152016932, 235077688, -11210110, 170874947, 64833400, 200418880; 313342401, 562353909, 954549576, -45340800, -321106557, -267417924, -321106557, -513238443, -513238443, 576163200, -33630330, 433037679, 669360414, -520989066, -350063016; 38039950, 114050657, 638294676, -318787454, -461430175, -291813450, -461430175, -601584556, -601584556, 1023271501, 170874947, 223120138, 1930789849, -541444084, -237691225; -204796885, -326155613, -458846634, 34343516, 239491960, 178995418, 239491960, 485142246, 485142246, -357972169, 64833400, -173663022, -541444084, 569166881, 388946823; -186542944, -291239090, -301560804, -57883345, 100971019, 132904190, 100971019, 261321707, 261321707, -132877912, 200418880, -116687672, -237691225, 388946823, 500303690]

open RH.ThesisCh11.Gaussian in
theorem integer_facts : Mk * MargAdj = (51682111569 : ℤ) • 1 ∧ oI ⬝ᵥ (MargAdj *ᵥ oI) = 428495800 ∧
    RH.Connect.BrandtGolden.mass167 ᵥ* (H * H) = 0 ∧ RH.Connect.BrandtGolden.mass167 ⬝ᵥ oI = 0 ∧
    RH.Connect.BrandtGolden.mass167 ⬝ᵥ (fun _ => 1) = 83 ∧
    diagonal RH.Connect.BrandtGolden.mass167 * H = Hᵀ * diagonal RH.Connect.BrandtGolden.mass167 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩

/-- The real kernel `K = H² + 𝟏πᵀ = M/83`. -/
noncomputable def K : Matrix (Fin 15) (Fin 15) ℝ := (1 / 83 : ℝ) • Mk.map (Int.castRingHom ℝ)

theorem map_mulVec_int (M : Matrix (Fin 15) (Fin 15) ℤ) (v : Fin 15 → ℤ) :
    M.map (Int.castRingHom ℝ) *ᵥ (fun i => (v i : ℝ)) = fun i => ((M *ᵥ v) i : ℝ) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) M v i).symm

theorem map_dot_int (v u : Fin 15 → ℤ) : (fun i => (v i : ℝ)) ⬝ᵥ (fun i => (u i : ℝ)) = ((v ⬝ᵥ u : ℤ) : ℝ) := by
  simp [dotProduct]

open RH.ThesisCh11.Gaussian in
/-- **`H² + εI` is invertible for `ε > 0`**: if `(H² + ε)v = 0` then `0 = vᵀW(H² + ε)v = (Hv)ᵀW(Hv) + εvᵀWv > 0` unless `v = 0`. -/
theorem sq_add_invertible {ε : ℝ} (hε : 0 < ε) : IsUnit (H2 + ε • 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set W : Matrix (Fin 15) (Fin 15) ℝ := diagonal wR
  set HR : Matrix (Fin 15) (Fin 15) ℝ := H.map (Int.castRingHom ℝ)
  have hWH : W * HR = HRᵀ * W := by
    ext i j
    have := congrFun (congrFun integer_facts.2.2.2.2.2 i) j
    simp only [diagonal_mul, mul_diagonal, Matrix.transpose_apply] at this
    simp only [W, HR, diagonal_mul, mul_diagonal, Matrix.map_apply, Matrix.transpose_apply, wR, eq_intCast]
    exact_mod_cast this
  have hH2 : H2 = HR * HR := by
    ext i j
    simp only [H2, HR, Matrix.map_apply, Matrix.mul_apply, eq_intCast]
    push_cast; rfl
  have hw : ∀ i, 0 < wR i := fun i => by simp only [wR]; exact_mod_cast mass_pos i
  have quad : v ⬝ᵥ (W *ᵥ (HR *ᵥ (HR *ᵥ v))) = (HR *ᵥ v) ⬝ᵥ (W *ᵥ (HR *ᵥ v)) := by
    rw [mulVec_mulVec, hWH, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have e1 : (H2 + ε • 1) *ᵥ v = HR *ᵥ (HR *ᵥ v) + ε • v := by
    rw [add_mulVec, hH2, ← mulVec_mulVec, smul_mulVec, one_mulVec]
  have key : 0 = (HR *ᵥ v) ⬝ᵥ (W *ᵥ (HR *ᵥ v)) + ε * (v ⬝ᵥ (W *ᵥ v)) := by
    have h0 : v ⬝ᵥ (W *ᵥ ((H2 + ε • 1) *ᵥ v)) = v ⬝ᵥ (W *ᵥ 0) := by rw [hv]
    rw [e1, mulVec_add, dotProduct_add, mulVec_smul, dotProduct_smul, smul_eq_mul, quad, mulVec_zero,
      dotProduct_zero] at h0
    exact h0.symm
  have q1 : 0 ≤ (HR *ᵥ v) ⬝ᵥ (W *ᵥ (HR *ᵥ v)) := by
    simp only [W, mulVec_diagonal, dotProduct]
    exact Finset.sum_nonneg fun i _ => by nlinarith [hw i, sq_nonneg ((HR *ᵥ v) i)]
  have q2 : 0 < v ⬝ᵥ (W *ᵥ v) := by
    simp only [W, mulVec_diagonal, dotProduct]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => v j * (wR j * v j))
      (fun j _ => by nlinarith [hw j, sq_nonneg (v j)]) (Finset.mem_univ i))
    have : 0 < v i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
    nlinarith [hw i]
  nlinarith

open RH.ThesisCh11.Gaussian in
/-- **For `ε > 0` the marginal response is the `K`-response**: `(H² + ε)⁻¹o = (K + ε)⁻¹o` whenever `K + ε` is invertible,
because `πᵀH² = 0`, `πᵀ𝟏 = 1` and `πᵀo = 0` force `πᵀ(K + ε)⁻¹o = 0`. -/
theorem response_eq {ε : ℝ} (hε : 0 < ε) (hK : IsUnit (K + ε • 1)) :
    (H2 + ε • 1)⁻¹ *ᵥ oR = (K + ε • 1)⁻¹ *ᵥ oR := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := integer_facts
  set y := (K + ε • 1)⁻¹ *ᵥ oR with hy
  have hdetK := (Matrix.isUnit_iff_isUnit_det _).mp hK
  have hKy : (K + ε • 1) *ᵥ y = oR := by rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetK, one_mulVec]
  set wv : Fin 15 → ℝ := wR
  have hwH : wv ᵥ* H2 = 0 := by
    funext j
    have := congrFun h3 j
    simp only [vecMul, dotProduct, Pi.zero_apply] at this ⊢
    simp only [H2, wv, wR, Matrix.map_apply, eq_intCast]
    exact_mod_cast this
  have hwo : wv ⬝ᵥ oR = 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h4
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] at this
    simpa [dotProduct, wv, wR, oR] using this
  have hw1 : wv ⬝ᵥ (fun _ => (1 : ℝ)) = 83 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h5
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_one] at this
    simpa [dotProduct, wv, wR] using this
  have hKdef : K = H2 + (1 / 83 : ℝ) • vecMulVec (fun _ : Fin 15 => (1 : ℝ)) wv := by
    ext i j
    simp only [K, H2, Mk, wv, wR, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, vecMulVec_apply, eq_intCast,
      smul_eq_mul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have vmv : ∀ z : Fin 15 → ℝ, vecMulVec (fun _ : Fin 15 => (1 : ℝ)) wv *ᵥ z = fun _ : Fin 15 => wv ⬝ᵥ z := by
    intro z; funext i; simp [mulVec, dotProduct, vecMulVec_apply]
  have dconst : ∀ c : ℝ, wv ⬝ᵥ (fun _ => c) = 83 * c := by
    intro c
    rw [show (fun _ : Fin 15 => c) = c • (fun _ : Fin 15 => (1 : ℝ)) by funext; simp, dotProduct_smul, hw1, smul_eq_mul,
      mul_comm]
  have hKy' : H2 *ᵥ y + (1 / 83 : ℝ) • (fun _ : Fin 15 => wv ⬝ᵥ y) + ε • y = oR := by
    rw [hKdef] at hKy
    rwa [add_mulVec, add_mulVec, smul_mulVec, vmv, smul_mulVec, one_mulVec] at hKy
  have hwy : wv ⬝ᵥ y = 0 := by
    have e : wv ⬝ᵥ (H2 *ᵥ y + (1 / 83 : ℝ) • (fun _ : Fin 15 => wv ⬝ᵥ y) + ε • y) = wv ⬝ᵥ oR := by rw [hKy']
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dconst, hwo,
      dotProduct_mulVec, hwH, zero_dotProduct] at e
    have : (1 + ε) * (wv ⬝ᵥ y) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hHy : (H2 + ε • 1) *ᵥ y = oR := by
    rw [hwy] at hKy'
    rw [add_mulVec, smul_mulVec, one_mulVec]
    rw [show (fun _ : Fin 15 => (0 : ℝ)) = 0 from rfl, smul_zero, add_zero] at hKy'
    exact hKy'
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp (sq_add_invertible hε)
  rw [← hHy, mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, one_mulVec]

/-- **`K` is invertible**, with `K⁻¹ = (83/d)·Adj`. -/
theorem K_right_inv : K * ((83 / 51682111569 : ℝ) • MargAdj.map (Int.castRingHom ℝ)) = 1 := by
  obtain ⟨h1, -⟩ := integer_facts
  rw [K, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, h1, smul_smul, smul_one_eq_diagonal]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> norm_num

/-- **The marginal variance**: integrating out the shed fields, `(83/6)·oᵀ(H² + εI)⁻¹o → 31100/3267` as `ε → 0⁺`. -/
theorem marginal_variance :
    Tendsto (fun ε : ℝ => (83 / 6 : ℝ) * (oR ⬝ᵥ ((H2 + ε • 1)⁻¹ *ᵥ oR))) (𝓝[>] 0) (𝓝 (31100 / 3267)) := by
  have h2 := integer_facts.2.1
  have hKu : IsUnit K.det := Matrix.isUnit_det_of_right_inverse K_right_inv
  have hKinv : K⁻¹ = (83 / 51682111569 : ℝ) • MargAdj.map (Int.castRingHom ℝ) := Matrix.inv_eq_right_inv K_right_inv
  set g : ℝ → Matrix (Fin 15) (Fin 15) ℝ := fun ε => K + ε • 1 with hg
  have hgc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hg0 : g 0 = K := by simp [hg]
  have hinv : ContinuousAt (fun ε => (g ε)⁻¹) 0 := by
    have hc : ContinuousAt Ring.inverse K.det := by
      have := NormedRing.inverse_continuousAt hKu.unit
      rwa [hKu.unit_spec] at this
    have hm : ContinuousAt Inv.inv (g 0) := by rw [hg0]; exact continuousAt_matrix_inv K hc
    exact hm.comp hgc.continuousAt
  have hf : ContinuousAt (fun ε => (83 / 6 : ℝ) * (oR ⬝ᵥ ((g ε)⁻¹ *ᵥ oR))) 0 := by
    have hv : Continuous fun M : Matrix (Fin 15) (Fin 15) ℝ => (83 / 6 : ℝ) * (oR ⬝ᵥ (M *ᵥ oR)) :=
      continuous_const.mul (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    exact hv.continuousAt.comp hinv
  have hval : (83 / 6 : ℝ) * (oR ⬝ᵥ ((g 0)⁻¹ *ᵥ oR)) = 31100 / 3267 := by
    rw [hg0, hKinv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    unfold oR
    rw [map_mulVec_int, map_dot_int, h2]
    norm_num
  have ht := hf.tendsto
  rw [hval] at ht
  have hdet : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (g ε) := by
    have hd : ContinuousAt (fun ε => (g ε).det) 0 := (hgc.matrix_det).continuousAt
    have hne : (g 0).det ≠ 0 := by rw [hg0]; exact hKu.ne_zero
    filter_upwards [hd.eventually_ne hne] with ε hε
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hε)
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hdet, self_mem_nhdsWithin] with ε hu hpos
  simp only [hg] at hu ⊢
  rw [response_eq hpos hu]

/-! ## The negative control -/

/-- `10B'`: `B₂(167)` with `1/10` of each direction of the edge `(3, 4)` moved to the diagonal. -/
def Bp : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j =>
  10 * Bm i j + (if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -1 else 0) + (if (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 4) then 1 else 0)

/-- `100(B'² + B' − I)`. -/
def Gp : Matrix (Fin 15) (Fin 15) ℤ := Bp * Bp + Matrix.of (fun i j => 10 * Bp i j) - Matrix.diagonal (fun _ => 100)

def CtrlAdj : Matrix (Fin 15) (Fin 15) ℤ := !![-44, 66, 12, 76, 76, -44, -90, -60, 20, -42, -30, -18, 24, 0, 62; 33, -33, -21, -12, -12, 0, 31, -5, -2, 24, 3, 15, -9, 11, -15; 6, -21, 6, 18, 18, -10, -31, 42, -42, -11, 27, 13, 0, 12, -19; 38, -12, 18, -108, -108, 76, 104, 58, 16, 26, 12, -16, -18, -34, -44; 38, -12, 18, -108, -108, 76, 104, -822, 896, 26, 12, -16, -18, -34, -44; -22, 0, -10, 76, 76, -44, -68, 6, -24, 2, -8, 4, 2, -22, 40; -45, 31, -31, 104, 104, -68, -109, 825, -890, -38, 43, 19, 17, 53, -7; -30, -5, 42, 58, -822, 6, 825, -1010, 990, 1, -117, -19, 12, -16, 93; 10, -2, -42, 16, 896, -24, -890, 990, -1044, -16, 54, 30, 6, 86, -62; -21, 24, -11, 26, 26, 2, -38, 1, -16, -57, -4, 22, 31, -9, 32; -15, 3, 27, 12, 12, -8, 43, -117, 54, -4, -57, -13, 7, 3, 61; -27, 45, 39, -48, -48, 12, 57, -57, 90, 66, -39, -31, -33, -21, 3; 12, -9, 0, -18, -18, 2, 17, 12, 6, 31, 7, -11, -2, 2, -23; 0, 11, 12, -34, -34, -22, 53, -16, 86, -9, 3, -7, 2, -66, 29; 31, -15, -19, -44, -44, 40, -7, 93, -62, 32, 61, 1, -23, 29, -65]

/-- **The perturbation keeps everything row-sum conservation gives**: rows of `10B'` sum to `30`, entries are non-negative, detailed
balance holds in the same weights; and the golden vector `e₄ − e₆` is no longer sent into the golden plane. -/
theorem control_keeps : (∀ i, ∑ j, Bp i j = 30) ∧ Bp = (Matrix.map Bp Int.natAbs).map (Nat.cast : ℕ → ℤ) ∧
    (∀ i j, RH.Connect.BrandtGolden.mass167 i * Bp i j = RH.Connect.BrandtGolden.mass167 j * Bp j i) ∧
    Bp *ᵥ RH.Connect.BrandtGolden.gold1 ≠ -(10 • RH.Connect.BrandtGolden.gold2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **`B'² + B' − I` is invertible**: `100(B'² + B' − I)·Adj = 8800·I`. -/
theorem control_invertible : Gp * CtrlAdj = (8800 : ℤ) • 1 := by decide +kernel

/-- **No eigenvalue of `B'` is a root of `x² + x − 1`**: for every `r ∈ ℂ` and `v ≠ 0` with `B'v = rv`, `r² + r − 1 ≠ 0`. -/
theorem control_no_golden (r : ℂ) (v : Fin 15 → ℂ) (hv : v ≠ 0)
    (h : ((1 / 10 : ℂ) • Bp.map (Int.castRingHom ℂ)) *ᵥ v = r • v) : r ^ 2 + r - 1 ≠ 0 := by
  intro hr
  set Bq := Bp.map (Int.castRingHom ℂ)
  have hB : Bq *ᵥ v = (10 * r) • v := by
    have := congrArg ((10 : ℂ) • ·) h
    simp only [smul_mulVec, smul_smul] at this
    norm_num at this
    exact this
  set Tq : Matrix (Fin 15) (Fin 15) ℂ := Bq * Bq + (10 : ℂ) • Bq - (100 : ℂ) • 1 with hTq
  have e : Gp.map (Int.castRingHom ℂ) = Tq := by
    ext i j
    simp only [Tq, Gp, Bq, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply, eq_intCast, smul_eq_mul]
    push_cast
    split_ifs <;> simp
  have hG : Tq *ᵥ v = 0 := by
    rw [hTq, sub_mulVec, add_mulVec, ← mulVec_mulVec, hB, mulVec_smul, hB, smul_mulVec, hB, smul_smul, smul_mulVec,
      one_mulVec, smul_smul, ← add_smul, ← sub_smul]
    have : (10 * r * (10 * r) + 10 * (10 * r) - 100 : ℂ) = 100 * (r ^ 2 + r - 1) := by ring
    rw [this, hr, mul_zero, zero_smul]
  have hA : Tq * ((1 / 8800 : ℂ) • CtrlAdj.map (Int.castRingHom ℂ)) = 1 := by
    rw [← e, Matrix.mul_smul, ← Matrix.map_mul, control_invertible, smul_one_eq_diagonal]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  have hdet : IsUnit Tq.det := Matrix.isUnit_det_of_right_inverse hA
  apply hv
  rw [← one_mulVec v, ← Matrix.nonsing_inv_mul Tq hdet, ← mulVec_mulVec, hG, mulVec_zero]

end RH.ThesisCh11.Closes
