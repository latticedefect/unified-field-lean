import Vendor.Whole.Dec30.WaveSystem.TrackK1.Loops167

/-!
# Wave system, Track K1, module 11: a nonzero eigenvalue of the 167 network opened at the cell 12

## Hits used

* `WaveSystem/TrackJ2/Spectrum167.lean`: **`model167`**, and J2's open question "prove that a nonzero eigenvalue exists"
  (its Vieta suggestion needs the leading coefficient of `D_op`; not used here).
* Module 10: **`loop_edge_signs`** (`Pz(1) < 0` at `12`), `F167`, `hR167`, `hq167`, `q167`, `q167C`, **`Bc167`**, **`tq167`**,
  **`model167_eq`**.
* Module 7: **`spectrum_resonances`**. Module 6: **`Nr`**, **`f_green`**, **`det_Nr`**, `eval_edge_pos`. Module 5:
  `eval_Pz_real`. Modules 2–4: `CellData.f_cont`, `Family.dop_eq`, `CellData.fC_ofReal`, `spec_vac`, `cellData`.
* Module 8: `B167z`, `BR_167` (the integer form of the network).

## This module

* **`det_Nr_neg_between`** (every Ramanujan family): for `1/q < u < 1`, `u ≠ 1/√q`, `det((1 + qu²) − uB) < 0`: every cusp factor
  is at least `(1 − √q u)² > 0` and the vacuum's `(1 − u)(1 − qu)` is negative.
* **`real_resonance`** (every Ramanujan family): if `Pz(1) < 0` and the Koster–Slater factor `1 + s(u₁) (N(u₁)⁻¹)_{cc}` is
  negative at some `u₁ ∈ (1/√q, 1)`, there is a real root of `D_op` in `(1/√q, u₁)`: a real resonance.
* **`N45_mul_W`**: `(57 − 20B) W = e · 1` (`e = 10255014657690967172703`), checked by the kernel; so
  `N(4/5)⁻¹ = 25 W/e` and at the cell `12`, `1 + s(4/5)·(N(4/5)⁻¹)_{12,12} = 1 − 12 W_{12,12}/e < 0`.
* **`nonzero_eigen_167`**: **the compressed wave operator of the 167 network opened at the cell `12` has a nonzero real
  eigenvalue** `λ ∈ (5/(4√2), 1)` (Sage: the real resonances at `u = 0.7824, 0.8407` give `λ = 0.9038, 0.8411`).

**Triviality check.** A certificate: one integer matrix identity; what is used is one diagonal entry.

What is not here: the count `dim K = 25` (it needs all 29 roots of `D_op` at the cell `12`, and their positions).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Matrix Polynomial Complex Finset
open scoped ComplexConjugate

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : 2 ≤ F.q)
  (c : ι)

include hR hq c in
/-- **Between the vacuum and the circle `|u| = 1`, the closed determinant is negative.** -/
theorem det_Nr_neg_between {u : ℝ} (h1 : 1 / (F.q : ℝ) < u) (h2 : u < 1) (h3 : u ≠ 1 / √(F.q : ℝ)) :
    (Nr F u).det < 0 := by
  have hq0 : (0 : ℝ) < F.q := (cellData F hR hq c).q_pos
  have hs : 0 < √(F.q : ℝ) := Real.sqrt_pos.2 hq0
  have hss : √(F.q : ℝ) * √(F.q : ℝ) = F.q := Real.mul_self_sqrt hq0.le
  have hu0 : 0 < u := lt_trans (by positivity) h1
  have hqu : 1 < (F.q : ℝ) * u := by rwa [div_lt_iff₀ hq0, mul_comm] at h1
  have hne : √(F.q : ℝ) * u ≠ 1 := by
    intro h
    apply h3
    field_simp
    linarith
  rw [det_Nr, ← mul_prod_erase univ _ (mem_univ (vac F c)), spec_vac, Qk_vac]
  refine mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (prod_pos fun i hi => ?_)
  have hl := (cellData F hR hq c).ram i (mem_erase.1 hi).1
  have hl2 : spec F i ≤ 2 * √(F.q : ℝ) := by
    by_contra h
    push Not at h
    have : (2 * √(F.q : ℝ)) ^ 2 < spec F i ^ 2 := by
      have h0 : 0 ≤ 2 * √(F.q : ℝ) := by positivity
      nlinarith
    change spec F i ^ 2 ≤ 4 * (F.q : ℝ) at hl
    nlinarith
  have hsq : 0 < (1 - √(F.q : ℝ) * u) ^ 2 := by positivity
  unfold Qk
  nlinarith [mul_le_mul_of_nonneg_right hl2 hu0.le]

include hR hq in
/-- **A real resonance from one Koster–Slater sign** between the band edge and `u₁`. -/
theorem real_resonance {u₁ : ℝ} (h1 : 1 / √(F.q : ℝ) < u₁) (h2 : u₁ < 1)
    (hedge : (eval (1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re < 0)
    (hG : 1 + (u₁ - (F.q : ℝ) * u₁ ^ 2) * (Nr F u₁)⁻¹ c c < 0) :
    ∃ u : ℝ, 1 / √(F.q : ℝ) < u ∧ u < u₁ ∧ RH.OpenEnd.Dop (Bc F) c (F.q : ℂ) u = 0 := by
  have hlt : 1 / (F.q : ℝ) < 1 / √(F.q : ℝ) := (cellData F hR hq c).inv_q_lt_edge
  have hdet := det_Nr_neg_between F hR hq c (lt_trans hlt h1) h2 (ne_of_gt h1)
  have hf1 : 0 < (cellData F hR hq c).f u₁ := by
    rw [f_green F hR hq c hdet.ne]
    exact mul_pos_of_neg_of_neg hdet hG
  rw [eval_edge_pos F hR hq, cd_q] at hedge
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Ioo h1.le (cellData F hR hq c).f_cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo ((cellData F hR hq c).f (1 / √(F.q : ℝ))) ((cellData F hR hq c).f u₁) from ⟨hedge, hf1⟩)
  refine ⟨u, hu.1, hu.2, ?_⟩
  rw [dop_eq F hR hq, CellData.fC_ofReal, hfu, ofReal_zero]

end Family

/-- `25 · e · N(4/5)⁻¹ / 25 = e (57 − 20B)⁻¹`, from Sage. -/
def W167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![387362496943619468819, 203869886461147658680, -18533072813533975200, -175162744659434135200, -351541854370267472000, -379466464343879040000, -351541854370267472000, -447265075951949120000, -447265075951949120000, -237180646281262672000, -378395714639520320000, -6502832566152272000, -279036054448544320000, -475898536140838400000, -461780676097491200000;
  101934943230573829340, 188579644976561584279, -17143092352518927060, -162025538809976575060, -325176215292497411600, -351006479518088112000, -325176215292497411600, -413720195255552936000, -413720195255552936000, -219392097810167971600, -350016036041556296000, -6015120123690851600, -258108350364903496000, -440206145930275520000, -427147125390179360000;
  -9266536406766987600, -17143092352518927060, 267051741249083804679, -297376481640228771600, -415189940161066536000, -394234241747946696000, -415189940161066536000, -491680606070864160000, -491680606070864160000, -15617274023807751060, -293187708659515011600, 93702365350555720940, -18373263557420883600, -494419181070032160000, -425733453907863336000;
  -87581372329717067600, -162025538809976575060, -297376481640228771600, 10766440691229667879, -160020419052283615060, -226667760534725383200, -160020419052283615060, -240156874455512587600, -240156874455512587600, -372469558453908296000, -325962279419400112000, -104342625136922376000, -438199480534009760000, -284269798690414672000, -329855177356656640000;
  -175770927185133736000, -325176215292497411600, -415189940161066536000, -160020419052283615060, 33535712507549827879, -147498319002939615060, -164417691514060719200, -161071682759849819600, -109655214182808119060, -421073071891735336000, -289488230151867011600, -145680680758268960000, -495380084578512160000, -184981390168703147600, -256470065038146032000;
  -189733232171939520000, -351006479518088112000, -394234241747946696000, -226667760534725383200, -147498319002939615060, 4761945102874627879, -147498319002939615060, -198464393726527147600, -198464393726527147600, -357577697097300291600, -204182551335476439060, -138327804122086560000, -420679643643882696000, -219660809391135608000, -229104519311682187600;
  -175770927185133736000, -325176215292497411600, -415189940161066536000, -160020419052283615060, -164417691514060719200, -147498319002939615060, 33535712507549827879, -109655214182808119060, -161071682759849819600, -421073071891735336000, -289488230151867011600, -145680680758268960000, -495380084578512160000, -184981390168703147600, -256470065038146032000;
  -223632537975974560000, -413720195255552936000, -491680606070864160000, -240156874455512587600, -161071682759849819600, -198464393726527147600, -109655214182808119060, 126103907761036595879, -20433027683532250660, -470010999340237120000, -294896625177944432000, -172519510902057600000, -552954116870867200000, -23266353899253690660, -171979988690377363600;
  -223632537975974560000, -413720195255552936000, -491680606070864160000, -240156874455512587600, -109655214182808119060, -198464393726527147600, -161071682759849819600, -20433027683532250660, 126103907761036595879, -470010999340237120000, -294896625177944432000, -172519510902057600000, -552954116870867200000, -23266353899253690660, -171979988690377363600;
  -118590323140631336000, -219392097810167971600, -15617274023807751060, -372469558453908296000, -421073071891735336000, -357577697097300291600, -421073071891735336000, -470010999340237120000, -470010999340237120000, 191322102656850355879, -176950292943835159060, -5479745271511491600, 225084826655118065740, -448447276887703336000, -338052740449480267600;
  -189197857319760160000, -350016036041556296000, -293187708659515011600, -325962279419400112000, -289488230151867011600, -204182551335476439060, -289488230151867011600, -294896625177944432000, -294896625177944432000, -176950292943835159060, -2943811002373828121, -102872880231408776000, -208176815228041363600, -256070526427330187600, -140007749962002170660;
  -9754248849228408000, -18045360371072554800, 281107096051667162820, -313027875410767128000, -437042042274806880000, -414983412366259680000, -437042042274806880000, -517558532706172800000, -517558532706172800000, -16439235814534474800, -308618640694226328000, 278546606644286147879, -19340277428864088000, -520441243231612800000, -448140477797750880000;
  -139518027224272160000, -258108350364903496000, -18373263557420883600, -438199480534009760000, -495380084578512160000, -420679643643882696000, -495380084578512160000, -552954116870867200000, -552954116870867200000, 225084826655118065740, -208176815228041363600, -6446759142954696000, 868041834752548734559, -527585031632592160000, -397709106411153256000;
  -237949268070419200000, -440206145930275520000, -494419181070032160000, -284269798690414672000, -184981390168703147600, -219660809391135608000, -184981390168703147600, -23266353899253690660, -23266353899253690660, -448447276887703336000, -256070526427330187600, -173480414410537600000, -527585031632592160000, 141938635455083819879, -61692914039052090660;
  -230890338048745600000, -427147125390179360000, -425733453907863336000, -329855177356656640000, -256470065038146032000, -229104519311682187600, -256470065038146032000, -171979988690377363600, -171979988690377363600, -338052740449480267600, -140007749962002170660, -149380159265916960000, -397709106411153256000, -61692914039052090660, 168135172369456268819]

/-- **The certificate**: `(57 − 20B) W = e · 1`. -/
theorem N45_mul_W : ((57 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) - (20 : ℤ) • B167z) * W167 =
    (10255014657690967172703 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  have h : ∀ i j, (((57 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) - (20 : ℤ) • B167z) * W167) i j =
      ((10255014657690967172703 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ)) i j := by decide +kernel
  exact Matrix.ext h

theorem Nr45 : Family.Nr F167 (4 / 5) =
    (1 / 25 : ℝ) • ((57 : ℝ) • (1 : Matrix (Fin 15) (Fin 15) ℝ) - (20 : ℝ) • Family.BR F167) := by
  rw [Family.Nr, q167]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Nr45_mul : Family.Nr F167 (4 / 5) * ((25 / 10255014657690967172703 : ℝ) • W167.map (Int.cast : ℤ → ℝ)) = 1 := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix N45_mul_W
  rw [map_mul, map_sub, map_zsmul, map_zsmul, map_zsmul, map_one] at h
  have e1 : (Int.castRingHom ℝ).mapMatrix B167z = Family.BR F167 := by rw [BR_167]; rfl
  have e2 : (Int.castRingHom ℝ).mapMatrix W167 = W167.map (Int.cast : ℤ → ℝ) := rfl
  rw [e1, e2, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at h
  push_cast at h
  rw [Nr45, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  norm_num

/-- **A nonzero real eigenvalue of the 167 network opened at the cell `12`.** -/
theorem nonzero_eigen_167 : ∃ lam : ℂ, lam ≠ 0 ∧ lam.im = 0 ∧ (TrackJ2.model167 12).IsEigenZ lam := by
  obtain ⟨h1, h2⟩ := loop_edge_signs 12 (Or.inr (Or.inl rfl))
  obtain ⟨ha0, ha1, ha2⟩ := sqrt2_bounds
  have hedge : 1 / √((F167.q : ℕ) : ℝ) < 4 / 5 := by
    rw [q167, div_lt_div_iff₀ ha0 (by norm_num)]
    nlinarith
  have hinv := Matrix.inv_eq_right_inv Nr45_mul
  have hW : W167 12 12 = 868041834752548734559 := by decide +kernel
  have hG : 1 + (4 / 5 - ((F167.q : ℕ) : ℝ) * (4 / 5) ^ 2) * (Family.Nr F167 (4 / 5))⁻¹ 12 12 < 0 := by
    rw [hinv, q167, Matrix.smul_apply, Matrix.map_apply, hW]
    norm_num
  obtain ⟨u, hu1, hu2, hD⟩ := Family.real_resonance F167 hR167 hq167 12 hedge (by norm_num) h2 hG
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  refine ⟨conj (1 / (Family.tq F167 * u)), ?_, ?_, ?_⟩
  · have ht := Family.tq_ne F167 hq167
    rw [Ne, map_eq_zero]
    exact one_div_ne_zero (mul_ne_zero ht (by exact_mod_cast hu0.ne'))
  · rw [Family.tq, ← ofReal_mul, ← ofReal_one, ← ofReal_div, conj_ofReal, ofReal_im]
  · rw [model167_eq]
    refine (Family.spectrum_resonances F167 hR167 hq167 12 h1 h2 ?_).2 ⟨u, hD, ?_, rfl⟩
    · rw [Ne, map_eq_zero]
      exact one_div_ne_zero (mul_ne_zero (Family.tq_ne F167 hq167) (by exact_mod_cast hu0.ne'))
    · rwa [norm_real, Real.norm_eq_abs, abs_of_pos hu0]

end RH.WaveSystem.TrackK1
