import Vendor.Whole.Dec23.OneBox.Flux
import Vendor.Whole.Dec23.OneBox.OneBox

/-!
# The box defect between the electric flux and the sector with no flux

`z ∈ SU(N)` is central with `z² = 1` (for `SU(2)`, `z = -1`). On the slice `a × b × c` of the box, `flip z` multiplies by
`z` the links in the first direction that start on the plane `x₁ = 0`. It is a symmetry of the transfer kernel
(`siteKernel_flip`), so it splits the states of a slice into two sectors, even and odd under it: no electric flux through
the plane, and odd flux (`boxTwist`).

* `noFluxZ`, `fluxZ`: the partition function of the box restricted to each sector; `boxZ = noFluxZ + fluxZ`, with
  `0 ≤ fluxZ < noFluxZ` (`fluxZ_nonneg`, `fluxZ_lt`).
* `boxZ_double_le`: `Z(2n) ≤ noFluxZ(n) Z(n)`; `noFluxZ_double_le`: `noFluxZ(2n) ≤ Z(2n)`.
* **`fluxFrac_le_boxDefect`**, **`boxDefect_le`**: with `φ` the weight of the flux sector at the period `L₀` on `(2L₀)³`
  and `u₊` the defect of the sector with no flux, `φ ≤ boxDefect N β L₀ ≤ u₊ + 2φ`.
* `fluxFrac_lt_of_box`: a small box has `φ < 1/80`. `smallBox_of_sectors`: `φ < 1/320` and `u₊ < 1/160` give one.
* `negOne`: in `SU(2)`, `-1` is such a `z`.

Why it is here: `RH.OneBox.SmallBox N β` is the one input of `UniformGap N β`. This splits it into two statements on one
box at temperature `1/L₀`: the electric flux is suppressed (confinement), and the states with no flux have a gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.OneBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator

/-- A plaquette with central factors on opposite links does not change. -/
theorem central_plaq {G : Type*} [Group G] {c₁ c₂ : G} (h₁ : ∀ g, c₁ * g = g * c₁) (h₂ : ∀ g, c₂ * g = g * c₂)
    (A B C D : G) : (c₁ * A) * (c₂ * B) * (c₁ * C)⁻¹ * (c₂ * D)⁻¹ = A * B * C⁻¹ * D⁻¹ := by
  calc (c₁ * A) * (c₂ * B) * (c₁ * C)⁻¹ * (c₂ * D)⁻¹ = c₁ * (A * c₂) * B * C⁻¹ * c₁⁻¹ * D⁻¹ * c₂⁻¹ := by group
    _ = c₁ * (c₂ * A) * B * C⁻¹ * c₁⁻¹ * D⁻¹ * c₂⁻¹ := by rw [h₂ A]
    _ = (c₁ * c₂) * (A * B * C⁻¹) * c₁⁻¹ * D⁻¹ * c₂⁻¹ := by group
    _ = (A * B * C⁻¹) * (c₂ * c₁) * c₁⁻¹ * D⁻¹ * c₂⁻¹ := by
        have hk : (c₂ * c₁) * (A * B * C⁻¹) = (A * B * C⁻¹) * (c₂ * c₁) := by
          rw [mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]
        rw [h₁ c₂, hk]
    _ = (A * B * C⁻¹) * (c₂ * D⁻¹) * c₂⁻¹ := by group
    _ = (A * B * C⁻¹) * (D⁻¹ * c₂) * c₂⁻¹ := by rw [h₂ D⁻¹]
    _ = A * B * C⁻¹ * D⁻¹ := by group

/-! ## A central twist of the links of a slice -/

section sites

variable {N : ℕ} {S : Type} (sh : Fin 3 → S → S) (c : S → Fin 3 → SUN N)

/-- Multiply each link by its central factor. -/
def twistLinks (U : Links N S) : Links N S := fun q k => c q k * U q k

/-- The factors are central, square to one, and do not change along the other two directions. -/
structure CentreTwist : Prop where
  central : ∀ q k g, c q k * g = g * c q k
  sq : ∀ q k, c q k * c q k = 1
  shift : ∀ p i j, j ≠ i → c (sh j p) i = c p i

variable {sh c}

theorem sPlaq_twist (hc : CentreTwist sh c) (U : Links N S) (p : S) {i j : Fin 3} (hij : i ≠ j) :
    sPlaq sh (twistLinks c U) p i j = sPlaq sh U p i j := by
  unfold sPlaq twistLinks
  rw [hc.shift p i j (Ne.symm hij), ← hc.shift p j i hij]
  exact central_plaq (hc.central p i) (hc.central (sh i p) j) _ _ _ _

theorem tPlaq_twist (hc : CentreTwist sh c) (U : Links N S) (W : Rungs N S) (V : Links N S) (p : S) (i : Fin 3) :
    tPlaq sh (twistLinks c U) W (twistLinks c V) p i = c p i * tPlaq sh U W V p i * (c p i)⁻¹ := by
  unfold tPlaq twistLinks
  have h := hc.central p i
  calc W p * (c p i * V p i) * (W (sh i p))⁻¹ * (c p i * U p i)⁻¹
      = (W p * c p i) * V p i * (W (sh i p))⁻¹ * (U p i)⁻¹ * (c p i)⁻¹ := by group
    _ = c p i * (W p * V p i * (W (sh i p))⁻¹ * (U p i)⁻¹) * (c p i)⁻¹ := by rw [← h (W p)]; group

variable [Fintype S]

theorem sAct_twist (hc : CentreTwist sh c) (U : Links N S) : sAct sh (twistLinks c U) = sAct sh U := by
  unfold sAct
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [sPlaq_twist hc U p (ne_of_lt (Finset.mem_filter.1 hj).2)]

theorem tAct_twist (hc : CentreTwist sh c) (U : Links N S) (W : Rungs N S) (V : Links N S) :
    tAct sh (twistLinks c U) W (twistLinks c V) = tAct sh U W V := by
  unfold tAct
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  rw [tPlaq_twist hc, plaq_conj]

/-- **The twist is a symmetry of the transfer kernel.** -/
theorem siteKernel_twist (hc : CentreTwist sh c) (β : ℝ) (U V : Links N S) :
    siteKernel N sh β (twistLinks c U, twistLinks c V) = siteKernel N sh β (U, V) := by
  rw [siteKernel_apply, siteKernel_apply, sAct_twist hc, sAct_twist hc]
  unfold stepKernel
  simp only [tAct_twist hc]

theorem twistLinks_twistLinks (hc : CentreTwist sh c) (U : Links N S) : twistLinks c (twistLinks c U) = U := by
  funext q k
  show c q k * (c q k * U q k) = U q k
  rw [← mul_assoc, hc.sq, one_mul]

theorem continuous_twistLinks : Continuous (twistLinks (N := N) c) :=
  continuous_pi fun q => continuous_pi fun k => continuous_const.mul ((continuous_apply k).comp (continuous_apply q))

theorem measurePreserving_twistLinks :
    MeasurePreserving (twistLinks (N := N) c) (linkHaar N S) (linkHaar N S) :=
  measurePreserving_pi _ _ fun q => measurePreserving_pi _ _ fun k => measurePreserving_mul_left (sunHaar N) (c q k)

/-- The twist as a measurable equivalence. -/
def twistEquiv (hc : CentreTwist sh c) : Links N S ≃ᵐ Links N S where
  toFun := twistLinks c
  invFun := twistLinks c
  left_inv := twistLinks_twistLinks hc
  right_inv := twistLinks_twistLinks hc
  measurable_toFun := continuous_twistLinks.measurable
  measurable_invFun := continuous_twistLinks.measurable

/-- **The twist of the transfer kernel.** -/
noncomputable def kernelTwist (hc : CentreTwist sh c) (β : ℝ) : Twist (linkHaar N S) (siteKernel N sh β) where
  κ := twistEquiv hc
  cont := continuous_twistLinks
  invol := twistLinks_twistLinks hc
  mp := measurePreserving_twistLinks
  inv := siteKernel_twist hc β

theorem stepKernel_pos (β : ℝ) (U V : Links N S) : 0 < stepKernel sh β U V :=
  integral_exp_pos (((continuous_stepIntegrand sh β).comp (Continuous.prodMk_right (U, V))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem siteKernel_pos (β : ℝ) (p : Links N S × Links N S) : 0 < siteKernel N sh β p :=
  mul_pos (mul_pos (Real.exp_pos _) (stepKernel_pos β p.1 p.2)) (Real.exp_pos _)

end sites

/-! ## The flip on the plane `x₁ = 0` of a box -/

/-- Multiply by `z` the links in the first direction that start on the plane `x₁ = 0`. -/
def flip {N : ℕ} (z : SUN N) (a b c : ℕ) : Fin a × Fin b × Fin c → Fin 3 → SUN N :=
  fun q k => if k = 0 ∧ (q.1 : ℕ) = 0 then z else 1

theorem sliceSh_fst (a b c : ℕ) {j : Fin 3} (hj : j ≠ 0) (p : Fin a × Fin b × Fin c) : (sliceSh a b c j p).1 = p.1 := by
  fin_cases j
  · exact absurd rfl hj
  · rfl
  · rfl

theorem centreTwist_flip {N : ℕ} {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (a b c : ℕ) :
    CentreTwist (sliceSh a b c) (flip z a b c) where
  central q k g := by unfold flip; split_ifs <;> simp [hz]
  sq q k := by unfold flip; split_ifs <;> simp [hz2]
  shift p i j hji := by
    unfold flip
    by_cases hi : i = 0
    · subst hi
      rw [sliceSh_fst a b c hji]
    · simp [hi]

/-! ## The two sectors of a box -/

section box

variable (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ)

/-- The flip of the slice `a × b × c` as a twist of its transfer kernel. -/
noncomputable def boxTwist (a b c : ℕ) :
    Twist (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) :=
  kernelTwist (centreTwist_flip hz hz2 a b c) β

/-- The partition function of the box `n × a × b × c` restricted to the states with no flux through the plane. -/
noncomputable def noFluxZ (n a b c : ℕ) : ℝ := (boxTwist N hz hz2 β a b c).sec 1 n

/-- The partition function of the box `n × a × b × c` restricted to the states with odd flux through the plane. -/
noncomputable def fluxZ (n a b c : ℕ) : ℝ := (boxTwist N hz hz2 β a b c).sec (-1) n

theorem boxZ_eq_trZ (n a b c : ℕ) [NeZero n] :
    boxZ N β n a b c = trZ (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) n := by
  rw [boxZ_time, siteZ_time, trZ_eq_cyclic]

theorem boxZ_eq_sec (n a b c : ℕ) [NeZero n] : boxZ N β n a b c = noFluxZ N hz hz2 β n a b c + fluxZ N hz hz2 β n a b c := by
  rw [boxZ_eq_trZ, Twist.trZ_eq_sec]; rfl

variable {N hz hz2 β}

theorem fluxZ_nonneg (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) : 0 ≤ fluxZ N hz hz2 β n a b c :=
  ((boxTwist N hz hz2 β a b c).spectral_sec (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (by norm_num)).nonneg hn

theorem fluxZ_lt (n a b c : ℕ) : fluxZ N hz hz2 β n a b c < noFluxZ N hz hz2 β n a b c := by
  have h := (boxTwist N hz hz2 β a b c).tw_pos (siteKernel_pos β) n
  rw [Twist.tw_eq_sec] at h
  unfold fluxZ noFluxZ
  linarith

/-- **Doubling the period is bounded by the sector with no flux.** -/
theorem boxZ_double_le (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    boxZ N β (2 * n) a b c ≤ noFluxZ N hz hz2 β n a b c * boxZ N β n a b c := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have h := (boxTwist N hz hz2 β a b c).tw_pos (siteKernel_pos β) n
  rw [boxZ_eq_trZ, boxZ_eq_trZ]
  exact (boxTwist N hz hz2 β a b c).double_le (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) hn h.le

theorem noFluxZ_le (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) : noFluxZ N hz hz2 β n a b c ≤ boxZ N β n a b c := by
  have : NeZero n := ⟨by omega⟩
  rw [boxZ_eq_sec N hz hz2]
  linarith [fluxZ_nonneg (hz := hz) (hz2 := hz2) hβ hn a b c]

theorem spectral_noFlux (hβ : 0 ≤ β) (a b c : ℕ) : Spectral fun n => noFluxZ N hz hz2 β n a b c :=
  (boxTwist N hz hz2 β a b c).spectral_sec (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (by norm_num)

/-! ## The box defect -/

/-- The weight of the flux sector in the thermal state of the slice `(2L₀)³` at the period `L₀`. -/
noncomputable def fluxFrac (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (L₀ : ℕ) : ℝ :=
  fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀)

/-- The defect of the sector with no flux on the same box. -/
noncomputable def noFluxDefect (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (L₀ : ℕ) : ℝ :=
  1 - noFluxZ N hz hz2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2

theorem fluxFrac_nonneg (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : 0 ≤ fluxFrac N hz hz2 β L₀ :=
  div_nonneg (fluxZ_nonneg hβ hL₀ _ _ _) (siteZ_pos _ β).le

theorem fluxFrac_lt_half {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : fluxFrac N hz hz2 β L₀ < 1 / 2 := by
  have : NeZero L₀ := ⟨by omega⟩
  have h1 := fluxZ_lt (hz := hz) (hz2 := hz2) (β := β) L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h2 := boxZ_eq_sec N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h3 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold fluxFrac
  rw [div_lt_iff₀ h3]
  linarith

/-- **The box defect is at least the weight of the electric flux.** -/
theorem fluxFrac_le_boxDefect (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : fluxFrac N hz hz2 β L₀ ≤ boxDefect N β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have h1 := boxZ_double_le (hz := hz) (hz2 := hz2) hβ hL₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h2 := boxZ_eq_sec N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h3 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold fluxFrac boxDefect
  have h4 : boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 ≤
      noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
    rw [div_le_div_iff₀ (by positivity) h3]
    nlinarith
  have h5 : fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) +
      noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) = 1 := by
    rw [← add_div, add_comm, ← h2, div_self h3.ne']
  linarith

/-- **The box defect is at most the defect of the sector with no flux plus twice the weight of the flux.** -/
theorem boxDefect_le (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    boxDefect N β L₀ ≤ noFluxDefect N hz hz2 β L₀ + 2 * fluxFrac N hz hz2 β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have : NeZero (2 * L₀) := ⟨by omega⟩
  set Z := boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  set P := noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  set F := fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  set Z₂ := boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)
  set P₂ := noFluxZ N hz hz2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)
  have hZ : Z = P + F := boxZ_eq_sec N hz hz2 β L₀ _ _ _
  have hF0 : 0 ≤ F := fluxZ_nonneg hβ hL₀ _ _ _
  have hFP : F < P := fluxZ_lt _ _ _ _
  have hZ0 : 0 < Z := siteZ_pos _ β
  have hP0 : 0 < P := by linarith
  have hP₂ : P₂ ≤ Z₂ := noFluxZ_le hβ (by omega) _ _ _
  have hP₂sq : P₂ ≤ P ^ 2 := (spectral_noFlux hβ _ _ _).sq_le hL₀
  have hP₂0 : 0 ≤ P₂ := (spectral_noFlux hβ _ _ _).nonneg (by omega)
  unfold boxDefect noFluxDefect fluxFrac
  -- `Z₂ / Z² ≥ P₂ / Z² = (P₂ / P²) (P / Z)²` and `(P / Z)² ≥ 1 - 2 F / Z`
  have e1 : P₂ / Z ^ 2 ≤ Z₂ / Z ^ 2 := div_le_div_of_nonneg_right hP₂ (by positivity)
  have e2 : P₂ / Z ^ 2 = P₂ / P ^ 2 * (P / Z) ^ 2 := by field_simp
  have e3 : P / Z = 1 - F / Z := by rw [eq_sub_iff_add_eq, ← add_div, ← hZ, div_self hZ0.ne']
  have hq0 : 0 ≤ P₂ / P ^ 2 := div_nonneg hP₂0 (by positivity)
  have hq1 : P₂ / P ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hP₂sq
  have hφ0 : 0 ≤ F / Z := div_nonneg hF0 hZ0.le
  have hφ1 : F / Z ≤ 1 := (div_le_one hZ0).2 (by linarith)
  rw [e2, e3] at e1
  nlinarith [mul_nonneg hq0 (mul_nonneg hφ0 (sub_nonneg.2 hφ1)), mul_nonneg (sub_nonneg.2 hq1) hφ0]

/-- **A small box has little flux.** -/
theorem fluxFrac_lt_of_box (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect N β L₀ < 1 / 80) :
    fluxFrac N hz hz2 β L₀ < 1 / 80 :=
  (fluxFrac_le_boxDefect hβ hL₀).trans_lt h

/-- **Little flux and a small defect with no flux give a small box.** -/
theorem smallBox_of_sectors (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hφ : fluxFrac N hz hz2 β L₀ < 1 / 320)
    (hu : noFluxDefect N hz hz2 β L₀ < 1 / 160) : SmallBox N β :=
  ⟨L₀, hL₀, by linarith [boxDefect_le (hz := hz) (hz2 := hz2) hβ hL₀]⟩

end box

/-! ## `SU(2)` -/

/-- `-1 ∈ SU(2)`. -/
def negOne : SUN 2 :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by simp), by rw [Matrix.det_neg]; simp⟩⟩

theorem negOne_central (g : SUN 2) : negOne * g = g * negOne := by
  apply Subtype.ext
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * g = g * (-1)
  simp

theorem negOne_sq : negOne * negOne = 1 := by
  apply Subtype.ext
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1
  simp

/-- **For `SU(2)`**: `φ ≤ boxDefect 2 β L₀ ≤ u₊ + 2φ`, with `φ` the weight of odd electric flux through a plane. -/
theorem boxDefect_two {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    fluxFrac 2 negOne_central negOne_sq β L₀ ≤ boxDefect 2 β L₀ ∧
      boxDefect 2 β L₀ ≤ noFluxDefect 2 negOne_central negOne_sq β L₀ + 2 * fluxFrac 2 negOne_central negOne_sq β L₀ :=
  ⟨fluxFrac_le_boxDefect hβ hL₀, boxDefect_le hβ hL₀⟩

end RH.OneBox
