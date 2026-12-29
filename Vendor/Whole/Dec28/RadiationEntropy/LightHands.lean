import Vendor.Whole.Dec28.RadiationEntropy.LightModes

/-!
# The two hands of light on the three-sphere, and that there are no other modes

Tom, 2026-12-28: "Prove the mode counts for light and fermions".

* `curl`: the rotation on the sphere, `(curl V)ᵢ = ∑ ε_{ijkm} xⱼ ∂ₖ V_m` (`curl_eps`). It is an operator on the sphere (`curl_rsq`), keeps `lightModes l` (`curl_mem`), and **`curl_curl`**: `curl (curl V) = (l + 1)² V`.
* **`light_wave_iff`**: `cos(ωη) V` solves the wave equation of light in conformal time, `V'' = −curl curl V`, exactly when `ω² = (l + 1)²`.
* **`light_count_hand`**: of the `2(n² − 1)` modes half turn to the left, `curl V = n V`, and half to the right, `curl V = −n V`: `n² − 1` of each. A mirror exchanges them.
* **`light_complete`**: on the sphere every polynomial vector field is a sum of modes of light, a gradient, whose field is zero (`gauge_zero`), and a field along the time. So there are no modes but these.
* `hopf_light`, `hopf_hand`, `hopf_circle`: the six lowest modes, `n = 2`, are `x ↦ M x` with `M` antisymmetric, three for each hand; when `M² = −1` the lines of the field are the circles
  `cos t · x + sin t · M x`, the fibres of Hopf's fibration.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open MvPolynomial SpherePacking

/-! ## 1. The curl -/

theorem field_anti (V : Fin 4 → Poly) (i j : Fin 4) : field V i j = -field V j i := by simp only [field]; ring

theorem bianchi (V : Fin 4 → Poly) (a b c : Fin 4) : pderiv a (field V b c) + pderiv b (field V c a) + pderiv c (field V a b) = 0 := by
  simp only [field, map_sub]
  linear_combination mvPolynomial_pderiv_commute a b (V c) + mvPolynomial_pderiv_commute b c (V a) + mvPolynomial_pderiv_commute c a (V b)

/-- The cyclic sum `xₐ F_{bc} + x_b F_{ca} + x_c F_{ab}`. -/
def cyc (V : Fin 4 → Poly) (a b c : Fin 4) : Poly := X a * field V b c + X b * field V c a + X c * field V a b

theorem field_add (V W : Fin 4 → Poly) (i j : Fin 4) : field (V + W) i j = field V i j + field W i j := by simp only [field, Pi.add_apply, map_add]; ring
theorem field_smul (r : ℝ) (V : Fin 4 → Poly) (i j : Fin 4) : field (r • V) i j = r • field V i j := by
  simp only [field, Pi.smul_apply, Derivation.map_smul, smul_sub]
theorem cyc_add (V W : Fin 4 → Poly) (a b c : Fin 4) : cyc (V + W) a b c = cyc V a b c + cyc W a b c := by simp only [cyc, field_add]; ring
theorem cyc_smul (r : ℝ) (V : Fin 4 → Poly) (a b c : Fin 4) : cyc (r • V) a b c = r • cyc V a b c := by simp only [cyc, field_smul, smul_eq_C_mul]; ring

/-- **The curl on the three-sphere.** -/
def curl : (Fin 4 → Poly) →ₗ[ℝ] (Fin 4 → Poly) where
  toFun V := ![cyc V 1 2 3, cyc V 0 3 2, cyc V 0 1 3, cyc V 0 2 1]
  map_add' V W := by funext i; fin_cases i <;> exact cyc_add _ _ _ _ _
  map_smul' r V := by funext i; fin_cases i <;> exact cyc_smul _ _ _ _ _

theorem curl_0 (V : Fin 4 → Poly) : curl V 0 = cyc V 1 2 3 := rfl
theorem curl_1 (V : Fin 4 → Poly) : curl V 1 = cyc V 0 3 2 := rfl
theorem curl_2 (V : Fin 4 → Poly) : curl V 2 = cyc V 0 1 3 := rfl
theorem curl_3 (V : Fin 4 → Poly) : curl V 3 = cyc V 0 2 1 := rfl

/-- `1` when `i` comes before `j`, `−1` after, `0` when they agree. -/
def ord (i j : Fin 4) : ℤ := if i < j then 1 else if i = j then 0 else -1

/-- The sign of the order of four indices, `0` when two agree. -/
def eps (i j k m : Fin 4) : ℤ := ord i j * ord i k * ord i m * ord j k * ord j m * ord k m

/-- **`(curl V)ᵢ = ∑ ε_{ijkm} xⱼ ∂ₖ V_m`.** -/
theorem curl_eps (V : Fin 4 → Poly) (i : Fin 4) : curl V i = ∑ j, ∑ k, ∑ m, (eps i j k m : Poly) * (X j * pderiv k (V m)) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl_0, curl_1, curl_2, curl_3, cyc, field, Fin.sum_univ_four, eps, ord, Fin.isValue, Fin.reduceLT, Fin.reduceEq, if_true, if_false,
    lt_self_iff_false] <;> push_cast <;> ring

/-- **It is an operator on the sphere**: it passes `|x|²`. -/
theorem curl_rsq (V : Fin 4 → Poly) : curl (fun i => rsq * V i) = fun i => rsq * curl V i := by
  have f : ∀ i j, field (fun i => rsq * V i) i j = 2 * (X i * V j - X j * V i) + rsq * field V i j := fun i j => by
    simp only [field, pderiv_mul, pderiv_radialPolynomial]; ring
  have k : ∀ a b c, cyc (fun i => rsq * V i) a b c = rsq * cyc V a b c := fun a b c => by simp only [cyc, f]; ring
  funext i
  fin_cases i <;> exact k _ _ _

theorem lightModes_succ_field {m : ℕ} {V : Fin 4 → Poly} (h : ∀ i, V i ∈ Har (m + 1)) (i j : Fin 4) : field V i j ∈ Har m := Submodule.sub_mem _ (har_pderiv (h j) i) (har_pderiv (h i) j)

theorem cyc_mem {m : ℕ} {V : Fin 4 → Poly} (h : ∀ i, V i ∈ Har (m + 1)) (a b c : Fin 4) : cyc V a b c ∈ Har (m + 1) := by
  have H := lightModes_succ_field h
  have hX : ∀ i j k : Fin 4, (X i * field V j k).IsHomogeneous (m + 1) := fun i j k => by simpa [Nat.add_comm] using (isHomogeneous_X ℝ i).mul (mem_har.1 (H j k)).1
  refine mem_har.2 ⟨((hX _ _ _).add (hX _ _ _)).add (hX _ _ _), ?_⟩
  rw [cyc, map_add, map_add, lap_X_mul, lap_X_mul, lap_X_mul, (mem_har.1 (H b c)).2, (mem_har.1 (H c a)).2, (mem_har.1 (H a b)).2]
  linear_combination 2 * bianchi V a b c

theorem curl_radial (V : Fin 4 → Poly) : radial (curl V) = 0 := by
  rw [radial_apply, Fin.sum_univ_four, curl_0, curl_1, curl_2, curl_3]
  simp only [cyc]
  rw [field_anti V 3 1, field_anti V 3 2, field_anti V 2 0, field_anti V 3 0, field_anti V 2 1, field_anti V 1 0]
  ring

theorem curl_divg (V : Fin 4 → Poly) : divg (curl V) = 0 := by
  rw [divg_apply, Fin.sum_univ_four, curl_0, curl_1, curl_2, curl_3]
  have b1 := bianchi V 0 1 2
  have b2 := bianchi V 0 1 3
  have b3 := bianchi V 0 2 3
  have b4 := bianchi V 1 2 3
  simp only [cyc, map_add, pderiv_mul, pd_X, Fin.isValue, Fin.reduceEq, if_false, zero_mul, zero_add]
  rw [field_anti V 3 1, field_anti V 3 2, field_anti V 2 0, field_anti V 3 0, field_anti V 2 1, field_anti V 1 0] at *
  simp only [map_neg] at *
  linear_combination -X 0 * b4 + X 1 * b3 - X 2 * b2 + X 3 * b1

/-- The curl keeps the modes of light. -/
theorem curl_mem {l : ℕ} {V : Fin 4 → Poly} (hV : V ∈ lightModes l) : curl V ∈ lightModes l := by
  cases l with
  | zero => rw [lightModes_zero, Submodule.mem_bot] at hV; rw [hV, map_zero]; exact zero_mem _
  | succ m =>
    have h := (mem_lightModes_iff.1 hV).1
    refine mem_lightModes_iff.2 ⟨fun i => ?_, curl_radial V, curl_divg V⟩
    fin_cases i <;> exact cyc_mem h _ _ _

/-- `∑ⱼ xⱼ Fⱼᵢ = (l + 1) Vᵢ`: the electric field of a mode is its potential times the frequency. -/
theorem electric {l : ℕ} {V : Fin 4 → Poly} (hV : V ∈ lightModes l) (i : Fin 4) : ∑ j, X j * field V j i = (C (l : ℝ) + 1) * V i := by
  have h1 := euler4 (hV.1 i)
  have h2 := congrArg (pderiv i) hV.2.1
  rw [radial_apply, map_sum, map_zero] at h2
  simp only [pderiv_mul, pd_X, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  simp only [field, mul_sub, Finset.sum_sub_distrib, h1]
  linear_combination -h2

theorem euler_field {l : ℕ} {V : Fin 4 → Poly} (hV : V ∈ lightModes l) (i j : Fin 4) : ∑ k, X k * pderiv k (field V i j) + field V i j = C (l : ℝ) * field V i j := by
  cases l with
  | zero => rw [lightModes_zero, Submodule.mem_bot] at hV; simp [hV, field]
  | succ m =>
    rw [euler4 (mem_har.1 (lightModes_succ_field (mem_lightModes_iff.1 hV).1 i j)).1]
    push_cast; rw [map_add, map_one]; ring

/-- **The curl of the curl is the square of the frequency.** -/
theorem curl_curl {l : ℕ} {V : Fin 4 → Poly} (hV : V ∈ lightModes l) : curl (curl V) = ((l : ℝ) + 1) ^ 2 • V := by
  have m := hV.2.2
  have e := electric hV
  have u := euler_field hV
  have m0 := m 0; have m1 := m 1; have m2 := m 2; have m3 := m 3
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  have u01 := u 0 1; have u02 := u 0 2; have u03 := u 0 3; have u12 := u 1 2; have u13 := u 1 3; have u23 := u 2 3
  clear m e u
  have z : ∀ i, field V i i = 0 := fun i => sub_self _
  have hc : (C (((l : ℝ) + 1) ^ 2) : Poly) = (C (l : ℝ) + 1) ^ 2 := by rw [map_pow, map_add, map_one]
  simp only [Fin.sum_univ_four, z, map_zero, mul_zero, add_zero, zero_add] at *
  rw [field_anti V 1 0, field_anti V 2 0, field_anti V 3 0, field_anti V 2 1, field_anti V 3 1, field_anti V 3 2] at *
  simp only [map_neg] at *
  have fc : ∀ a b, field (curl V) a b = pderiv a (curl V b) - pderiv b (curl V a) := fun _ _ => rfl
  have a10 := field_anti V 1 0; have a20 := field_anti V 2 0; have a30 := field_anti V 3 0; have a21 := field_anti V 2 1; have a31 := field_anti V 3 1; have a32 := field_anti V 3 2
  funext i
  rw [Pi.smul_apply, smul_eq_C_mul, hc]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl_0, curl_1, curl_2, curl_3, cyc, fc, a10, a20, a30, a21, a31, a32, map_add, map_neg, pderiv_mul, pd_X, Fin.isValue, Fin.reduceEq, if_true, if_false,
      zero_mul, one_mul, zero_add]
  · linear_combination X 0 * (X 0 * m0 + X 1 * m1 + X 2 * m2 + X 3 * m3) - (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * m0 - X 1 * u01 - X 2 * u02 - X 3 * u03 + (C (l : ℝ) + 1) * e0
  · linear_combination X 1 * (X 0 * m0 + X 1 * m1 + X 2 * m2 + X 3 * m3) - (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * m1 + X 0 * u01 - X 2 * u12 - X 3 * u13 + (C (l : ℝ) + 1) * e1
  · linear_combination X 2 * (X 0 * m0 + X 1 * m1 + X 2 * m2 + X 3 * m3) - (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * m2 + X 0 * u02 + X 1 * u12 - X 3 * u23 + (C (l : ℝ) + 1) * e2
  · linear_combination X 3 * (X 0 * m0 + X 1 * m1 + X 2 * m2 + X 3 * m3) - (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * m3 + X 0 * u03 + X 1 * u13 + X 2 * u23 + (C (l : ℝ) + 1) * e3

/-! ## 2. The wave equation -/

/-- **Light at the frequency `l + 1`, and at no other**: `cos(ωη) V` solves `V'' = −curl curl V` in conformal time exactly when `ω² = (l + 1)²`. -/
theorem light_wave_iff {l : ℕ} {V : Fin 4 → Poly} (hV : V ∈ lightModes l) (h0 : V ≠ 0) (ω : ℝ) :
    (∀ η : ℝ, deriv (deriv fun η : ℝ => Real.cos (ω * η)) η • V = -(Real.cos (ω * η) • curl (curl V))) ↔ ω ^ 2 = ((l : ℝ) + 1) ^ 2 := by
  have d1 : deriv (fun η : ℝ => Real.cos (ω * η)) = fun η => -ω * Real.sin (ω * η) := funext fun η => by
    have := ((hasDerivAt_id η).const_mul ω).cos
    simp only [id, mul_one] at this
    rw [this.deriv]; ring
  have d2 : ∀ η, deriv (deriv fun η : ℝ => Real.cos (ω * η)) η = -(ω ^ 2 * Real.cos (ω * η)) := fun η => by
    have := (((hasDerivAt_id η).const_mul ω).sin).const_mul (-ω)
    simp only [id, mul_one] at this
    rw [d1, this.deriv]; ring
  simp_rw [d2, curl_curl hV, smul_smul, neg_smul, neg_inj]
  constructor
  · intro h
    have h1 := h 0
    rw [mul_zero, Real.cos_zero, mul_one, one_mul] at h1
    exact smul_left_injective ℝ h0 h1
  · intro h η; rw [h, mul_comm]

/-- A gradient is no light: its field is zero. -/
theorem gauge_zero (f : Poly) (i j : Fin 4) : field (fun i => pderiv i f) i j = 0 := by rw [field, mvPolynomial_pderiv_commute, sub_self]

/-! ## 3. The two hands -/

instance (l : ℕ) : FiniteDimensional ℝ (lightModes l) := by
  cases l with
  | zero => rw [lightModes_zero]; infer_instance
  | succ m => exact Module.Finite.equiv (lightEquiv m)

/-- The modes with `curl V = s (l + 1) V`: `s = 1` turns to the left, `s = −1` to the right. -/
def hand (l : ℕ) (s : ℝ) : Submodule ℝ (Fin 4 → Poly) := lightModes l ⊓ LinearMap.ker (curl - (s * ((l : ℝ) + 1)) • LinearMap.id)

theorem mem_hand {l : ℕ} {s : ℝ} {V : Fin 4 → Poly} : V ∈ hand l s ↔ V ∈ lightModes l ∧ curl V = (s * ((l : ℝ) + 1)) • V := by
  rw [hand, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

/-- `−1` for the first direction, `1` for the others. -/
def sg (i : Fin 4) : ℝ := if i = 0 then -1 else 1

/-- The mirror `x₀ ↦ −x₀` on polynomials. -/
def flip : Poly →ₐ[ℝ] Poly := aeval fun i => C (sg i) * X i

theorem sg_sq (i : Fin 4) : sg i * sg i = 1 := by unfold sg; split <;> norm_num

theorem pd_flip (p : Poly) (i : Fin 4) : pderiv i (flip p) = C (sg i) * flip (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [flip]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p j hp =>
    have hX : flip (X j) = C (sg j) * X j := by simp [flip]
    rw [map_mul, pderiv_mul, hp, hX, pderiv_C_mul, pderiv_mul, map_add, map_mul, map_mul, hX, pd_X]
    by_cases h : i = j
    · subst h; simp only [if_true, map_one]; ring
    · simp only [h, if_false, map_zero]; ring

/-- The mirror on fields. -/
def mir : (Fin 4 → Poly) →ₗ[ℝ] (Fin 4 → Poly) := LinearMap.pi fun i => sg i • (flip.toLinearMap ∘ₗ LinearMap.proj i)

theorem mir_apply (V : Fin 4 → Poly) (i : Fin 4) : mir V i = C (sg i) * flip (V i) := by simp [mir, smul_eq_C_mul]

theorem flip_flip (p : Poly) : flip (flip p) = p := by
  have h : flip.comp flip = AlgHom.id ℝ Poly := by
    ext i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    have hX : flip (X i) = C (sg i) * X i := by simp [flip]
    rw [hX, map_mul, hX, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, ← mul_assoc, ← map_mul, sg_sq, map_one, one_mul]
  exact DFunLike.congr_fun h p

theorem mir_mir (V : Fin 4 → Poly) : mir (mir V) = V := funext fun i => by
  rw [mir_apply, mir_apply, map_mul, flip_flip, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, ← mul_assoc, ← map_mul, sg_sq, map_one, one_mul]

theorem field_mir (V : Fin 4 → Poly) (i j : Fin 4) : field (mir V) i j = C (sg i * sg j) * flip (field V i j) := by
  simp only [field, mir_apply, pderiv_C_mul, pd_flip, map_sub, map_mul]; ring

theorem mir_mem {l : ℕ} {V : Fin 4 → Poly} (hV : V ∈ lightModes l) : mir V ∈ lightModes l := by
  have hX : ∀ i, flip (X i) = C (sg i) * X i := fun i => by simp [flip]
  refine ⟨fun i => ?_, ?_, fun j => ?_⟩
  · rw [mir_apply]
    have h1 := (hV.1 i).aeval (g := fun i => (C (sg i) * X i : Poly)) (n := 1) fun i => by simpa using (isHomogeneous_C (Fin 4) (sg i)).mul (isHomogeneous_X ℝ i)
    rw [one_mul] at h1
    have h2 := (isHomogeneous_C (Fin 4) (sg i)).mul h1
    rwa [zero_add] at h2
  · have h := congrArg flip hV.2.1
    rw [radial_apply, map_sum, map_zero] at h
    rw [radial_apply, ← h]
    exact Finset.sum_congr rfl fun i _ => by rw [mir_apply, map_mul, hX]; ring
  · have h := congrArg (fun p => C (sg j) * flip p) (hV.2.2 j)
    simp only [map_sum, map_zero, mul_zero, Finset.mul_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (C (sg i) : Poly) * C (sg i) = 1 := by rw [← map_mul, sg_sq, map_one]
    rw [field_mir, pderiv_C_mul, pd_flip, map_mul]
    linear_combination C (sg j) * flip (pderiv i (field V i j)) * e

/-- **The mirror exchanges the hands.** -/
theorem curl_mir (V : Fin 4 → Poly) : curl (mir V) = -mir (curl V) := by
  have hX : ∀ i, flip (X i) = C (sg i) * X i := fun i => by simp [flip]
  have k : ∀ a b c : Fin 4, cyc (mir V) a b c = C (sg a * sg b * sg c) * flip (cyc V a b c) := fun a b c => by
    have ea : (C (sg a) : Poly) * C (sg a) = 1 := by rw [← map_mul, sg_sq, map_one]
    have eb : (C (sg b) : Poly) * C (sg b) = 1 := by rw [← map_mul, sg_sq, map_one]
    have ec : (C (sg c) : Poly) * C (sg c) = 1 := by rw [← map_mul, sg_sq, map_one]
    simp only [cyc, field_mir, map_add, map_mul, hX]
    linear_combination -(X a * C (sg b) * C (sg c) * flip (field V b c)) * ea - X b * C (sg c) * C (sg a) * flip (field V c a) * eb - X c * C (sg a) * C (sg b) * flip (field V a b) * ec
  funext i
  rw [Pi.neg_apply, mir_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl_0, curl_1, curl_2, curl_3, k] <;> simp [sg]

theorem hand_le (l : ℕ) (s : ℝ) : (hand l s).map mir ≤ hand l (-s) := by
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨h1, h2⟩ := mem_hand.1 hV
  refine mem_hand.2 ⟨mir_mem h1, ?_⟩
  rw [curl_mir, h2, map_smul, neg_mul, neg_smul]

theorem mir_inj : Function.Injective mir := fun V W h => by rw [← mir_mir V, h, mir_mir]

instance (l : ℕ) (s : ℝ) : FiniteDimensional ℝ (hand l s) := Submodule.finiteDimensional_of_le (inf_le_left : hand l s ≤ lightModes l)

theorem hand_finrank_le (l : ℕ) (s : ℝ) : Module.finrank ℝ (hand l s) ≤ Module.finrank ℝ (hand l (-s)) := by
  rw [(Submodule.equivMapOfInjective mir mir_inj (hand l s)).finrank_eq]
  exact Submodule.finrank_mono (hand_le l s)

/-- **`n² − 1` modes for each hand**, `n = l + 1`. -/
theorem light_count_hand (l : ℕ) : Module.finrank ℝ (hand l 1) = (l + 1) ^ 2 - 1 ∧ Module.finrank ℝ (hand l (-1)) = (l + 1) ^ 2 - 1 := by
  have hn : (l : ℝ) + 1 ≠ 0 := by positivity
  have a := hand_finrank_le l 1
  have b := hand_finrank_le l (-1)
  rw [neg_neg] at b
  have sup : hand l 1 ⊔ hand l (-1) = lightModes l := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun V hV => ?_
    have c := curl_curl hV
    have e : V = (2 : ℝ)⁻¹ • (V + ((l : ℝ) + 1)⁻¹ • curl V) + (2 : ℝ)⁻¹ • (V - ((l : ℝ) + 1)⁻¹ • curl V) := by module
    rw [e]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (mem_hand.2 ⟨add_mem hV (Submodule.smul_mem _ _ (curl_mem hV)), ?_⟩))
      (Submodule.smul_mem _ _ (mem_hand.2 ⟨sub_mem hV (Submodule.smul_mem _ _ (curl_mem hV)), ?_⟩))
    · rw [map_add, map_smul, c, smul_smul, smul_add, smul_smul, one_mul, mul_inv_cancel₀ hn, one_smul, show ((l : ℝ) + 1)⁻¹ * ((l : ℝ) + 1) ^ 2 = (l : ℝ) + 1 by field_simp, add_comm]
    · rw [map_sub, map_smul, c, smul_smul, smul_sub, smul_smul, show ((l : ℝ) + 1)⁻¹ * ((l : ℝ) + 1) ^ 2 = (l : ℝ) + 1 by field_simp,
        show -1 * ((l : ℝ) + 1) * ((l : ℝ) + 1)⁻¹ = -1 by field_simp]
      module
  have inf : hand l 1 ⊓ hand l (-1) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun V hV => ?_
    have h1 := (mem_hand.1 hV.1).2
    rw [(mem_hand.1 hV.2).2, ← sub_eq_zero, ← sub_smul] at h1
    refine (smul_eq_zero.1 h1).resolve_left ?_
    intro h; apply hn; linarith
  have h := Submodule.finrank_sup_add_finrank_inf_eq (hand l 1) (hand l (-1))
  rw [sup, inf, finrank_bot, light_count] at h
  omega

/-! ## 4. There are no other modes -/

theorem har_field_split {l : ℕ} {V : Fin 4 → Poly} (h : ∀ i, V i ∈ Har l) (hd : divg V = 0) :
    ∃ w ∈ lightModes l, ∃ f : Poly, V = w + fun i => pderiv i f := by
  obtain ⟨g1, g2, g3⟩ := grad_facts (radial_mem h hd)
  have hc : (l : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨V - ((l : ℝ) + 1)⁻¹ • fun i => pderiv i (radial V), mem_lightModes_iff.2 ⟨fun i => sub_mem (h i) (Submodule.smul_mem _ _ (g1 i)), ?_, ?_⟩, ((l : ℝ) + 1)⁻¹ • radial V, ?_⟩
  · rw [map_sub, map_smul, g3, smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, sub_self]
  · rw [map_sub, map_smul, g2, hd, smul_zero, sub_zero]
  · funext i; simp [Derivation.map_smul]

/-- A field of harmonics on the sphere: light, a gradient, and a part along the time. -/
theorem har_field_dense {l : ℕ} {V : Fin 4 → Poly} (h : ∀ i, V i ∈ Har l) :
    ∃ w ∈ lightModes l, ∃ f k : Poly, ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → ∀ i, eval x (V i) = eval x (w i) + eval x (pderiv i f) + x i * eval x k := by
  cases l with
  | zero =>
    obtain ⟨w, hw, f, e⟩ := har_field_split h (divg_zero fun i => (mem_har.1 (h i)).1)
    exact ⟨w, hw, f, 0, fun x _ i => by rw [e]; simp⟩
  | succ m =>
    have hp : divg V ∈ Har m := by rw [divg_apply]; exact Submodule.sum_mem _ fun i _ => har_pderiv (h i) i
    set p := divg V
    set c : ℝ := (((m : ℝ) + 2) ^ 2 / ((m : ℝ) + 1))⁻¹
    have hc : c * (((m : ℝ) + 2) ^ 2 / ((m : ℝ) + 1)) = 1 := inv_mul_cancel₀ (by positivity)
    have h1 : ∀ i, (V - c • lift m p) i ∈ Har (m + 1) := fun i => sub_mem (h i) (Submodule.smul_mem _ _ (lift_mem hp i))
    have h2 : divg (V - c • lift m p) = 0 := by
      rw [map_sub, map_smul, divg_lift hp, smul_eq_C_mul, ← mul_assoc, ← map_mul, hc, map_one, one_mul, sub_self]
    obtain ⟨w, hw, f, e⟩ := har_field_split h1 h2
    refine ⟨w, hw, f - (c * (1 / (2 * ((m : ℝ) + 1)))) • p, c • p, fun x hx i => ?_⟩
    have e2 : V i = w i + pderiv i f + c • lift m p i := by
      have := congrFun e i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at this
      rw [← this, sub_add_cancel]
    rw [e2, map_sub, Derivation.map_smul]
    simp only [lift, map_add, map_sub, map_mul, smul_eval, eval_X, eval_C, eval_rsq hx]
    ring

/-- **There is no other light on the sphere**: every polynomial vector field on the three-sphere is a sum of modes of light, a gradient and a field along the time. -/
theorem light_complete (V : Fin 4 → Poly) :
    ∃ w ∈ ⨆ l, lightModes l, ∃ f k : Poly, ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → ∀ i, eval x (V i) = eval x (w i) + eval x (pderiv i f) + x i * eval x k := by
  let P : (Fin 4 → Poly) → Prop := fun V => ∃ w ∈ ⨆ l, lightModes l, ∃ f k : Poly, ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → ∀ i, eval x (V i) = eval x (w i) + eval x (pderiv i f) + x i * eval x k
  have add : ∀ V W, P V → P W → P (V + W) := by
    rintro V W ⟨w, hw, f, k, h⟩ ⟨w', hw', f', k', h'⟩
    refine ⟨w + w', add_mem hw hw', f + f', k + k', fun x hx i => ?_⟩
    simp only [Pi.add_apply, map_add, h x hx i, h' x hx i]; ring
  have zero : P 0 := ⟨0, zero_mem _, 0, 0, fun x _ i => by simp⟩
  have one : ∀ (j : Fin 4) (q : Poly), q ∈ ⨆ l, Har l → P (Pi.single j q) := fun j q hq => by
    induction hq using Submodule.iSup_induction' with
    | mem l q hq =>
      obtain ⟨w, hw, f, k, h⟩ := har_field_dense (V := Pi.single j q) (l := l) fun i => by
        rcases eq_or_ne i j with rfl | hne
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hne]; exact zero_mem _
      exact ⟨w, Submodule.mem_iSup_of_mem l hw, f, k, h⟩
    | zero => rw [Pi.single_zero]; exact zero
    | add q r _ _ h1 h2 => rw [Pi.single_add]; exact add _ _ h1 h2
  choose q hq hs using fun i => har_dense (V i)
  have k : P (∑ j, Pi.single j (q j)) := Finset.sum_induction _ P add zero fun j _ => one j _ (hq j)
  rw [Finset.univ_sum_single] at k
  obtain ⟨w, hw, f, k, h⟩ := k
  exact ⟨w, hw, f, k, fun x hx i => by rw [hs i x hx, h x hx i]⟩

/-! ## 5. The lowest notes are Hopf's fibration -/

/-- The field `x ↦ M x`. -/
def linField (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : Poly := ∑ j, C (M i j) * X j

theorem pd_lin (M : Matrix (Fin 4) (Fin 4) ℝ) (i k : Fin 4) : pderiv k (linField M i) = C (M i k) := by
  simp only [linField, map_sum, pderiv_C_mul, pd_X, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The lowest light, `n = 2`**: `x ↦ M x` with `M` antisymmetric. -/
theorem hopf_light {M : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ i j, M i j = -M j i) : linField M ∈ lightModes 1 := by
  refine ⟨fun i => IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin 4) (M i j)).mul (isHomogeneous_X ℝ j), ?_, fun j => ?_⟩
  · have z : ∀ i, M i i = 0 := fun i => by linarith [h i i]
    rw [radial_apply]
    simp only [linField, Fin.sum_univ_four, z, map_zero, zero_mul]
    rw [h 1 0, h 2 0, h 3 0, h 2 1, h 3 1, h 3 2]
    simp only [map_neg]; ring
  · exact Finset.sum_eq_zero fun i _ => by rw [field, pd_lin, pd_lin, map_sub, pderiv_C, pderiv_C, sub_self]

/-- Its hand: `curl V = −2 V` when `M₀₁ = M₂₃`, `M₀₂ = M₃₁`, `M₀₃ = M₁₂`, and `2 V` with the opposite signs. -/
theorem hopf_hand {M : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ i j, M i j = -M j i) {s : ℝ} (h1 : M 2 3 = -(s * M 0 1)) (h2 : M 3 1 = -(s * M 0 2)) (h3 : M 1 2 = -(s * M 0 3)) (hs : s * s = 1) :
    curl (linField M) = (s * 2) • linField M := by
  have z : ∀ i, M i i = 0 := fun i => by linarith [h i i]
  have cs : (C s : Poly) * C s = 1 := by rw [← map_mul, hs, map_one]
  have h13 : M 1 3 = s * M 0 2 := by rw [h 1 3, h2, neg_neg]
  have fl : ∀ a b, field (linField M) a b = C (M b a) - C (M a b) := fun a b => by rw [field, pd_lin, pd_lin]
  funext i
  rw [Pi.smul_apply, smul_eq_C_mul]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl_0, curl_1, curl_2, curl_3, cyc, fl] <;>
    simp only [linField, Fin.sum_univ_four, z, map_zero, zero_mul, add_zero, zero_add] <;>
    simp only [h 1 0, h 2 0, h 3 0, h 2 1, h 3 2, h1, h2, h3, h13, map_neg, map_mul, map_ofNat]
  · ring
  · linear_combination (2 * C (M 0 3) * X 2 - 2 * C (M 0 2) * X 3) * cs
  · linear_combination (2 * C (M 0 1) * X 3 - 2 * C (M 0 3) * X 1) * cs
  · linear_combination (2 * C (M 0 2) * X 1 - 2 * C (M 0 1) * X 2) * cs

/-- **The lines of the lowest light are circles**: for `M² = −1` the curve `cos t · x + sin t · M x` follows the field, and closes after `2π`. -/
theorem hopf_circle {M : Matrix (Fin 4) (Fin 4) ℝ} (h : M * M = -1) (x : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos t • x + Real.sin t • M.mulVec x) (M.mulVec (Real.cos t • x + Real.sin t • M.mulVec x)) t ∧
      Real.cos (t + 2 * Real.pi) • x + Real.sin (t + 2 * Real.pi) • M.mulVec x = Real.cos t • x + Real.sin t • M.mulVec x := by
  refine ⟨?_, by rw [Real.cos_add_two_pi, Real.sin_add_two_pi]⟩
  have d := ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const (M.mulVec x))
  refine d.congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h, Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg, neg_smul, add_comm]

end RH.RadiationEntropy
