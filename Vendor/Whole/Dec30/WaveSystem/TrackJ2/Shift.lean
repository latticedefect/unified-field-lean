import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Structure
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeModel

/-!
# Wave system, Track J2, module 2: the ray's translation representation `ℓ²(ℤ)`, its shift, and the resonance profiles

## Hits used

* `Vendor/Whole/Dec24/GravityLaw/ManyPoints/FreeModel.lean`: **`Mom`** (`= lp (fun _ : ℤ => ℂ) 2`), **`mom_inner`**
  (`⟪u, v⟫ = Σ conj(u k) v k`), **`mom_norm_sq`** (`‖u‖² = Σ ‖u k‖²`), **`mom_mem`** (square-summable ⇒ in `ℓ²`).
* Module 1: `LaxPhillipsZ`.
* Mathlib: `lp.single`, `lp.inner_single_left`, `lp.inner_single_right`, `lp.ext`, `Equiv.tsum_eq`, `Equiv.summable_iff`,
  `Summable.of_nat_of_neg`, `summable_nat_add_iff`, `summable_geometric_of_lt_one`, `LinearIsometryEquiv.inner_map_eq_flip`.

## The space

On Serre's ray a free wave of the discrete wave equation `u(k, τ+1) + u(k, τ−1) = u(k+1, τ) + u(k−1, τ)` is `f(k − τ) + g(k + τ)`
(d'Alembert holds exactly on the lattice). A wave leaving along the ray is a profile `f : ℤ → ℂ` read at `k − τ`, and one step of
time moves it one site out: the right shift. So the ray's outgoing translation representation is `ℓ²(ℤ)` (`Mom`) with
* **`U`**: `(U f)(n) = f(n − 1)`, a linear isometry onto (`U_apply`, `U_symm_apply`);
* **`Dp`**: profiles supported in `n ≥ 0` (waves already out on the ray), closed (`Dp_closed`), `U Dp ⊆ Dp` (`U_Dp`);
* **`Hin`**: profiles supported in `n ≤ −1` (still to arrive); **`Dp_orth_eq`**: `Dpᗮ = Hin`; `U⁻¹ Hin ⊆ Hin` (`U_symm_Hin`).

## The resonance profiles

For `|λ| < 1`, **`geo λ`** is `e_λ(n) = λ^{−1−n}` on `n ≤ −1` and `0` on `n ≥ 0`: the profile of a wave that decays by `λ` each step
(the discrete `resL s₀ = 1_{u<0} e^{(s̄₀ − ½)u}` of Track G1). **`U_geo`**: `U e_λ = λ e_λ + δ₀`. **`pair λ f = ⟪e_λ, f⟫`**, and
**`pair_U_symm`**: on `Hin`, `pair λ (U⁻¹ f) = λ̄ · pair λ f`: on incoming profiles, `U⁻¹` is multiplication by the spectral variable
and the pairing with `e_λ` evaluates at `λ̄` (the Szegő kernel). `pair_delta`: `pair λ δ₋₁ = 1`.

What is not here: the scattering (module 3), the eigenvalue theorem (module 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open scoped InnerProductSpace ComplexConjugate
open RH.GravityLaw.ManyPoints (Mom mom_inner mom_norm_sq mom_mem)

theorem summable_sq (f : Mom) : Summable fun n => ‖f n‖ ^ 2 := by
  simpa using (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)

/-! ## The shift -/

/-- Translation by `k`: `(shiftBy k f)(n) = f(n − k)`. -/
def shiftBy (k : ℤ) (f : Mom) : Mom :=
  ⟨fun n => f (n - k), mom_mem ((Equiv.subRight k).summable_iff.2 (summable_sq f))⟩

theorem shiftBy_apply (k : ℤ) (f : Mom) (n : ℤ) : shiftBy k f n = f (n - k) := rfl

theorem norm_shiftBy (k : ℤ) (f : Mom) : ‖shiftBy k f‖ = ‖f‖ := by
  have h1 := mom_norm_sq (shiftBy k f)
  have h3 : ∑' n, ‖shiftBy k f n‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 :=
    (Equiv.subRight k).tsum_eq (fun m => ‖f m‖ ^ 2)
  rw [h3, ← mom_norm_sq f] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- **The wave group of the ray in its translation representation**: one step of time moves every profile one site out. -/
def U : Mom ≃ₗᵢ[ℂ] Mom where
  toFun := shiftBy 1
  invFun := shiftBy (-1)
  map_add' f g := lp.ext (funext fun n => by simp [shiftBy_apply])
  map_smul' c f := lp.ext (funext fun n => by simp [shiftBy_apply])
  left_inv f := lp.ext (funext fun n => by simp [shiftBy_apply])
  right_inv f := lp.ext (funext fun n => by simp [shiftBy_apply])
  norm_map' := norm_shiftBy 1

theorem U_apply (f : Mom) (n : ℤ) : U f n = f (n - 1) := rfl

theorem U_symm_apply (f : Mom) (n : ℤ) : U.symm f n = f (n + 1) := by
  show f (n - -1) = f (n + 1)
  rw [sub_neg_eq_add]

/-! ## The unit profiles -/

/-- `δ_n`. -/
def delta (n : ℤ) : Mom := lp.single 2 n 1

theorem delta_apply (n m : ℤ) : delta n m = if m = n then 1 else 0 := by
  simp [delta, lp.single_apply, Pi.single_apply]

theorem inner_delta (n : ℤ) (f : Mom) : ⟪delta n, f⟫_ℂ = f n := by
  simp [delta, lp.inner_single_left]

theorem inner_delta_right (n : ℤ) (f : Mom) : ⟪f, delta n⟫_ℂ = conj (f n) := by
  simp [delta, lp.inner_single_right]

/-! ## Outgoing and incoming profiles -/

/-- **Outgoing profiles**: supported in `n ≥ 0`. -/
def Dp : Submodule ℂ Mom where
  carrier := {f | ∀ n < 0, f n = 0}
  add_mem' {f g} hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' n _ := by simp
  smul_mem' c f hf n hn := by simp [hf n hn]

/-- **Incoming profiles**: supported in `n ≤ −1`. -/
def Hin : Submodule ℂ Mom where
  carrier := {f | ∀ n, 0 ≤ n → f n = 0}
  add_mem' {f g} hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' n _ := by simp
  smul_mem' c f hf n hn := by simp [hf n hn]

theorem mem_Dp {f : Mom} : f ∈ Dp ↔ ∀ n < 0, f n = 0 := Iff.rfl

theorem mem_Hin {f : Mom} : f ∈ Hin ↔ ∀ n, 0 ≤ n → f n = 0 := Iff.rfl

theorem Dp_closed : IsClosed (Dp : Set Mom) := by
  have h : (Dp : Set Mom) = ⋂ n ∈ {n : ℤ | n < 0}, {f : Mom | ⟪delta n, f⟫_ℂ = 0} := by
    ext f
    simp only [SetLike.mem_coe, mem_Dp, Set.mem_iInter, Set.mem_ofPred_eq, inner_delta]
  rw [h]
  exact isClosed_biInter fun n _ => isClosed_eq (continuous_const.inner continuous_id) continuous_const

theorem Hin_le_Dp_orth : Hin ≤ Dpᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro d hd
  rw [mom_inner]
  have h : ∀ n, conj (d n) * x n = 0 := fun n => by
    rcases lt_or_ge n 0 with h | h
    · rw [hd n h]; simp
    · rw [hx n h, mul_zero]
  simp [h]

theorem Dp_orth_le_Hin : Dpᗮ ≤ Hin := by
  intro x hx n hn
  have hd : delta n ∈ Dp := fun m hm => by rw [delta_apply, if_neg (by omega)]
  have h := Submodule.inner_right_of_mem_orthogonal hd hx
  rwa [inner_delta] at h

/-- **`Dpᗮ = Hin`**: a profile orthogonal to every outgoing one has not arrived yet. -/
theorem Dp_orth_eq : Dpᗮ = Hin := le_antisymm Dp_orth_le_Hin Hin_le_Dp_orth

theorem U_Dp {f : Mom} (hf : f ∈ Dp) : U f ∈ Dp := fun n hn => by
  rw [U_apply]; exact hf _ (by omega)

theorem U_symm_Hin {f : Mom} (hf : f ∈ Hin) : U.symm f ∈ Hin := fun n hn => by
  rw [U_symm_apply]; exact hf _ (by omega)

theorem delta_zero_mem_Dp : delta 0 ∈ Dp := fun m hm => by rw [delta_apply, if_neg (by omega)]

theorem delta_neg_one_mem_Hin : delta (-1) ∈ Hin := fun m hm => by rw [delta_apply, if_neg (by omega)]

/-! ## The resonance profiles `e_λ` -/

/-- `e_λ(n) = λ^{−1−n}` for `n ≤ −1`, `0` for `n ≥ 0`. -/
def geoFun (lam : ℂ) (n : ℤ) : ℂ := if n < 0 then lam ^ (-1 - n).toNat else 0

theorem geoFun_neg (lam : ℂ) (j : ℕ) : geoFun lam (-1 - j) = lam ^ j := by
  rw [geoFun, if_pos (by omega)]
  congr 1
  omega

theorem geoFun_nonneg (lam : ℂ) {n : ℤ} (hn : 0 ≤ n) : geoFun lam n = 0 := by
  rw [geoFun, if_neg (by omega)]

theorem summable_geoFun {lam : ℂ} (h : ‖lam‖ < 1) : Summable fun n => ‖geoFun lam n‖ ^ 2 := by
  apply Summable.of_nat_of_neg
  · have : (fun n : ℕ => ‖geoFun lam n‖ ^ 2) = fun _ => 0 := by
      funext n; rw [geoFun_nonneg lam (by omega)]; simp
    rw [this]; exact summable_zero
  · rw [← summable_nat_add_iff 1]
    have : (fun n : ℕ => ‖geoFun lam (-((n + 1 : ℕ) : ℤ))‖ ^ 2) = fun n => (‖lam‖ ^ 2) ^ n := by
      funext n
      have e : -((n + 1 : ℕ) : ℤ) = -1 - (n : ℤ) := by push_cast; ring
      rw [e, geoFun_neg, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [this]
    exact summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg lam])

/-- **The resonance profile** `e_λ ∈ ℓ²(ℤ)`, `|λ| < 1`. -/
def geo (lam : ℂ) (h : ‖lam‖ < 1) : Mom := ⟨geoFun lam, mom_mem (summable_geoFun h)⟩

variable {lam : ℂ} (h : ‖lam‖ < 1)

theorem geo_apply (n : ℤ) : geo lam h n = geoFun lam n := rfl

theorem geo_neg (j : ℕ) : geo lam h (-1 - j) = lam ^ j := geoFun_neg lam j

theorem geo_mem_Hin : geo lam h ∈ Hin := fun _ hn => geoFun_nonneg lam hn

theorem geo_ne_zero : geo lam h ≠ 0 := by
  intro h0
  have := congrArg (fun f : Mom => f (-1)) h0
  simp only at this
  have e := geo_neg h 0
  simp only [Nat.cast_zero, sub_zero, pow_zero] at e
  rw [e] at this
  simp at this

/-- **`U e_λ = λ e_λ + δ₀`**: the profile decays by `λ` each step, and what reaches the end of the ray leaves at `n = 0`. -/
theorem U_geo : U (geo lam h) = lam • geo lam h + delta 0 := by
  refine lp.ext (funext fun n => ?_)
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, U_apply, geo_apply, delta_apply]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -1 - j := ⟨(-1 - n).toNat, by omega⟩
    have e : -1 - (j : ℤ) - 1 = -1 - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, geoFun_neg, geoFun_neg, if_neg (by omega), add_zero, pow_succ, mul_comm]
  · have e : (0 : ℤ) - 1 = -1 - ((0 : ℕ) : ℤ) := by norm_num
    rw [e, geoFun_neg, geoFun_nonneg lam le_rfl, if_pos rfl]
    simp
  · rw [geoFun_nonneg lam (by omega), geoFun_nonneg lam hn.le, if_neg (by omega)]
    simp

/-! ## The pairing with `e_λ` -/

/-- `pair λ f = ⟪e_λ, f⟫ = Σ_{j ≥ 0} λ̄ʲ f(−1−j)`. -/
def pair (f : Mom) : ℂ := ⟪geo lam h, f⟫_ℂ

theorem pair_add (f g : Mom) : pair h (f + g) = pair h f + pair h g := inner_add_right _ _ _

theorem pair_smul (c : ℂ) (f : Mom) : pair h (c • f) = c * pair h f := inner_smul_right _ _ _

theorem pair_sub (f g : Mom) : pair h (f - g) = pair h f - pair h g := inner_sub_right _ _ _

/-- **On incoming profiles `U⁻¹` is multiplication by `λ̄` under the pairing with `e_λ`.** -/
theorem pair_U_symm {f : Mom} (hf : f ∈ Hin) : pair h (U.symm f) = conj lam * pair h f := by
  unfold pair
  rw [← U.inner_map_eq_flip, U_geo, inner_add_left, inner_smul_left, inner_delta, hf 0 le_rfl, add_zero]

theorem pair_delta : pair h (delta (-1)) = 1 := by
  unfold pair
  rw [inner_delta_right, geo_apply]
  have e := geoFun_neg lam 0
  simp only [Nat.cast_zero, sub_zero, pow_zero] at e
  rw [e, map_one]

end RH.WaveSystem.TrackJ2
