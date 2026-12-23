import Vendor.Whole.Dec23.RotorLeeYang.SU2Haar
import Vendor.Whole.Dec23.TransferOperator.SliceKernel

/-!
# The Lee–Yang theorem and the decay of correlations for spins in `SU(2)`

Spins `U_x ∈ SU(2)` on a finite set, with product Haar measure `sunHaar 2`, are coupled by `J x y · ½ Re tr (U_x U_y⁻¹)`, `J ≥ 0`.

* `su2_leeYang`: in a field `z c_x · ½ Re tr (U_x E⁻¹)`, `c ≥ 0`, `E ∈ SU(2)`, every zero of the partition function has `Re z = 0`;
* `su2_decay`: in the uniform field `z · ½ Re tr U_x`, `Re z > 0`, the truncated correlation of `½ Re tr (U_x A⁻¹)` and
  `½ Re tr (U_y B⁻¹)` decays exponentially in the distance of `x` and `y`, uniformly in `A`, `B ∈ SU(2)` and in the finite set;
* `hecke_su2_zeros`, `hecke_su2_decay`: the same on the classes of a genus coupled by a Hecke operator, at one rate for every genus of a
  fixed degree;
* `plaquette_zeros`: the one-plaquette integral `∫ exp (z · ½ Re tr U) dU` of `SU(2)` lattice gauge theory, `YMCentre.Toy2D.Zβ` at real
  `z`, has only imaginary zeros;
* `slices_leeYang`: the plaquettes of the 4D Wilson action between consecutive time slices, with time links equal to one, are such a
  ferromagnet on the spatial links, so in a uniform field on the links every zero has `Re z = 0`.

Why it is here: it is the join of the rotor theorems, and through them of the Hecke operators, to the gauge group and measure of the
lattice Yang–Mills files. The spatial plaquettes couple four links and are not of this form.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MeasureTheory StatementsV3 RH.HeckeLeeYang
open YMCentre.Compactified (halfReTr)

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The model -/

/-- The energy of the pairs: `½ ∑_{x ≠ y} J x y · ½ Re tr (U_x U_y⁻¹)`. -/
noncomputable def su2Pair (J : V → V → ℝ) (U : V → SUN 2) : ℝ := ∑ x, ∑ y, if x = y then 0 else J x y / 2 * halfReTr (U x * (U y)⁻¹)

/-- The partition function in the field `h x · ½ Re tr (U_x E⁻¹)`. -/
noncomputable def su2Z (J : V → V → ℝ) (h : V → ℂ) (E : SUN 2) : ℂ :=
  ∫ U, Complex.exp (su2Pair J U + ∑ x, h x * halfReTr (U x * E⁻¹)) ∂su2Haar V

theorem continuous_halfReTr_mul (A : SUN 2) (x : V) : Continuous fun U : V → SUN 2 => halfReTr (U x * A) :=
  YMCentre.Toy2D.continuous_halfReTr.comp ((continuous_apply x).mul continuous_const)

theorem continuous_su2Pair (J : V → V → ℝ) : Continuous (su2Pair J) := by
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
  by_cases hxy : x = y
  · simp only [if_pos hxy]; exact continuous_const
  · simp only [if_neg hxy]
    exact continuous_const.mul (YMCentre.Toy2D.continuous_halfReTr.comp ((continuous_apply x).mul (continuous_apply y).inv))

theorem su2Pair_toSU (J : V → V → ℝ) (s : V → Rotor 2) : su2Pair J (fun x => toSU (s x)) = pairE J s := by
  simp only [su2Pair, pairE, halfReTr_toSU]

/-- The rotor partition function in a real direction, by components. -/
theorem rotorZ_dir {m : ℕ} (J : V → V → ℝ) (h : V → ℂ) (e : Rotor m) :
    rotorZ J (fun x j => h x * ((comp j e : ℝ) : ℂ)) = ∫ s : V → Rotor m, Complex.exp (pairE J s + ∑ x, h x * dotR (s x) e) ∂spins V m := by
  unfold rotorZ
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  congr 2
  · rw [pairE, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [if_neg hxy, spin_dot]; push_cast; ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [dotR, dotProduct, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [spin, comp]; push_cast; ring

/-- The `SU(2)` partition function is the partition function of rotors with four components. -/
theorem su2Z_eq (J : V → V → ℝ) (h : V → ℂ) (e : Rotor 2) : su2Z J h (toSU e) = rotorZ J fun x j => h x * ((comp j e : ℝ) : ℂ) := by
  have hc : Continuous fun U : V → SUN 2 => Complex.exp (su2Pair J U + ∑ x, h x * halfReTr (U x * (toSU e)⁻¹)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_su2Pair J)).add (continuous_finset_sum _ fun x _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_halfReTr_mul _ x))))
  rw [su2Z, integral_toSU hc, rotorZ_dir]
  simp only [su2Pair_toSU, halfReTr_toSU]

/-- **The Lee–Yang theorem for spins in `SU(2)`.** -/
theorem su2_leeYang {J : V → V → ℝ} (hJs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) {c : V → ℝ} (hc : ∀ x, 0 ≤ c x) (E : SUN 2) {z : ℂ}
    (h0 : su2Z J (fun x => z * c x) E = 0) : z.re = 0 := by
  obtain ⟨e, rfl⟩ := toSU_surjective E
  rw [su2Z_eq] at h0
  exact leeYangRotors 2 V J hJs hJ c hc e (mem_sphere_zero_iff_norm.1 e.2) z h0

/-! ## The truncated correlations -/

/-- The mean of `F` in the uniform field `z · ½ Re tr U_x`. -/
noncomputable def su2M (J : V → V → ℝ) (z : ℂ) (F : (V → SUN 2) → ℂ) : ℂ :=
  (∫ U, F U * Complex.exp (su2Pair J U + z * ∑ v, (halfReTr (U v) : ℂ)) ∂su2Haar V)
    / ∫ U, Complex.exp (su2Pair J U + z * ∑ v, (halfReTr (U v) : ℂ)) ∂su2Haar V

/-- The truncated correlation of `½ Re tr (U_x A⁻¹)` and `½ Re tr (U_y B⁻¹)`. -/
noncomputable def su2Cov (J : V → V → ℝ) (z : ℂ) (x y : V) (A B : SUN 2) : ℂ :=
  su2M J z (fun U => (halfReTr (U x * A⁻¹) : ℂ) * halfReTr (U y * B⁻¹))
    - su2M J z (fun U => (halfReTr (U x * A⁻¹) : ℂ)) * su2M J z fun U => (halfReTr (U y * B⁻¹) : ℂ)

theorem su2M_eq (J : V → V → ℝ) (y : V) (j : Fin 4) (z : ℂ) {F : (V → SUN 2) → ℂ} (hF : Continuous F) :
    su2M J z F = uI (m := 2) J y j (fun s => F fun x => toSU (s x)) z 0 / uZ (m := 2) J y j z 0 := by
  have hE : Continuous fun U : V → SUN 2 => Complex.exp (su2Pair J U + z * ∑ v, (halfReTr (U v) : ℂ)) := by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_su2Pair J)).add (continuous_const.mul
      (continuous_finset_sum _ fun v _ => Complex.continuous_ofReal.comp ?_)))
    exact YMCentre.Toy2D.continuous_halfReTr.comp (continuous_apply v)
  have he : ∀ s : V → Rotor 2, uniE J y j z 0 s = pairE J s + z * ∑ v, (comp 0 (s v) : ℂ) := fun s => by rw [uniE]; ring
  rw [su2M, integral_toSU (f := fun U => F U * Complex.exp (su2Pair J U + z * ∑ v, (halfReTr (U v) : ℂ))) (hF.mul hE), integral_toSU hE]
  simp only [uZ, uI, he, su2Pair_toSU, halfReTr_toSU_one, one_mul]

/-- The covariance of two functions of the rotors in the uniform field. -/
noncomputable def uCov {m : ℕ} (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (z : ℂ) (f g : (V → Rotor m) → ℂ) : ℂ :=
  uI J y j (fun s => f s * g s) z 0 / uZ (m := m) J y j z 0 - uI J y j f z 0 / uZ (m := m) J y j z 0 * (uI J y j g z 0 / uZ (m := m) J y j z 0)

theorem uI_sum {m : ℕ} (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (z : ℂ) {ι : Type*} (S : Finset ι) (a : ι → ℂ) {f : ι → (V → Rotor m) → ℂ}
    (hf : ∀ i, Continuous (f i)) : uI J y j (fun s => ∑ i ∈ S, a i * f i s) z 0 = ∑ i ∈ S, a i * uI J y j (f i) z 0 := by
  have hE : Continuous fun s : V → Rotor m => Complex.exp (uniE J y j z 0 s) :=
    Complex.continuous_exp.comp (continuous_uniE J y j continuous_const continuous_const continuous_id)
  unfold uI
  simp only [Finset.sum_mul, mul_assoc]
  have hi : ∀ i, Integrable (fun s : V → Rotor m => a i * (f i s * Complex.exp (uniE J y j z 0 s))) (spins V m) := fun i =>
    integrable_spins (continuous_const.mul ((hf i).mul hE))
  rw [integral_finset_sum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- The covariance is bilinear. -/
theorem uCov_sum {m : ℕ} (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (z : ℂ) {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ)
    {f : ι → (V → Rotor m) → ℂ} {g : κ → (V → Rotor m) → ℂ} (hf : ∀ i, Continuous (f i)) (hg : ∀ k, Continuous (g k)) :
    uCov J y j z (fun s => ∑ i, a i * f i s) (fun s => ∑ k, b k * g k s) = ∑ i, ∑ k, a i * b k * uCov J y j z (f i) (g k) := by
  have h1 : uI J y j (fun s => (∑ i, a i * f i s) * ∑ k, b k * g k s) z 0 = ∑ i, ∑ k, a i * b k * uI J y j (fun s => f i s * g k s) z 0 := by
    have e : (fun s : V → Rotor m => (∑ i, a i * f i s) * ∑ k, b k * g k s) = fun s => ∑ p : ι × κ, (a p.1 * b p.2) * (f p.1 s * g p.2 s) := by
      funext s
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, uI_sum J y j z Finset.univ (fun p : ι × κ => a p.1 * b p.2) (f := fun p s => f p.1 s * g p.2 s) (fun p => (hf p.1).mul (hg p.2)), Fintype.sum_prod_type]
  rw [uCov, h1, uI_sum J y j z Finset.univ a hf, uI_sum J y j z Finset.univ b hg]
  simp only [uCov, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- The covariance of two components is the truncated correlation of `RotorDecay`. -/
theorem uCov_comp {m : ℕ} {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (x y : V) (i j j' : Fin (m + 2)) {z : ℂ} (hz : 0 < z.re) :
    uCov J y j' z (fun s : V → Rotor m => (comp i (s x) : ℂ)) (fun s => (comp j (s y) : ℂ)) = ddlogZ J (fun _ k => if k = 0 then z else 0) x i y j := by
  have hZ : uZ (m := m) J y j z 0 ≠ 0 := uZ_ne_zero hJ y j (by simpa using hz)
  have he : ∀ s : V → Rotor m, uniE J y j' z 0 s = uniE J y j z 0 s := fun s => by simp only [uniE, zero_mul]
  have e1 : ∀ f : (V → Rotor m) → ℂ, uI J y j' f z 0 = uI J y j f z 0 := fun f => by simp only [uI, he]
  have e2 : uZ (m := m) J y j' z 0 = uZ (m := m) J y j z 0 := e1 _
  rw [ddlogZ_eq, deriv_cM x y i j hZ, uCov, e1, e1, e1, e2]
  field_simp

theorem halfReTr_expand (a t : Rotor 2) : halfReTr (toSU t * (toSU a)⁻¹) = ∑ i, comp i a * comp i t := by
  rw [halfReTr_toSU, dotR]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Exponential decay of the truncated correlations of spins in `SU(2)`**, uniformly in the finite set and in the two observables. -/
theorem su2_decay (K : ℝ) {C : Set ℂ} (hC : IsCompact C) (hCpos : C ⊆ {z | 0 < z.re}) :
    ∃ A₀ μ : ℝ, 0 < A₀ ∧ 0 < μ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (J : V → V → ℝ), (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) →
      (∀ x, ∑ y ∈ Finset.univ.erase x, J x y ≤ K) → ∀ z ∈ C, ∀ (x y : V) (A B : SUN 2) (d : ℕ),
        (d : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < J x y).edist x y → ‖su2Cov J z x y A B‖ ≤ A₀ * Real.exp (-μ * d) := by
  obtain ⟨A₀, μ, hA₀, hμ, h⟩ := rotorDecay 2 K C hC hCpos
  refine ⟨16 * A₀, μ, by positivity, hμ, fun V _ _ J hJs hJ hK z hz x y A B d hd => ?_⟩
  obtain ⟨a, rfl⟩ := toSU_surjective A
  obtain ⟨b, rfl⟩ := toSU_surjective B
  have hcA : ∀ (E : SUN 2) (v : V), Continuous fun U : V → SUN 2 => (halfReTr (U v * E⁻¹) : ℂ) := fun E v =>
    Complex.continuous_ofReal.comp (continuous_halfReTr_mul _ v)
  have hexp : ∀ (e : Rotor 2) (v : V), (fun s : V → Rotor 2 => ((halfReTr (toSU (s v) * (toSU e)⁻¹) : ℝ) : ℂ))
      = fun s => ∑ i, ((comp i e : ℝ) : ℂ) * (comp i (s v) : ℂ) := fun e v => by
    funext s; rw [halfReTr_expand]; push_cast; rfl
  have hprod : (fun s : V → Rotor 2 => ((halfReTr (toSU (s x) * (toSU a)⁻¹) : ℝ) : ℂ) * ((halfReTr (toSU (s y) * (toSU b)⁻¹) : ℝ) : ℂ))
      = fun s => (∑ i, ((comp i a : ℝ) : ℂ) * (comp i (s x) : ℂ)) * ∑ k, ((comp k b : ℝ) : ℂ) * (comp k (s y) : ℂ) := by
    funext s; rw [congrFun (hexp a x) s, congrFun (hexp b y) s]
  have key : su2Cov J z x y (toSU a) (toSU b) = ∑ i, ∑ k, ((comp i a : ℝ) : ℂ) * ((comp k b : ℝ) : ℂ) * ddlogZ (m := 2) J (fun _ k => if k = 0 then z else 0) x i y k := by
    rw [su2Cov, su2M_eq J y 0 z (F := fun U => (halfReTr (U x * (toSU a)⁻¹) : ℂ) * halfReTr (U y * (toSU b)⁻¹)) ((hcA (toSU a) x).mul (hcA (toSU b) y)),
      su2M_eq J y 0 z (hcA (toSU a) x), su2M_eq J y 0 z (hcA (toSU b) y), hprod, hexp, hexp]
    have h1 := uCov_sum (m := 2) J y 0 z (fun i => ((comp i a : ℝ) : ℂ)) (fun k => ((comp k b : ℝ) : ℂ)) (fun i => continuous_comp_at i x)
      (fun k => continuous_comp_at k y)
    rw [uCov] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [uCov_comp hJ x y i k 0 (hCpos hz)]
  rw [key]
  have hterm : ∀ i k : Fin (2 + 2), ‖((comp i a : ℝ) : ℂ) * ((comp k b : ℝ) : ℂ) * ddlogZ (m := 2) J (fun _ k => if k = 0 then z else 0) x i y k‖
      ≤ A₀ * Real.exp (-μ * d) := by
    intro i k
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := h V J hJs hJ hK z hz x y i k d hd
    calc _ ≤ 1 * 1 * (A₀ * Real.exp (-μ * d)) :=
          mul_le_mul (mul_le_mul (abs_comp_le _ _) (abs_comp_le _ _) (abs_nonneg _) zero_le_one) h1 (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  calc _ ≤ ∑ i : Fin (2 + 2), ∑ k : Fin (2 + 2), A₀ * Real.exp (-μ * d) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hterm i k))
    _ = 16 * A₀ * Real.exp (-μ * d) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-! ## The classes of a genus -/

/-- **`SU(2)` spins on the classes of a genus, coupled by a Hecke operator**: every zero in a uniform field has `Re z = 0`. -/
theorem hecke_su2_zeros {n : ℕ} {w : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hB : ∀ i j, 0 ≤ B i j)
    (hrec : ∀ i j, w i * B i j = w j * B j i) {β : ℝ} (hβ : 0 ≤ β) (E : SUN 2) {z : ℂ}
    (h0 : su2Z (fun i j => β * flux w B i j) (fun _ => z) E = 0) : z.re = 0 :=
  su2_leeYang (fun i j => by rw [flux_symm hrec i j]) (fun i j => mul_nonneg hβ (flux_nonneg hw hB i j)) (c := fun _ => 1) (fun _ => zero_le_one) E
    (by simpa using h0)

/-- **One decay rate for `SU(2)` spins on the classes of every genus**, at a fixed degree. -/
theorem hecke_su2_decay {β : ℝ} (hβ : 0 ≤ β) (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ∃ A₀ μ : ℝ, 0 < A₀ ∧ 0 < μ ∧ ∀ (n : ℕ) (w : Fin n → ℝ) (B : Fin n → Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → (∀ i j, 0 ≤ B i j) →
      (∀ i j, w i * B i j = w j * B j i) → (∀ i, ∑ j, B i j ≤ N) → ∀ (x y : Fin n) (A A' : SUN 2) (d : ℕ),
        (d : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < β * flux w B x y).edist x y →
          ‖su2Cov (fun x y => β * flux w B x y) z x y A A'‖ ≤ A₀ * Real.exp (-μ * d) := by
  obtain ⟨A₀, μ, hA, hμ, h⟩ := su2_decay (β * N) (C := {z}) isCompact_singleton (by simpa using hz)
  exact ⟨A₀, μ, hA, hμ, fun n w B hw hw1 hB hrec hN x y A A' d hd =>
    h (Fin n) _ (fun i j => by rw [flux_symm hrec i j]) (fun i j => mul_nonneg hβ (flux_nonneg hw hB i j)) (flux_row_le hw hw1 hB hN hβ) z rfl x y A A' d hd⟩

/-! ## The lattice gauge theory -/

/-- **The one-plaquette integral of `SU(2)` has only imaginary zeros.** -/
theorem plaquette_zeros {z : ℂ} (h0 : ∫ U : SUN 2, Complex.exp (z * halfReTr U) ∂sunHaar 2 = 0) : z.re = 0 := by
  have hmp := measurePreserving_funUnique (sunHaar 2) Unit
  have h1 : su2Z (V := Unit) (fun _ _ => 0) (fun _ => z * ((1 : ℝ) : ℂ)) 1 = ∫ U : SUN 2, Complex.exp (z * halfReTr U) ∂sunHaar 2 := by
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    unfold su2Z
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp [su2Pair, MeasurableEquiv.funUnique]
  exact su2_leeYang (V := Unit) (fun _ _ => rfl) (fun _ _ => le_rfl) (c := fun _ => 1) (fun _ => zero_le_one) 1 (h1.trans h0)

/-- At real `β` that integral is the one-plaquette partition function. -/
theorem plaquette_real (β : ℝ) : ∫ U : SUN 2, Complex.exp ((β : ℂ) * halfReTr U) ∂sunHaar 2 = ((YMCentre.Toy2D.Zβ β : ℝ) : ℂ) := by
  unfold YMCentre.Toy2D.Zβ YMCentre.Toy2D.plaqWeight
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by push_cast; rfl)

section Slices

open RH.TransferOperator

variable {L T : ℕ} [NeZero L]

/-- The spatial links of `T + 1` time slices. -/
abbrev Links (L T : ℕ) : Type := Fin (T + 1) × (SliceSite L × Fin 3)

/-- The slice at time `t`. -/
def sliceAt (U : Links L T → SUN 2) (t : Fin (T + 1)) : SliceConfig 2 L := fun x i => U (t, (x, i))

/-- The coupling `β` between the same link at consecutive times. -/
def timeJ (β : ℝ) (a b : Links L T) : ℝ := if a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) then β else 0

theorem plaq_eq (g : SUN 2) : plaq 2 g = 1 - halfReTr g := by simp [plaq, halfReTr]

/-- **With time links equal to one, the plaquettes between consecutive slices are a ferromagnet of `SU(2)` spins on the spatial links.** -/
theorem timeAction_eq (β : ℝ) (U : Links L T → SUN 2) :
    -β * ∑ t : Fin T, timeAction (sliceAt U t.castSucc) (fun _ => 1) (sliceAt U t.succ)
      = su2Pair (timeJ β) U - β * (T * (Fintype.card (SliceSite L) * 3)) := by
  have hsymm : ∀ A B : SUN 2, halfReTr (A * B⁻¹) = halfReTr (B * A⁻¹) := by
    intro A B
    obtain ⟨a, rfl⟩ := toSU_surjective A
    obtain ⟨b, rfl⟩ := toSU_surjective B
    rw [halfReTr_toSU, halfReTr_toSU, dotR_comm]
  -- the time plaquettes
  have h1 : ∀ t : Fin T, timeAction (sliceAt U t.castSucc) (fun _ => 1) (sliceAt U t.succ)
      = Fintype.card (SliceSite L) * 3 - ∑ l : SliceSite L × Fin 3, halfReTr (U (t.succ, l) * (U (t.castSucc, l))⁻¹) := by
    intro t
    rw [Fintype.sum_prod_type]
    simp only [timeAction, timePlaquette, plaq_eq, one_mul, inv_one, mul_one, sliceAt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  -- the pairs, by the order of the two times
  let g : Fin (T + 1) → Fin (T + 1) → ℝ := fun t t' => ∑ l : SliceSite L × Fin 3, halfReTr (U (t, l) * (U (t', l))⁻¹)
  have hg : ∀ t t', g t t' = g t' t := fun t t' => Finset.sum_congr rfl fun l _ => hsymm _ _
  have h2 : su2Pair (timeJ β) U = ∑ t, ∑ t', (if t.val + 1 = t'.val ∨ t'.val + 1 = t.val then β / 2 * g t t' else 0) := by
    rw [su2Pair, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h3 : ∀ l : SliceSite L × Fin 3, (∑ b : Links L T, if (t, l) = b then 0 else timeJ β (t, l) b / 2 * halfReTr (U (t, l) * (U b)⁻¹))
        = ∑ t', (if t.val + 1 = t'.val ∨ t'.val + 1 = t.val then β / 2 * halfReTr (U (t, l) * (U (t', l))⁻¹) else 0) := by
      intro l
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Finset.sum_eq_single l]
      · by_cases h : t.val + 1 = t'.val ∨ t'.val + 1 = t.val
        · have hne : ((t, l) : Links L T) ≠ (t', l) := fun he => by
            have : t = t' := congrArg Prod.fst he
            subst this; omega
          simp only [timeJ, if_neg hne, true_and, if_pos h]
        · simp only [timeJ, true_and, if_neg h, zero_div, zero_mul, ite_self]
      · intro l' _ hl
        have : ¬ (l = l') := fun h => hl h.symm
        simp [timeJ, this]
      · simp
    rw [Finset.sum_congr rfl fun l _ => h3 l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    by_cases h : t.val + 1 = t'.val ∨ t'.val + 1 = t.val
    · simp only [if_pos h, g, Finset.mul_sum]
    · simp only [if_neg h, Finset.sum_const_zero]
  have h4 : ∀ G : Fin (T + 1) → Fin (T + 1) → ℝ, ∑ t, ∑ t', (if t.val + 1 = t'.val then G t t' else 0) = ∑ t : Fin T, G t.castSucc t.succ := by
    intro G
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ t' : Fin (T + 1), (if (Fin.last T).val + 1 = t'.val then G (Fin.last T) t' else 0) = 0 :=
      Finset.sum_eq_zero fun t' _ => if_neg (by have := t'.2; simp only [Fin.val_last]; omega)
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.succ]
    · simp
    · intro t' _ ht; exact if_neg fun h => ht (Fin.ext (by simp at h ⊢; omega))
    · simp
  have h5 : su2Pair (timeJ β) U = β * ∑ t : Fin T, g t.succ t.castSucc := by
    have h6 : ∀ t t' : Fin (T + 1), (if t.val + 1 = t'.val ∨ t'.val + 1 = t.val then β / 2 * g t t' else 0)
        = (if t.val + 1 = t'.val then β / 2 * g t t' else 0) + (if t'.val + 1 = t.val then β / 2 * g t t' else 0) := by
      intro t t'
      by_cases ha : t.val + 1 = t'.val
      · have hb : ¬ (t'.val + 1 = t.val) := by omega
        simp [ha, hb]
      · simp [ha]
    rw [h2]
    simp only [h6, Finset.sum_add_distrib]
    rw [h4 fun t t' => β / 2 * g t t', Finset.sum_comm, h4 fun t' t => β / 2 * g t t', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [hg t.castSucc t.succ]; ring
  rw [h5]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [g]; ring

/-- **Lee–Yang for the time plaquettes of the 4D Wilson action** of `SU(2)` with time links equal to one: in a uniform field on the spatial
links of any number of slices, for every `β ≥ 0` and every side `L`, every zero has `Re z = 0`. -/
theorem slices_leeYang {β : ℝ} (hβ : 0 ≤ β) {z : ℂ}
    (h0 : ∫ U : Links L T → SUN 2, Complex.exp (((-β * ∑ t : Fin T, timeAction (sliceAt U t.castSucc) (fun _ => 1) (sliceAt U t.succ) : ℝ) : ℂ)
      + z * ∑ l, (halfReTr (U l) : ℂ)) ∂su2Haar (Links L T) = 0) : z.re = 0 := by
  classical
  have hs : ∀ a b : Links L T, timeJ β a b = timeJ β b a := fun a b => by
    unfold timeJ
    congr 1
    exact propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have hn : ∀ a b : Links L T, 0 ≤ timeJ β a b := fun a b => by unfold timeJ; split_ifs <;> [exact hβ; exact le_rfl]
  refine su2_leeYang hs hn (c := fun _ => 1) (fun _ => zero_le_one) 1 ?_
  have h1 : ∀ U : Links L T → SUN 2, Complex.exp (((-β * ∑ t : Fin T, timeAction (sliceAt U t.castSucc) (fun _ => 1) (sliceAt U t.succ) : ℝ) : ℂ)
      + z * ∑ l, (halfReTr (U l) : ℂ)) = Complex.exp (-((β * (T * (Fintype.card (SliceSite L) * 3)) : ℝ) : ℂ))
        * Complex.exp (su2Pair (timeJ β) U + ∑ l, z * ((1 : ℝ) : ℂ) * halfReTr (U l * 1⁻¹)) := by
    intro U
    rw [timeAction_eq, ← Complex.exp_add]
    congr 1
    simp only [inv_one, mul_one, Complex.ofReal_one, ← Finset.mul_sum]
    push_cast; ring
  simp only [h1] at h0
  rw [integral_const_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Complex.exp_ne_zero _)

end Slices

end RH.RotorLeeYang
