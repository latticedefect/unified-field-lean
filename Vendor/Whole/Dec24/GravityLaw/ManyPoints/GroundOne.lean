import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Modulus
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.MinPrinciple
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.StateSymmetry

/-!
# States of lowest energy, and the lowest state of one point of space

`IsGround T N ε x`: `x` is in the form domain and is an eigenvector of the energy form at coupling `ε` for its lowest
eigenvalue `lamN T N 0 ε`.

* `isGround_iff_ham`: this says that `x` is in the domain of the Hamiltonian and `ham x = λ_0 x`.
* `isGround_of_le`: a vector whose energy is at most `λ_0 ‖x‖²` is such a state.
* `IsGround.abs`, `IsGround.conj`: so are its modulus and its conjugate.
* `lowest_wave`: among the Hecke waves of a basis exactly one has the lowest eigenvalue, and it has no zero in the open
  table.
* `ground_zero`: at zero coupling the lowest state of `N` points is the product of `N` copies of this wave, and it is the
  only one.

On the proof path: the uniqueness of the vacuum of the uncoupled points, from which that of the coupled ones follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal NNReal ComplexConjugate Real InnerProductSpace

/-! ## 1. States of lowest energy -/

section ground

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)

theorem qsmul_right (c : ℂ) (u v : QN N) : ⟪u, c • v⟫_ℂ = c * ⟪u, v⟫_ℂ := inner_smul_right u v c

theorem qsmul_left (c : ℂ) (u v : QN N) : ⟪c • u, v⟫_ℂ = conj c * ⟪u, v⟫_ℂ := inner_smul_left u v c

include hε in
/-- The Rayleigh bound of the lowest eigenvalue. -/
theorem rayleigh (u : QN N) : (1 + lamN T N 0 ε) * ‖embN N u‖ ^ 2 ≤ (⟪u, formM N ε u⟫_ℂ).re := by
  have := separable_HN T N
  let S := specAt (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) ε hε
  have h : lamN T N 0 ε = S.lam 0 :=
    lamAt_eq (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) hε S 0
  rw [h]
  exact S.rayleigh_ge (one_le_formM N hε) 0 u fun k hk => absurd hk (Nat.not_lt_zero k)

variable (ε) in
/-- `x` is a state of lowest energy at coupling `ε`. -/
def IsGround (x : HN N) : Prop :=
  ∃ u : QN N, embN N u = x ∧ ∀ w : QN N, ⟪w, formM N ε u⟫_ℂ = (1 + lamN T N 0 ε : ℂ) * ⟪embN N w, x⟫_ℂ

/-- **A state of lowest energy is an eigenvector of the Hamiltonian for its lowest eigenvalue.** -/
theorem isGround_iff_ham (x : HN N) : IsGround T N ε x ↔
    ∃ h : x ∈ (ham T N hε).domain, ham T N hε ⟨x, h⟩ = (lamN T N 0 ε : ℂ) • x := by
  refine Iff.trans ?_ (mem_op_iff (formE T N) (one_le_formM N hε) x ((lamN T N 0 ε : ℂ) • x)).symm
  have k : ∀ w : QN N, (formE T N).emb w = embN N w := fun _ => rfl
  constructor
  · rintro ⟨u, h1, h2⟩
    refine ⟨u, h1, fun v => ?_⟩
    rw [k, k, h2, h1, inner_smul_right]; ring
  · rintro ⟨u, h1, h2⟩
    refine ⟨u, h1, fun v => ?_⟩
    have := h2 v
    rw [k, k, show embN N u = x from h1, inner_smul_right] at this
    linear_combination this

include hε in
/-- **A vector whose energy is at most the lowest one is a state of lowest energy.** -/
theorem isGround_of_le (u : QN N) (h : (⟪u, formM N ε u⟫_ℂ).re ≤ (1 + lamN T N 0 ε) * ‖embN N u‖ ^ 2) :
    IsGround T N ε (embN N u) := by
  refine ⟨u, rfl, fun w => ?_⟩
  set l := 1 + lamN T N 0 ε with hl
  let B : QN N → QN N → ℂ := fun v w => ⟪v, formM N ε w⟫_ℂ - (l : ℂ) * ⟪embN N v, embN N w⟫_ℂ
  have hB : ∀ v, 0 ≤ (B v v).re := fun v => by
    have h1 := rayleigh T N hε v
    have h2 : (⟪embN N v, embN N v⟫_ℂ).re = ‖embN N v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    simp only [B, Complex.sub_re, Complex.re_ofReal_mul, h2]
    linarith
  have hBu : (B u u).re ≤ 0 := by
    have h2 : (⟪embN N u, embN N u⟫_ℂ).re = ‖embN N u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    simp only [B, Complex.sub_re, Complex.re_ofReal_mul, h2]
    linarith
  set c := B w u with hc
  have hsymm : B u w = conj c := by
    have e : conj ⟪w, formM N ε u⟫_ℂ = ⟪u, formM N ε w⟫_ℂ :=
      (inner_conj_symm (formM N ε u) w).trans (symm_of_one_le (one_le_formM N hε) u w)
    simp only [hc, B, map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm, e]
  have hexp : ∀ s : ℂ, B (u + s • w) (u + s • w) = B u u + s * conj c + conj s * c + conj s * s * B w w := fun s => by
    rw [← hsymm, hc]
    simp only [B, map_add, map_smul, inner_add_left, inner_add_right, qsmul_left, qsmul_right, inner_smul_left,
      inner_smul_right]
    ring
  have hc0 : c = 0 := by
    by_contra hne
    have hn : 0 < ‖c‖ ^ 2 := by positivity
    set b := (B w w).re with hb
    have hb0 : 0 ≤ b := hB w
    set t : ℝ := 1 / (b + 1) with ht
    have ht0 : 0 < t := by positivity
    have h1 := hB (u + (-(t : ℂ) * c) • w)
    rw [hexp] at h1
    have e1 : (-(t : ℂ) * c) * conj c + conj (-(t : ℂ) * c) * c = ((-(2 * t * ‖c‖ ^ 2) : ℝ) : ℂ) := by
      rw [map_mul, map_neg, Complex.conj_ofReal]
      have := Complex.mul_conj' c
      push_cast
      linear_combination (-2 * (t : ℂ)) * this
    have e2 : conj (-(t : ℂ) * c) * (-(t : ℂ) * c) = ((t ^ 2 * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_neg, Complex.conj_ofReal]
      have := Complex.conj_mul' c
      push_cast
      linear_combination ((t : ℂ) ^ 2) * this
    rw [add_assoc (B u u), e1, e2, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h1
    have h3 : t * b ≤ 1 := by rw [ht, one_div, inv_mul_le_one₀ (by positivity)]; linarith
    nlinarith [mul_pos ht0 hn, mul_le_mul_of_nonneg_left h3 (mul_pos ht0 hn).le]
  have h4 : ⟪w, formM N ε u⟫_ℂ - (l : ℂ) * ⟪embN N w, embN N u⟫_ℂ = 0 := hc0
  rw [sub_eq_zero] at h4
  rw [h4, hl]
  push_cast
  ring

variable {T N}

theorem IsGround.energy {x : HN N} {u : QN N} (hu : embN N u = x)
    (h : ∀ w : QN N, ⟪w, formM N ε u⟫_ℂ = (1 + lamN T N 0 ε : ℂ) * ⟪embN N w, x⟫_ℂ) :
    (⟪u, formM N ε u⟫_ℂ).re = (1 + lamN T N 0 ε) * ‖embN N u‖ ^ 2 := by
  have h2 : (⟪embN N u, embN N u⟫_ℂ).re = ‖embN N u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have e : (1 + lamN T N 0 ε : ℂ) = ((1 + lamN T N 0 ε : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← hu, e, Complex.re_ofReal_mul, h2]

theorem IsGround.add {x y : HN N} (hx : IsGround T N ε x) (hy : IsGround T N ε y) : IsGround T N ε (x + y) := by
  obtain ⟨u, h1, h2⟩ := hx
  obtain ⟨v, h3, h4⟩ := hy
  exact ⟨u + v, by rw [map_add, h1, h3], fun w => by rw [map_add, inner_add_right, h2, h4, inner_add_right]; ring⟩

theorem IsGround.smul (c : ℂ) {x : HN N} (hx : IsGround T N ε x) : IsGround T N ε (c • x) := by
  obtain ⟨u, h1, h2⟩ := hx
  refine ⟨c • u, by rw [map_smul, h1], fun w => ?_⟩
  have : ⟪w, c • formM N ε u⟫_ℂ = c * ⟪w, formM N ε u⟫_ℂ := qsmul_right N c _ _
  rw [map_smul, this, h2, inner_smul_right]; ring

theorem IsGround.sub {x y : HN N} (hx : IsGround T N ε x) (hy : IsGround T N ε y) : IsGround T N ε (x - y) := by
  have := hx.add (hy.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

include hε in
/-- **The modulus of a state of lowest energy is one.** -/
theorem IsGround.abs {x : HN N} (hx : IsGround T N ε x) : IsGround T N ε (absV x) := by
  obtain ⟨u, h1, h2⟩ := hx
  obtain ⟨v, h3, h4⟩ := abs_energy T ε u
  rw [← h1, ← h3]
  refine isGround_of_le T N hε v (h4.trans (le_of_eq ?_))
  rw [IsGround.energy h1 h2, h3, norm_absV]

theorem norm_conjV (F : HN N) : ‖conjV F‖ = ‖F‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
  · filter_upwards [conjV_ae F] with z h
    rw [h, RCLike.norm_conj]

include hε in
/-- **The conjugate of a state of lowest energy is one.** -/
theorem IsGround.conj {x : HN N} (hx : IsGround T N ε x) : IsGround T N ε (conjV x) := by
  obtain ⟨u, h1, h2⟩ := hx
  obtain ⟨v, h3, h4⟩ := conj_energy T ε u
  rw [← h1, ← h3]
  refine isGround_of_le T N hε v (h4.trans (le_of_eq ?_))
  rw [IsGround.energy h1 h2, h3, norm_conjV]

variable (T N) in
include hε in
/-- There is a state of lowest energy of norm `1`. -/
theorem exists_isGround : ∃ x : HN N, IsGround T N ε x ∧ ‖x‖ = 1 := by
  obtain ⟨e, he, -, -⟩ := exists_ham_eigenbasis T N hε
  exact ⟨e 0, (isGround_iff_ham T N hε _).2 (he 0), e.orthonormal.1 0⟩

end ground

/-! ## 2. At zero coupling -/

section zero

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N]

theorem lam_le_evN (J : Fin N → κ) : lamN T N 0 0 ≤ T.evN J := by
  have h := rayleigh T N le_rfl (toQ (T.waveC J))
  have h1 : ‖T.waveBasis N J‖ = 1 := (T.waveBasis N).orthonormal.1 J
  have h2 : ⟪T.waveBasis N J, T.waveBasis N J⟫_ℂ = 1 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T.waveBasis N J); rw [h1] at this; simpa using this
  rw [inner_pert, T.weak_eigen, T.embN_waveC, h1, h2] at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one, one_pow, Complex.add_re, Complex.one_re,
    Complex.ofReal_re] at h
  linarith

/-- The products with the lowest eigenvalue are states of lowest energy. -/
theorem isGround_wave {J : Fin N → κ} (hJ : T.evN J = lamN T N 0 0) : IsGround T N 0 (T.waveBasis N J) := by
  refine ⟨toQ (T.waveC J), T.embN_waveC J, fun w => ?_⟩
  rw [inner_pert, T.weak_eigen, hJ]
  push_cast
  ring

/-- A state of lowest energy at zero coupling has components only on the products with the lowest eigenvalue. -/
theorem ground_coef {x : HN N} (hx : IsGround T N 0 x) {J : Fin N → κ} (hJ : T.evN J ≠ lamN T N 0 0) :
    ⟪T.waveBasis N J, x⟫_ℂ = 0 := by
  obtain ⟨u, h1, h2⟩ := hx
  have h3 := h2 (toQ (T.waveC J))
  have h4 : ⟪toQ (T.waveC J), u⟫_ℂ = (1 + (T.evN J : ℝ) : ℂ) * ⟪T.waveBasis N J, x⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) (toQ (T.waveC J)) u, T.weak_eigen, map_mul, inner_conj_symm, h1]
    congr 1
    rw [map_add, map_one, Complex.conj_ofReal]
  rw [inner_pert, h4, T.embN_waveC] at h3
  have h5 : ((T.evN J - lamN T N 0 0 : ℝ) : ℂ) * ⟪T.waveBasis N J, x⟫_ℂ = 0 := by
    push_cast
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h3
    linear_combination h3
  exact (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast sub_ne_zero.2 hJ)

/-- A state of lowest energy at zero coupling is a finite combination of products. -/
theorem ground_sum {x : HN N} (hx : IsGround T N 0 x) :
    x = ∑ J ∈ (T.finite_evN (N := N) (lamN T N 0 0)).toFinset, ⟪T.waveBasis N J, x⟫_ℂ • T.waveBasis N J := by
  have h1 := (T.waveBasis N).hasSum_repr x
  simp only [HilbertBasis.repr_apply_apply] at h1
  refine h1.unique (hasSum_sum_of_ne_finset_zero fun J hJ => ?_)
  rw [ground_coef T N hx fun e => hJ ?_, zero_smul]
  rw [Set.Finite.mem_toFinset]
  exact e.le

/-! ## 3. One point -/

/-- Solutions of `−y²Δφ = λφ` of class `C²` on the upper half plane. -/
def IsEig (lam : ℝ) (φ : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ 2 φ upper ∧ ∀ z ∈ upper, RH.Paths.Scattering.hypLap φ z = lam * φ z

theorem isEig_comb {lam : ℝ} {φ χ : ℂ → ℂ} (h1 : IsEig lam φ) (h2 : IsEig lam χ) (c : ℂ) :
    IsEig lam (WeylLaw.comb c φ χ) := by
  refine ⟨(contDiffOn_const.mul h1.1).add h2.1, fun z hz => ?_⟩
  have e : ∀ ψ : ℂ → ℂ, RH.Paths.Scattering.hypLap ψ z =
      -((z.im : ℂ) ^ 2) * (pxx ψ (z.re, z.im) + pyy ψ (z.re, z.im)) := fun ψ => by
    have := hypLap_eq ψ (z.re, z.im); simpa only [Complex.re_add_im] using this
  have k1 := h1.2 z hz
  have k2 := h2.2 z hz
  rw [e] at k1 k2 ⊢
  rw [WeylLaw.pxx_comb h1.1 h2.1 (p := (z.re, z.im)) hz, WeylLaw.pyy_comb h1.1 h2.1 (p := (z.re, z.im)) hz]
  show _ = (lam : ℂ) * (c * φ z + χ z)
  linear_combination c * k1 + k2

theorem isEig_wave (k : κ) : IsEig (T.ev k) (T.ψ k) :=
  ⟨wave_c2 (T.wave k), fun z hz => by
    have := (T.wave k).lap ⟨z, hz⟩
    rw [T.ev_eq] at this
    exact this⟩

theorem isEig_zero (lam : ℝ) : IsEig lam fun _ => 0 :=
  ⟨contDiffOn_const, fun z _ => by simp [RH.Paths.Scattering.hypLap]⟩

theorem isEig_sum {ι : Type*} {lam : ℝ} (s : Finset ι) (c : ι → ℂ) {φ : ι → ℂ → ℂ} (h : ∀ i ∈ s, c i ≠ 0 → IsEig lam (φ i)) :
    IsEig lam fun z => ∑ i ∈ s, c i * φ i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEig_zero lam
  | insert a s ha ih =>
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    by_cases hc : c a = 0
    · simpa only [hc, zero_mul, zero_add] using h1
    · exact isEig_comb (h a (Finset.mem_insert_self a s) hc) h1 (c a)

theorem evN_one (J : Fin 1 → κ) : T.evN J = T.ev (J 0) := by simp [WaveSystem.evN]

/-- A state of lowest energy of one point is given by a smooth solution. -/
theorem ground_one_rep {x : HN 1} (hx : IsGround T 1 0 x) :
    ∃ φ : ℂ → ℂ, IsEig (lamN T 1 0 0) φ ∧ (x : (Fin 1 → ℍ) → ℂ) =ᵐ[muN 1] fun z => φ (z 0) := by
  classical
  set s := (T.finite_evN (N := 1) (lamN T 1 0 0)).toFinset with hs
  refine ⟨fun w => ∑ J ∈ s, ⟪T.waveBasis 1 J, x⟫_ℂ * T.ψ (J 0) w, isEig_sum s _ fun J _ hJ => ?_, ?_⟩
  · have h1 : T.evN J = lamN T 1 0 0 := by
      by_contra hc
      exact hJ (ground_coef T 1 hx hc)
    rw [← h1, evN_one]
    exact isEig_wave T (J 0)
  · have h1 := ground_sum T 1 hx
    rw [← hs] at h1
    have h2 : ((∑ J ∈ s, ⟪T.waveBasis 1 J, x⟫_ℂ • T.waveBasis 1 J : HN 1) : (Fin 1 → ℍ) → ℂ) =ᵐ[muN 1]
        fun z => ∑ J ∈ s, ⟪T.waveBasis 1 J, x⟫_ℂ * T.ψ (J 0) (z 0) := by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      have h3 : ∀ᵐ z ∂muN 1, ∀ J ∈ s, ((⟪T.waveBasis 1 J, x⟫_ℂ • T.waveBasis 1 J : HN 1) : (Fin 1 → ℍ) → ℂ) z =
          ⟪T.waveBasis 1 J, x⟫_ℂ * T.ψ (J 0) (z 0) := by
        refine (ae_ball_iff s.countable_toSet).2 fun J _ => ?_
        filter_upwards [Lp.coeFn_smul ⟪T.waveBasis 1 J, x⟫_ℂ (T.waveBasis 1 J), T.waveBasis_ae J] with z a b
        rw [a, Pi.smul_apply, b, smul_eq_mul, WaveSystem.waveF, Fin.prod_univ_one]
        rfl
      filter_upwards [h3] with z hz
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl hz
    rwa [← h1] at h2

theorem continuous_eig {lam : ℝ} {φ : ℂ → ℂ} (h : IsEig lam φ) : Continuous fun z : ℍ => φ z :=
  h.1.continuousOn.comp_continuous continuous_coe fun z => z.im_pos

/-- Continuous functions of one point that agree almost everywhere agree on the open table. -/
theorem eq_on_tile {f g : ℍ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : (fun z : Fin 1 → ℍ => f (z 0)) =ᵐ[muN 1] fun z => g (z 0)) : ∀ z ∈ tile, f z = g z := by
  intro z hz
  by_contra hne
  have h1 : IsOpen {w : Fin 1 → ℍ | f (w 0) ≠ g (w 0)} :=
    isOpen_ne_fun (hf.comp (continuous_apply 0)) (hg.comp (continuous_apply 0))
  exact (muN_pos h1 (z := fun _ => z) hne fun _ => hz).ne' (ae_iff.1 h)

/-- **A state of lowest energy of one point with a zero in the open table is zero.** -/
theorem ground_one_zero {x : HN 1} (hx : IsGround T 1 0 x) {φ : ℂ → ℂ} (hφ : IsEig (lamN T 1 0 0) φ)
    (hxφ : (x : (Fin 1 → ℍ) → ℂ) =ᵐ[muN 1] fun z => φ (z 0)) {p : ℍ} (hp : p ∈ tile) (hp0 : φ p = 0) :
    ∀ z ∈ tile, φ z = 0 := by
  obtain ⟨χ, h1, h2⟩ := ground_one_rep T (hx.abs le_rfl)
  have h3 : ∀ z ∈ tile, χ z = ((‖φ z‖ : ℝ) : ℂ) := by
    refine eq_on_tile (f := fun z : ℍ => χ z) (g := fun z : ℍ => ((‖φ z‖ : ℝ) : ℂ)) (continuous_eig h1)
      (Complex.continuous_ofReal.comp (continuous_eig hφ).norm) ?_
    filter_upwards [h2, absV_ae x, hxφ] with z a b c
    rw [← a, b, c]
  have hl : 0 ≤ lamN T 1 0 0 := le_trans (by positivity) (lamN_lower_bound T 1 le_rfl 0)
  have h4 := zero_on_tile h1.1 hl (fun z hz => by
      have := h3 ⟨z, hz.2.2.2⟩ ⟨hz.1, hz.2.1, hz.2.2.1⟩
      have e : χ z = ((‖φ z‖ : ℝ) : ℂ) := this
      rw [e]
      exact ⟨by rw [Complex.ofReal_re]; exact norm_nonneg _, Complex.ofReal_im _⟩)
    (fun z hz => h1.2 z hz.2.2.2) (p := p) ⟨hp.1, hp.2.1, hp.2.2, p.im_pos⟩ (by rw [h3 p hp, hp0]; simp)
  intro z hz
  have h5 := h4 z ⟨hz.1, hz.2.1, hz.2.2, z.im_pos⟩
  rw [h3 z hz] at h5
  exact norm_eq_zero.1 (by exact_mod_cast h5)

/-- **Exactly one wave of the basis has the lowest eigenvalue, and it has no zero in the open table.** -/
theorem lowest_wave : ∃ k₀ : κ, T.ev k₀ = lamN T 1 0 0 ∧ (∀ k, T.ev k₀ ≤ T.ev k) ∧ (∀ k, T.ev k = T.ev k₀ → k = k₀) ∧
    ∀ z : ℍ, z ∈ tile → T.ψ k₀ z ≠ 0 := by
  obtain ⟨g, hg⟩ := lamN_zero T 1
  let k₀ : κ := g 0 0
  have h0 : T.ev k₀ = lamN T 1 0 0 := by rw [hg 0, evN_one]
  have hwave : ∀ k, T.ev k = lamN T 1 0 0 → IsGround T 1 0 (T.waveBasis 1 fun _ => k) := fun k hk =>
    isGround_wave T 1 (by rw [evN_one, hk])
  have hrep : ∀ k, (T.waveBasis 1 (fun _ => k) : (Fin 1 → ℍ) → ℂ) =ᵐ[muN 1] fun z => T.ψ k (z 0) := fun k => by
    filter_upwards [T.waveBasis_ae (N := 1) fun _ => k] with z hz
    rw [hz, WaveSystem.waveF, Fin.prod_univ_one]
    rfl
  have hne : ∀ z : ℍ, z ∈ tile → T.ψ k₀ z ≠ 0 := fun z hz hz0 => by
    have hE := isEig_wave T k₀
    rw [h0] at hE
    have h1 := ground_one_zero T (hwave k₀ h0) hE (hrep k₀) hz hz0
    obtain ⟨p, hp, hp0⟩ := (T.wave k₀).ne
    refine hp0 (h1 ⟨p.1 + p.2 * Complex.I, mem_upper (table_subset_upper hp)⟩ ⟨?_, ?_, ?_⟩)
    · show 0 < (p.1 + p.2 * Complex.I : ℂ).re
      simpa using hp.1
    · show (p.1 + p.2 * Complex.I : ℂ).re < 1 / 2
      simpa using hp.2.1
    · show 1 < Complex.normSq (p.1 + p.2 * Complex.I : ℂ)
      rw [Complex.normSq_add_mul_I]
      exact hp.2.2.2
  refine ⟨k₀, h0, fun k => ?_, fun k hk => ?_, hne⟩
  · rw [h0, ← evN_one T fun _ => k]
    exact lam_le_evN T 1 _
  · by_contra hkk
    obtain ⟨z, hz⟩ := exists_tile_point
    set a := T.ψ k₀ z with ha
    set b := T.ψ k z with hb
    have hk' : T.ev k = lamN T 1 0 0 := hk.trans h0
    let x : HN 1 := a • T.waveBasis 1 (fun _ => k) + (-b) • T.waveBasis 1 fun _ => k₀
    have hx : IsGround T 1 0 x := ((hwave k hk').smul a).add ((hwave k₀ h0).smul (-b))
    have e1 := isEig_wave T k
    have e2 := isEig_wave T k₀
    rw [hk'] at e1
    rw [h0] at e2
    have hE := isEig_comb e1 (isEig_comb e2 (isEig_zero _) (-b)) a
    have hxr : (x : (Fin 1 → ℍ) → ℂ) =ᵐ[muN 1] fun w => WeylLaw.comb a (T.ψ k) (WeylLaw.comb (-b) (T.ψ k₀) fun _ => 0) (w 0) := by
      filter_upwards [Lp.coeFn_add (a • T.waveBasis 1 fun _ => k) ((-b) • T.waveBasis 1 fun _ => k₀),
        Lp.coeFn_smul a (T.waveBasis 1 fun _ => k), Lp.coeFn_smul (-b) (T.waveBasis 1 fun _ => k₀), hrep k, hrep k₀]
        with w h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
      simp [WeylLaw.comb]
    have h6 := ground_one_zero T hx hE hxr hz (by simp only [WeylLaw.comb, ← ha, ← hb]; ring)
    have h7 : x = 0 := by
      refine Lp.ext ?_
      filter_upwards [hxr, Lp.coeFn_zero ℂ 2 (muN 1), ae_mem_tile 1] with w h1 h2 h3
      rw [h1, h2]
      exact h6 (w 0) (h3 0)
    have h8 : ⟪T.waveBasis 1 (fun _ => k), x⟫_ℂ = a := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, (T.waveBasis 1).orthonormal.2 (i := fun _ => k)
        (j := fun _ => k₀) (fun e => hkk (congrFun e 0)), inner_self_eq_norm_sq_to_K, (T.waveBasis 1).orthonormal.1]
      simp
    rw [h7, inner_zero_right] at h8
    exact hne z hz h8.symm

/-- **At zero coupling the state of lowest energy is unique**: it is the product of `N` copies of the lowest wave, which has
no zero when all the points are in the open table. -/
theorem ground_zero : ∃ J₀ : Fin N → κ, IsGround T N 0 (T.waveBasis N J₀) ∧
    (∀ x, IsGround T N 0 x → ∃ c : ℂ, x = c • T.waveBasis N J₀) ∧
    ∀ᵐ z ∂muN N, (T.waveBasis N J₀ : (Fin N → ℍ) → ℂ) z ≠ 0 := by
  obtain ⟨k₀, -, h1, h2, h3⟩ := lowest_wave T
  obtain ⟨g, hg⟩ := lamN_zero T N
  have hle : ∀ J : Fin N → κ, T.evN (fun _ : Fin N => k₀) ≤ T.evN J := fun J => Finset.sum_le_sum fun i _ => h1 (J i)
  have h0 : T.evN (fun _ : Fin N => k₀) = lamN T N 0 0 :=
    le_antisymm (by rw [hg 0]; exact hle _) (lam_le_evN T N _)
  have huniq : ∀ J : Fin N → κ, T.evN J = lamN T N 0 0 → J = fun _ => k₀ := fun J hJ => by
    funext i
    refine h2 _ ?_
    have h4 : ∑ i, T.ev (J i) = ∑ _i : Fin N, T.ev k₀ := hJ.trans h0.symm
    exact ((Finset.sum_eq_sum_iff_of_le fun i _ => h1 (J i)).1 h4.symm i (Finset.mem_univ i)).symm
  refine ⟨fun _ => k₀, isGround_wave T N h0, fun x hx => ⟨⟪T.waveBasis N (fun _ => k₀), x⟫_ℂ, ?_⟩, ?_⟩
  · have h5 := (T.waveBasis N).hasSum_repr x
    simp only [HilbertBasis.repr_apply_apply] at h5
    refine h5.unique (hasSum_single _ fun J hJ => ?_)
    rw [ground_coef T N hx fun e => hJ (huniq J e), zero_smul]
  · filter_upwards [T.waveBasis_ae (N := N) fun _ => k₀, ae_mem_tile N] with z h4 h5
    rw [h4, WaveSystem.waveF]
    exact Finset.prod_ne_zero_iff.2 fun i _ => h3 (z i) (h5 i)

end zero

end RH.GravityLaw.ManyPoints
