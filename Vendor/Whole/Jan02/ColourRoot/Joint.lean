import Vendor.Whole.Jan02.ColourRoot.AddWeight
import Vendor.Whole.Jan02.ColourPoint.Form
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Main

/-!
# The states of gravity and colour together, at one point of space

Geometry at one point is a place `z` of the half-plane at the time `s` (`betaOf s z`); the field is `A = Σ φ_i σ^i T_i`, each colour along its own side, `φ ∈ ℝ³`.

* `mag`: the magnetic part `B_i = φ_i − φ_j φ_k`; `fld a b`: the pieces `a ∂_i` and `b B_i` of its energy, in the form of `RH.ColourPoint`.
* `wt`: the weight `s e^(−β_i)` with which the field along the side `i` enters, and **`wt_cut`**: on a cut-off wave it goes to zero.
* `JS`: geometry with values in the field's states; `tens`, `cmp`: a wave times a field state, and a component.
* **`joint`**: the states of finite energy of `hypLap + c s² wallPot(−β) + η + s² Σ e^(−2β_i) (−a² ∂_i² + b² B_i²)`, unchanged, up to the sign of the wave, when the sides are
  relabelled and the colours with them (`mag_perm`, `wt_perm`: the energy is).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourRoot

open MeasureTheory Set Filter Topology UpperHalfPlane Submodule
open RH.GravityLaw.BianchiNine RH.BilliardBound RH.GravityLaw.QuantumWalls RH.ColourPoint
open scoped InnerProductSpace ContDiff ComplexConjugate ENNReal

/-! ## 1. The field -/

/-- The states of the field at one point: functions of `φ ∈ ℝ³`. -/
abbrev Fs := St (Fin 3)

/-- The magnetic part of the field along the side `i`. -/
def mag (i : Fin 3) (φ : Fin 3 → ℝ) : ℝ := φ i - φ (i + 1) * φ (i + 2)

/-- The pieces of the energy of the field: `a ∂_i` and `b B_i`. -/
def fld (a b : ℝ) : Pot (Fin 3) (Fin 3) where
  s := a
  P i φ := b * mag i φ
  smooth i := by unfold mag; fun_prop

/-- Permuting the colours permutes the magnetic parts. -/
theorem mag_perm (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (φ : Fin 3 → ℝ) : mag i (φ ∘ σ) = mag (σ i) φ := by
  have h : ∀ i : Fin 3, φ (σ (i + 1)) * φ (σ (i + 2)) = φ (σ i + 1) * φ (σ i + 2) := by
    have key : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3), (σ (i + 1) = σ i + 1 ∧ σ (i + 2) = σ i + 2) ∨ (σ (i + 1) = σ i + 2 ∧ σ (i + 2) = σ i + 1) := by decide
    intro i
    rcases key σ i with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, mul_comm]
  simp only [mag, Function.comp_apply, h]

theorem perm_volume (σ : Equiv.Perm (Fin 3)) : MeasurePreserving (fun φ : Fin 3 → ℝ => φ ∘ σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm
  refine (congrArg (fun f => MeasurePreserving f (volume : Measure (Fin 3 → ℝ)) volume) ?_).mp h
  funext φ i
  have e := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => ℝ) σ.symm φ (σ i)
  rwa [Equiv.symm_apply_apply] at e

/-- Permuting the colours, on the states of the field. -/
def perm (σ : Equiv.Perm (Fin 3)) : Fs →ₗᵢ[ℂ] Fs := Lp.compMeasurePreservingₗᵢ ℂ (fun φ : Fin 3 → ℝ => φ ∘ σ) (perm_volume σ)

theorem perm_ae (σ : Equiv.Perm (Fin 3)) (x : Fs) : ∀ᵐ φ, perm σ x φ = x (φ ∘ σ) := Lp.coeFn_compMeasurePreserving x (perm_volume σ)

theorem perm_mul (σ τ : Equiv.Perm (Fin 3)) (x : Fs) : perm σ (perm τ x) = perm (σ * τ) x := by
  refine Lp.ext ?_
  filter_upwards [perm_ae σ (perm τ x), (perm_volume σ).quasiMeasurePreserving.ae (perm_ae τ x), perm_ae (σ * τ) x] with φ a b c
  rw [a, b, c]; rfl

/-! ## 2. A wave with values in the field's states -/

/-- Waves of the geometry with values in the states of the field. -/
abbrev LK := Lp Fs 2 (volume : Measure ℍ)

/-- A wave times a state of the field. -/
def tens (χ : Fs) : L2 →L[ℂ] LK := (ContinuousLinearMap.toSpanSingleton ℂ χ).compLpL 2 volume

/-- A component of a joint wave. -/
def cmp (κ : Fs) : LK →L[ℂ] L2 := (innerSL ℂ κ).compLpL 2 volume

theorem tens_ae (χ : Fs) (u : L2) : ∀ᵐ z, tens χ u z = u z • χ := ContinuousLinearMap.coeFn_compLpL _ u
theorem cmp_ae (κ : Fs) (v : LK) : ∀ᵐ z, cmp κ v z = ⟪κ, v z⟫_ℂ := ContinuousLinearMap.coeFn_compLpL _ v

theorem inner_tens (χ : Fs) (u : L2) (v : LK) : ⟪tens χ u, v⟫_ℂ = ⟪u, cmp χ v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tens_ae χ u, cmp_ae χ v] with z a b
  rw [a, b, inner_smul_left, RCLike.inner_apply, mul_comm]

theorem cmp_tens (κ χ : Fs) (u : L2) : cmp κ (tens χ u) = ⟪κ, χ⟫_ℂ • u := by
  refine Lp.ext ?_
  filter_upwards [cmp_ae κ (tens χ u), tens_ae χ u, Lp.coeFn_smul ⟪κ, χ⟫_ℂ u] with z a b c
  rw [a, b, c, inner_smul_right, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem norm_tens (χ : Fs) (u : L2) : ‖tens χ u‖ = ‖χ‖ * ‖u‖ := by
  have h : ⟪tens χ u, tens χ u⟫_ℂ = ((‖χ‖ * ‖u‖) ^ 2 : ℝ) := by
    rw [inner_tens, cmp_tens, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rw [mul_pow]; rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖tens χ u‖ ^ 2 = (‖χ‖ * ‖u‖) ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [← h]; push_cast; rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h2

theorem tens_sub (χ χ' : Fs) (u : L2) : tens (χ - χ') u = tens χ u - tens χ' u := by
  refine Lp.ext ?_
  filter_upwards [tens_ae (χ - χ') u, tens_ae χ u, tens_ae χ' u, Lp.coeFn_sub (tens χ u) (tens χ' u)] with z a b c d
  rw [a, d, Pi.sub_apply, b, c, smul_sub]

/-! ## 3. The weight of the field -/

/-- The side of a piece. -/
def dir : Fin 3 ⊕ Fin 3 → Fin 3 := Sum.elim id id

/-- The weight of the field along its side: `s e^(−β_i)`. -/
def wt (s : ℝ) (p : Fin 3 ⊕ Fin 3) (z : ℍ) : ℝ := s * Real.exp (-betaOf s z (dir p))

theorem continuous_wt (s : ℝ) (p : Fin 3 ⊕ Fin 3) : Continuous (wt s p) := by
  have := continuous_betaOf s (dir p)
  unfold wt; fun_prop

/-- Relabelling the sides permutes the weights. -/
theorem wt_perm {g : W} {σ : Equiv.Perm (Fin 3)} (h : ∀ (z : ℍ) i, betaOf 1 (g • z) i = betaOf 1 z (σ i)) (s : ℝ) (i : Fin 3) (z : ℍ) :
    wt s (.inl i) (g • z) = wt s (.inl (σ i)) z ∧ wt s (.inr i) (g • z) = wt s (.inr (σ i)) z := by
  have e : ∀ i, betaOf s (g • z) i = betaOf s z (σ i) := fun i => by rw [betaOf_smul, h, ← betaOf_smul]
  simp only [wt, dir, Sum.elim_inl, Sum.elim_inr, id, e, and_self]

variable {Y : ℝ} {Φ : ℂ → ℂ}

/-- **Inside the walls the field weighs nothing in the limit**: its weight on a cut-off wave goes to zero. -/
theorem wt_cut (h : Cut Y Φ) (p : Fin 3 ⊕ Fin 3) :
    Tendsto (fun s => cutC h (fun z => ((wt s p z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (continuous_wt s p))) atTop (𝓝 0) := by
  obtain ⟨M, hM, hb⟩ := wall_bound h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set D : ℝ → ℍ → ℂ := fun s => bigTable.indicator fun z => ((wt s p z : ℝ) : ℂ) * Φ z with hD
  have e1 : ∀ s, ‖cutC h (fun z => ((wt s p z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (continuous_wt s p))‖ = (∫⁻ z, ‖D s z‖ₑ ^ 2).toReal ^ (1 / 2 : ℝ) := by
    intro s
    rw [Lp.norm_def, eLpNorm_congr_ae (cutC_ae h _ _), ← eLpNorm_sq, ENNReal.toReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rfl
  simp only [e1]
  have small : ∀ {b s : ℝ}, 0 < b → 0 ≤ s → s * Real.exp (-(s * b)) * b ≤ 1 := fun {b s} hb hs => by
    have h1 : s * b ≤ Real.exp (s * b) := by linarith [Real.add_one_le_exp (s * b)]
    calc s * Real.exp (-(s * b)) * b = s * b * Real.exp (-(s * b)) := by ring
      _ ≤ Real.exp (s * b) * Real.exp (-(s * b)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlim : Tendsto (fun s => ∫⁻ z, ‖D s z‖ₑ ^ 2) atTop (𝓝 (∫⁻ _ : ℍ, 0)) := by
    have hms : MeasurableSet (core Y) := (isCompact_core h.one_le).measurableSet
    refine tendsto_lintegral_filter_of_dominated_convergence ((core Y).indicator fun _ => ENNReal.ofReal (M ^ 2)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun s => ?_
      have hcD : Continuous fun z : ℍ => ((wt s p z : ℝ) : ℂ) * Φ z := (Complex.continuous_ofReal.comp (continuous_wt s p)).mul h.cont
      exact ((hcD.measurable.indicator isOpen_bigTable.measurableSet).enorm.pow_const 2)
    · filter_upwards [eventually_ge_atTop 0] with s hs
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ bigTable
      swap
      · simp only [hD, indicator_of_notMem hz]; simp
      by_cases ht : Thick Y z
      swap
      · simp only [hD, indicator_of_mem hz, h.thin z ht, mul_zero]; simp
      have hzc : z ∈ core Y := mem_box_of_big h.one_le (bigTable_subset hz) ht
      rw [indicator_of_mem hzc]
      simp only [hD, indicator_of_mem hz]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      have hpos := (mem_bigTable_iff one_pos z).1 hz (dir p)
      have w0 : 0 ≤ wt s p z := mul_nonneg hs (Real.exp_pos _).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg w0]
      calc wt s p z * ‖Φ z‖ ≤ wt s p z * (M * betaOf 1 z (dir p)) := mul_le_mul_of_nonneg_left (hb z hz _) w0
        _ = M * (s * Real.exp (-(s * betaOf 1 z (dir p))) * betaOf 1 z (dir p)) := by rw [wt, betaOf_smul]; ring
        _ ≤ M := mul_le_of_le_one_right hM (small hpos hs)
    · rw [lintegral_indicator hms, setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_core h.one_le).measure_lt_top.ne
    · refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ bigTable
      · simp only [hD, indicator_of_mem hz]
        have hpos := (mem_bigTable_iff one_pos z).1 hz (dir p)
        have h1 : Tendsto (fun s => wt s p z) atTop (𝓝 0) := by
          have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hpos)
          have b := a.const_mul (betaOf 1 z (dir p))⁻¹
          rw [mul_zero] at b
          refine b.congr fun s => ?_
          simp only [Function.comp_apply, id, pow_one, wt]
          rw [betaOf_smul s, mul_comm s (betaOf 1 z (dir p))]
          field_simp
        have h2 : Tendsto (fun s => ((wt s p z : ℝ) : ℂ) * Φ z) atTop (𝓝 0) := by
          have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const (Φ z)
          simpa using h3
        have h4 : Tendsto (fun s => ‖((wt s p z : ℝ) : ℂ) * Φ z‖ₑ ^ 2) atTop (𝓝 (‖(0 : ℂ)‖ₑ ^ 2)) := ((ENNReal.continuous_pow 2).tendsto _).comp h2.enorm
        rw [enorm_zero, zero_pow two_ne_zero] at h4
        exact h4
      · simp only [hD, indicator_of_notMem hz]; simp
  rw [lintegral_zero] at hlim
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have h6 := h5.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
  simpa using h6

/-! ## 4. The joint states of finite energy -/

/-- A joint wave, the two parts of its slope, its part in gravity's potential, and the six pieces of the energy of the field. -/
abbrev JS := PiLp 2 fun _ : Fin 4 ⊕ (Fin 3 ⊕ Fin 3) => LK

/-- One function of the list. -/
def at' (i : Fin 4 ⊕ (Fin 3 ⊕ Fin 3)) : JS →L[ℂ] LK := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 4 ⊕ (Fin 3 ⊕ Fin 3) => LK) i

/-- Four functions as one vector. -/
def four (L : Fin 4 → JS →L[ℂ] L2) : JS →L[ℂ] Q4 :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 4 => L2).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi L

theorem four_apply (L : Fin 4 → JS →L[ℂ] L2) (x : JS) (k : Fin 4) : four L x k = L k x := rfl

/-- The component of the geometry's part along a state of the field. -/
def geo (κ : Fs) : JS →L[ℂ] Q4 := four fun k => cmp κ ∘L at' (.inl k)

theorem geo_apply (κ : Fs) (x : JS) (k : Fin 4) : geo κ x k = cmp κ (x (.inl k)) := rfl

/-- Weak derivatives, without a symmetry. -/
def base0 : Submodule ℂ Q4 := ⨅ A : {A : ℂ → ℂ // IsTest A}, (gradK A.1 A.2 1 1).ker ⊓ (gradK A.1 A.2 2 Complex.I).ker

/-- Odd under the relabellings. -/
def odd0 : Submodule ℂ Q4 := ⨅ g : {g : W // (g : Equiv.Perm ℍ) ∈ relabelGroup}, ((compW g.1).comp (pr 0) - (chi g.1 : ℂ) • pr 0).ker

theorem base_eq : base = base0 ⊓ odd0 := rfl

theorem isClosed_base0 : IsClosed (base0 : Set Q4) := by
  rw [base0, coe_iInf]
  exact isClosed_iInter fun A => (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)

/-- The joint symmetry: the sides relabelled by `g`, the colours permuted with them. -/
def symK (g : W) (σ : Equiv.Perm (Fin 3)) (κ : Fs) : JS →L[ℂ] L2 := compW g ∘L cmp κ ∘L at' (.inl 0) - (chi g : ℂ) • (cmp (perm σ κ) ∘L at' (.inl 0))

/-- Which relabellings of the sides go with which permutations. -/
def Goes (g : W) (σ : Equiv.Perm (Fin 3)) : Prop := (g : Equiv.Perm ℍ) ∈ relabelGroup ∧ ∀ (z : ℍ) i, betaOf 1 (g • z) i = betaOf 1 z (σ i)

/-- `ζ` is the piece `p` moved to the other side, on `θ`. -/
def Adj (a b : ℝ) (p : Fin 3 ⊕ Fin 3) (θ ζ : Fs) : Prop := ∀ f : Test (Fin 3), ⟪θ, toSt (piece (fld a b) (some p) f)⟫_ℂ = ⟪ζ, toSt f⟫_ℂ

/-- A piece of the field's energy beside the wave, tested with a pair of states. -/
def pieceK (p : Fin 3 ⊕ Fin 3) (θ ζ : Fs) : JS →L[ℂ] Q4 := four ![cmp θ ∘L at' (.inr p), cmp ζ ∘L at' (.inl 0), 0, 0]

/-- **The joint states of finite energy** for gravity's potential `q` and the field's weights on the slice `s`. -/
def joint (a b : ℝ) (q : ℍ → ℝ) (s : ℝ) : Submodule ℂ JS :=
  (⨅ κ : Fs, (base0 ⊓ mulG 3 0 fun z => ((√(q z) : ℝ) : ℂ)).comap (geo κ).toLinearMap) ⊓
    (⨅ r : {r : W × Equiv.Perm (Fin 3) × Fs // Goes r.1 r.2.1}, (symK r.1.1 r.1.2.1 r.1.2.2).ker) ⊓
      ⨅ r : {r : (Fin 3 ⊕ Fin 3) × Fs × Fs // Adj a b r.1 r.2.1 r.2.2}, (mulG 0 1 fun z => ((wt s r.1.1 z : ℝ) : ℂ)).comap (pieceK r.1.1 r.1.2.1 r.1.2.2).toLinearMap

theorem mem_joint {a b : ℝ} {q : ℍ → ℝ} {s : ℝ} {x : JS} : x ∈ joint a b q s ↔
    (∀ κ, geo κ x ∈ base0 ∧ geo κ x ∈ mulG 3 0 fun z => ((√(q z) : ℝ) : ℂ)) ∧ (∀ g σ κ, Goes g σ → symK g σ κ x = 0) ∧
      ∀ p θ ζ, Adj a b p θ ζ → (cmp θ (x (.inr p)) : ℍ → ℂ) =ᵐ[volume] fun z => ((wt s p z : ℝ) : ℂ) * cmp ζ (x (.inl 0)) z := by
  simp only [joint, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, and_assoc]
  refine and_congr Iff.rfl (and_congr ⟨fun h g σ κ r => h ⟨(g, σ, κ), r⟩, fun h r => h _ _ _ r.2⟩ ⟨fun h p θ ζ r => h ⟨(p, θ, ζ), r⟩, fun h r => h _ _ _ r.2⟩)

theorem isClosed_joint (a b : ℝ) (q : ℍ → ℝ) (s : ℝ) : IsClosed (joint a b q s : Set JS) := by
  rw [joint, coe_inf, coe_inf, coe_iInf, coe_iInf, coe_iInf]
  refine ((isClosed_iInter fun κ => ?_).inter (isClosed_iInter fun r => ContinuousLinearMap.isClosed_ker _)).inter (isClosed_iInter fun r => ?_)
  · have h : IsClosed ((base0 ⊓ mulG 3 0 fun z => ((√(q z) : ℝ) : ℂ) : Submodule ℂ Q4) : Set Q4) := by
      rw [coe_inf]; exact isClosed_base0.inter (isClosed_mulG _ _ _)
    exact h.preimage (geo κ).continuous
  · exact (isClosed_mulG 0 1 _).preimage (pieceK r.1.1 r.1.2.1 r.1.2.2).continuous

instance (a b : ℝ) (q : ℍ → ℝ) (s : ℝ) : CompleteSpace (joint a b q s) := (isClosed_joint a b q s).completeSpace_coe

/-- The source: a joint wave and nothing else. -/
def src (F : LK) : JS := WithLp.toLp 2 (Sum.elim ![F, 0, 0, 0] fun _ => 0)

/-- **The solution of the joint equation with the source `F`**, with the pieces of its energy. -/
def sol (a b : ℝ) (q : ℍ → ℝ) (s : ℝ) (F : LK) : JS := (joint a b q s).starProjection (src F)

theorem inner_JS (x y : JS) : ⟪x, y⟫_ℂ = ∑ k : Fin 4, ⟪x (.inl k), y (.inl k)⟫_ℂ + ∑ p, ⟪x (.inr p), y (.inr p)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]

theorem inner_src (x : JS) (F : LK) : ⟪x, src F⟫_ℂ = ⟪x (.inl 0), F⟫_ℂ := by
  rw [inner_JS, Fin.sum_univ_four]
  show ⟪x (.inl 0), F⟫_ℂ + ⟪x (.inl 1), (0 : LK)⟫_ℂ + ⟪x (.inl 2), (0 : LK)⟫_ℂ + ⟪x (.inl 3), (0 : LK)⟫_ℂ + ∑ p, ⟪x (.inr p), (0 : LK)⟫_ℂ = _
  simp

/-- **The joint equation, in the energy space**: gravity's terms and the six of the field. -/
theorem sol_weak (a b : ℝ) (q : ℍ → ℝ) (s : ℝ) (F : LK) {x : JS} (hx : x ∈ joint a b q s) :
    ∑ k : Fin 4, ⟪x (.inl k), sol a b q s F (.inl k)⟫_ℂ + ∑ p, ⟪x (.inr p), sol a b q s F (.inr p)⟫_ℂ = ⟪x (.inl 0), F⟫_ℂ := by
  have h := inner_starProjection_of_mem (fun _ : Unit => joint a b q s) () (src F) hx
  rw [inner_src, inner_JS] at h
  exact h

theorem sol_mem (a b : ℝ) (q : ℍ → ℝ) (s : ℝ) (F : LK) : sol a b q s F ∈ joint a b q s := starProjection_apply_mem _ _

end RH.ColourRoot

end
