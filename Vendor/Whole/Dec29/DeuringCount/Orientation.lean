import Vendor.Whole.Dec29.DeuringCount.OrientationPlace
import Vendor.Whole.Dec29.DeuringCount.OrientationWeierstrass

/-!
# The orientation of the lifts at the one place

Tom, 2026-12-29: "close Deuring's count".

For a lift `L` at the one place `V ⊂ Ω` with `β'` multiplication by `a` on a uniformization `C • E_Λ = E'_ℂ`
through `σ : Ω ≃ ℂ` (`LiftAt.HasMultiplier`), and `k ∈ ℤ`, put `ψ = β' + k` and `w = a + k`.

* **`LiftAt.veluK`** (the Vélu identity at the one place): the kernel `G` of `ψ` is finite and, for every point `R`
  with `ψ R ≠ 0`,
    `x(ψ R) = σ⁻¹(w)⁻² · ∑_{Q ∈ G} x(R + Q) + K`;
  this is `℘(wz) = w⁻² ∑ ℘(z + g) + K` (`OrientWP.weierstrassP_mul_eq_sum`) carried to `Ω` through `C` and `σ⁻¹`.
  The scalar `σ⁻¹(w)⁻²` is determined by `ψ` (`velu_const_unique`): the multiplier read in `Ω` does not depend on `σ`.

* **`multiplierMemMaximal`** (O2): for a lift of `π + n`, `σ⁻¹(a) − n ∈ 𝔪_V`. With `k = −n`, `ψ = β' − n` reduces to
  Frobenius, which is injective on points, so `G` lies in the kernel of reduction, and `x(R + Q) ≡ x(R)` for `R` off it.
  If `γ = σ⁻¹(a) − n` were a unit of `V` the identity would make `x(ψR) mod 𝔪_V` an affine function of `x(R) mod 𝔪_V`,
  while it is `x ↦ u²(u⁻²(x − r))^p + r`. So `y^p = y` on all of `κ(V)`, which is false.

* **`swapLift`** (O3): at trace `0`, `δ = σ⁻¹(a) − n` has `δ² = −p`, so `δ ∉ K₀` (`p` has odd valuation) and some
  `ψ ∈ Aut(Ω/K₀)` has `ψ(δ) = −δ`. `ψ` preserves `V` (`OrientationPlace`) and acts trivially on `κ(V)`, so `ψ(L)` is a
  lift of `π + n` at the one place. Comparing the Vélu identity of `ψ(L)` (multiplier `b`, `k = 1 − n`) with `ψ` applied
  to that of `L` gives `(1 + σ⁻¹(b) − n)² = (1 − δ)²`, so `b = 2n − a`.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve IsLocalRing RH.LefschetzTau RH.WeilES
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (vcAddEquiv vcAddEquiv_apply vcAddEquiv_symm_apply vcAddEquiv_symm_some vcAddEquiv_mem_rationalHomSet
    vcAddEquiv_symm_mem_rationalHomSet mapEquiv mapEquiv_apply mapEquiv_some mapEquiv_symm_some conj conj_apply
    conj_apply_apply conj_mapEquiv_mem_rationalHomSet equivOfVariableChangeEq_some some_eq_some' some_congr')
open scoped PeriodPair

open scoped Classical

namespace RH.DeuringCount

/-! ## The `x`-coordinate and the Vélu identity -/

/-- The `x`-coordinate of a point, `0` at infinity. -/
def xc {F : Type*} [Field F] {E : WeierstrassCurve F} : E.toAffine.Point → F
  | .zero => 0
  | .some x _ _ => x

@[simp] theorem xc_zero {F : Type*} [Field F] {E : WeierstrassCurve F} : xc (0 : E.toAffine.Point) = 0 := rfl

@[simp] theorem xc_some {F : Type*} [Field F] {E : WeierstrassCurve F} {x y : F} (h : E.toAffine.Nonsingular x y) :
    xc (Affine.Point.some x y h) = x := rfl

/-- **The Vélu identity** for an endomorphism `ψ` of `E(F)`: `G` is the kernel of `ψ` and
`x(ψ R) = c · ∑_{Q ∈ G} x(R + Q) + K` whenever `ψ R ≠ 0`. -/
def VeluK {F : Type*} [Field F] {E : WeierstrassCurve F} (ψ : E.toAffine.Point →+ E.toAffine.Point) (c : F)
    (G : Finset E.toAffine.Point) : Prop :=
  (∀ R, R ∈ G ↔ ψ R = 0) ∧ ∃ K : F, ∀ R, ψ R ≠ 0 → xc (ψ R) = c * ∑ Q ∈ G, xc (R + Q) + K

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The multiplier: lattice and quadratic -/

theorem LiftAt.HasMultiplier.lattice {σ : Omega p ≃+* ℂ} {W : WeierstrassCurve (kbar p)}
    {β₀ : W.toAffine.Point →+ W.toAffine.Point} {L : LiftAt p W β₀} {a : ℂ} {Λ : PeriodPair}
    {C : VariableChange ℂ} (hC : C • Λ.weierstrassCurve = (L.E'.map (place p).V.subtype).map σ.toRingHom)
    (hmul : ∀ z, conj ((mapEquiv σ (L.E'.map (place p).V.subtype)).trans (vcAddEquiv hC)) L.β (toPointHom Λ z) =
      toPointHom Λ (a * z)) :
    ∀ l ∈ Λ.lattice, a * l ∈ Λ.lattice := by
  have hU := Λ.isUniformization_toPoint Λ.discriminant_ne_zero
  intro l hl
  apply hU.2.2
  rw [← toPointHom_apply, ← hmul, toPointHom_apply, PeriodPair.toPoint_of_mem _ _ hl, map_zero]

theorem LiftAt.HasMultiplier.quad {σ : Omega p ≃+* ℂ} {W : WeierstrassCurve (kbar p)}
    {β₀ : W.toAffine.Point →+ W.toAffine.Point} {L : LiftAt p W β₀} {a : ℂ} (s m : ℤ)
    (hchar : ∀ P, β₀ (β₀ P) + m • P = s • β₀ P) {Λ : PeriodPair}
    {C : VariableChange ℂ} (hC : C • Λ.weierstrassCurve = (L.E'.map (place p).V.subtype).map σ.toRingHom)
    (hmul : ∀ z, conj ((mapEquiv σ (L.E'.map (place p).V.subtype)).trans (vcAddEquiv hC)) L.β (toPointHom Λ z) =
      toPointHom Λ (a * z)) :
    a ^ 2 - s * a + m = 0 := by
  have hU := Λ.isUniformization_toPoint Λ.discriminant_ne_zero
  set e := (mapEquiv σ (L.E'.map (place p).V.subtype)).trans (vcAddEquiv hC) with he
  set βΛ := conj e L.β with hβΛ
  have ha' : ∀ z, βΛ (toPointHom Λ z) = toPointHom Λ (a * z) := hmul
  set c := a ^ 2 - s * a + m
  have hω : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  suffices hc : c * Λ.ω₁ = 0 from (mul_eq_zero.1 hc).resolve_right hω
  refine eq_zero_of_forall_div_mem (p := p) Λ ?_
  intro N hN hpN
  set z := Λ.ω₁ / N
  have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNz : (N : ℂ) * z = Λ.ω₁ := by simp only [z]; field_simp
  have htor : N • toPointHom Λ z = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, hNz, toPointHom_apply, PeriodPair.toPoint_of_mem _ _ Λ.ω₁_mem_lattice]
  have hQ : N • e.symm (toPointHom Λ z) = 0 := by rw [← map_nsmul, htor, map_zero]
  have key := L.charPoly_torsion s m hchar hpN _ hQ
  have key' := congrArg e key
  rw [map_add, map_zsmul, map_zsmul] at key'
  have e1 : ∀ R, e (L.β R) = βΛ (e R) := fun R => by rw [hβΛ, conj_apply, AddEquiv.symm_apply_apply]
  simp only [e1, AddEquiv.apply_symm_apply, ha'] at key'
  have hzero : toPointHom Λ (c * z) = 0 := by
    have : c * z = a * (a * z) + m * z - s * (a * z) := by simp only [c]; ring
    rw [this, map_sub, map_add, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, key', sub_self]
  have hmem := hU.2.2 _ hzero
  convert hmem using 1
  simp only [z]; ring

/-! ## The Vélu identity at the one place -/

theorem toPointHom_eq_zero_iff (Λ : PeriodPair) (z : ℂ) : toPointHom Λ z = 0 ↔ z ∈ Λ.lattice :=
  ⟨(Λ.isUniformization_toPoint Λ.discriminant_ne_zero).2.2 z,
    fun h => by rw [toPointHom_apply, PeriodPair.toPoint_of_mem _ _ h]⟩

theorem toPointHom_surjective (Λ : PeriodPair) : Function.Surjective (toPointHom Λ) :=
  (Λ.isUniformization_toPoint Λ.discriminant_ne_zero).2.1

/-- `β' + k`. -/
def LiftAt.shift {W : WeierstrassCurve (kbar p)} {β₀ : W.toAffine.Point →+ W.toAffine.Point} (L : LiftAt p W β₀)
    (k : ℤ) : (L.E'.map (place p).V.subtype).toAffine.Point →+ (L.E'.map (place p).V.subtype).toAffine.Point :=
  L.β + k • AddMonoidHom.id _

/-- **The Vélu identity at the one place.** -/
theorem LiftAt.veluK (σ : Omega p ≃+* ℂ) {W : WeierstrassCurve (kbar p)}
    {β₀ : W.toAffine.Point →+ W.toAffine.Point} (L : LiftAt p W β₀) (s m : ℤ)
    (hchar : ∀ P, β₀ (β₀ P) + m • P = s • β₀ P) {a : ℂ} (h : L.HasMultiplier σ a) (k : ℤ) (N : ℕ)
    (hN : 0 < N) (hNk : (N : ℤ) = m + k * s + k ^ 2) :
    (∃ G, VeluK (L.shift k) ((σ.symm (a + k))⁻¹ ^ 2) G) ∧ Function.Surjective (L.shift k) := by
  obtain ⟨Λ, C, hC, hmul⟩ := h
  have hquad := LiftAt.HasMultiplier.quad s m hchar hC hmul
  have hlat := LiftAt.HasMultiplier.lattice hC hmul
  set EΩ := L.E'.map (place p).V.subtype
  set e := (mapEquiv σ EΩ).trans (vcAddEquiv hC) with he
  set T := toPointHom Λ
  set P : ℂ →+ EΩ.toAffine.Point := e.symm.toAddMonoidHom.comp T with hPdef
  set ψ := L.shift k
  set w : ℂ := a + k
  set w' : ℂ := s + k - a
  have hww : w * w' = N := by
    have : ((N : ℤ) : ℂ) = (m : ℂ) + k * s + k ^ 2 := by exact_mod_cast hNk
    rw [show ((N : ℤ) : ℂ) = (N : ℂ) by norm_cast] at this
    rw [this]; simp only [w, w']; linear_combination (-1 : ℂ) * hquad
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hww; exact hN.ne' (by exact_mod_cast hww.symm)
  have hwl : ∀ l ∈ Λ.lattice, w * l ∈ Λ.lattice := fun l hl => by
    simp only [w, add_mul]
    exact add_mem (hlat l hl) (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ hl)
  have hwl' : ∀ l ∈ Λ.lattice, w' * l ∈ Λ.lattice := fun l hl => by
    simp only [w', sub_mul, add_mul]
    refine sub_mem (add_mem ?_ ?_) (hlat l hl)
    · rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ hl
    · rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ hl
  -- `ψ ∘ P = P ∘ (w ·)`
  have hψP : ∀ z, ψ (P z) = P (w * z) := by
    intro z
    have h1 := hmul z
    rw [conj_apply] at h1
    have h2 : L.β (e.symm (T z)) = e.symm (T (a * z)) := by
      rw [← h1, AddEquiv.symm_apply_apply]
    simp only [ψ, LiftAt.shift, P, AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom]
    rw [h2]
    change e.symm (T (a * z)) + k • e.symm (T z) = e.symm (T (w * z))
    rw [← map_zsmul, ← map_add, ← map_zsmul, ← map_add]
    congr 2
    simp only [w, zsmul_eq_mul]; ring
  have hP0 : ∀ z, P z = 0 ↔ z ∈ Λ.lattice := fun z => by
    simp only [P, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [map_eq_zero_iff _ e.symm.injective]
    exact toPointHom_eq_zero_iff Λ z
  have hPsurj : Function.Surjective P := fun R => by
    obtain ⟨z, hz⟩ := toPointHom_surjective Λ (e R)
    exact ⟨z, by simp only [P, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]; rw [hz,
      AddEquiv.symm_apply_apply]⟩
  -- the `x`-coordinate of `P z`
  have hxP : ∀ z, z ∉ Λ.lattice → xc (P z) = σ.symm (Affine.vcXInv C (℘[Λ] z)) := by
    intro z hz
    have hT : T z = .some _ _ ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        Λ.discriminant_ne_zero.weierstrassCurve_Δ_ne_zero).mp (Λ.equation_weierstrassP hz)) := by
      simp only [T, toPointHom_apply]; exact PeriodPair.toPoint_of_notMem _ _ hz
    simp only [P, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, he,
      AddEquiv.symm_trans_apply]
    rw [hT]
    obtain ⟨h', e'⟩ := vcAddEquiv_symm_some hC ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        Λ.discriminant_ne_zero.weierstrassCurve_Δ_ne_zero).mp (Λ.equation_weierstrassP hz))
    rw [e']
    obtain ⟨h'', e''⟩ := mapEquiv_symm_some σ EΩ h'
    rw [e'']
    rfl
  -- the identity on `ℂ`
  obtain ⟨K, hK⟩ := OrientWP.weierstrassP_mul_eq_sum (L := Λ) hN hww hwl hwl'
  set I := OrientWP.kerIdx Λ w N
  set g := OrientWP.gpt Λ N
  set G : Finset EΩ.toAffine.Point := I.image (fun ij => P (g ij))
  have hPinj : Set.InjOn (fun ij => P (g ij)) I := by
    intro ij hij ij' hij' hpq
    have : P (g ij - g ij') = 0 := by
      simp only at hpq; rw [map_sub, hpq, sub_self]
    rw [hP0] at this
    exact OrientWP.eq_of_gpt_sub_mem hN ((OrientWP.mem_kerIdx Λ).1 hij).1 ((OrientWP.mem_kerIdx Λ).1 hij').1 this
  refine ⟨⟨G, ?_, ?_⟩, ?_⟩
  · intro R
    constructor
    · intro hR
      obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hR
      rw [hψP, hP0]
      exact ((OrientWP.mem_kerIdx Λ).1 hij).2
    · intro hR
      obtain ⟨z, rfl⟩ := hPsurj R
      rw [hψP, hP0] at hR
      have hR' : w * (-z) ∈ Λ.lattice := by rw [mul_neg]; exact neg_mem hR
      obtain ⟨ij, hij, hmem⟩ := OrientWP.exists_kerIdx_add_mem hN hww hwl hwl' hR'
      refine Finset.mem_image.2 ⟨ij, hij, ?_⟩
      have : P (g ij) - P z = 0 := by
        rw [← map_sub, hP0]; simpa [neg_add_eq_sub] using hmem
      exact (sub_eq_zero.1 this)
  · set U : ℂ := ((C.u⁻¹ : ℂˣ) : ℂ) ^ 2
    refine ⟨σ.symm (U * (w⁻¹ ^ 2 * (I.card * C.r) + K - C.r)), ?_⟩
    intro R hR
    obtain ⟨z, rfl⟩ := hPsurj R
    rw [hψP] at hR ⊢
    have hwz : w * z ∉ Λ.lattice := fun h => hR ((hP0 _).2 h)
    have hzg : ∀ ij ∈ I, z + g ij ∉ Λ.lattice := by
      intro ij hij hm
      apply hwz
      have : w * z = w * (z + g ij) - w * g ij := by ring
      rw [this]; exact sub_mem (hwl _ hm) ((OrientWP.mem_kerIdx Λ).1 hij).2
    rw [Finset.sum_image hPinj, hxP _ hwz]
    have hsum : ∑ ij ∈ I, xc (P z + P (g ij)) = σ.symm (∑ ij ∈ I, Affine.vcXInv C (℘[Λ] (z + g ij))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun ij hij => ?_)
      rw [← map_add, hxP _ (hzg ij hij)]
    rw [hsum, hK z]
    have hvc : ∀ x : ℂ, Affine.vcXInv C x = U * (x - C.r) := fun x => rfl
    simp only [hvc]
    rw [show (σ.symm (a + k))⁻¹ ^ 2 = σ.symm (w⁻¹ ^ 2) by
      rw [map_pow, map_inv₀]]
    rw [← map_mul, ← map_add]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro R
    obtain ⟨z, rfl⟩ := hPsurj R
    refine ⟨P (z / w), ?_⟩
    rw [hψP, mul_div_cancel₀ _ hw0]

/-! ## Frobenius at the one place -/

section Frob

variable (p) in
/-- The `p`-power Frobenius on `E(𝔽̄_p)`. -/
abbrev frobPt (x : Model p) :
    ((curve p x).baseChange (kbar p)).toAffine.Point →+ ((curve p x).baseChange (kbar p)).toAffine.Point :=
  Affine.Point.map (W' := curve p x) (FiniteField.frobeniusAlgHom (ZMod p) (kbar p))

/-- A lift of a curve over `𝔽_p` forces the curve to be elliptic. -/
theorem isElliptic_of_liftAt {x : Model p} {β₀ : ((curve p x).baseChange (kbar p)).toAffine.Point →+
    ((curve p x).baseChange (kbar p)).toAffine.Point} (L : LiftAt p ((curve p x).baseChange (kbar p)) β₀) :
    (curve p x).IsElliptic := by
  have h1 : (L.v • L.E'.map (residue (place p).V)).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) L.hΔ
  rw [L.hv, map_Δ] at h1
  have h2 : ((curve p x).baseChange (kbar p)).Δ ≠ 0 := fun h => h1 (by rw [h, map_zero])
  have h3 : (curve p x).Δ ≠ 0 := fun h => h2 (by rw [WeierstrassCurve.baseChange, map_Δ, h, map_zero])
  exact ⟨isUnit_iff_ne_zero.mpr h3⟩

/-- `(π + n)² + m = s(π + n)` for an elliptic model. -/
theorem frobShift_charPoly' (x : Model p) [(curve p x).IsElliptic] (n : ℤ) (P) :
    frobShift p x n (frobShift p x n P) + mOf p (trace p x) n • P = (trace p x + 2 * n) • frobShift p x n P := by
  have h := RH.FrobeniusCount.frobenius_charPoly_ap (k := kbar p) (curve p x)
  set π : AddMonoid.End ((curve p x).baseChange (kbar p)).toAffine.Point := WeilPos.frobeniusPoint (kbar p) (curve p x)
  have hfP : ∀ Q, frobShift p x n Q = π Q + n • Q := fun Q => rfl
  have hP := congrArg (fun f : AddMonoid.End _ => f P) h
  change π (π P) - (curve p x).traceOfFrobenius • π P + (p : ℤ) • P = 0 at hP
  rw [hfP, hfP, map_add, map_zsmul]
  simp only [mOf, trace] at *
  linear_combination (norm := module) hP

theorem conj_add {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (f g : A →+ A) :
    conj e (f + g) = conj e f + conj e g := by
  ext b; simp only [conj_apply, AddMonoidHom.add_apply, map_add]

theorem conj_zsmul_id {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (n : ℤ) :
    conj e (n • AddMonoidHom.id A) = n • AddMonoidHom.id B := by
  ext b; simp only [conj_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_zsmul,
    AddEquiv.apply_symm_apply]

/-- **`β' − n` reduces to Frobenius**: `T(red((β' − n) Q)) = π(T(red Q))`. -/
theorem LiftAt.T_reduce_shift {x : Model p} {n : ℤ}
    (L : LiftAt p ((curve p x).baseChange (kbar p)) (frobShift p x n))
    (Q : (L.E'.map (place p).V.subtype).toAffine.Point) :
    L.T (reduceHom L.hΔ (L.shift (-n) Q)) = betaRes (frobPt p x) (L.T (reduceHom L.hΔ Q)) := by
  have h := L.compat_residue Q
  have hb : betaRes (frobShift p x n) = betaRes (frobPt p x) + n • AddMonoidHom.id _ := by
    unfold betaRes frobShift
    rw [conj_add, conj_zsmul_id]
  rw [hb] at h
  simp only [LiftAt.shift, AddMonoidHom.add_apply, map_add]
  change L.T (reduceHom L.hΔ (L.β Q)) + L.T (reduceHom L.hΔ ((-n) • Q)) = _
  rw [map_zsmul, map_zsmul, ← h]
  change betaRes (frobPt p x) _ + n • _ + (-n) • _ = _
  rw [neg_zsmul, AddMonoidHom.id_apply, add_neg_cancel_right]

theorem betaRes_frobPt_injective (x : Model p) : Function.Injective (betaRes (p := p) (frobPt p x)) := by
  intro R₁ R₂ h
  unfold betaRes at h
  rw [conj_apply, conj_apply] at h
  exact (mapEquiv (place p).φ _).symm.injective (Affine.Point.map_injective _
    ((mapEquiv (place p).φ _).injective h))

theorem betaRes_frobPt_some (x : Model p) {x' y' : kappa p}
    (h : (((curve p x).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Nonsingular x' y') :
    ∃ h', betaRes (frobPt p x) (.some x' y' h) = .some (x' ^ p) (y' ^ p) h' := by
  unfold betaRes
  rw [conj_apply]
  obtain ⟨h₁, e₁⟩ := mapEquiv_symm_some (place p).φ ((curve p x).baseChange (kbar p)) h
  rw [e₁]
  simp only [frobPt]
  rw [Affine.Point.map_some, mapEquiv_some]
  exact some_eq_some' _
    (by rw [FiniteField.coe_frobeniusAlgHom, ZMod.card, map_pow, RingEquiv.apply_symm_apply])
    (by rw [FiniteField.coe_frobeniusAlgHom, ZMod.card, map_pow, RingEquiv.apply_symm_apply])

end Frob

/-! ## Points and reduction -/

section Reduce

theorem exists_nonsingular_of_x {F : Type*} [Field F] [IsAlgClosed F] (E : WeierstrassCurve F) (hΔ : E.Δ ≠ 0)
    (x : F) : ∃ y, E.toAffine.Nonsingular x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * x + E.a₃) * Polynomial.X +
      Polynomial.C (-(x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  refine ⟨y, (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_⟩
  rw [Affine.equation_iff]
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hy
  linear_combination hy

theorem exists_pow_ne_self (F : Type*) [Field F] [IsAlgClosed F] {q : ℕ} (hq : 1 < q) : ∃ y : F, y ^ q ≠ y := by
  by_contra h
  push Not at h
  have hne : (Polynomial.X ^ q - Polynomial.X : Polynomial F) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ((Polynomial.X ^ q - Polynomial.X : Polynomial F).roots.toFinset)
  apply hy
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
  simp [Polynomial.IsRoot, h y]

variable {W : WeierstrassCurve (kbar p)} {β₀ : W.toAffine.Point →+ W.toAffine.Point}

/-- A point whose reduction is affine has integral `x`, reducing to the reduced `x`. -/
theorem xc_mem_of_reduceHom_eq_some (L : LiftAt p W β₀) {R : (L.E'.map (place p).V.subtype).toAffine.Point}
    {xb yb : kappa p} {h : (L.E'.map (residue (place p).V)).toAffine.Nonsingular xb yb}
    (hR : reduceHom L.hΔ R = .some xb yb h) :
    ∃ hx : xc R ∈ (place p).V, residue (place p).V ⟨xc R, hx⟩ = xb := by
  cases R with
  | zero =>
    rw [show reduceHom L.hΔ (Affine.Point.zero : (L.E'.map (place p).V.subtype).toAffine.Point) = 0 from
      map_zero _] at hR
    cases hR
  | some x y h₀ =>
    change reducePoint L.hΔ (.some x y h₀) = _ at hR
    by_cases hx : x ∈ (place p).V
    · refine ⟨hx, ?_⟩
      rw [reducePoint_some_of_mem _ _ hx] at hR
      exact (Affine.Point.some.inj hR).1
    · rw [reducePoint_some_of_notMem _ _ hx] at hR
      cases hR

end Reduce

/-! ## (O2) -/

theorem LiftAt.reduce_shift_some {x : Model p} {n : ℤ}
    (L : LiftAt p ((curve p x).baseChange (kbar p)) (frobShift p x n))
    {R : (L.E'.map (place p).V.subtype).toAffine.Point} {xb yb : kappa p}
    {h : (L.E'.map (residue (place p).V)).toAffine.Nonsingular xb yb} (hR : reduceHom L.hΔ R = .some xb yb h) :
    ∃ y' h', reduceHom L.hΔ (L.shift (-n) R) =
      .some (Affine.vcX L.v ((Affine.vcXInv L.v xb) ^ p)) y' h' := by
  have h1 := L.T_reduce_shift R
  rw [hR] at h1
  obtain ⟨h₂, e₂⟩ := vcAddEquiv_symm_some L.hv h
  have hT : L.T (.some xb yb h) = .some _ _ h₂ := e₂
  rw [hT] at h1
  obtain ⟨h₃, e₃⟩ := betaRes_frobPt_some x h₂
  rw [e₃] at h1
  have h4 : reduceHom L.hΔ (L.shift (-n) R) = L.T.symm (.some _ _ h₃) := by
    rw [← h1, AddEquiv.symm_apply_apply]
  rw [h4]
  have e5 : L.T.symm (.some _ _ h₃) = vcAddEquiv L.hv (.some _ _ h₃) := by
    simp only [LiftAt.T, AddEquiv.symm_symm]
  rw [e5, vcAddEquiv_apply, equivOfVariableChangeEq_some]
  exact ⟨_, _, rfl⟩

/-- **(O2) The multiplier of a lift of `π + n` is `n` modulo the maximal ideal of the one place.** -/
theorem multiplierMemMaximal : MultiplierMemMaximal p := by
  intro x n L σ a ha
  have := isElliptic_of_liftAt L
  set t := trace p x
  set s : ℤ := t + 2 * n
  set m : ℤ := mOf p t n
  have hchar : ∀ P, frobShift p x n (frobShift p x n P) + m • P = s • frobShift p x n P :=
    frobShift_charPoly' x n
  set V := (place p).V
  obtain ⟨Λ, C, hC, hmul⟩ := id ha
  have hquad := LiftAt.HasMultiplier.quad s m hchar hC hmul
  set γ := σ.symm a - n with hγdef
  have hγq : γ ^ 2 - t * γ + p = 0 := by
    have h1 := congrArg σ.symm hquad
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero] at h1
    simp only [s, m, mOf] at h1
    push_cast at h1
    rw [hγdef]
    linear_combination h1
  have hγV : γ ∈ V := by
    apply mem_of_isIntegral_witt V (place p).hV
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (t : WittVector p (kbar p)) * Polynomial.X +
      Polynomial.C (p : WittVector p (kbar p)), by monicity!, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_intCast, map_natCast]
    linear_combination hγq
  by_contra hγm
  have hγinv : γ⁻¹ ∈ V := V.inv_mem_of_notMem_nonunits hγm
  set c := (σ.symm (a + ((-n : ℤ) : ℂ)))⁻¹ ^ 2
  have hc : c = γ⁻¹ ^ 2 := by
    simp only [c, γ, map_add, map_neg, map_intCast, Int.cast_neg, sub_eq_add_neg]
  have hcV : c ∈ V := hc ▸ pow_mem hγinv 2
  obtain ⟨⟨G, hGmem, K, hK⟩, -⟩ := L.veluK σ s m hchar ha (-n) p hp.out.pos
    (by simp only [s, m, mOf]; ring)
  have hGred : ∀ Q ∈ G, reduceHom L.hΔ Q = 0 := by
    intro Q hQ
    have h1 := L.T_reduce_shift Q
    rw [(hGmem Q).1 hQ, map_zero, map_zero] at h1
    apply L.T.injective
    rw [map_zero]
    exact betaRes_frobPt_injective x (by rw [map_zero]; exact h1.symm)
  have hred_ne : ∀ R, reduceHom L.hΔ R ≠ 0 → L.shift (-n) R ≠ 0 := by
    intro R hR h0
    have h1 := L.T_reduce_shift R
    rw [h0, map_zero, map_zero] at h1
    apply hR
    apply L.T.injective
    rw [map_zero]
    exact betaRes_frobPt_injective x (by rw [map_zero]; exact h1.symm)
  have : HenselianLocalRing V := ValuationSubring.henselianLocalRing_of_isAlgClosed V
  have : IsAlgClosed (kappa p) := ValuationSubring.isAlgClosed_residueField V
  have hsurj := reduceHom_surjective_of_henselianLocalRing L.hΔ
  -- the residue identity at a point with affine reduction
  have hres : ∀ (R : (L.E'.map V.subtype).toAffine.Point) (xb yb : kappa p)
      (h : (L.E'.map (residue V)).toAffine.Nonsingular xb yb), reduceHom L.hΔ R = .some xb yb h →
      ∃ (h1 : xc (L.shift (-n) R) ∈ V) (h2 : ∑ Q ∈ G, xc (R + Q) ∈ V),
        residue V ⟨xc (L.shift (-n) R), h1⟩ = Affine.vcX L.v ((Affine.vcXInv L.v xb) ^ p) ∧
        residue V ⟨∑ Q ∈ G, xc (R + Q), h2⟩ = G.card * xb := by
    intro R xb yb h hR
    obtain ⟨y', h', e'⟩ := L.reduce_shift_some hR
    obtain ⟨h1, e1⟩ := xc_mem_of_reduceHom_eq_some L e'
    have hQ : ∀ Q ∈ G, ∃ hq : xc (R + Q) ∈ V, residue V ⟨xc (R + Q), hq⟩ = xb := by
      intro Q hQ
      have : reduceHom L.hΔ (R + Q) = .some xb yb h := by rw [map_add, hGred Q hQ, add_zero, hR]
      exact xc_mem_of_reduceHom_eq_some L this
    have h2 : ∑ Q ∈ G, xc (R + Q) ∈ V := V.toSubring.sum_mem (fun Q hq => (hQ Q hq).1)
    refine ⟨h1, h2, e1, ?_⟩
    have hsplit : (⟨∑ Q ∈ G, xc (R + Q), h2⟩ : V) =
        ∑ Q ∈ G.attach, (⟨xc (R + Q.1), (hQ Q.1 Q.2).1⟩ : V) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (Finset.sum_attach G (fun Q => xc (R + Q))).symm
    rw [hsplit, map_sum]
    rw [Finset.sum_congr rfl (fun Q _ => (hQ Q.1 Q.2).2), Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  -- `K ∈ V`
  obtain ⟨yb₀, h₀⟩ := exists_nonsingular_of_x _ L.hΔ (0 : kappa p)
  obtain ⟨R₀, hR₀⟩ := hsurj (.some 0 yb₀ h₀)
  have hKV : K ∈ V := by
    obtain ⟨h1, h2, -, -⟩ := hres R₀ 0 yb₀ h₀ hR₀
    have e := hK R₀ (hred_ne R₀ (by rw [hR₀]; exact Affine.Point.some_ne_zero h₀))
    have : K = xc (L.shift (-n) R₀) - c * ∑ Q ∈ G, xc (R₀ + Q) := by rw [e]; ring
    rw [this]
    exact V.toSubring.sub_mem h1 (V.toSubring.mul_mem hcV h2)
  -- the residue identity for every `xb`
  set A : kappa p := residue V ⟨c, hcV⟩ * G.card
  set B : kappa p := residue V ⟨K, hKV⟩
  have hid : ∀ xb : kappa p, Affine.vcX L.v ((Affine.vcXInv L.v xb) ^ p) = A * xb + B := by
    intro xb
    obtain ⟨yb, h⟩ := exists_nonsingular_of_x _ L.hΔ xb
    obtain ⟨R, hR⟩ := hsurj (.some xb yb h)
    obtain ⟨h1, h2, e1, e2⟩ := hres R xb yb h hR
    have e := hK R (hred_ne R (by rw [hR]; exact Affine.Point.some_ne_zero h))
    have : (⟨xc (L.shift (-n) R), h1⟩ : V) = ⟨c, hcV⟩ * ⟨∑ Q ∈ G, xc (R + Q), h2⟩ + ⟨K, hKV⟩ :=
      Subtype.ext e
    rw [← e1, this, map_add, map_mul, e2]
    simp only [A, B]; ring
  -- so `y^p = y` on `κ(V)`
  have hu : ((L.v.u : (kappa p)ˣ) : kappa p) ^ 2 ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hvc : ∀ y : kappa p, Affine.vcX L.v y = (L.v.u : kappa p) ^ 2 * y + L.v.r := fun _ => rfl
  have hy : ∀ y : kappa p, Affine.vcX L.v (y ^ p) = A * Affine.vcX L.v y + B := by
    intro y
    have := hid (Affine.vcX L.v y)
    rwa [Affine.vcXInv_vcX] at this
  have h0 := hy 0
  have h1 := hy 1
  simp only [hvc, zero_pow hp.out.ne_zero, one_pow, mul_zero, mul_one, zero_add] at h0 h1
  have hA : A = 1 := by
    have : (L.v.u : kappa p) ^ 2 * (A - 1) = 0 := by linear_combination h0 - h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hu)
  have hB : B = 0 := by rw [hA] at h0; linear_combination -h0
  obtain ⟨y, hyne⟩ := exists_pow_ne_self (kappa p) hp.out.one_lt
  apply hyne
  have h2 := hy y
  simp only [hvc] at h2
  rw [hA, hB] at h2
  have : (L.v.u : kappa p) ^ 2 * (y ^ p - y) = 0 := by linear_combination h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hu)

/-! ## The Vélu constant is determined by the endomorphism -/

theorem velu_const_unique {F : Type*} [Field F] [IsAlgClosed F] {E : WeierstrassCurve F} (hΔ : E.Δ ≠ 0)
    {ψ : E.toAffine.Point →+ E.toAffine.Point} (hsurj : Function.Surjective ψ) {c₁ c₂ : F}
    {G₁ G₂ : Finset E.toAffine.Point} (h₁ : VeluK ψ c₁ G₁) (h₂ : VeluK ψ c₂ G₂) : c₁ = c₂ := by
  obtain ⟨hG₁, K₁, hK₁⟩ := h₁
  obtain ⟨hG₂, K₂, hK₂⟩ := h₂
  have hG : G₁ = G₂ := Finset.ext fun R => (hG₁ R).trans (hG₂ R).symm
  subst hG
  obtain ⟨y₀, h₀⟩ := exists_nonsingular_of_x E hΔ 0
  obtain ⟨y₁, h₁'⟩ := exists_nonsingular_of_x E hΔ 1
  obtain ⟨S₀, hS₀⟩ := hsurj (.some 0 y₀ h₀)
  obtain ⟨S₁, hS₁⟩ := hsurj (.some 1 y₁ h₁')
  have hne₀ : ψ S₀ ≠ 0 := by rw [hS₀]; exact Affine.Point.some_ne_zero h₀
  have hne₁ : ψ S₁ ≠ 0 := by rw [hS₁]; exact Affine.Point.some_ne_zero h₁'
  have e₀₁ := hK₁ S₀ hne₀
  have e₀₂ := hK₂ S₀ hne₀
  have e₁₁ := hK₁ S₁ hne₁
  have e₁₂ := hK₂ S₁ hne₁
  rw [hS₀, xc_some] at e₀₁ e₀₂
  rw [hS₁, xc_some] at e₁₁ e₁₂
  by_contra hc
  have hc' : c₁ - c₂ ≠ 0 := sub_ne_zero.2 hc
  have h3 : (c₁ - c₂) * (∑ Q ∈ G₁, xc (S₀ + Q) - ∑ Q ∈ G₁, xc (S₁ + Q)) = 0 := by
    linear_combination -e₀₁ + e₀₂ + e₁₁ - e₁₂
  have hSig := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hc')
  have : (0 : F) = 1 := by linear_combination e₀₁ - e₁₁ + c₁ * hSig
  exact zero_ne_one this

/-- **Transport of the Vélu identity** along a point bijection that acts by a field automorphism on `x`. -/
theorem VeluK.transport {F : Type*} [Field F] {E E' : WeierstrassCurve F}
    (τ : E.toAffine.Point ≃+ E'.toAffine.Point) (f : F ≃+* F) (hτ : ∀ R, xc (τ R) = f (xc R))
    {ψ : E.toAffine.Point →+ E.toAffine.Point} {c : F} {G : Finset E.toAffine.Point} (h : VeluK ψ c G) :
    VeluK (conj τ ψ) (f c) (G.map τ.toEquiv.toEmbedding) := by
  obtain ⟨hG, K, hK⟩ := h
  refine ⟨fun R' => ?_, f K, fun R' hR' => ?_⟩
  · rw [Finset.mem_map_equiv, conj_apply, map_eq_zero_iff _ τ.injective]
    exact hG _
  · rw [conj_apply] at hR' ⊢
    have hne : ψ (τ.symm R') ≠ 0 := fun h0 => hR' (by rw [h0, map_zero])
    rw [hτ, hK _ hne, map_add, map_mul, map_sum, Finset.sum_map]
    congr 2
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [← hτ, map_add, AddEquiv.apply_symm_apply]
    rfl

/-! ## `√−p ∉ K₀` and the automorphism swapping its signs -/

variable (p) in
theorem not_sq_eq_neg_p (c : K0 p) : c ^ 2 ≠ -(p : K0 p) := by
  intro hc
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p (kbar p)) c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hinj := IsFractionRing.injective (WittVector p (kbar p)) (K0 p)
  have hbK : algebraMap (WittVector p (kbar p)) (K0 p) b ≠ 0 := by
    rw [map_ne_zero_iff _ hinj]; exact hb0
  have h1 : algebraMap (WittVector p (kbar p)) (K0 p) (a ^ 2) =
      algebraMap (WittVector p (kbar p)) (K0 p) (-(p : WittVector p (kbar p)) * b ^ 2) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hbK)] at hc
    simp only [map_pow, map_mul, map_neg, map_natCast]
    rw [hc]
  have h2 : a ^ 2 = -(p : WittVector p (kbar p)) * b ^ 2 := hinj h1
  have hirr : Irreducible (p : WittVector p (kbar p)) := WittVector.irreducible p
  have hp0 : (p : WittVector p (kbar p)) ≠ 0 := hirr.ne_zero
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h3 : (p : WittVector p (kbar p)) * b ^ 2 = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact hp0 h
    · exact hb0 (pow_eq_zero_iff two_ne_zero |>.1 h)
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hirr
  obtain ⟨l, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hirr
  have h3 : ((u ^ 2 : (WittVector p (kbar p))ˣ) : WittVector p (kbar p)) * (p : WittVector p (kbar p)) ^ (2 * k) =
      ((-(v ^ 2) : (WittVector p (kbar p))ˣ) : WittVector p (kbar p)) * (p : WittVector p (kbar p)) ^ (2 * l + 1) := by
    simp only [Units.val_pow_eq_pow_val, Units.val_neg]
    rw [hu, hv] at h2
    linear_combination h2
  have := IsDiscreteValuationRing.unit_mul_pow_congr_pow hirr hirr _ _ _ _ h3
  omega

theorem exists_algEquiv_neg (δ : Omega p) (hδ : δ ^ 2 = -(p : Omega p)) :
    ∃ ψ : Omega p ≃ₐ[K0 p] Omega p, ψ δ = -δ := by
  set f : Polynomial (K0 p) := Polynomial.X ^ 2 + Polynomial.C (p : K0 p)
  have hmon : f.Monic := by simp only [f]; monicity!
  have hdeg : f.natDegree = 2 := by simp only [f]; compute_degree!
  have hirr : Irreducible f := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) (fun c hc => not_sq_eq_neg_p p c (by
      simp only [f, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hc
      linear_combination hc))
  have h1 : f = minpoly (K0 p) δ := minpoly.eq_of_irreducible_of_monic hirr (by
    simp only [f, map_add, map_pow, Polynomial.aeval_X, map_natCast]
    rw [hδ]; ring) hmon
  have h2 : f = minpoly (K0 p) (-δ) := minpoly.eq_of_irreducible_of_monic hirr (by
    simp only [f, map_add, map_pow, Polynomial.aeval_X, map_natCast, neg_sq]
    rw [hδ]; ring) hmon
  obtain ⟨ψ, hψ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K0 p) (E := Omega p)).1 (h2.symm.trans h1)
  exact ⟨ψ, hψ⟩

/-! ## Moving a lift by an automorphism over `K₀` -/

/-- `ψ` restricted to the one place. -/
def placeEquiv (ψ : Omega p ≃ₐ[K0 p] Omega p) : (place p).V ≃+* (place p).V where
  toFun v := ⟨ψ v, (mem_place_iff_of_algEquiv ψ v).2 v.2⟩
  invFun v := ⟨ψ.symm v, by rw [← mem_place_iff_of_algEquiv ψ, AlgEquiv.apply_symm_apply]; exact v.2⟩
  left_inv v := Subtype.ext (ψ.symm_apply_apply v)
  right_inv v := Subtype.ext (ψ.apply_symm_apply v)
  map_mul' _ _ := Subtype.ext (map_mul ψ _ _)
  map_add' _ _ := Subtype.ext (map_add ψ _ _)

@[simp] theorem coe_placeEquiv (ψ : Omega p ≃ₐ[K0 p] Omega p) (v : (place p).V) :
    ((placeEquiv ψ v : (place p).V) : Omega p) = ψ v := rfl

/-- **`ψ` acts trivially on `κ(V)`**: every residue is the residue of a Witt vector, which `ψ` fixes. -/
theorem residue_placeEquiv (ψ : Omega p ≃ₐ[K0 p] Omega p) (v : (place p).V) :
    residue (place p).V (placeEquiv ψ v) = residue (place p).V v := by
  set a₀ := (place p).φ.symm (residue (place p).V v)
  set wv : WittVector p (kbar p) := WittVector.mk p (fun _ => a₀)
  have hw : residue (place p).V ⟨wittToΩ p (kbar p) (Omega p) wv, (place p).hV wv⟩ =
      residue (place p).V v := by
    rw [← (place p).hφ wv]
    simp only [wv, WittVector.coeff_mk, a₀, RingEquiv.apply_symm_apply]
  have h1 : (v : Omega p) - wittToΩ p (kbar p) (Omega p) wv ∈ (place p).V.nonunits :=
    ((place p).V.residue_eq_residue_iff_sub_mem_nonunits v.2 ((place p).hV wv)).1 hw.symm
  have h2 : (ψ : Omega p ≃+* Omega p) ((v : Omega p) - wittToΩ p (kbar p) (Omega p) wv) ∈
      (place p).V.nonunits := by
    rw [← mem_nonunits_comap_iff, comap_place_of_algEquiv]; exact h1
  have hfix : ψ (wittToΩ p (kbar p) (Omega p) wv) = wittToΩ p (kbar p) (Omega p) wv := ψ.commutes _
  have h3 : ψ (v : Omega p) - ψ (wittToΩ p (kbar p) (Omega p) wv) ∈ (place p).V.nonunits := by
    have h4 := h2; rw [map_sub] at h4; exact h4
  rw [hfix] at h3
  rw [← hw]
  exact ((place p).V.residue_eq_residue_iff_sub_mem_nonunits _ _).2 h3

theorem map_residue_placeEquiv (ψ : Omega p ≃ₐ[K0 p] Omega p) (E : WeierstrassCurve (place p).V) :
    (E.map (placeEquiv ψ).toRingHom).map (residue (place p).V) = E.map (residue (place p).V) := by
  rw [WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext fun v => residue_placeEquiv ψ v

theorem map_subtype_placeEquiv (ψ : Omega p ≃ₐ[K0 p] Omega p) (E : WeierstrassCurve (place p).V) :
    (E.map (placeEquiv ψ).toRingHom).map (place p).V.subtype =
      (E.map (place p).V.subtype).map (ψ : Omega p ≃+* Omega p).toRingHom := by
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  rfl

variable {W : WeierstrassCurve (kbar p)} {β₀ : W.toAffine.Point →+ W.toAffine.Point}

/-- The points of `E'_Ω` moved by `ψ`. -/
def transportEquiv (L : LiftAt p W β₀) (ψ : Omega p ≃ₐ[K0 p] Omega p) :
    (L.E'.map (place p).V.subtype).toAffine.Point ≃+
      ((L.E'.map (placeEquiv ψ).toRingHom).map (place p).V.subtype).toAffine.Point :=
  mapEquiv (ψ : Omega p ≃+* Omega p) (L.E'.map (place p).V.subtype)

theorem transportEquiv_some (L : LiftAt p W β₀) (ψ : Omega p ≃ₐ[K0 p] Omega p) {x y : Omega p}
    (h : (L.E'.map (place p).V.subtype).toAffine.Nonsingular x y) :
    ∃ h' : ((L.E'.map (placeEquiv ψ).toRingHom).map (place p).V.subtype).toAffine.Nonsingular (ψ x) (ψ y),
      transportEquiv L ψ (.some x y h) = .some (ψ x) (ψ y) h' :=
  ⟨((L.E'.map (place p).V.subtype).toAffine.map_nonsingular (ψ : Omega p ≃+* Omega p).toRingHom.injective x y).mpr h,
    rfl⟩

theorem xc_transportEquiv (L : LiftAt p W β₀) (ψ : Omega p ≃ₐ[K0 p] Omega p)
    (R : (L.E'.map (place p).V.subtype).toAffine.Point) :
    xc (transportEquiv L ψ R) = (ψ : Omega p ≃+* Omega p) (xc R) := by
  cases R with
  | zero => rw [show (Affine.Point.zero : (L.E'.map (place p).V.subtype).toAffine.Point) = 0 from rfl, map_zero,
      xc_zero, xc_zero, map_zero]
  | some x y h =>
    obtain ⟨h', e⟩ := transportEquiv_some L ψ h
    rw [e, xc_some, xc_some]; rfl

theorem reduceHom_apply_eq {L : Type*} [Field L] [DecidableEq L] {A : ValuationSubring L}
    [DecidableEq (ResidueField A)] {E : WeierstrassCurve A} (hΔ : (E.map (residue A)).Δ ≠ 0)
    (P : (E.map A.subtype).toAffine.Point) : reduceHom hΔ P = reducePoint hΔ P := rfl

theorem symm_reduce_transport (L : LiftAt p W β₀) (ψ : Omega p ≃ₐ[K0 p] Omega p)
    (hΔ' : ((L.E'.map (placeEquiv ψ).toRingHom).map (residue (place p).V)).Δ ≠ 0)
    (hv' : L.v • (L.E'.map (placeEquiv ψ).toRingHom).map (residue (place p).V) = W.map (place p).φ.toRingHom)
    (R : (L.E'.map (place p).V.subtype).toAffine.Point) :
    (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' (transportEquiv L ψ R)) =
      (Affine.Point.equivOfVariableChangeEq L.hv).symm (reduceHom L.hΔ R) := by
  rw [← vcAddEquiv_symm_apply, ← vcAddEquiv_symm_apply]
  cases R with
  | zero =>
    rw [show (Affine.Point.zero : (L.E'.map (place p).V.subtype).toAffine.Point) = 0 from rfl]
    simp only [map_zero]
  | some x y h =>
    obtain ⟨h', e⟩ := transportEquiv_some L ψ h
    rw [e]
    by_cases hx : x ∈ (place p).V
    · have hψx : ψ x ∈ (place p).V := (mem_place_iff_of_algEquiv ψ x).2 hx
      rw [reduceHom_apply_eq, reduceHom_apply_eq, reducePoint_some_of_mem _ _ hψx, reducePoint_some_of_mem _ _ hx]
      have hy : y ∈ (place p).V := Affine.Y_mem_of_X_mem L.E' h.1 hx
      have hψy : ψ y ∈ (place p).V := Affine.Y_mem_of_X_mem _ h'.1 hψx
      obtain ⟨g₁, e₁⟩ := vcAddEquiv_symm_some hv'
        (Affine.nonsingular_residue (L.E'.map (placeEquiv ψ).toRingHom) hΔ' (x := ⟨ψ x, hψx⟩)
          (y := ⟨ψ y, hψy⟩) h'.1)
      obtain ⟨g₂, e₂⟩ := vcAddEquiv_symm_some L.hv
        (Affine.nonsingular_residue L.E' L.hΔ (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h.1)
      rw [e₁, e₂]
      have rx : residue (place p).V ⟨ψ x, hψx⟩ = residue (place p).V ⟨x, hx⟩ :=
        residue_placeEquiv ψ ⟨x, hx⟩
      have ry : residue (place p).V ⟨ψ y, hψy⟩ = residue (place p).V ⟨y, hy⟩ :=
        residue_placeEquiv ψ ⟨y, hy⟩
      exact some_congr' (by rw [rx]) (by rw [rx, ry]) _ _
    · have hψx : ψ x ∉ (place p).V := fun h1 => hx ((mem_place_iff_of_algEquiv ψ x).1 h1)
      rw [reduceHom_apply_eq, reduceHom_apply_eq, reducePoint_some_of_notMem _ _ hψx,
        reducePoint_some_of_notMem _ _ hx, map_zero, map_zero]

/-- **The lift moved by `ψ ∈ Aut(Ω/K₀)`**: `ψ` preserves the one place and acts trivially on its residue field, so
`(E'^ψ, ψ β' ψ⁻¹)` is again a lift of `(W, β₀)` at the one place. -/
def LiftAt.transport (L : LiftAt p W β₀) (ψ : Omega p ≃ₐ[K0 p] Omega p) : LiftAt p W β₀ :=
  have hΔ' : ((L.E'.map (placeEquiv ψ).toRingHom).map (residue (place p).V)).Δ ≠ 0 := by
    rw [map_residue_placeEquiv]; exact L.hΔ
  have hv' : L.v • (L.E'.map (placeEquiv ψ).toRingHom).map (residue (place p).V) =
      W.map (place p).φ.toRingHom := by
    rw [map_residue_placeEquiv]; exact L.hv
  { E' := L.E'.map (placeEquiv ψ).toRingHom
    hΔ := hΔ'
    v := L.v
    hv := hv'
    β := conj (transportEquiv L ψ) L.β
    hβ := conj_mapEquiv_mem_rationalHomSet (ψ : Omega p ≃+* Omega p) (L.E'.map (place p).V.subtype) L.hβ
    compat := fun Q P₀ hQ => by
      have hQR : Q = transportEquiv L ψ ((transportEquiv L ψ).symm Q) := (AddEquiv.apply_symm_apply _ _).symm
      rw [hQR, symm_reduce_transport L ψ hΔ' hv'] at hQ
      rw [L.compat _ P₀ hQ, ← symm_reduce_transport L ψ hΔ' hv', conj_apply] }

theorem LiftAt.transport_shift (L : LiftAt p W β₀) (ψ : Omega p ≃ₐ[K0 p] Omega p) (k : ℤ) :
    conj (transportEquiv L ψ) (L.shift k) = (L.transport ψ).shift k := by
  simp only [LiftAt.shift, conj_add, conj_zsmul_id]
  rfl

theorem LiftAt.Δ_ne_zero (L : LiftAt p W β₀) : (L.E'.map (place p).V.subtype).Δ ≠ 0 := by
  rw [map_Δ]
  intro h0
  apply L.hΔ
  rw [map_Δ, show L.E'.Δ = 0 from Subtype.ext h0, map_zero]

/-! ## (O3) -/

/-- **(O3) At trace `0` the multiplier of a lift can be swapped for the other root.** -/
theorem swapLift : SwapLift p := by
  intro x ht0 n L σ a ha
  have := isElliptic_of_liftAt L
  set t := trace p x
  set s : ℤ := t + 2 * n
  set m : ℤ := mOf p t n
  have hchar : ∀ P, frobShift p x n (frobShift p x n P) + m • P = s • frobShift p x n P :=
    frobShift_charPoly' x n
  obtain ⟨Λ, C, hC, hmul⟩ := id ha
  have hquad := LiftAt.HasMultiplier.quad s m hchar hC hmul
  set δ := σ.symm a - n with hδdef
  have hδ : δ ^ 2 = -(p : Omega p) := by
    have h1 := congrArg σ.symm hquad
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero] at h1
    simp only [s, m, mOf, t, ht0] at h1
    push_cast at h1
    rw [hδdef]
    linear_combination h1
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_neg δ hδ
  set L' := L.transport ψ
  obtain ⟨Λ', C', hC', b, hmul', -, hquad'⟩ := L'.exists_multiplier σ s m hchar
  have hb : L'.HasMultiplier σ b := ⟨Λ', C', hC', hmul'⟩
  have hab : (b - a) * (b - (s - a)) = 0 := by linear_combination hquad' - hquad
  have hs : (s : ℂ) = 2 * n := by simp only [s, t, ht0]; push_cast; ring
  rcases mul_eq_zero.1 hab with h | h
  · exfalso
    have hba : b = a := sub_eq_zero.1 h
    set k : ℤ := 1 - n
    have hN : ((p + 1 : ℕ) : ℤ) = m + k * s + k ^ 2 := by
      simp only [m, s, k, mOf, t, ht0]; push_cast; ring
    obtain ⟨⟨G₁, hG₁⟩, hsurj₁⟩ := L'.veluK σ s m hchar hb k (p + 1) (Nat.succ_pos p) hN
    obtain ⟨⟨G, hG⟩, -⟩ := L.veluK σ s m hchar ha k (p + 1) (Nat.succ_pos p) hN
    have hG' := VeluK.transport (transportEquiv L ψ) (ψ : Omega p ≃+* Omega p) (xc_transportEquiv L ψ) hG
    rw [LiftAt.transport_shift] at hG'
    have hc := velu_const_unique (LiftAt.Δ_ne_zero L') hsurj₁ hG₁ hG'
    rw [hba] at hc
    have e1 : σ.symm (a + (k : ℂ)) = δ + 1 := by
      simp only [k, δ, map_add, map_intCast]; push_cast; ring
    rw [e1, map_pow, map_inv₀, map_add, map_one] at hc
    change (δ + 1)⁻¹ ^ 2 = (ψ δ + 1)⁻¹ ^ 2 at hc
    rw [hψ, inv_pow, inv_pow, inv_inj] at hc
    have h4 : (4 : Omega p) * δ = 0 := by linear_combination hc
    have hδ0 : δ = 0 := (mul_eq_zero.1 h4).resolve_left (by norm_num)
    rw [hδ0] at hδ
    have : (p : Omega p) = 0 := by linear_combination hδ
    exact hp.out.ne_zero (by exact_mod_cast this)
  · refine ⟨L', ?_⟩
    have hb' : b = 2 * n - a := by rw [← hs]; exact sub_eq_zero.1 h
    rw [← hb']
    exact hb

end RH.DeuringCount
