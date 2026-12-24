import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.Symmetry
import Mathlib.MeasureTheory.Integral.Prod

/-! # Concrete 4D Osterwalder–Seiler Site Reflection Positivity (`YMCentre/Reflection/Positivity.lean`)
**Status:** `[UNREFEREED — solo-driver mode]` (`clay_complete = false`, `0` Clay seams `PROVED`). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Reflection
open StatementsV3 MeasureTheory

instance instNeZeroTwoMul (M : ℕ) [NeZero M] : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩
def isBdryLink (M : ℕ) (e : LatticeSite (2 * M) × Fin 4) : Bool := (e.2 != 0) && (decide ((e.1 0).val = 0) || decide ((e.1 0).val = M))
def isPosLink (M : ℕ) (e : LatticeSite (2 * M) × Fin 4) : Bool := if e.2 = 0 then decide ((e.1 0).val < M) else decide (0 < (e.1 0).val ∧ (e.1 0).val < M)
def isNegLink (M : ℕ) (e : LatticeSite (2 * M) × Fin 4) : Bool := if e.2 = 0 then decide (M ≤ (e.1 0).val) else decide (M < (e.1 0).val)
def SupportedOnPosHalf {N M : ℕ} (F : LatticeConfig N (2 * M) → ℝ) : Prop :=
  ∀ U U' : LatticeConfig N (2 * M), (∀ x μ, isNegLink M (x, μ) = false → U x μ = U' x μ) → F U = F U'
abbrev BdryLinks (M : ℕ) : Type := { e : LatticeSite (2 * M) × Fin 4 // isBdryLink M e = true }
abbrev PosLinks (M : ℕ) : Type := { e : LatticeSite (2 * M) × Fin 4 // isPosLink M e = true }
private lemma link_trichotomy {M : ℕ} [NeZero M] (e : LatticeSite (2 * M) × Fin 4) :
    (isBdryLink M e = true ∧ isPosLink M e = false ∧ isNegLink M e = false) ∨
    (isBdryLink M e = false ∧ isPosLink M e = true ∧ isNegLink M e = false) ∨ (isBdryLink M e = false ∧ isPosLink M e = false ∧ isNegLink M e = true) := by
  have hv := ZMod.val_lt (e.1 0); unfold isBdryLink isPosLink isNegLink; by_cases hμ : e.2 = 0
  · rw [if_pos hμ, if_pos hμ, show (e.2 != 0) = false by simp [hμ], Bool.false_and]; rcases lt_or_ge (e.1 0).val M with h | h <;>
      [exact .inr (.inl ⟨rfl, decide_eq_true h, decide_eq_false (by omega)⟩); exact .inr (.inr ⟨rfl, decide_eq_false (by omega), decide_eq_true h⟩)]
  · rw [if_neg hμ, if_neg hμ, bne_iff_ne.mpr hμ, Bool.true_and]
    rcases (by omega : ((e.1 0).val = 0 ∨ (e.1 0).val = M) ∨ (0 < (e.1 0).val ∧ (e.1 0).val < M) ∨ M < (e.1 0).val) with (h | h) | h | h <;>
      [exact .inl ⟨by rw [decide_eq_true h, Bool.true_or], decide_eq_false (by omega), decide_eq_false (by omega)⟩;
       exact .inl ⟨by rw [decide_eq_true h, Bool.or_true], decide_eq_false (by omega), decide_eq_false (by omega)⟩;
       exact .inr (.inl ⟨by rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl, decide_eq_true h, decide_eq_false (by omega)⟩);
       exact .inr (.inr ⟨by rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl, decide_eq_false (by omega), decide_eq_true h⟩)]
abbrev linkReflect {L : ℕ} (e : LatticeSite L × Fin 4) : LatticeSite L × Fin 4 := siteReflectLink e
private lemma linkReflect_involutive {L : ℕ} (e : LatticeSite L × Fin 4) : linkReflect (linkReflect e) = e := siteReflectLink_involutive e
@[simp] private lemma linkReflect_snd {L : ℕ} (e : LatticeSite L × Fin 4) : (linkReflect e).2 = e.2 := siteReflectLink_snd e
private lemma val_shift_zero {M : ℕ} [NeZero M] (x : LatticeSite (2 * M)) : (latticeShift x 0 0).val = ((x 0).val + 1) % (2 * M) := by
  have h2M : 2 * M ≠ 1 := by have := NeZero.pos M; omega
  simp only [latticeShift, Pi.add_apply, Pi.single_eq_same, ZMod.val_add, ZMod.val_one'' h2M]
private lemma isPosLink_linkReflect {M : ℕ} [NeZero M] (e : LatticeSite (2 * M) × Fin 4) : isPosLink M (linkReflect e) = isNegLink M e := by
  have := ZMod.val_lt (e.1 0); rw [Bool.eq_iff_iff]; by_cases hμ : e.2 = 0
  · have hvs : (siteReflectSite (latticeShift e.1 0) 0).val = 2 * M - 1 - (e.1 0).val := by
      simp only [siteReflectSite, Function.update_self, ZMod.neg_val, ← ZMod.val_eq_zero, val_shift_zero]
      by_cases h : (e.1 0).val + 1 = 2 * M <;> [rw [h, Nat.mod_self, if_pos rfl]; rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]] <;> omega
    simp [siteReflectLink, isPosLink, isNegLink, hμ, hvs]; omega
  · simp [siteReflectLink, hμ, isPosLink, isNegLink, siteReflectSite, ZMod.neg_val, ← ZMod.val_eq_zero]; split_ifs <;> omega
private def linkValReflect {N : ℕ} (μ : Fin 4) (g : SUN N) : SUN N := if μ = 0 then g⁻¹ else g
private def linkSplitEquiv (M : ℕ) [NeZero M] : (LatticeSite (2 * M) × Fin 4) ≃ BdryLinks M ⊕ (PosLinks M ⊕ PosLinks M) where
  toFun a := if h0 : isBdryLink M a = true then .inl ⟨a, h0⟩ else if hp : isPosLink M a = true then .inr (.inl ⟨a, hp⟩)
    else .inr (.inr ⟨linkReflect a, by rw [isPosLink_linkReflect]; rcases link_trichotomy a with h | h | h <;> simp_all⟩)
  invFun := Sum.elim Subtype.val (Sum.elim Subtype.val (fun q => linkReflect q.1))
  left_inv a := by by_cases h0 : isBdryLink M a = true <;> [simp [h0]; (by_cases hp : isPosLink M a = true <;> [simp [h0, hp]; simp [h0, hp, linkReflect_involutive]])]
  right_inv := by
    rintro (b | p | q); · simp [b.2]
    · have := p.2; rcases link_trichotomy p.1 with h | h | h <;> simp_all
    · have hq : isNegLink M (linkReflect q.1) = true := by rw [← isPosLink_linkReflect, linkReflect_involutive]; exact q.2
      rcases link_trichotomy (linkReflect q.1) with ⟨_, _, hn⟩ | ⟨_, _, hn⟩ | ⟨hb, hp, _⟩ <;> [
        (rw [hq] at hn; cases hn); (rw [hq] at hn; cases hn);
        (dsimp; rw [dif_neg (by simp [hb]), dif_neg (by simp [hp])]; exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (linkReflect_involutive q.1))))]
def assembleConfig {N M : ℕ} [NeZero M] (u₀ : BdryLinks M → SUN N) (up um : PosLinks M → SUN N) : LatticeConfig N (2 * M) :=
  fun x μ => Sum.elim u₀ (Sum.elim up (fun q => linkValReflect q.1.2 (um q))) (linkSplitEquiv M (x, μ))
private lemma siteReflectConfig_assembleConfig {N M : ℕ} [NeZero M] (u₀ : BdryLinks M → SUN N) (up um : PosLinks M → SUN N) :
    siteReflectConfig (assembleConfig u₀ up um) = assembleConfig u₀ um up := by
  funext x μ; rw [show siteReflectConfig (assembleConfig u₀ up um) x μ =
    linkValReflect (x, μ).2 (assembleConfig u₀ up um (linkReflect (x, μ)).1 (linkReflect (x, μ)).2) by
    by_cases h : μ = 0 <;> simp [siteReflectConfig, siteReflectLink, linkValReflect, h]]
  let f := Sum.elim u₀ (Sum.elim up (fun q => linkValReflect q.1.2 (um q))); unfold assembleConfig; rw [Prod.mk.eta]; generalize (x, μ) = e
  obtain ⟨b | p | q, rfl⟩ := (linkSplitEquiv M).symm.surjective e <;> rw [(linkSplitEquiv M).apply_symm_apply]
  · have hb := b.2; simp only [isBdryLink, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq] at hb
    have hFix : linkReflect b.1 = b.1 := by
      rcases b with ⟨⟨z, _⟩, _⟩; simp only [siteReflectLink, if_neg hb.1, Prod.mk.injEq, and_true]
      have h0 : siteReflectSite z 0 = z 0 := ZMod.val_injective (2 * M) (by
        simp only [siteReflectSite, Function.update_self, ZMod.neg_val, ← ZMod.val_eq_zero]
        rcases hb.2 with h | h <;> [rw [h, if_pos rfl]; (rw [h, if_neg (NeZero.ne M)]; omega)])
      funext ν; by_cases hν : ν = 0 <;> [exact hν ▸ h0; simp [siteReflectSite, Function.update_of_ne hν]]
    change linkValReflect b.1.2 (f (linkSplitEquiv M (linkReflect b.1))) = u₀ b; rw [hFix]
    change linkValReflect b.1.2 (f (linkSplitEquiv M ((linkSplitEquiv M).symm (.inl b)))) = u₀ b; rw [(linkSplitEquiv M).apply_symm_apply]; exact if_neg hb.1
  · change linkValReflect p.1.2 (f (linkSplitEquiv M ((linkSplitEquiv M).symm (.inr (.inr p))))) = um p
    rw [(linkSplitEquiv M).apply_symm_apply]; by_cases h : p.1.2 = 0 <;> simp [f, linkValReflect, h]
  · change linkValReflect (linkReflect q.1).2 (f (linkSplitEquiv M (linkReflect (linkReflect q.1)))) = _; rw [linkReflect_snd, linkReflect_involutive]
    exact congrArg (linkValReflect q.1.2) (congrArg f ((linkSplitEquiv M).apply_symm_apply (.inr (.inl q))))
private lemma assembleConfig_eq_on_nonNeg {N M : ℕ} [NeZero M] (u₀ : BdryLinks M → SUN N)
    (up um um' : PosLinks M → SUN N) (x : LatticeSite (2 * M)) (μ : Fin 4) (h : isNegLink M (x, μ) = false) :
    assembleConfig u₀ up um x μ = assembleConfig u₀ up um' x μ := by
  dsimp only [assembleConfig, linkSplitEquiv, Equiv.coe_fn_mk]
  rcases link_trichotomy (x, μ) with ⟨hb, hp, _⟩ | ⟨hb, hp, _⟩ | ⟨_, _, hn⟩ <;> simp_all
private lemma continuous_siteReflectConfig (N L : ℕ) : Continuous (siteReflectConfig (N := N) (L := L)) := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_; unfold siteReflectConfig; by_cases h : μ = 0
  · simp only [if_pos h]; exact continuous_inv.comp ((continuous_apply 0).comp (continuous_apply _))
  · simp only [if_neg h]; exact (continuous_apply μ).comp (continuous_apply _)

private def plaqTerm {N L : ℕ} (U : LatticeConfig N L) (y : LatticeSite L) (μ ν : Fin 4) : ℝ :=
  1 - (Matrix.trace (plaquetteHolonomy U y μ ν : Matrix (Fin N) (Fin N) ℂ)).re / (N : ℝ)
def actionBdry {N M : ℕ} [NeZero M] (β : ℝ) (u₀ : BdryLinks M → SUN N) : ℝ :=
  β * ∑ y : LatticeSite (2 * M), ∑ μ : Fin 4, if isBdryLink M (y, μ) then
    ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaqTerm (assembleConfig u₀ (fun _ => 1) (fun _ => 1)) y μ ν else 0
def actionHalf {N M : ℕ} [NeZero M] (β : ℝ) (u₀ : BdryLinks M → SUN N) (u : PosLinks M → SUN N) : ℝ :=
  β * ∑ y : LatticeSite (2 * M), ∑ μ : Fin 4, if isPosLink M (y, μ) then
    ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaqTerm (assembleConfig u₀ u (fun _ => 1)) y μ ν else 0
theorem wilsonAction_assembleConfig {N M : ℕ} [NeZero M] (β : ℝ) (u₀ : BdryLinks M → SUN N) (up um : PosLinks M → SUN N) :
    wilsonAction N (2 * M) β (assembleConfig u₀ up um) = actionBdry β u₀ + actionHalf β u₀ up + actionHalf β u₀ um := by
  let U := assembleConfig u₀ up um
  let S (V : LatticeConfig N (2 * M)) (y : LatticeSite (2 * M)) (μ : Fin 4) : ℝ :=
    ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaqTerm V y μ ν
  have hν0 : ∀ {μ ν : Fin 4}, ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν) → ν ≠ 0 :=
    fun h h0 => by subst h0; exact Nat.not_lt_zero _ (Finset.mem_filter.mp h).2
  have hPlaqR : ∀ (V : LatticeConfig N (2 * M)) y {μ ν}, ν ≠ 0 →
      plaqTerm (siteReflectConfig V) (linkReflect (y, μ)).1 μ ν = plaqTerm V y μ ν := fun V y {μ ν} hν => by
    by_cases hμ : μ = 0
    · subst hμ; change plaqTerm (siteReflectConfig V) (siteReflectSite (latticeShift y 0)) 0 ν = plaqTerm V y 0 ν
      simp only [plaqTerm, plaquetteHolonomy_siteReflect_zero V _ hν, trace_conj_SUN, re_trace_inv_SUN, siteReflectSite_latticeShift_zero_idem]
    · rw [show (linkReflect (y, μ)).1 = siteReflectSite y by simp [siteReflectLink, hμ]]
      simp only [plaqTerm, plaquetteHolonomy_siteReflect_spatial V (siteReflectSite y) hμ hν, siteReflectSite_involutive y]
  have hPosEq : ∀ (vp vm : PosLinks M → SUN N) {y μ ν}, isPosLink M (y, μ) = true → ν ≠ 0 →
      plaqTerm (assembleConfig u₀ vp vm) y μ ν = plaqTerm (assembleConfig u₀ vp (fun _ => 1)) y μ ν := fun vp vm {y μ ν} hp hν => by
    have : (y 0).val < M := by by_cases hμ : μ = 0 <;> simp_all [isPosLink]
    have hN := assembleConfig_eq_on_nonNeg u₀ vp vm (fun _ => 1)
    have hn1 : isNegLink M (y, μ) = false := by rcases link_trichotomy (y, μ) with h | h | h <;> simp_all
    have hn2 : isNegLink M (latticeShift y μ, ν) = false := by
      rw [isNegLink, if_neg hν, decide_eq_false_iff_not]; dsimp only; by_cases hμ : μ = 0
      · rw [hμ, val_shift_zero, Nat.mod_eq_of_lt (by omega : (y 0).val + 1 < 2 * M)]; omega
      · rw [show latticeShift y μ 0 = y 0 by simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hμ), add_zero]]; omega
    have : isPosLink M (latticeShift y ν, μ) = true := by simpa [isPosLink, latticeShift, Pi.single_eq_of_ne hν.symm] using hp
    have hn3 : isNegLink M (latticeShift y ν, μ) = false := by rcases link_trichotomy (latticeShift y ν, μ) with h | h | h <;> simp_all
    simp only [plaqTerm, plaquetteHolonomy, hN y μ hn1, hN (latticeShift y μ) ν hn2, hN (latticeShift y ν) μ hn3, hN y ν (by simp [isNegLink, hν]; omega)]
  have hBdryEq : ∀ {y μ ν}, isBdryLink M (y, μ) = true → ν ≠ 0 →
      plaqTerm U y μ ν = plaqTerm (assembleConfig u₀ (fun _ => 1) (fun _ => 1)) y μ ν := fun {y μ ν} hb hν => by
    have hb0 := hb; simp [isBdryLink, bne_iff_ne] at hb0
    have hEq : ∀ z ρ, isBdryLink M (z, ρ) = true → U z ρ = assembleConfig u₀ (fun _ => 1) (fun _ => 1) z ρ :=
      fun z ρ h => by dsimp only [U, assembleConfig, linkSplitEquiv, Equiv.coe_fn_mk]; rw [dif_pos h]; rfl
    simp only [plaqTerm, plaquetteHolonomy, hEq y μ hb,
      hEq (latticeShift y μ) ν (by simp [isBdryLink, bne_iff_ne, hν, latticeShift, Pi.single_eq_of_ne (Ne.symm hb0.1), hb0.2]),
      hEq (latticeShift y ν) μ (by simp [isBdryLink, bne_iff_ne, hb0.1, latticeShift, Pi.single_eq_of_ne (Ne.symm hν), hb0.2]),
      hEq y ν (by simp [isBdryLink, bne_iff_ne, hν, hb0.2])]
  have hSplit : ∀ y μ, S U y μ = (if isBdryLink M (y, μ) then S (assembleConfig u₀ (fun _ => 1) (fun _ => 1)) y μ else 0) +
      (if isPosLink M (y, μ) then S (assembleConfig u₀ up (fun _ => 1)) y μ else 0) + (if isNegLink M (y, μ) then S U y μ else 0) := fun y μ => by
    rcases link_trichotomy (y, μ) with ⟨hb, hp, hn⟩ | ⟨hb, hp, hn⟩ | ⟨hb, hp, hn⟩ <;> [
      (simp only [hb, hp, hn, if_true, Bool.false_eq_true, if_false, add_zero]; exact Finset.sum_congr rfl fun _ hν => hBdryEq hb (hν0 hν));
      (simp only [hb, hp, hn, if_true, Bool.false_eq_true, if_false, zero_add, add_zero]; exact Finset.sum_congr rfl fun _ hν => hPosEq up um hp (hν0 hν));
      simp only [hb, hp, hn, Bool.false_eq_true, if_false, if_true, zero_add]]
  have hNegSum : (∑ y : LatticeSite (2 * M), ∑ μ : Fin 4, if isNegLink M (y, μ) then S U y μ else 0) =
      ∑ y : LatticeSite (2 * M), ∑ μ : Fin 4, if isPosLink M (y, μ) then S (assembleConfig u₀ um (fun _ => 1)) y μ else 0 := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    have hPair : ∀ (y : LatticeSite (2 * M)) (μ : Fin 4), ((linkReflect (y, μ)).1, μ) = linkReflect (y, μ) :=
      fun y μ => Prod.ext rfl (linkReflect_snd (y, μ)).symm
    refine Finset.sum_congr rfl fun μ _ => (Fintype.sum_bijective (fun y => (linkReflect (y, μ)).1)
      (Function.Involutive.bijective fun y => by rw [hPair y μ, linkReflect_involutive]) _ _ fun y => ?_).symm
    rw [hPair y μ, ← isPosLink_linkReflect, linkReflect_involutive]
    by_cases hp : isPosLink M (y, μ) = true
    · simp only [hp, if_true]; refine (Finset.sum_congr rfl fun _ hν => ?_).symm
      rw [show U = siteReflectConfig (assembleConfig u₀ um up) from (siteReflectConfig_assembleConfig u₀ um up).symm,
        hPlaqR _ y (hν0 hν), hPosEq um up hp (hν0 hν)]
    · rw [if_neg hp, if_neg hp]
  have hSum := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => Finset.sum_congr rfl fun μ (_ : μ ∈ Finset.univ) => hSplit y μ
  simp only [Finset.sum_add_distrib] at hSum; unfold wilsonAction localWilsonDensity actionBdry actionHalf; change β * ∑ y, ∑ μ, S U y μ = _; rw [hSum, hNegSum, mul_add, mul_add]
attribute [local irreducible] linkSplitEquiv actionBdry actionHalf
private abbrev SplitCfg (N M : ℕ) := (BdryLinks M → SUN N) × (PosLinks M → SUN N) × (PosLinks M → SUN N)
private lemma measurePreserving_assembleConfig (N M : ℕ) [NeZero M] :
    MeasurePreserving (fun p : SplitCfg N M => assembleConfig p.1 p.2.1 p.2.2)
      ((Measure.pi fun _ : BdryLinks M => sunHaar N).prod ((Measure.pi fun _ : PosLinks M => sunHaar N).prod (Measure.pi fun _ : PosLinks M => sunHaar N)))
      (latticeHaar N (2 * M)) := by
  let μ₀ : Measure (BdryLinks M → SUN N) := Measure.pi fun _ => sunHaar N; let mup : Measure (PosLinks M → SUN N) := Measure.pi fun _ => sunHaar N
  have h1 := (MeasurePreserving.id μ₀).prod ((MeasurePreserving.id mup).prod (measurePreserving_pi (fun _ : PosLinks M => sunHaar N) (fun _ : PosLinks M => sunHaar N) (f := fun e g => linkValReflect e.1.2 g) fun e => by
    by_cases h : e.1.2 = 0 <;> [exact (by simp only [linkValReflect, if_pos h]; exact ⟨measurable_inv, by rw [← Measure.inv_def, sunHaar_inv N]⟩);
      exact (by simp only [linkValReflect, if_neg h]; exact MeasurePreserving.id (sunHaar N))]))
  have hRest := (MeasurePreserving.symm (YMIRBasin.ConcreteLink.uncurryEquiv N (2 * M)) (YMIRBasin.ConcreteLink.measurePreserving_uncurry N (2 * M))).comp <|
    (measurePreserving_piCongrLeft (α := fun _ => SUN N) (fun _ : YMIRBasin.ConcreteLink.Link (2 * M) => sunHaar N) (linkSplitEquiv M).symm).comp <|
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : BdryLinks M ⊕ (PosLinks M ⊕ PosLinks M) => sunHaar N)).comp <|
    (MeasurePreserving.id μ₀).prod (measurePreserving_sumPiEquivProdPi_symm (fun _ : PosLinks M ⊕ PosLinks M => sunHaar N))
  have hf_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μa : Measure α} {μb : Measure β} {f g : α → β}
      (hm : MeasurePreserving f μa μb) (h : ∀ a, g a = f a) : MeasurePreserving g μa μb := (funext h : g = f) ▸ hm
  refine hf_eq (hRest.comp h1) fun ⟨u₀, up, um⟩ => ?_; funext x μ
  let W := (MeasurableEquiv.sumPiEquivProdPi (fun _ : BdryLinks M ⊕ (PosLinks M ⊕ PosLinks M) => SUN N)).symm
    (u₀, (MeasurableEquiv.sumPiEquivProdPi (fun _ : PosLinks M ⊕ PosLinks M => SUN N)).symm (up, fun e => linkValReflect e.1.2 (um e)))
  have hApp := @MeasurableEquiv.piCongrLeft_apply_apply _ _ (linkSplitEquiv M).symm (fun _ => SUN N) _ W (linkSplitEquiv M (x, μ))
  rw [Equiv.symm_apply_apply] at hApp
  exact (hApp.trans ((fun s => by rcases s with _ | _ | _ <;> rfl : ∀ s, W s = Sum.elim u₀ (Sum.elim up (fun q => linkValReflect q.1.2 (um q))) s) (linkSplitEquiv M (x, μ)))).symm
attribute [local irreducible] assembleConfig
def halfSpaceIntegral {N M : ℕ} [NeZero M] (β : ℝ) (F : LatticeConfig N (2 * M) → ℝ) (u₀ : BdryLinks M → SUN N) : ℝ :=
  ∫ u : PosLinks M → SUN N, F (assembleConfig u₀ u (fun _ => 1)) * Real.exp (-actionHalf β u₀ u) ∂(Measure.pi fun _ => sunHaar N)
private lemma integral_latticeHaar_assembleConfig (N M : ℕ) [NeZero M] (H : LatticeConfig N (2 * M) → ℝ) (hH : Continuous H) :
    ∫ U, H U ∂(latticeHaar N (2 * M)) = ∫ u₀, (∫ q : (PosLinks M → SUN N) × (PosLinks M → SUN N), H (assembleConfig u₀ q.1 q.2)
      ∂((Measure.pi fun _ : PosLinks M => sunHaar N).prod (Measure.pi fun _ : PosLinks M => sunHaar N))) ∂(Measure.pi fun _ : BdryLinks M => sunHaar N) := by
  have hΦ := measurePreserving_assembleConfig N M
  have hH_int : Integrable H (latticeHaar N (2 * M)) := hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show ∫ U, H U ∂(latticeHaar N (2 * M)) = ∫ p : SplitCfg N M, H (assembleConfig p.1 p.2.1 p.2.2) ∂_ by
    rw [← integral_map hΦ.measurable.aemeasurable (by rw [hΦ.map_eq]; exact hH_int.aestronglyMeasurable), hΦ.map_eq]]
  exact integral_prod (fun p : SplitCfg N M => H (assembleConfig p.1 p.2.1 p.2.2)) (hΦ.integrable_comp_of_integrable hH_int)
theorem wilsonIntegral_siteReflect_mul_eq (N M : ℕ) [NeZero M] (β : ℝ)
    (F G : LatticeConfig N (2 * M) → ℝ) (hF : Continuous F) (hG : Continuous G) (hf : SupportedOnPosHalf F) (hg : SupportedOnPosHalf G) :
    ∫ U, F (siteReflectConfig U) * G U * Real.exp (-wilsonAction N (2 * M) β U) ∂(latticeHaar N (2 * M)) =
      ∫ u₀, Real.exp (-actionBdry β u₀) * halfSpaceIntegral β F u₀ * halfSpaceIntegral β G u₀ ∂(Measure.pi fun _ : BdryLinks M => sunHaar N) := by
  let mup : Measure (PosLinks M → SUN N) := Measure.pi fun _ => sunHaar N
  let H : LatticeConfig N (2 * M) → ℝ := fun U => F (siteReflectConfig U) * G U * Real.exp (-wilsonAction N (2 * M) β U)
  rw [integral_latticeHaar_assembleConfig N M H (((hF.comp (continuous_siteReflectConfig N (2 * M))).mul hG).mul
    (Real.continuous_exp.comp (wilsonAction_continuous N (2 * M) β).neg))]; congr 1; funext u₀
  have hIntEq : (fun q : (PosLinks M → SUN N) × (PosLinks M → SUN N) => H (assembleConfig u₀ q.1 q.2)) =
      fun q => Real.exp (-actionBdry β u₀) * ((G (assembleConfig u₀ q.1 (fun _ => 1)) * Real.exp (-actionHalf β u₀ q.1)) *
        (F (assembleConfig u₀ q.2 (fun _ => 1)) * Real.exp (-actionHalf β u₀ q.2))) := funext fun ⟨up, um⟩ => by
    have hF1 := (congrArg F (siteReflectConfig_assembleConfig u₀ up um)).trans (hf _ _ (assembleConfig_eq_on_nonNeg u₀ um up (fun _ => 1)))
    have hG1 := hg _ _ (assembleConfig_eq_on_nonNeg u₀ up um (fun _ => 1))
    have hE1 : Real.exp (-wilsonAction N (2 * M) β (assembleConfig u₀ up um)) =
        Real.exp (-actionBdry β u₀) * (Real.exp (-actionHalf β u₀ up) * Real.exp (-actionHalf β u₀ um)) :=
      (congrArg (fun x => Real.exp (-x)) (wilsonAction_assembleConfig β u₀ up um)).trans <|
        (congrArg Real.exp ((fun a b c : ℝ => by ring : ∀ a b c : ℝ, -(a + b + c) = -a + (-b + -c)) _ _ _)).trans <|
        (Real.exp_add (-actionBdry β u₀) _).trans (congrArg _ (Real.exp_add (-actionHalf β u₀ up) (-actionHalf β u₀ um)))
    dsimp only [H]; rw [hF1, hG1, hE1]
    exact (fun f g eb ep em : ℝ => by ring : ∀ f g eb ep em : ℝ, f * g * (eb * (ep * em)) = eb * ((g * ep) * (f * em))) _ _ _ _ _
  have hProdMul : ∫ q : (PosLinks M → SUN N) × (PosLinks M → SUN N),
      (G (assembleConfig u₀ q.1 (fun _ => 1)) * Real.exp (-actionHalf β u₀ q.1)) * (F (assembleConfig u₀ q.2 (fun _ => 1)) * Real.exp (-actionHalf β u₀ q.2)) ∂(mup.prod mup) =
      halfSpaceIntegral β G u₀ * halfSpaceIntegral β F u₀ :=
    integral_prod_mul (fun up => G (assembleConfig u₀ up (fun _ => 1)) * Real.exp (-actionHalf β u₀ up)) (fun um => F (assembleConfig u₀ um (fun _ => 1)) * Real.exp (-actionHalf β u₀ um))
  rw [hIntEq, integral_const_mul, hProdMul]
  exact (fun a b c : ℝ => by ring : ∀ a b c : ℝ, a * (b * c) = a * c * b) (Real.exp (-actionBdry β u₀)) (halfSpaceIntegral β G u₀) (halfSpaceIntegral β F u₀)
theorem wilsonIntegral_siteReflection_nonneg (N M : ℕ) [NeZero M] (β : ℝ) (F : LatticeConfig N (2 * M) → ℝ) (hCont : Continuous F) (hPos : SupportedOnPosHalf F) :
    0 ≤ ∫ U, F (siteReflectConfig U) * F U * Real.exp (-wilsonAction N (2 * M) β U) ∂(latticeHaar N (2 * M)) := by
  rw [wilsonIntegral_siteReflect_mul_eq N M β F F hCont hCont hPos hPos]
  exact integral_nonneg fun _ => by rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
theorem wilsonExpectation_siteReflection_nonneg (N M : ℕ) [NeZero M] (β : ℝ) (F : LatticeConfig N (2 * M) → ℝ) (hCont : Continuous F) (hPos : SupportedOnPosHalf F) :
    0 ≤ wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * F U) :=
  div_nonneg (wilsonIntegral_siteReflection_nonneg N M β F hCont hPos) (YMCentre.Reflection.wilsonPartitionFunction_pos N (2 * M) β).le
theorem wilsonExpectation_siteReflection_gram_nonneg (N M : ℕ) [NeZero M] (β : ℝ) (m : ℕ) (c : Fin m → ℝ) (G : Fin m → LatticeConfig N (2 * M) → ℝ)
    (hCont : ∀ a, Continuous (G a)) (hPos : ∀ a, SupportedOnPosHalf (G a)) :
    0 ≤ ∑ a : Fin m, ∑ b : Fin m, c a * c b * wilsonExpectation N (2 * M) β (fun U => G a (siteReflectConfig U) * G b U) := by
  let F : LatticeConfig N (2 * M) → ℝ := fun U => ∑ a : Fin m, c a * G a U
  have h0 := wilsonExpectation_siteReflection_nonneg N M β F (continuous_finsetSum Finset.univ fun a _ => continuous_const.mul (hCont a))
    (fun U U' h => Finset.sum_congr rfl fun a _ => by rw [hPos a U U' h])
  have hw := Real.continuous_exp.comp (wilsonAction_continuous N (2 * M) β).neg; have hRC := continuous_siteReflectConfig N (2 * M)
  have hEq : wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * F U) =
      ∑ a : Fin m, ∑ b : Fin m, c a * c b * wilsonExpectation N (2 * M) β (fun U => G a (siteReflectConfig U) * G b U) := by
    unfold wilsonExpectation
    have hExp : (fun U => F (siteReflectConfig U) * F U * Real.exp (-wilsonAction N (2 * M) β U)) =
        fun U => ∑ p : Fin m × Fin m, (c p.1 * c p.2) * (G p.1 (siteReflectConfig U) * G p.2 U * Real.exp (-wilsonAction N (2 * M) β U)) := by
      funext U; rw [Fintype.sum_prod_type]; dsimp only [F]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hExp, integral_finsetSum Finset.univ fun p _ => (continuous_const.mul ((((hCont p.1).comp hRC).mul (hCont p.2)).mul hw)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), div_eq_mul_inv, Finset.sum_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [integral_const_mul]; ring
  rwa [hEq] at h0
end YMCentre.Reflection
end
