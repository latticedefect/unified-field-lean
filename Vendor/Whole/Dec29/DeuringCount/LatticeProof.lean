import Vendor.Whole.Dec29.DeuringCount.AutBound

/-!
# The lattice classification of the lifts, from the orientation statements

Tom, 2026-12-29: "close Deuring's count".

Fix `t` with `t² < 4p`, `n = nOf p t`, `s = t + 2n`, `m = n² + tn + p`, and `σ : Ω ≃ ℂ`.

* **`OneMultiplier p`**: for every `t` there are `σ` and `a₀ ∈ ℂ` such that every class of trace `t` has a lift at the one
  place whose `β'` is `z ↦ a₀ z` on a uniformization through `σ`;
* **`oneMultiplier_of_orientation`**: `MultiplierMemMaximal p` and `SwapLift p` give it. Two multipliers are roots of
  `X² − sX + m`; if they differ, `σ⁻¹(a) − n` and `σ⁻¹(a₀) − n` are the two roots of `X² − tX + p`, both in the maximal ideal
  of the one place (O2), so `t` is, so `p ∣ t` and `t = 0`; at `t = 0` the swap (O3) replaces `a` by `2n − a = a₀`;
* **`deuringLattice_of_oneMultiplier`**: with one multiplier, `ι ω` is the reduced form of the lattice of the lift
  (`exists_reducedForm`); equal forms give equal lattice `j` (`jLattice_eq_of_form_eq`), hence lifts isomorphic
  compatibly with `β'` (`exists_liftIso`); `formAut ≤ #Aut` (`formAut_le_card_aut`, through `jLattice_of_formAut_four`,
  `jLattice_of_formAut_six`, `LiftAt.j_eq_jLattice`, `LiftAt.curve_j_eq`);
* **`deuringLattice_of_orientation`**, **`deuringCount_of_orientation`**, **`towerOne_of_orientation`**.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve RH.LefschetzTau RH.WeilES
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (vcAddEquiv mapEquiv conj)

open scoped Classical

namespace RH.DeuringCount

variable (p : ℕ) [hp : Fact p.Prime]

/-- **One multiplier for all classes of a trace.** -/
def OneMultiplier : Prop :=
  ∀ t ∈ hasseRange p, ∃ (σ : Omega p ≃+* ℂ) (a₀ : ℂ), ∀ ω : Cls p, traceCls p ω = t →
    ∃ L : LiftAt p ((curve p ω.out).baseChange (kbar p)) (frobShift p ω.out (nOf p t)), L.HasMultiplier σ a₀

variable {p}

theorem frobShift_charPoly_apply (h5 : 5 ≤ p) (x : Model p) (n : ℤ) (P) :
    frobShift p x n (frobShift p x n P) + mOf p (trace p x) n • P = (trace p x + 2 * n) • frobShift p x n P := by
  have h := congrArg (fun f => f P) (frobShift_charPoly p h5 x n)
  simpa using h

/-- An integer in the maximal ideal of the one place is divisible by `p`. -/
theorem dvd_of_intCast_mem_nonunits {t : ℤ} (h : (t : Omega p) ∈ (place p).V.nonunits) : (p : ℤ) ∣ t := by
  obtain ⟨ha, hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 h
  have e : (⟨(t : Omega p), ha⟩ : (place p).V) = (t : (place p).V) := Subtype.ext (by simp)
  rw [e, ← IsLocalRing.residue_eq_zero_iff, map_intCast] at hm
  have h1 : (place p).φ (t : kbar p) = 0 := by rw [map_intCast]; exact hm
  have h2 : (t : kbar p) = 0 := (map_eq_zero_iff _ (place p).φ.injective).1 h1
  exact (CharP.intCast_eq_zero_iff (kbar p) p t).1 h2

theorem add_mem_nonunits {x y : Omega p} (hx : x ∈ (place p).V.nonunits) (hy : y ∈ (place p).V.nonunits) :
    x + y ∈ (place p).V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx hy ⊢
  exact Valuation.map_add_lt _ hx hy

omit hp in
theorem eq_zero_of_dvd {t : ℤ} (ht : t ^ 2 < 4 * p) (h5 : 5 ≤ p) (hdvd : (p : ℤ) ∣ t) : t = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  by_contra hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : 1 ≤ k ^ 2 := by nlinarith [sq_nonneg k, Int.one_le_abs hk0, sq_abs k]
  have hp5 : (5 : ℤ) ≤ p := by exact_mod_cast h5
  have h2 : (p : ℤ) ^ 2 * 1 ≤ (p : ℤ) ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have e : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
  nlinarith

/-- **The orientation statements give one multiplier.** -/
theorem oneMultiplier_of_orientation (h5 : 5 ≤ p) (hO2 : MultiplierMemMaximal p) (hO3 : SwapLift p) :
    OneMultiplier p := by
  intro t ht
  obtain ⟨σ⟩ := nonempty_omega_ringEquiv_complex p
  refine ⟨σ, ?_⟩
  have htp : t ^ 2 < 4 * p := (mem_hasseRange p t).1 ht
  set n := nOf p t with hn
  set s : ℤ := t + 2 * n with hs
  set m : ℤ := mOf p t n with hm
  -- every class has a lift with a multiplier, a root of `X² − sX + m`
  have hlift : ∀ ω : Cls p, traceCls p ω = t →
      ∃ (L : LiftAt p ((curve p ω.out).baseChange (kbar p)) (frobShift p ω.out n)) (a : ℂ),
        L.HasMultiplier σ a ∧ a ^ 2 - s * a + m = 0 := by
    intro ω hω
    have hx : trace p ω.out = t := hω
    obtain ⟨L⟩ := exists_liftAt p h5 ht ω.out hx
    have hchar : ∀ P, frobShift p ω.out n (frobShift p ω.out n P) + m • P = s • frobShift p ω.out n P := by
      intro P
      have := frobShift_charPoly_apply h5 ω.out n P
      rwa [hx] at this
    obtain ⟨Λ, C, hC, a, ha, -, hpoly⟩ := L.exists_multiplier σ s m hchar
    exact ⟨L, a, ⟨Λ, C, hC, ha⟩, hpoly⟩
  by_cases hne : ∃ ω₀ : Cls p, traceCls p ω₀ = t
  swap
  · exact ⟨0, fun ω hω => absurd ⟨ω, hω⟩ hne⟩
  obtain ⟨ω₀, h₀⟩ := hne
  obtain ⟨L₀, a₀, hL₀, hpoly₀⟩ := hlift ω₀ h₀
  refine ⟨a₀, fun ω hω => ?_⟩
  obtain ⟨L, a, hL, hpoly⟩ := hlift ω hω
  have hfac : (a - a₀) * (a + a₀ - s) = 0 := by linear_combination hpoly - hpoly₀
  rcases mul_eq_zero.1 hfac with h | h
  · have : a = a₀ := sub_eq_zero.1 h
    exact ⟨L, this ▸ hL⟩
  · have ha : a = s - a₀ := by linear_combination h
    by_cases ht0 : t = 0
    · have hx : trace p ω.out = 0 := by rw [← ht0]; exact hω
      obtain ⟨L', hL'⟩ := hO3 ω.out hx n L σ a hL
      refine ⟨L', ?_⟩
      have e : (2 * (n : ℂ) - a) = a₀ := by
        rw [ha, hs, ht0]; push_cast; ring
      rw [← e]
      exact hL'
    · exfalso
      have r₀ := hO2 ω₀.out n L₀ σ a₀ hL₀
      have r := hO2 ω.out n L σ a hL
      have hsum := add_mem_nonunits r r₀
      have e : σ.symm a - n + (σ.symm a₀ - n) = (t : Omega p) := by
        rw [ha, map_sub, map_intCast, hs]; push_cast; ring
      rw [e] at hsum
      exact ht0 (eq_zero_of_dvd htp h5 (dvd_of_intCast_mem_nonunits hsum))

/-- **One multiplier gives the lattice classification of the lifts.** -/
theorem deuringLattice_of_oneMultiplier (h5 : 5 ≤ p) (hM : OneMultiplier p) : DeuringLattice p := by
  intro t ht
  obtain ⟨σ, a₀, hall⟩ := hM t ht
  have htp : t ^ 2 < 4 * p := (mem_hasseRange p t).1 ht
  set n := nOf p t with hn
  set s : ℤ := t + 2 * n with hs
  set m : ℤ := mOf p t n with hm
  choose L hL using hall
  unfold LiftAt.HasMultiplier at hL
  choose Λ C hC ha using hL
  have hD : 4 * m - s ^ 2 = 4 * p - t ^ 2 := by simp only [hm, hs, mOf]; ring
  have hdisc : s ^ 2 < 4 * m := by linarith
  have hspec : ∀ ω (h : traceCls p ω = t),
      (∀ l ∈ (Λ ω h).lattice, a₀ * l ∈ (Λ ω h).lattice) ∧ a₀ ^ 2 - s * a₀ + m = 0 := by
    intro ω h
    have hx : trace p ω.out = t := h
    refine (L ω h).hasMultiplier_spec σ s m (fun P => ?_) (hC ω h) (ha ω h)
    have := frobShift_charPoly_apply h5 ω.out n P
    rwa [hx] at this
  have hform : ∀ ω (h : traceCls p ω = t), ∃ (f : ℤ × ℤ × ℤ) (τ : UpperHalfPlane), IsReducedForm (4 * m - s ^ 2) f ∧
      (f.1 : ℂ) * τ ^ 2 + f.2.1 * τ + f.2.2 = 0 ∧ Homothetic (PeriodPair.ofTau τ) (Λ ω h) := fun ω h =>
    exists_reducedForm (Λ ω h) (hspec ω h).2 hdisc (hspec ω h).1
  choose f τ hred hroot hhom using hform
  have hred' : ∀ ω (h : traceCls p ω = t), IsReducedForm (4 * p - t ^ 2) (f ω h) := fun ω h => hD ▸ hred ω h
  have hf0 : ∀ ω (h : traceCls p ω = t), (f ω h).1 ≠ 0 := fun ω h => by
    have := (hred' ω h).1; omega
  let ι : Cls p → ℤ × ℤ × ℤ := fun ω => if h : traceCls p ω = t then f ω h else 0
  have hι : ∀ ω (h : traceCls p ω = t), ι ω = f ω h := fun ω h => dif_pos h
  refine ⟨L, ι, ?_, ?_⟩
  · intro ω h
    rw [hι ω h]
    have hjΩ := (L ω h).j_eq_jLattice σ (hC ω h)
    refine ⟨hred' ω h, formAut_le_card_aut h5 ω.out (f ω h) (hred' ω h) ?_ ?_⟩
    · intro h4
      rw [jLattice_of_formAut_four (hf0 ω h) h4 (hroot ω h) (hhom ω h)] at hjΩ
      have hJ : @WeierstrassCurve.j _ _ ((L ω h).E'.map (place p).V.subtype) (L ω h).isElliptic = ((1728 : ℤ) : Omega p) := by
        apply σ.injective; rw [hjΩ, map_intCast]; simp
      have := LiftAt.curve_j_eq h5 ω.out (L ω h) 1728 hJ
      rw [this]; simp
    · intro h6
      rw [jLattice_of_formAut_six (hf0 ω h) h6 (hroot ω h) (hhom ω h)] at hjΩ
      have hJ : @WeierstrassCurve.j _ _ ((L ω h).E'.map (place p).V.subtype) (L ω h).isElliptic = ((0 : ℤ) : Omega p) := by
        apply σ.injective; rw [hjΩ, map_intCast, Int.cast_zero]
      have := LiftAt.curve_j_eq h5 ω.out (L ω h) 0 hJ
      rw [this, Int.cast_zero]
  · intro ω₁ h₁ ω₂ h₂ he
    rw [hι ω₁ h₁, hι ω₂ h₂] at he
    have hj : (Λ ω₁ h₁).jLattice = (Λ ω₂ h₂).jLattice :=
      jLattice_eq_of_form_eq (hf0 ω₁ h₁) (hroot ω₁ h₁) (by rw [he]; exact hroot ω₂ h₂) (hhom ω₁ h₁) (hhom ω₂ h₂)
    exact exists_liftIso σ (L ω₁ h₁) (L ω₂ h₂) (hC ω₁ h₁) (hC ω₂ h₂) (ha ω₁ h₁) (ha ω₂ h₂) hj

/-- **The lattice classification from the orientation statements.** -/
theorem deuringLattice_of_orientation (h5 : 5 ≤ p) (hO2 : MultiplierMemMaximal p) (hO3 : SwapLift p) :
    DeuringLattice p :=
  deuringLattice_of_oneMultiplier h5 (oneMultiplier_of_orientation h5 hO2 hO3)

/-- **Deuring's count from the orientation statements**, at every prime `p ≥ 5`. -/
theorem deuringCount_of_orientation (h5 : 5 ≤ p) (hO2 : MultiplierMemMaximal p) (hO3 : SwapLift p) :
    DeuringCount p :=
  deuringCount_of_deuringLattice p h5 (deuringLattice_of_orientation h5 hO2 hO3)

/-- **The first floor from the orientation statements and Eichler–Selberg.** -/
theorem towerOne_of_orientation (h5 : 5 ≤ p) (hO2 : MultiplierMemMaximal p) (hO3 : SwapLift p)
    (hE : EichlerSelberg12 p) : TowerOne p :=
  towerOne_of_deuringLattice p h5 (deuringLattice_of_orientation h5 hO2 hO3) hE

end RH.DeuringCount
