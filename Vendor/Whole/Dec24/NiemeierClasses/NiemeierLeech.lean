import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.Design24
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.KissingUniqueness
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.CE.GlobalRigidity

/-!
# Niemeier's theorem for the rootless class: an even unimodular lattice of `ℚ²⁴` without roots is `leechQ`

Tom, 2026-12-24 (the Niemeier job, item 4, step 3). The corpus (`Vendor/Whole/Dec14/LeechLattice/SP/`, the math.inc
Sphere-Packing port) proves, for real lattices: an even unimodular rootless lattice has 196560 vectors of norm 4
(`NiemeierRootless.minShell_ncard_eq_196560_of_even_unimodular_rootless`); a kissing configuration of 196560 points is the
Leech one up to isometry (`BS81.kissing_configuration_unique_24_bs81`); and a unimodular lattice whose norm-4 shell is the
Leech kissing configuration is the Leech lattice up to isometry (`CE.lattice_isometric_leech_of_contactSet_is_leech`). All
three are used by name. The bridge here:

* `rootless_latR`, `kissing_latR`: for `A` even unimodular with no roots, `latR A` is rootless and its norm-4 shell is a
  kissing configuration of 196560 points.
* `latR_isometric_leech`: a *linear* isometry of `ℝ²⁴` carrying `latR A` onto `LeechLattice` (the corpus's isometry, moved so
  that it fixes `0`, then Mazur–Ulam).
* **`niemeier_class23`**: it maps `ℚ²⁴/√2` into itself (`span_rat_top`), so it restricts to a `ℚ`-linear isometry carrying
  `A` onto `leechQ` (`RH.PlaneJoins.mem_leech_iff`): `IsIsom A leechQ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NiemeierClasses

open SPPort.SpherePacking.Dim24 SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.NiemeierRootless
open RH.PlaneJoins (rL leechQ)
open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

variable {A : AddSubgroup V24}

theorem emb_eq_toR24 (q : V24) : emb q = RH.PlaneJoins.toR24 q := by
  ext i
  simp [emb_apply, RH.PlaneJoins.toR24]

theorem rootsOf24_empty (hA : GoodLatN A) (h0 : rL A 1 = 0) : rootsOf24 A = ∅ := by
  have h := ncard_rootsOf24 (A := A)
  rw [h0] at h
  exact (Set.ncard_eq_zero (rootsOf_finite hA)).1 h

theorem rootless_latR (hA : GoodLatN A) (h0 : rL A 1 = 0) : Rootless (latR A) := by
  intro v hv _ h2
  obtain ⟨x, hx, rfl⟩ := mem_latR.1 hv
  rw [norm_emb_sq] at h2
  have h4 : x ⬝ᵥ x = 4 := by
    have : ((x ⬝ᵥ x : ℚ) : ℝ) = ((4 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hr : x ∈ rootsOf24 A := ⟨hx, h4⟩
  rw [rootsOf24_empty hA h0] at hr
  exact hr

/-- The vectors of norm 2 (`‖v‖² = 4`). -/
def shell2 (L : Submodule ℤ ℝ²⁴) : Set ℝ²⁴ := {v | v ∈ (L : Set ℝ²⁴) ∧ ‖v‖ = 2}

theorem shell2_eq (L : Submodule ℤ ℝ²⁴) : shell2 L = minShell L := by
  ext v
  simp only [shell2, minShell_def, thetaShell, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; norm_num⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    norm_num at h2
    have h0 := norm_nonneg v
    nlinarith [sq_nonneg (‖v‖ - 2), sq_nonneg (‖v‖ + 2)]

theorem kissing_latR (hA : GoodLatN A) (h0 : rL A 1 = 0) :
    CE.IsKissingConfiguration (shell2 (latR A)) ∧ (shell2 (latR A)).ncard = 196560 := by
  haveI := discreteTopology_latR hA
  haveI := isZLattice_latR hA
  have hE := evenNormSq_latR hA
  have hR := rootless_latR hA h0
  refine ⟨⟨?_, fun x hx => hx.2, fun x y hx hy hxy => ?_⟩, ?_⟩
  · rw [shell2_eq]; exact (finite_minShell (latR A)).to_subtype
  · have hm : x - y ∈ latR A := (latR A).sub_mem hx.1 hy.1
    obtain ⟨n, hn⟩ := hE _ hm
    have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    have h2 : ‖x - y‖ ^ 2 ≠ 2 := hR _ hm hne
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 hne
    have hn2 : 2 ≤ n := by
      by_contra hlt
      push Not at hlt
      interval_cases n
      · have : ‖x - y‖ ^ 2 = 0 := by rw [hn]; norm_num
        nlinarith [hpos]
      · exact h2 (by rw [hn]; norm_num)
    have h4 : (4 : ℝ) ≤ ‖x - y‖ ^ 2 := by
      rw [hn]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    nlinarith [norm_nonneg (x - y)]
  · rw [shell2_eq]
    exact minShell_ncard_eq_196560_of_even_unimodular_rootless (latR A) hE (unimodular_latR hA) hR

/-- **A linear isometry of `ℝ²⁴` carrying `latR A` onto the Leech lattice.** -/
theorem latR_isometric_leech (hA : GoodLatN A) (h0 : rL A 1 = 0) :
    ∃ E : ℝ²⁴ ≃ₗᵢ[ℝ] ℝ²⁴, E '' (latR A : Set ℝ²⁴) = (LeechLattice : Set ℝ²⁴) := by
  haveI := discreteTopology_latR hA
  obtain ⟨hK, hc⟩ := kissing_latR hA h0
  obtain ⟨e1, he1⟩ := Uniqueness.BS81.kissing_configuration_unique_24_bs81 _ hK hc
  obtain ⟨e, he⟩ := CE.lattice_isometric_leech_of_contactSet_is_leech (L' := latR A) (isZLattice_latR hA)
    (unimodular_latR hA) ⟨e1, he1⟩
  have hz : e 0 ∈ (LeechLattice : Set ℝ²⁴) := he ▸ ⟨0, (latR A).zero_mem, rfl⟩
  let e' : ℝ²⁴ ≃ᵢ ℝ²⁴ := e.trans (IsometryEquiv.addRight (-(e 0)))
  have he' : ∀ x, e' x = e x - e 0 := fun x => by simp [e', sub_eq_add_neg]
  have he'0 : e' 0 = 0 := by rw [he', sub_self]
  refine ⟨e'.toRealLinearIsometryEquivOfMapZero he'0, ?_⟩
  ext y
  simp only [Set.mem_image, IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero, he']
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : e x ∈ (LeechLattice : Set ℝ²⁴) := he ▸ ⟨x, hx, rfl⟩
    exact (LeechLattice).sub_mem h1 hz
  · intro hy
    have h1 : y + e 0 ∈ (LeechLattice : Set ℝ²⁴) := (LeechLattice).add_mem hy hz
    rw [← he] at h1
    obtain ⟨x, hx, hex⟩ := h1
    exact ⟨x, hx, by rw [hex]; abel⟩

/-- **Niemeier's theorem for the rootless class**: an even unimodular lattice of `ℚ²⁴` with no roots is isometric to
`leechQ`. -/
theorem niemeier_class23 (hA : GoodLatN A) (h0 : rL A 1 = 0) : RH.D16Rung.IsIsom A leechQ := by
  obtain ⟨E, hE⟩ := latR_isometric_leech hA h0
  have hΛ : ∀ v : ℝ²⁴, v ∈ (LeechLattice : Set ℝ²⁴) ↔ ∃ q ∈ leechQ, emb q = v := fun v => by
    have := RH.PlaneJoins.mem_leech_iff v
    simp only [emb_eq_toR24]
    exact this
  have hrat : ∀ x : V24, ∃ y : V24, emb y = E (emb x) := by
    intro x
    have hx : x ∈ Submodule.span ℚ (A : Set V24) := by rw [span_rat_top hA]; trivial
    induction hx using Submodule.span_induction with
    | mem a ha =>
      have : E (emb a) ∈ (LeechLattice : Set ℝ²⁴) := hE ▸ ⟨emb a, emb_mem_latR ha, rfl⟩
      obtain ⟨q, -, hq⟩ := (hΛ _).1 this
      exact ⟨q, hq⟩
    | zero => exact ⟨0, by simp [emb_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [emb_add, ha, hb, emb_add, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c • a, by rw [emb_smul, ha, emb_smul, map_smul]⟩
  choose f hf using hrat
  have hadd : ∀ x y, f (x + y) = f x + f y := fun x y => emb_injective (by rw [emb_add, hf, hf, hf, emb_add, map_add])
  have hsmul : ∀ (c : ℚ) x, f (c • x) = c • f x := fun c x => emb_injective (by rw [emb_smul, hf, hf, emb_smul, map_smul])
  let F : V24 →ₗ[ℚ] V24 := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  have hdot : ∀ x y, F x ⬝ᵥ F y = x ⬝ᵥ y := fun x y => by
    have h1 := inner_emb (f x) (f y)
    rw [hf, hf, LinearIsometryEquiv.inner_map_map, inner_emb] at h1
    have : ((x ⬝ᵥ y : ℚ) : ℝ) = ((f x ⬝ᵥ f y : ℚ) : ℝ) := by linarith
    exact_mod_cast this.symm
  refine ⟨F, hdot, ?_⟩
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : E (emb x) ∈ (LeechLattice : Set ℝ²⁴) := hE ▸ ⟨emb x, emb_mem_latR hx, rfl⟩
    obtain ⟨q', hq', he⟩ := (hΛ _).1 this
    have : q' = f x := emb_injective (by rw [he, hf])
    show f x ∈ leechQ
    rw [← this]; exact hq'
  · intro hq
    have : emb q ∈ (LeechLattice : Set ℝ²⁴) := (hΛ _).2 ⟨q, hq, rfl⟩
    rw [← hE] at this
    obtain ⟨v, hv, hEv⟩ := this
    obtain ⟨a, ha, rfl⟩ := mem_latR.1 hv
    exact ⟨a, ha, emb_injective (show emb (f a) = emb q by rw [hf, hEv])⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.rootless_latR
#print axioms RH.NiemeierClasses.kissing_latR
#print axioms RH.NiemeierClasses.latR_isometric_leech
#print axioms RH.NiemeierClasses.niemeier_class23
