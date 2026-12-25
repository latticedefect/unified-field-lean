import Vendor.Whole.Dec24.SpectralShtuka.SpectralJoins
import Vendor.Whole.Dec13.Rank16Holonomy.Rank16MassGap
import Vendor.Whole.Dec13.PhaseIndependence.DeltaAngles
import Vendor.Whole.Dec23.FltInputs.IharaEveryLevel
import Vendor.Whole.Dec24.GravityLaw.CoverEuler

/-!
# SpectralLevels: Beal's conjugation branch on Δ, the Brandt graphs, the Frey curve and the Euler factor's hole

`SpectralJoins` showed that Beal's conjugation branch on a Satake ratio is the local Riemann hypothesis
(`conj_inv_ratio_iff_local_rh`). Here it is fed the eigenvalues the tree has (Tom: "keep chasing and connecting to other
things we have").

* **Δ: Deligne is the critical line, Lehmer is Beal's admissibility.** At a prime `p`, Deligne's bound
  `|τ(p)| ≤ 2p^{11/2}` holds exactly when every zero of Δ's normalized local factor `1 − (τ(p)/p⁵) p^{−s} + p p^{−2s}`
  lies on `Re s = ½` (`deligne_at_iff_local_rh`), so the tree's open node `DeligneBound` is the local Riemann hypothesis
  of Δ at every prime (`deligneBound_iff_local_rh`). `τ(p)² ≠ 4p¹¹` always (`tau_sq_ne`), so Δ's Satake ratios in `ℚ̄`
  are an admissible inverse-stable set for Beal's bound exactly when `τ(p) ≠ 0` (`lehmer_at_iff_admissible`): the tree's
  open node `LehmerTau` is Beal's admissibility at every prime (`lehmerTau_iff_admissible`). Below `20` both hold, from
  the tree's values of `τ` (`delta_local_rh_lt_twenty`, `delta_admissible_lt_twenty`).
* **The Brandt graphs.** At every odd prime level the supersingular Brandt eigenvalue `λ` of `B(2)` has `λ² ≤ 8`
  (`RH.FltInputs.Levels.flt_site_sq_le_four`), so conjugation inverts its Satake ratio at `2` and every zero of its local
  factor lies on `Re s = ½` (`brandt_local_rh`); the tree's `ihara_rh_every_level` (`|u|² = ½`) gives the same line by
  the other road (`brandt_line_of_ihara`).
* **The Frey curve.** At a prime of good reduction, `a_p² < 4p` (`RH.FreyStitch.freyAB_matter`) gives the same
  (`frey_local_rh`).
* **The Euler factor's hole.** Conjugation inverts the ratio exactly when the hole `M = λ/4`, `a = √p/2` of the Euler
  factor has `kerrDelta ≥ 0` on the real line (`conj_inv_iff_kerrDelta_nonneg`); strictly inside the bound the sum over
  the covers has no real pole (`no_real_pole`, through `RH.GravityLaw.HoleLattice.euler_pole_iff_horizon`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy Complex ComplexConjugate OAI.NumberTheory.Beal.Cyclic

/-- A Satake pair exists in `ℂ` for every real `a`, `q`. -/
theorem exists_satake_complex (a q : ℝ) : ∃ α β : ℂ, α + β = a ∧ α * β = q := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((a : ℂ) ^ 2 - 4 * q)
  exact ⟨((a : ℂ) + s) / 2, ((a : ℂ) - s) / 2, by ring, by linear_combination (1 / 4 : ℂ) * hs⟩

/-- **The local critical line in terms of the Ramanujan bound**: for `p > 1` and real `a`, every zero of
`1 − a p^{−s} + p p^{−2s}` lies on `Re s = ½` exactly when `a² ≤ 4p`. -/
theorem local_rh_iff_sq {a : ℝ} {p : ℕ} (hp : 1 < p) :
    (∀ s : ℂ, RH.PhotonRenorm.heckePoly a p s = 0 → s.re = 1 / 2) ↔ a ^ 2 ≤ 4 * p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  obtain ⟨α, β, hs, hpr⟩ := exists_satake_complex a p
  have hpr' : α * β = (p : ℂ) := by rw [hpr]; push_cast; rfl
  rw [← conj_inv_ratio_iff_local_rh hp hs hpr', conj_inv_ratio_iff hp0 hs hpr]

/-! ## 19. Δ: Deligne is the critical line, Lehmer is Beal's admissibility -/

section Delta

/-- **`τ(p)² ≠ 4p¹¹`**: `4p¹¹` is not a square, its `p`-adic valuation being odd. -/
theorem tau_sq_ne {p : ℕ} (hp : p.Prime) (t : ℤ) : t ^ 2 ≠ 4 * (p : ℤ) ^ 11 := by
  intro h
  have hn : t.natAbs ^ 2 = 4 * p ^ 11 := by
    have := congrArg Int.natAbs h
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
    exact this
  have hf := congrArg (fun n => n.factorization p) hn
  simp only [Nat.factorization_pow, Nat.factorization_mul (by norm_num : (4 : ℕ) ≠ 0) (pow_ne_zero 11 hp.ne_zero),
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self] at hf
  have h4 : (4 : ℕ).factorization p = 2 * (2 : ℕ).factorization p := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow]
    simp
  omega

/-- Deligne's bound at `p` in squared form. -/
theorem deligne_at_iff_sq (p : ℕ) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔ (tau p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hr : (0 : ℝ) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by positivity
  have hsq : (2 * (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = 4 * (p : ℝ) ^ 11 := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((11 : ℝ) / 2)) 2, ← Real.rpow_mul hp0]
    norm_num
  rw [← hsq, ← sq_abs (tau p : ℝ)]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hr two_ne_zero).symm

/-- The normalized Ramanujan bound is Deligne's: `(τ(p)/p⁵)² ≤ 4p` iff `τ(p)² ≤ 4p¹¹`. -/
theorem tau_norm_sq_iff {p : ℕ} (hp : p.Prime) :
    ((tau p : ℝ) / (p : ℝ) ^ 5) ^ 2 ≤ 4 * p ↔ (tau p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h10 : (0 : ℝ) < ((p : ℝ) ^ 5) ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ h10]
  constructor <;> intro h <;> nlinarith [h]

/-- **Deligne at `p` is the local Riemann hypothesis of Δ at `p`**: `|τ(p)| ≤ 2p^{11/2}` exactly when every zero of
`1 − (τ(p)/p⁵) p^{−s} + p p^{−2s}` lies on `Re s = ½`. -/
theorem deligne_at_iff_local_rh {p : ℕ} (hp : p.Prime) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2 := by
  rw [deligne_at_iff_sq p, local_rh_iff_sq hp.one_lt, tau_norm_sq_iff hp]

/-- **The tree's node `DeligneBound` is the local Riemann hypothesis of Δ at every prime.** -/
theorem deligneBound_iff_local_rh :
    DeligneBound ↔ ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2 :=
  forall₂_congr fun _ hp => deligne_at_iff_local_rh hp

/-- **Lehmer at `p` is Beal's admissibility of Δ's Satake ratios**: `τ(p) ≠ 0` exactly when, for every Satake pair of
`τ(p)`, `p¹¹` in `ℚ̄`, the ratios avoid `0` and `±1`. (They are always inverse-stable, `satake_inverseStable`.) -/
theorem lehmer_at_iff_admissible {p : ℕ} (hp : p.Prime) :
    tau p ≠ 0 ↔ ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) → α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) →
      ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  constructor
  · intro h0 α β hs hpr
    exact satake_admissible hs hpr (pow_ne_zero 11 (by exact_mod_cast hp.ne_zero)) h0 (tau_sq_ne hp _)
  · intro h h0
    obtain ⟨α, β, hs, hpr⟩ := exists_satake (tau p) ((p : ℤ) ^ 11)
    have hβ : β ≠ 0 := by
      intro hb
      rw [hb, mul_zero] at hpr
      have : ((p : ℤ) ^ 11 : ℤ) = 0 := by exact_mod_cast hpr.symm
      exact pow_ne_zero 11 (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) this
    have hab : α = -β := by
      rw [h0, Int.cast_zero] at hs
      linear_combination hs
    have := (h α β hs hpr (α / β) (Finset.mem_insert_self _ _)).2.2
    apply this
    rw [hab, neg_div, div_self hβ]

/-- **The tree's node `LehmerTau` is Beal's admissibility of Δ's Satake ratios at every prime.** -/
theorem lehmerTau_iff_admissible :
    RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime →
      ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) → α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) →
        ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 :=
  forall₂_congr fun _ hp => lehmer_at_iff_admissible hp

/-- The primes below `20`. -/
def primesBelowTwenty : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}

theorem prime_of_mem_primesBelowTwenty {p : ℕ} (h : p ∈ primesBelowTwenty) : p.Prime := by
  simp only [primesBelowTwenty, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem tau_sq_le_lt_twenty {p : ℕ} (h : p ∈ primesBelowTwenty) : (tau p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by
  simp only [primesBelowTwenty, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [tau_two]; norm_num
  · rw [tau_three]; norm_num
  · rw [RH.PhaseIndependence.tau_five]; norm_num
  · rw [RH.PhaseIndependence.tau_seven]; norm_num
  · rw [RH.PhaseIndependence.tau_eleven]; norm_num
  · rw [RH.PhaseIndependence.tau_thirteen]; norm_num
  · rw [RH.PhaseIndependence.tau_seventeen]; norm_num
  · rw [RH.PhaseIndependence.tau_nineteen]; norm_num

theorem tau_ne_zero_lt_twenty {p : ℕ} (h : p ∈ primesBelowTwenty) : tau p ≠ 0 := by
  simp only [primesBelowTwenty, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [tau_two]; norm_num
  · rw [tau_three]; norm_num
  · rw [RH.PhaseIndependence.tau_five]; norm_num
  · rw [RH.PhaseIndependence.tau_seven]; norm_num
  · rw [RH.PhaseIndependence.tau_eleven]; norm_num
  · rw [RH.PhaseIndependence.tau_thirteen]; norm_num
  · rw [RH.PhaseIndependence.tau_seventeen]; norm_num
  · rw [RH.PhaseIndependence.tau_nineteen]; norm_num

/-- **Below `20`, Δ's local factor has its zeros on `Re s = ½`**, from the tree's values of `τ`. -/
theorem delta_local_rh_lt_twenty {p : ℕ} (h : p ∈ primesBelowTwenty) :
    ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2 :=
  (deligne_at_iff_local_rh (prime_of_mem_primesBelowTwenty h)).1
    ((deligne_at_iff_sq p).2 (tau_sq_le_lt_twenty h))

/-- **Below `20`, Δ's Satake ratios are admissible for Beal's bound.** -/
theorem delta_admissible_lt_twenty {p : ℕ} (h : p ∈ primesBelowTwenty) :
    ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) → α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) →
      ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 :=
  (lehmer_at_iff_admissible (prime_of_mem_primesBelowTwenty h)).1 (tau_ne_zero_lt_twenty h)

end Delta

/-! ## 20. The Brandt graphs -/

section Brandt

/-- **The supersingular Brandt eigenvalues at every odd prime level satisfy Beal's conjugation branch and the local
Riemann hypothesis at `2`.** Under the hypotheses of `RH.FltInputs.ihara_rh_every_level`: conjugation inverts the Satake
ratio of `λ` at `2`, and every zero of `1 − λ 2^{−s} + 2 · 2^{−2s}` lies on `Re s = ½`. -/
theorem brandt_local_rh (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (v : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2
      (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 2)
      (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 2) b a : ℝ) *
        v b = lam * v a)
    (hperp : ∑ a, v a / (ModularCurve.placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0)
    {α β : ℂ} (hs : α + β = lam) (hpr : α * β = (2 : ℕ)) :
    conj (α / β) = (α / β)⁻¹ ∧ ∀ s : ℂ, RH.PhotonRenorm.heckePoly lam 2 s = 0 → s.re = 1 / 2 := by
  have hlam : lam ^ 2 ≤ 8 := (RH.ConnectRuelle.ramanujan_iff_site_vendored lam).2
    (RH.FltInputs.Levels.flt_site_sq_le_four p hp hp2 A hA v lam hv hperp hne)
  have h8 : lam ^ 2 ≤ 4 * ((2 : ℕ) : ℝ) := by norm_num; linarith
  have hpr' : α * β = (((2 : ℕ) : ℝ) : ℂ) := by rw [hpr]; push_cast; rfl
  have hc := (conj_inv_ratio_iff (by norm_num) hs hpr').2 h8
  exact ⟨hc, (conj_inv_ratio_iff_local_rh (by norm_num) hs hpr).1 hc⟩

/-- **The same line by Ihara's road**: the tree's `ihara_rh_every_level` (`|u|² = ½` for the roots of `2u² − λu + 1`)
puts every zero of the local factor at `2` on `Re s = ½`, through `u = 2^{−s}` (`ihara_factor`, `normSq_cpow_iff`). -/
theorem brandt_line_of_ihara (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (v : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2
      (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 2)
      (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 2) b a : ℝ) *
        v b = lam * v a)
    (hperp : ∑ a, v a / (ModularCurve.placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0)
    (s : ℂ) (hz : RH.PhotonRenorm.heckePoly lam 2 s = 0) : s.re = 1 / 2 := by
  have hu : 2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 = 0 := by rw [← ihara_factor]; exact hz
  have hn := RH.FltInputs.ihara_rh_every_level p hp hp2 A hA v lam hv hperp hne _ hu
  rw [Complex.normSq_eq_norm_sq] at hn
  have h2 : ‖((2 : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ((2 : ℕ) : ℝ)⁻¹ := by
    push_cast
    rw [hn]
    norm_num
  exact (normSq_cpow_iff (by norm_num) s).1 h2

end Brandt

/-! ## 21. The Frey curve -/

section Frey

open RH.FreyStitch in
/-- **The Frey curve at a prime of good reduction satisfies Beal's conjugation branch and the local Riemann
hypothesis**: for a Satake pair of `a_p` at `p`, conjugation inverts the ratio, and every zero of
`1 − a_p p^{−s} + p p^{−2s}` lies on `Re s = ½`, from `a_p² < 4p` (`freyAB_matter`). -/
theorem frey_local_rh {p : ℕ} [Fact p.Prime] (A B : ℤ) [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic]
    {α β : ℂ} (hs : α + β = ((freyAB A B).apOfModel p : ℝ)) (hpr : α * β = p) :
    conj (α / β) = (α / β)⁻¹ ∧
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((freyAB A B).apOfModel p : ℝ) p s = 0 → s.re = 1 / 2 := by
  have hp := (Fact.out : p.Prime)
  have hlt := (freyAB_matter (p := p) A B).1
  have hle : ((freyAB A B).apOfModel p : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hlt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpr' : α * β = ((p : ℝ) : ℂ) := by rw [hpr]; push_cast; rfl
  have hc := (conj_inv_ratio_iff hp0 hs hpr').2 hle
  exact ⟨hc, (conj_inv_ratio_iff_local_rh hp.one_lt hs hpr).1 hc⟩

end Frey

/-! ## 22. The Euler factor's hole -/

section Hole

/-- **Beal's conjugation branch is the hole with no real crossing**: conjugation inverts the Satake ratio exactly when
the horizon function of the hole `M = λ/4`, `a = √p/2` is nonnegative on the whole real line. -/
theorem conj_inv_iff_kerrDelta_nonneg {lam p : ℝ} (hp : 0 < p) {α β : ℂ} (hs : α + β = lam) (hpr : α * β = p) :
    conj (α / β) = (α / β)⁻¹ ↔ ∀ r : ℝ, 0 ≤ RH.HeckeHoles.kerrDelta (lam / 4) (Real.sqrt p / 2) r := by
  rw [conj_inv_ratio_iff hp hs hpr]
  constructor
  · intro h r
    rw [RH.HeckeHoles.kerrDelta_hole hp.le]
    nlinarith [sq_nonneg (2 * r - lam / 2)]
  · intro h
    have := h (lam / 4)
    rw [RH.HeckeHoles.kerrDelta_hole hp.le] at this
    nlinarith

/-- **Strictly inside the bound the sum over the covers has no real pole**: with `λ² < 4p` the Euler denominator
`1 − λx + px²` has no real zero, through `RH.GravityLaw.HoleLattice.euler_pole_iff_horizon`. -/
theorem no_real_pole {lam p : ℝ} (hp : 0 < p) (hlt : lam ^ 2 < 4 * p) {x : ℝ} (hx : x ≠ 0) :
    1 - lam * x + p * x ^ 2 ≠ 0 := by
  rw [Ne, RH.GravityLaw.HoleLattice.euler_pole_iff_horizon hp.le lam hx, RH.HeckeHoles.kerrDelta_hole hp.le]
  intro h
  nlinarith [sq_nonneg (2 * (1 / (2 * x)) - lam / 2)]

end Hole

end RH.SpectralShtuka
