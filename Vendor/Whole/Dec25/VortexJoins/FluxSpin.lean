import Vendor.Whole.Dec25.ToricCode.SheetHole
import Vendor.Whole.Dec25.YmGapSupplied.Sectors

/-!
# The box defect is at least twice the flux weight times the no-flux weight

`z ∈ SU(N)` is central with `z² = 1` and `β ≥ 0`. On the box `n × a × b × c` of the 4D Wilson lattice, `P = noFluxZ` and
`F = fluxZ` are the partition functions of the states with no flux and with odd flux through one plane, `Z = P + F`. On the box
`L₀ × (2L₀)³`, `φ = fluxFrac = F/Z`, `D = boxDefect = 1 - Z(2L₀)/Z(L₀)²` and `u₊ = noFluxDefect`.

* **`boxZ_double_le_sq`**: `Z(2n) ≤ P(n)² + F(n)²`.
* **`two_fluxFrac_le_boxDefect`**: `2 φ (1 - φ) ≤ D`. `fluxFrac_le_two_mul`: this is at least the bound `φ ≤ D` that was there.
* **`boxDefect_bracket`**: `2 φ (1 - φ) ≤ D ≤ u₊ + 2 φ`; `abs_boxDefect_sub_le`: `|D - 2 φ| ≤ u₊ + 2 φ²`. So when the defect of the states with
  no flux is small compared with the flux weight, the box defect is twice the flux weight to first order.
* **`fluxFrac_lt_of_box_sharp`**: `D < 1/80` gives `φ < 0.00629` (`fluxFrac_lt_of_box` has `1/80 = 0.0125`).
* **`flux_spin_le_box_spin`**: the hole whose horizons are `P` and `F` has spin squared `4 P F/Z²`, and it is at most the spin
  squared `2 D` of a hole of the doubled box (`BoxHole`). `SheetHole.lean` calls these two holes "not one hole"; this orders them.
* **`timeDefect_ge_share`**: with `s = irrShare = P/Z`,
  `-log s ≤ -log (1 - 2 s (1 - s)) ≤ 2 log Z(n) - log Z(2n)`, on every slice.
* **`two_deficit_le`**: for any `Sectors`, `2 Φ (1 - Φ) ≤ 1 - e^{-D}`, `Φ` the share of all sectors but the largest;
  **`two_fluxFrac3_le_boxDefect`**, `fluxFrac3_lt_of_box_sharp`: so for the flux in any of the three directions.

**Used by name, not proved here.** `boxZ_eq_sec`, `boxTwist`, `fluxZ_nonneg`, `fluxZ_lt`, `fluxFrac_nonneg`, `fluxFrac_lt_half`,
`fluxFrac_lt_of_box`, `spectral_noFlux`, `boxDefect_le` (`Dec23/OneBox/BoxFlux.lean`); `Spectral.sq_le` (`Doubling.lean`);
`fluxFrac3`, `fluxFrac3_lt_of_box`, `Twist3.sum_leafB` (`FluxThree.lean`); `Sectors`, `sectors_box`, `Sectors.exp_neg_D`
(`Dec25/YmGapSupplied/Sectors.lean`); `BoxHole`, `boxHole_spin` (`Dec25/YmChainJoins/BoxHole.lean`); `irrShare_pair`
(`Dec24/PenroseProcess/StiffnessAreaLaw.lean`); `pairStiff` (`Nov17/YmGapNewer/ErgoStiffness.lean`).

**Already there.** The headline itself, in another form: `RH.YmChainJoins.defect_ge_of_neutral`
(`YmChainJoins/RateTrace.lean:224`, applied to `boxDefect` in `RateBox.lean` as `boxDefect_ge_of`) gives `2q(1 − q) ≤` defect for
a symmetry of any finite order when the neutral share is at most `1 − q` and `q ≤ 1/2`; `two_fluxFrac_le_boxDefect` is that
statement at `q = fluxFrac` and order two (found by the independent checker of this module; the finder's table had missed it).
New here: the form `Z(2n) ≤ P² + F²`, the pairing with the upper bound, the corollary `0.00629`, the ordering of the two spins
and the versions for three directions. For odd `N` the statement is empty (a central `z` with `z² = 1` is `1` and the flux weight
is `0`), and `flux_spin_le_box_spin` assumes a `BoxHole`, which exists only when `boxDefect ≤ 1/2`. Also there, the weaker forms: `boxZ_double_le` (`Z(2n) ≤ P Z`), `fluxFrac_le_boxDefect` (`φ ≤ D`), `deficit_le` with
`sectors_box` (`Φ ≤ 1 - e^{-D}`), and in the hole's words `box_flux_mined_le` (`Dec25/ToricCode/SheetHole.lean`).

**How thin.** Elementary. Two nonnegative parts add up to `Z`, and each at the doubled period is at most its square; the older
proofs bound `P² + F²` by `P (P + F)` and here it is kept. The physics (positivity of the transfer operator, the centre as its
symmetry) is all in the theorems used. The gain over `φ ≤ D` is the factor `2 (1 - φ)`, at most two. The spin statement and the
logarithmic one are the same inequality in other variables.

**What it does not say.** It bounds neither `φ` nor `u₊` at weak coupling, and it is no step toward `SmallBox` there: it is an
inequality between two unknowns. The lower bound on `D` it gives is never more than `1/2`. For the three directions `Φ` can exceed
`1/2`, and there `2 Φ (1 - Φ)` is weaker than the older `Φ ≤ D`. A centre element of order `q > 2` gives no such hole: the
no-flux share can then be below one half (`1/3` for three equal sectors), and `irrShare` never is.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VortexJoins

open StatementsV3 RH.OneBox RH.PenroseProcess RH.YmGapSupplied.FluxDefect
open RH.YmChainJoins (BoxHole boxHole_spin)
open YangMills.ErgoStiffness (pairStiff)

/-! ## The algebra -/

/-- Two parts `P + F = Z`, each squaring: the defect is at least `2 (F/Z)(1 - F/Z)`. -/
theorem two_share_le {P F Z Z₂ : ℝ} (hZ : 0 < Z) (h : Z = P + F) (h₂ : Z₂ ≤ P ^ 2 + F ^ 2) :
    2 * (F / Z) * (1 - F / Z) ≤ 1 - Z₂ / Z ^ 2 := by
  have h1 : Z₂ / Z ^ 2 ≤ (P ^ 2 + F ^ 2) / Z ^ 2 := div_le_div_of_nonneg_right h₂ (by positivity)
  have h2 : 2 * (F / Z) * (1 - F / Z) = 1 - (P ^ 2 + F ^ 2) / Z ^ 2 := by
    obtain rfl : P = Z - F := by linarith
    field_simp
    ring
  linarith

/-- `x ≤ 1/2` and `2 x (1 - x) < 1/80` give `x < 0.00629`. -/
theorem lt_of_two_mul_lt {x : ℝ} (hx : x ≤ 1 / 2) (h : 2 * x * (1 - x) < 1 / 80) : x < 629 / 100000 := by
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ 1 - x - 629 / 100000)]

/-! ## Flux through one plane -/

section box

variable {N : ℕ} {z : SUN N} {hz : ∀ g, z * g = g * z} {hz2 : z * z = 1} {β : ℝ}

/-- **Doubling the period squares each sector**: `Z(2n) ≤ P(n)² + F(n)²`. -/
theorem boxZ_double_le_sq (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    boxZ N β (2 * n) a b c ≤ noFluxZ N hz hz2 β n a b c ^ 2 + fluxZ N hz hz2 β n a b c ^ 2 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [boxZ_eq_sec N hz hz2]
  exact add_le_add ((spectral_noFlux hβ a b c).sq_le hn)
    (((boxTwist N hz hz2 β a b c).spectral_sec (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (s := -1)
      (by norm_num)).sq_le hn)

/-- **The box defect is at least twice the flux weight times the no-flux weight.** -/
theorem two_fluxFrac_le_boxDefect (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    2 * fluxFrac N hz hz2 β L₀ * (1 - fluxFrac N hz hz2 β L₀) ≤ boxDefect N β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  exact two_share_le (siteZ_pos _ β) (boxZ_eq_sec N hz hz2 β L₀ _ _ _) (boxZ_double_le_sq hβ hL₀ _ _ _)

/-- The new lower bound is at least the old one, `φ`. -/
theorem fluxFrac_le_two_mul (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    fluxFrac N hz hz2 β L₀ ≤ 2 * fluxFrac N hz hz2 β L₀ * (1 - fluxFrac N hz hz2 β L₀) := by
  nlinarith [fluxFrac_nonneg (hz := hz) (hz2 := hz2) hβ hL₀, fluxFrac_lt_half (hz := hz) (hz2 := hz2) (β := β) hL₀]

/-- **The two sides of the box defect have the same first order in the flux weight.** -/
theorem boxDefect_bracket (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    2 * fluxFrac N hz hz2 β L₀ * (1 - fluxFrac N hz hz2 β L₀) ≤ boxDefect N β L₀ ∧
      boxDefect N β L₀ ≤ noFluxDefect N hz hz2 β L₀ + 2 * fluxFrac N hz hz2 β L₀ :=
  ⟨two_fluxFrac_le_boxDefect hβ hL₀, boxDefect_le hβ hL₀⟩

/-- The defect of the states with no flux is nonnegative. -/
theorem noFluxDefect_nonneg (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : 0 ≤ noFluxDefect N hz hz2 β L₀ := by
  unfold noFluxDefect
  exact sub_nonneg.2 (div_le_one_of_le₀ ((spectral_noFlux hβ _ _ _).sq_le hL₀) (sq_nonneg _))

/-- **The box defect is twice the flux weight**, up to the defect with no flux and the square of the flux weight. -/
theorem abs_boxDefect_sub_le (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    |boxDefect N β L₀ - 2 * fluxFrac N hz hz2 β L₀| ≤
      noFluxDefect N hz hz2 β L₀ + 2 * fluxFrac N hz hz2 β L₀ ^ 2 := by
  obtain ⟨h1, h2⟩ := boxDefect_bracket (hz := hz) (hz2 := hz2) hβ hL₀
  have h3 := noFluxDefect_nonneg (hz := hz) (hz2 := hz2) hβ hL₀
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (fluxFrac N hz hz2 β L₀)]

/-- **A small box has a flux weight below `0.00629`.** -/
theorem fluxFrac_lt_of_box_sharp (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect N β L₀ < 1 / 80) :
    fluxFrac N hz hz2 β L₀ < 629 / 100000 :=
  lt_of_two_mul_lt (fluxFrac_lt_half hL₀).le ((two_fluxFrac_le_boxDefect hβ hL₀).trans_lt h)

/-! ## In the variables of the holes -/

/-- **The flux hole spins no faster than the hole of the doubled box.** -/
theorem flux_spin_le_box_spin (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {M a : ℝ} (hh : BoxHole N β L₀ M a) :
    (√(noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) * fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) /
        ((noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) + fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) / 2)) ^ 2 ≤
      (a / M) ^ 2 := by
  have : NeZero L₀ := ⟨by omega⟩
  have h0 := fluxZ_nonneg (hz := hz) (hz2 := hz2) hβ hL₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h1 := fluxZ_lt (hz := hz) (hz2 := hz2) (β := β) L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h2 := two_fluxFrac_le_boxDefect (hz := hz) (hz2 := hz2) hβ hL₀
  rw [boxHole_spin hh]
  unfold fluxFrac at h2
  rw [boxZ_eq_sec N hz hz2 β L₀] at h2
  set P := noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  set F := fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have hZ : 0 < P + F := by linarith
  have e : (√(P * F) / ((P + F) / 2)) ^ 2 = 2 * (2 * (F / (P + F)) * (1 - F / (P + F))) := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg (h0.trans h1.le) h0)]
    field_simp
    ring
  rw [e]
  linarith

/-- **The time defect against the irreducible share of the flux hole**, on every slice: with `s = irrShare`,
`-log s ≤ -log (1 - 2 s (1 - s)) ≤ 2 log Z(n) - log Z(2n)`. -/
theorem timeDefect_ge_share (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    let P := noFluxZ N hz hz2 β n a b c
    let F := fluxZ N hz hz2 β n a b c
    let s := irrShare ((P + F) / 2) (√(P * F))
    (-Real.log s ≤ -Real.log (1 - 2 * s * (1 - s)) ∧
      -Real.log (1 - 2 * s * (1 - s)) ≤ 2 * Real.log (boxZ N β n a b c) - Real.log (boxZ N β (2 * n) a b c)) := by
  intro P F s
  have : NeZero n := ⟨by omega⟩
  have h0 : 0 ≤ F := fluxZ_nonneg hβ hn a b c
  have h1 : F < P := fluxZ_lt n a b c
  have hZ : boxZ N β n a b c = P + F := boxZ_eq_sec N hz hz2 β n a b c
  have hZ0 : 0 < boxZ N β n a b c := siteZ_pos _ β
  have hZ2 : 0 < boxZ N β (2 * n) a b c := siteZ_pos _ β
  have hs : s = 1 - F / boxZ N β n a b c := by
    rw [hZ]; exact irrShare_pair h0 h1.le (h0.trans_lt h1)
  have hφ0 : 0 ≤ F / boxZ N β n a b c := div_nonneg h0 hZ0.le
  have hφ1 : F / boxZ N β n a b c < 1 / 2 := by rw [div_lt_iff₀ hZ0]; linarith
  have h2 := two_share_le hZ0 hZ (boxZ_double_le_sq (hz := hz) (hz2 := hz2) hβ hn a b c)
  have hpos : 0 < 1 - 2 * s * (1 - s) := by nlinarith [sq_nonneg (2 * s - 1)]
  refine ⟨neg_le_neg (Real.log_le_log hpos ?_), ?_⟩
  · rw [hs]; nlinarith
  · have h3 : boxZ N β (2 * n) a b c / boxZ N β n a b c ^ 2 ≤ 1 - 2 * s * (1 - s) := by
      rw [hs]; linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_div hZ2.ne' (by positivity), Real.log_pow] at h4
    push_cast at h4
    linarith

end box

/-! ## Flux in any of the three directions -/

section sectors

variable {E : Type*} [Fintype E] {a b : E → ℝ} {e₀ : E}

/-- The doubled total is at most the square of the largest sector plus the square of all the others together. -/
theorem sectors_sum_le_sq (h : Sectors a b e₀) : ∑ e, b e ≤ a e₀ ^ 2 + (∑ e, a e - a e₀) ^ 2 := by
  classical
  have h1 : ∑ e, a e - a e₀ = ∑ e ∈ Finset.univ.erase e₀, a e := by
    rw [← Finset.add_sum_erase _ a (Finset.mem_univ e₀)]; ring
  rw [h1]
  calc ∑ e, b e ≤ ∑ e, a e ^ 2 := Finset.sum_le_sum fun e _ => h.sq e
    _ = a e₀ ^ 2 + ∑ e ∈ Finset.univ.erase e₀, a e ^ 2 :=
        (Finset.add_sum_erase _ (fun e => a e ^ 2) (Finset.mem_univ e₀)).symm
    _ ≤ _ := by gcongr; exact Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => h.a_nonneg e

/-- **For any sectors `2 Φ (1 - Φ) ≤ 1 - e^{-D}`**, `Φ` the share of all but the largest. -/
theorem two_deficit_le (h : Sectors a b e₀) : 2 * deficit a e₀ * (1 - deficit a e₀) ≤ 1 - Real.exp (-D a b) := by
  have h1 := two_share_le h.posA (by ring : ∑ e, a e = a e₀ + (∑ e, a e - a e₀)) (sectors_sum_le_sq h)
  have h2 : deficit a e₀ = (∑ e, a e - a e₀) / ∑ e, a e := by
    unfold deficit; rw [sub_div, div_self h.posA.ne']
  rw [h.exp_neg_D, h2]
  exact h1

end sectors

section three

variable {N : ℕ} {z : SUN N} {hz : ∀ g, z * g = g * z} {hz2 : z * z = 1} {β : ℝ}

/-- **The box defect against the weight of the flux in any direction.** -/
theorem two_fluxFrac3_le_boxDefect (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    2 * fluxFrac3 N hz hz2 β L₀ * (1 - fluxFrac3 N hz hz2 β L₀) ≤ boxDefect N β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have : NeZero (2 * L₀) := ⟨by omega⟩
  have h := sectors_box hz hz2 hβ hL₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h1 := two_deficit_le h
  rw [h.exp_neg_D] at h1
  simp only [deficit, Twist3.sum_leafB, ← boxZ_eq_trZ] at h1
  exact h1

/-- **A small box has a weight of flux in any direction below `0.00629`.** -/
theorem fluxFrac3_lt_of_box_sharp (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect N β L₀ < 1 / 80) :
    fluxFrac3 N hz hz2 β L₀ < 629 / 100000 :=
  lt_of_two_mul_lt ((fluxFrac3_lt_of_box hβ hL₀ h).le.trans (by norm_num)) ((two_fluxFrac3_le_boxDefect hβ hL₀).trans_lt h)

end three

end RH.VortexJoins

#print axioms RH.VortexJoins.boxZ_double_le_sq
#print axioms RH.VortexJoins.two_fluxFrac_le_boxDefect
#print axioms RH.VortexJoins.boxDefect_bracket
#print axioms RH.VortexJoins.abs_boxDefect_sub_le
#print axioms RH.VortexJoins.fluxFrac_lt_of_box_sharp
#print axioms RH.VortexJoins.flux_spin_le_box_spin
#print axioms RH.VortexJoins.timeDefect_ge_share
#print axioms RH.VortexJoins.two_deficit_le
#print axioms RH.VortexJoins.two_fluxFrac3_le_boxDefect
#print axioms RH.VortexJoins.fluxFrac3_lt_of_box_sharp
