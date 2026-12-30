import Vendor.Whole.Dec28.SerreLaw.Joins
import Vendor.Whole.Dec14.GapSurvival.GapSurvival

/-!
# Thesis chapter 9: the gap floor `(√q − 1)²` is the exact infimum over the supersingular tower

Tom, 2026-12-30: "review chapter 9 in the thesis final", then "find the insights, hypothesis make the join", "try and prove
from the lean the fundamental math the results".

`thesis_final` ch. 9 §9.1.1 bounds the `q`-gap of the Brandt operator below by Deligne's floor `Δ(q) = (√q − 1)²` and
computes the actual gap at level 167 (`0.6354…` at `q = 3`, above the floor `0.5359…`). The addendum of 2026-11-16 to
§9.3.7 then observes, from a scan, that the smallest normalised gaps found (`0.060` at `q = 2`, `0.147` at `q = 3`) sit
just above `1 − T_min/T_HP` (`0.0572`, `0.1340`), the fractional width of the window in which an AdS black hole exists but
does not yet dominate. The chapter reads this as a numerical coincidence of two rungs.

**The theorem here.** At every prime `ℓ`, over the supersingular networks of `T_ℓ` at all prime levels:
* `gap_ge`: every cusp value has gap at least `(√ℓ − 1)²` (Ramanujan at every level, `RH.FltInputs.ramanujan_every_level`
  through `SupersingularSerre.exists_net`);
* `gap_floor_sharp`: for every `ε > 0` some level has a cusp value with gap below `(√ℓ − 1)² + ε` (Serre's law for these
  networks, `traceLimit_supersingular`, through the tent argument `dense_of_moments`);
* `gap_floor_isGLB`: so `(√ℓ − 1)²` is the greatest lower bound of the gaps of the tower, not only a bound;
* `floor_is_window`: and `(√ℓ − 1)²/(ℓ + 1) = 1 − T_min/T_HP` for the AdS–Schwarzschild horizon whose Hecke factor has
  degree `ℓ`, boundary dimension `d = 2ℓ/(ℓ − 1)` (`RH.HorizonHecke.temp_ratio`), equal to `1 − sech η_ℓ`
  (`RH.GapSurvival.gap_floor_eq`).

**What it teaches.** The chapter's two scanned minima were the first terms of sequences whose limit is the black-hole window
exactly: the infimum of the normalised gap over the tower *is* `1 − T_min/T_HP`, at every prime, with `d = 4` at `ℓ = 2` and
`d = 3` at `ℓ = 3` and a non-integer `d` from `ℓ = 5` on. What is special to level 167 is only how far above the floor its
gap sits. The same applies to §9.3.7's "colour factor" `Δ(T₃)/Δ(T₂) = 1.76 ≈ √3`: it is a level-167 ratio; the floors
of the tower have ratio `(√3 − 1)²/(√2 − 1)² > 3` (`floor_ratio_gt_three`).

**Used by name.** `RH.PastExtremal.{momentLim_of_hPoly, momentLim_hPoly, vac_small, dense_of_moments, netEig_mem,
networkVals_band}`, `RH.SerreLaw.traceLimit_supersingular`, `RH.WaveDoors.band_iff_abs`, `RH.GapSurvival.gap_floor_eq`,
`RH.HorizonHecke.{temp_ratio, degree}`, `RH.BoostRotation.sech_rapidity`.

**Triviality check.** `gap_ge` is Ramanujan rewritten. `gap_floor_sharp` is the content: it needs the equidistribution of
the actual supersingular spectra (Serre), and fails for a fixed level. `moments_supersingular` repeats the body of
`RH.PastExtremal.serreMoments_of_trace` for the named family, because `SerreMoments` hides its witness in an `∃`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

open Real Filter Topology Polynomial RH.PastExtremal RH.PastExtremal.SupersingularSerre RH.BoostRotation

/-! ## Serre's moments on the named supersingular networks -/

/-- **Serre's moments on the supersingular networks themselves** (vacuum left out, divided by `2√ℓ`). -/
theorem moments_supersingular (ℓ : Nat.Primes) (P : ℝ[X]) :
    Tendsto (fun j => (Fintype.card (vert ℓ j) : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i => netEig (net ℓ j) i ≠ ((ℓ : ℕ) : ℝ) + 1),
          P.eval (netEig (net ℓ j) i / (2 * √((ℓ : ℕ) : ℝ))))
      atTop (𝓝 (planch ((ℓ : ℕ) : ℝ) fun t => P.eval t)) := by
  set q : ℕ := (ℓ : ℕ) with hqdef
  have hq : 2 ≤ q := ℓ.2.two_le
  have htr := RH.SerreLaw.traceLimit_supersingular ℓ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hs0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs : (2 * √(q : ℝ)) ≠ 0 := by positivity
  have hall : ∀ P : ℝ[X], MomentLim (fun j i => netEig (net ℓ j) i / (2 * √(q : ℝ))) q P :=
    momentLim_of_hPoly _ hq1 (momentLim_hPoly hq (net ℓ) htr)
  have ha : 1 < ((q : ℝ) + 1) / (2 * √(q : ℝ)) := by
    rw [one_lt_div (by positivity)]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ q by linarith)
    nlinarith [sq_nonneg (√(q : ℝ) - 1)]
  have hvac := vac_small _ hq1 hall ha
  have hsplit : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => netEig (net ℓ j) i ≠ (q : ℝ) + 1),
        P.eval (netEig (net ℓ j) i / (2 * √(q : ℝ))) =
      ∑ i, P.eval (netEig (net ℓ j) i / (2 * √(q : ℝ))) -
        ((Finset.univ.filter fun i => netEig (net ℓ j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ))).card : ℝ) *
          P.eval (((q : ℝ) + 1) / (2 * √(q : ℝ))) := by
    intro j
    have hf : (Finset.univ.filter fun i => netEig (net ℓ j) i ≠ (q : ℝ) + 1) =
        Finset.univ.filter fun i => ¬ (netEig (net ℓ j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ))) := by
      apply Finset.filter_congr
      intro i _
      rw [div_left_inj' hs]
    have hp : ∑ i ∈ Finset.univ.filter
          (fun i => netEig (net ℓ j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ))),
        P.eval (netEig (net ℓ j) i / (2 * √(q : ℝ))) =
        ((Finset.univ.filter fun i => netEig (net ℓ j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ))).card : ℝ) *
          P.eval (((q : ℝ) + 1) / (2 * √(q : ℝ))) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
    rw [hf, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => netEig (net ℓ j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ)))
      (fun i => P.eval (netEig (net ℓ j) i / (2 * √(q : ℝ)))), hp]
    ring
  have hlim := (hall P).sub (hvac.mul_const (P.eval (((q : ℝ) + 1) / (2 * √(q : ℝ)))))
  rw [zero_mul, sub_zero] at hlim
  refine hlim.congr fun j => ?_
  rw [hsplit j]
  ring

/-! ## The floor, and that it is the infimum -/

theorem net_q (ℓ : Nat.Primes) (j : ℕ) : (net ℓ j).q = ℓ := (Classical.choose_spec (exists_net ℓ j)).1

theorem net_ramanujan (ℓ : Nat.Primes) (j : ℕ) : (net ℓ j).Ramanujan := (Classical.choose_spec (exists_net ℓ j)).2.2

/-- A cusp value of a supersingular network is a network value. -/
theorem vals_sub (ℓ : Nat.Primes) (j : ℕ) {l : ℝ} (hl : l ∈ (brandtStep (net ℓ j)).vals) : l ∈ networkVals ℓ :=
  ⟨vert ℓ j, inferInstance, net ℓ j, net_q ℓ j, net_ramanujan ℓ j, hl⟩

/-- `(√q − 1)² = q + 1 − 2√q`. -/
theorem floor_eq {q : ℝ} (hq : 0 ≤ q) : (√q - 1) ^ 2 = (q + 1) - 2 * √q := by
  have := Real.sq_sqrt hq
  linear_combination this

/-- **The floor at every level**: every cusp value of `T_ℓ` on the supersingular network has gap `≥ (√ℓ − 1)²`. -/
theorem gap_ge (ℓ : Nat.Primes) (j : ℕ) {l : ℝ} (hl : l ∈ (brandtStep (net ℓ j)).vals) :
    (√((ℓ : ℕ) : ℝ) - 1) ^ 2 ≤ (((ℓ : ℕ) : ℝ) + 1) - l := by
  have hb := (RH.WaveDoors.band_iff_abs (show (0 : ℝ) ≤ ((ℓ : ℕ) : ℝ) by positivity)).1
    (networkVals_band (vals_sub ℓ j hl))
  rw [floor_eq (by positivity)]
  linarith [le_abs_self l]

/-- **The floor is reached in the limit**: for every `ε > 0` some level has a cusp value with gap below `(√ℓ − 1)² + ε`. -/
theorem gap_floor_sharp (ℓ : Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, ∃ l ∈ (brandtStep (net ℓ j)).vals, (((ℓ : ℕ) : ℝ) + 1) - l < (√((ℓ : ℕ) : ℝ) - 1) ^ 2 + ε := by
  set q : ℕ := (ℓ : ℕ) with hqdef
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by have := ℓ.2.two_le; omega)
  have hs0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by linarith)
  set s : ∀ j, Finset (vert ℓ j) := fun j => Finset.univ.filter (fun i => netEig (net ℓ j) i ≠ (q : ℝ) + 1)
  set x : ∀ j, vert ℓ j → ℝ := fun j i => netEig (net ℓ j) i / (2 * √(q : ℝ))
  have hval : ∀ j, ∀ i ∈ s j, netEig (net ℓ j) i ∈ (brandtStep (net ℓ j)).vals := fun j i hi => by
    have hne : netEig (net ℓ j) i ≠ ((net ℓ j).q : ℝ) + 1 := by rw [net_q ℓ j]; exact (Finset.mem_filter.1 hi).2
    exact netEig_mem (net ℓ j) hne
  have hx : ∀ j, ∀ i ∈ s j, x j i ∈ Set.Icc (-1 : ℝ) 1 := fun j i hi => by
    have hb := (RH.WaveDoors.band_iff_abs (show (0 : ℝ) ≤ q by positivity)).1
      (networkVals_band (vals_sub ℓ j (hval j i hi)))
    have h2 : |x j i| ≤ 1 := by
      simp only [x]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(q : ℝ)), div_le_one (by positivity)]
      exact hb
    exact ⟨(abs_le.1 h2).1, (abs_le.1 h2).2⟩
  obtain ⟨j, i, hi, hclose⟩ := dense_of_moments hq1 s x hx (moments_supersingular ℓ)
    (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num) (show 0 < ε / (2 * √(q : ℝ)) by positivity)
  refine ⟨j, netEig (net ℓ j) i, hval j i hi, ?_⟩
  simp only [x] at hclose
  rw [div_sub_one (by positivity : (2 * √(q : ℝ)) ≠ 0), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(q : ℝ)),
    div_lt_div_iff_of_pos_right (by positivity)] at hclose
  rw [floor_eq (by positivity)]
  linarith [neg_abs_le (netEig (net ℓ j) i - 2 * √(q : ℝ))]

/-- **`(√ℓ − 1)²` is the greatest lower bound of the `ℓ`-gaps of the supersingular tower.** -/
theorem gap_floor_isGLB (ℓ : Nat.Primes) :
    IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ℓ j)).vals, g = (((ℓ : ℕ) : ℝ) + 1) - l} ((√((ℓ : ℕ) : ℝ) - 1) ^ 2) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro g ⟨j, l, hl, rfl⟩
    exact gap_ge ℓ j hl
  · by_contra h
    push Not at h
    obtain ⟨j, l, hl, hlt⟩ := gap_floor_sharp ℓ (sub_pos.2 h)
    have := hb ⟨j, l, hl, rfl⟩
    linarith

/-! ## The floor is the window between the two black-hole temperatures -/

/-- The boundary dimension whose AdS–Schwarzschild horizon equation has Hecke degree `q`: `d = 2q/(q − 1)`. -/
def adsDim (q : ℝ) : ℝ := 2 * q / (q - 1)

theorem two_lt_adsDim {q : ℝ} (hq : 1 < q) : 2 < adsDim q := by
  unfold adsDim
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem degree_adsDim {q : ℝ} (hq : 1 < q) : RH.HorizonHecke.degree (adsDim q) = q := by
  unfold RH.HorizonHecke.degree adsDim
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : 2 * q / (q - 1) - 2 = 2 / (q - 1) := by field_simp; ring
  rw [h2]
  field_simp

theorem adsDim_two : adsDim 2 = 4 := by norm_num [adsDim]

theorem adsDim_three : adsDim 3 = 3 := by norm_num [adsDim]

/-- **The normalised floor is the black-hole window**: `(√q − 1)²/(q + 1) = 1 − T_min/T_HP = 1 − sech η_q`, for the
AdS–Schwarzschild horizon whose Hecke factor has degree `q`. -/
theorem floor_is_window {q : ℝ} (hq : 1 < q) :
    (√q - 1) ^ 2 / (q + 1) =
        1 - RH.HorizonHecke.hecke (adsDim q) (1 / √(RH.HorizonHecke.degree (adsDim q))) /
          RH.HorizonHecke.hecke (adsDim q) 1 ∧
      (√q - 1) ^ 2 / (q + 1) = 1 - 1 / cosh (rapidity q) := by
  have hg := RH.GapSurvival.gap_floor_eq (show 0 < q by linarith)
  refine ⟨?_, hg⟩
  rw [RH.HorizonHecke.temp_ratio (two_lt_adsDim hq), degree_adsDim hq]
  exact hg

/-- **Chapter 9's gap ladder, as one theorem at every prime `ℓ`**: the floor holds at every level of the supersingular
tower, it is the greatest lower bound there, and normalised it is the black-hole window `1 − T_min/T_HP`. -/
theorem tower_gap (ℓ : Nat.Primes) :
    (∀ j, ∀ l ∈ (brandtStep (net ℓ j)).vals, (√((ℓ : ℕ) : ℝ) - 1) ^ 2 ≤ (((ℓ : ℕ) : ℝ) + 1) - l) ∧
      IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ℓ j)).vals, g = (((ℓ : ℕ) : ℝ) + 1) - l}
        ((√((ℓ : ℕ) : ℝ) - 1) ^ 2) ∧
      (√((ℓ : ℕ) : ℝ) - 1) ^ 2 / (((ℓ : ℕ) : ℝ) + 1) =
        1 - RH.HorizonHecke.hecke (adsDim ((ℓ : ℕ) : ℝ)) (1 / √(RH.HorizonHecke.degree (adsDim ((ℓ : ℕ) : ℝ)))) /
          RH.HorizonHecke.hecke (adsDim ((ℓ : ℕ) : ℝ)) 1 := by
  have hq1 : (1 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast (show 1 < (ℓ : ℕ) by have := ℓ.2.two_le; omega)
  exact ⟨fun j l hl => gap_ge ℓ j hl, gap_floor_isGLB ℓ, (floor_is_window hq1).1⟩

/-- **The floors of the tower are not in the ratio `√3`**: `(√3 − 1)² > 3 (√2 − 1)²`. Chapter 9's `1.76 ≈ √3` is the ratio
of the two gaps at level 167, not of the floors the tower approaches. -/
theorem floor_ratio_gt_three : 3 * (√2 - 1) ^ 2 < (√3 - 1) ^ 2 := by
  have h2 : (1.414 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : √3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith

end RH.ThesisCh9
