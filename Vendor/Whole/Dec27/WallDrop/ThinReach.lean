import Vendor.Whole.Dec27.WallDrop.Corner
import Vendor.Whole.Dec27.HoleDirections.Marker

/-!
# Where thin lines end: colour carried on the fine links dies at the length `β`

Tom, 2026-12-27: "yeah unless a defect no mass .. I don't think it's trivial but you're missing something"; "I mean solve it".

`slip_drop` bounds the part of a doubling that light has not from below by `M²/(9/2 + 6/β)`, `M` the mean of `½tr` over the big plaquette. Here is a bound of `M` from above, on Wilson's SU(2) state on `(ℤ/L)⁴`, at every `β > 0` and every `L`.

* `one_link`: with the other links held, the mean of one link is `m` times a rotation, `m² ≤ (6β + 1)/(6β + 4)`. At weak coupling this is `1 - 1/(2β)`.
* **`loose_loop`**: a loop that goes through `n` links, no two of which share a plaquette, has `⟨½tr⟩² ≤ ((6β + 1)/(6β + 4))ⁿ`: the means of the links multiply. No other property of the loop is used, and none of the state.
* **`straight_loop`**: so for a loop with a straight stretch of `n` links. **`mixed_loops`**: and for every average, with any weights, of such loops. So the average of many fine paths dies where one path does.
* **`bigMean_sq_le`**: the big plaquette of side `n` has `M² ≤ ((6β + 1)/(6β + 4))ⁿ`.
* **`thin_total`**: the squares `M²` of all the doublings together are at most `K + 1`, where `2ᴷ ≥ 2β + 2`. So the floors that `one_twist` gives add up to at most `(2/9)(K + 1)`, about `(2/9) log₂ β`. The coupling runs over a length of the order `β` doublings.

**What it says.** The loops of fine links open because the links jitter, and that has nothing to do with the colours failing to commute: the proof uses the plaquettes at a link and nothing more. So a loop that opens is not yet the defect that makes mass. The colour has to be carried on links
that are averaged *and made rotations again* at every scale, which `mixed_loops` does not cover. OpenAI's blocking does this (`YM/RG/Block.lean`, `prediction`), with the coupling's fall proved at every level above their reference coupling (`History.Transfer`, `Running`, `reaches`).

**Triviality check.** It is the perimeter bound of Simon and Yaffe, for one group, with a constant. The tree and ym_gap had no decay of a Wilson loop at every coupling. It bounds loops from above, so it gives no gap, and no area law: a perimeter only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WallDrop

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit RH.SharedLink Filter Topology Finset
open YMCentre.StrongCoupling (updateLink staple shiftBack otherDir otherDir_ne latticeShift_shiftBack sum_sun2_eq_smul_sun2 integral_exp_sum_staples_mul_chiK_probe integral_exp_sum_staples_eq_Zβ)
open YMCentre.Compactified (halfReTr)
open YMIRBasin.ConcreteLink (Link)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

/-! ### The mean of one link, the others held -/

lemma half_c0 (U : SUN 2) : halfReTr U = c0 U := RH.SharedLink.halfReTr_eq U

lemma chi_one (U : SUN 2) : chiK 1 U = 2 * c0 U := by rw [← half_c0]; simp [chiK]

/-- With no weight the mean of a link is zero. -/
lemma mean_free : ∫ v, c0 v ∂(sunHaar 2) = 0 := by
  have h := integral_mul_right_eq_self (μ := sunHaar 2) c0 (unit 0 * unit 0)
  have e : ∀ v : SUN 2, c0 (v * (unit 0 * unit 0)) = -c0 v := fun v => by colours; ring
  simp only [e, integral_neg] at h
  linarith

/-- **The mean plaquette from above**: `ĉ₁(κ)² ≤ (κ + 1)/(κ + 4)`. -/
theorem cHat_one_sq_le {κ : ℝ} (hκ : 0 < κ) : cHat κ 1 ^ 2 ≤ (κ + 1) / (κ + 4) := by
  have hZ := Zβ_pos κ
  have cw := continuous_plaqWeight κ
  have i0 : Integrable (plaqWeight κ) (sunHaar 2) := integrable_sunHaar cw
  have i1 : Integrable (fun U => plaqWeight κ U * c0 U) (sunHaar 2) := integrable_sunHaar (cw.mul continuous_c0)
  have i2 : Integrable (fun U => plaqWeight κ U * c0 U ^ 2) (sunHaar 2) := integrable_sunHaar (cw.mul (continuous_c0.pow 2))
  have e1 : ∫ U, plaqWeight κ U * c0 U ∂(sunHaar 2) = Zβ κ * cHat κ 1 := by
    have h := aW_eq κ 1
    have h2 : aW κ 1 = 2 * ∫ U, plaqWeight κ U * c0 U ∂(sunHaar 2) := by
      rw [aW, ← integral_const_mul]; congr 1; ext U; rw [chi_one]; ring
    push_cast at h; linarith
  have e2 : ∫ U, plaqWeight κ U * c0 U ^ 2 ∂(sunHaar 2) = Zβ κ * ((1 + 3 * cHat κ 2) / 4) := by
    have h := RH.HoleDirections.meanTwice_cHat κ
    have h2 : ∫ U, plaqWeight κ U * halfReTr (U * U) ∂(sunHaar 2) = 2 * ∫ U, plaqWeight κ U * c0 U ^ 2 ∂(sunHaar 2) - Zβ κ := by
      rw [Zβ, ← integral_const_mul, ← integral_sub (i2.const_mul 2) i0]
      congr 1; ext U; rw [RH.HoleDirections.twice]; ring
    rw [RH.HoleDirections.meanTwice, h2, div_eq_iff hZ.ne'] at h
    linarith
  have h0 : 0 ≤ ∫ U, plaqWeight κ U * (c0 U - cHat κ 1) ^ 2 ∂(sunHaar 2) := integral_nonneg fun U => mul_nonneg (plaqWeight_pos κ U).le (sq_nonneg _)
  have e3 : ∫ U, plaqWeight κ U * (c0 U - cHat κ 1) ^ 2 ∂(sunHaar 2) = Zβ κ * ((1 + 3 * cHat κ 2) / 4 - cHat κ 1 ^ 2) := by
    have : ∀ U, plaqWeight κ U * (c0 U - cHat κ 1) ^ 2 = plaqWeight κ U * c0 U ^ 2 - 2 * cHat κ 1 * (plaqWeight κ U * c0 U) + cHat κ 1 ^ 2 * plaqWeight κ U := fun U => by ring
    simp only [this]
    have j1 : Integrable (fun U => 2 * cHat κ 1 * (plaqWeight κ U * c0 U)) (sunHaar 2) := i1.const_mul _
    have j2 : Integrable (fun U => cHat κ 1 ^ 2 * plaqWeight κ U) (sunHaar 2) := i0.const_mul _
    have j3 : Integrable (fun U => plaqWeight κ U * c0 U ^ 2 - 2 * cHat κ 1 * (plaqWeight κ U * c0 U)) (sunHaar 2) := i2.sub j1
    rw [integral_add j3 j2, integral_sub i2 j1, integral_const_mul, integral_const_mul, e1, e2, show ∫ U, plaqWeight κ U ∂(sunHaar 2) = Zβ κ from rfl]; ring
  rw [e3] at h0
  have h1 := nonneg_of_mul_nonneg_right h0 hZ
  have h2 := cHat_two_le hκ
  have h3 : (1 + 3 * (κ / (κ + 4))) / 4 = (κ + 1) / (κ + 4) := by field_simp; ring
  linarith

/-- The square of the longest mean a link of the four-dimensional lattice can have. -/
def rate (β : ℝ) : ℝ := (6 * β + 1) / (6 * β + 4)

lemma rate_pos {β : ℝ} (hβ : 0 < β) : 0 < rate β := by unfold rate; positivity
lemma rate_lt_one {β : ℝ} (hβ : 0 < β) : rate β < 1 := by unfold rate; rw [div_lt_one (by positivity)]; linarith

/-- **One link, the others held**: its mean is a rotation times a number `m` with `m² ≤ (6β + 1)/(6β + 4)`. -/
theorem one_link {β : ℝ} (hβ : 0 < β) (S : Fin 6 → SUN 2) : ∃ (m : ℝ) (V : SUN 2), m ^ 2 ≤ rate β ∧
    ∀ Q : SUN 2, (∫ v, c0 (v * Q) * Real.exp (β * ∑ j, c0 (S j * v)) ∂(sunHaar 2)) / ∫ v, Real.exp (β * ∑ j, c0 (S j * v)) ∂(sunHaar 2) = m * c0 (V * Q) := by
  obtain ⟨r, V, hr0, hr6, hsum⟩ := sum_sun2_eq_smul_sun2 (univ : Finset (Fin 6)) S
  have hr6' : r ≤ 6 := by simpa using hr6
  have ew : ∀ v : SUN 2, Real.exp (β * ∑ j, c0 (S j * v)) = Real.exp ((β / 2) * ∑ j ∈ (univ : Finset (Fin 6)), (Matrix.trace (v.1 * (S j).1)).re) := fun v => by
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [half_comm, ← half_c0]
    show β * ((Matrix.trace ((v * S j : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) = _
    have : ((v * S j : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = v.1 * (S j).1 := rfl
    rw [this]; ring
  have hP : ∀ Q : SUN 2, ∫ v, c0 (v * Q) * Real.exp (β * ∑ j, c0 (S j * v)) ∂(sunHaar 2) = cHat (β * r) 1 * Zβ (β * r) * c0 (V⁻¹ * Q) := fun Q => by
    have h := integral_exp_sum_staples_mul_chiK_probe (univ : Finset (Fin 6)) S β r V Q hsum 1
    have e : ∫ v, c0 (v * Q) * Real.exp (β * ∑ j, c0 (S j * v)) ∂(sunHaar 2) =
        (1 / 2) * ∫ v, Real.exp ((β / 2) * ∑ j ∈ (univ : Finset (Fin 6)), (Matrix.trace (v.1 * (S j).1)).re) * chiK 1 (v * Q) ∂(sunHaar 2) := by
      rw [← integral_const_mul]; congr 1; ext v; rw [ew, chi_one]; ring
    rw [e, h, chi_one]; ring
  have hD : ∫ v, Real.exp (β * ∑ j, c0 (S j * v)) ∂(sunHaar 2) = Zβ (β * r) := by
    simp only [ew]; exact integral_exp_sum_staples_eq_Zβ (univ : Finset (Fin 6)) S β r V hsum
  have hZ := Zβ_pos (β * r)
  rcases hr0.eq_or_lt with h0 | h0
  · refine ⟨0, 1, by simpa using (rate_pos hβ).le, fun Q => ?_⟩
    have hc : cHat (β * r) 1 = 0 := by
      have h := aW_eq (β * r) 1
      have h2 : aW (β * r) 1 = 0 := by
        have e : ∀ U : SUN 2, plaqWeight (β * r) U * chiK 1 U = 2 * c0 U := fun U => by rw [← h0, mul_zero, plaqWeight, zero_mul, Real.exp_zero, one_mul, chi_one]
        rw [aW]; simp only [e]; rw [integral_const_mul, mean_free, mul_zero]
      rw [h2] at h
      have h3 : (0 : ℝ) = 2 * Zβ (β * r) * cHat (β * r) 1 := by rw [h]; push_cast; ring
      rcases mul_eq_zero.1 h3.symm with h4 | h4
      · exact absurd h4 (by positivity)
      · exact h4
    rw [hP, hc]; simp
  · refine ⟨cHat (β * r) 1, V⁻¹, ?_, fun Q => ?_⟩
    · refine (cHat_one_sq_le (mul_pos hβ h0)).trans ?_
      unfold rate
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hr6' hβ.le]
    · rw [hP, hD]; field_simp

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ}

/-! ### A loop through links that share no plaquette -/

/-- A link of a loop, the way it is passed, and what comes between it and the next. -/
structure Pass (L : ℕ) [NeZero L] where
  link : Link L
  ahead : Bool
  rest : LatticeConfig 2 L → SUN 2

/-- A link passed ahead or back. -/
def pass (b : Bool) (v : SUN 2) : SUN 2 := if b then v else v⁻¹

lemma continuous_pass (b : Bool) : Continuous (pass b) := by
  cases b
  · exact continuous_inv
  · exact continuous_id

/-- The product along the loop. -/
def path : List (Pass L) → LatticeConfig 2 L → SUN 2
  | [], _ => 1
  | i :: l, U => pass i.ahead (U i.link.1 i.link.2) * i.rest U * path l U

/-- The mean of `½tr (q · path)` over the links of the path one after another, the others held. -/
def held (β : ℝ) : List (Pass L) → LatticeConfig 2 L → SUN 2 → ℝ
  | [], _, q => c0 q
  | i :: l, U, q => (∫ v, held β l U (q * pass i.ahead v * i.rest U) * linkW β i.link U v ∂(sunHaar 2)) / ∫ v, linkW β i.link U v ∂(sunHaar 2)

/-- **The means multiply**: held at the other links, the path is a rotation times a number `m`, `m² ≤ rateⁿ`. -/
theorem held_eq (hβ : 0 < β) (l : List (Pass L)) (U : LatticeConfig 2 L) : ∃ (m : ℝ) (V : SUN 2), m ^ 2 ≤ rate β ^ l.length ∧ ∀ q, held β l U q = m * c0 (q * V) := by
  induction l with
  | nil => exact ⟨1, 1, by simp, fun q => by simp [held]⟩
  | cons i l ih =>
    obtain ⟨m, V, hm, hV⟩ := ih
    obtain ⟨m', V', hm', hV'⟩ := one_link hβ (staple U i.link.1 i.link.2)
    refine ⟨m * m', pass i.ahead V' * i.rest U * V, ?_, fun q => ?_⟩
    · rw [mul_pow, List.length_cons, pow_succ]
      exact mul_le_mul hm hm' (sq_nonneg _) (pow_nonneg (rate_pos hβ).le _)
    · have key : (∫ v, c0 (q * pass i.ahead v * i.rest U * V) * linkW β i.link U v ∂(sunHaar 2)) / ∫ v, linkW β i.link U v ∂(sunHaar 2) = m' * c0 (q * pass i.ahead V' * i.rest U * V) := by
        cases hb : i.ahead
        · have e : ∀ v : SUN 2, c0 (q * pass false v * i.rest U * V) = c0 (v * (i.rest U * V * q)⁻¹) := fun v => by
            calc c0 (q * v⁻¹ * i.rest U * V) = c0 (q * v⁻¹ * (i.rest U * V)) := by rw [mul_assoc _ (i.rest U) V]
              _ = c0 (i.rest U * V * (q * v⁻¹)) := half_comm _ _
              _ = c0 ((v * (i.rest U * V * q)⁻¹)⁻¹) := by congr 1; group
              _ = _ := c0_inv _
          simp only [e]; exact hV' _
        · have e : ∀ v : SUN 2, c0 (q * pass true v * i.rest U * V) = c0 (v * (i.rest U * V * q)) := fun v => by
            calc c0 (q * v * i.rest U * V) = c0 (q * (v * i.rest U * V)) := by simp only [mul_assoc]
              _ = c0 (v * i.rest U * V * q) := half_comm _ _
              _ = _ := by simp only [mul_assoc]
          simp only [e]; exact hV' _
      rw [held]
      simp only [hV]
      have e2 : ∀ v, m * c0 (q * pass i.ahead v * i.rest U * V) * linkW β i.link U v = m * (c0 (q * pass i.ahead v * i.rest U * V) * linkW β i.link U v) := fun v => mul_assoc _ _ _
      simp only [e2]
      rw [integral_const_mul, mul_div_assoc, key]
      simp only [mul_assoc]

/-- What a loop must satisfy: its links are different and no two share a plaquette, and what comes between them reads none of them. -/
structure Loose (l : List (Pass L)) : Prop where
  apart : l.Pairwise fun i j => (∀ (U : LatticeConfig 2 L) v, staple (updateLink U j.link.1 j.link.2 v) i.link.1 i.link.2 = staple U i.link.1 i.link.2) ∧
    (∀ (U : LatticeConfig 2 L) v, staple (updateLink U i.link.1 i.link.2 v) j.link.1 j.link.2 = staple U j.link.1 j.link.2) ∧ i.link ≠ j.link
  between : ∀ i ∈ l, ∀ j ∈ l, Held j.link.1 j.link.2 i.rest
  cont : ∀ i ∈ l, Continuous i.rest

lemma Loose.tail {i : Pass L} {l : List (Pass L)} (h : Loose (i :: l)) : Loose l :=
  ⟨(List.pairwise_cons.1 h.apart).2, fun a ha b hb => h.between a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb), fun a ha => h.cont a (List.mem_cons_of_mem _ ha)⟩

lemma continuous_held {l : List (Pass L)} (h : ∀ i ∈ l, Continuous i.rest) : Continuous fun p : LatticeConfig 2 L × SUN 2 => held β l p.1 p.2 := by
  induction l with
  | nil => exact continuous_c0.comp continuous_snd
  | cons i l ih =>
    have ci := h i (List.mem_cons_self ..)
    have ch := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have cn : Continuous fun a : (LatticeConfig 2 L × SUN 2) × SUN 2 => held β l a.1.1 (a.1.2 * pass i.ahead a.2 * i.rest a.1.1) * linkW β i.link a.1.1 a.2 := by
      have c1 : Continuous fun a : (LatticeConfig 2 L × SUN 2) × SUN 2 => (a.1.1, a.1.2 * pass i.ahead a.2 * i.rest a.1.1) :=
        (continuous_fst.comp continuous_fst).prodMk (((continuous_snd.comp continuous_fst).mul ((continuous_pass _).comp continuous_snd)).mul (ci.comp (continuous_fst.comp continuous_fst)))
      have c2 : Continuous fun a : (LatticeConfig 2 L × SUN 2) × SUN 2 => (a.1.1, a.2) := (continuous_fst.comp continuous_fst).prodMk continuous_snd
      have c3 := Continuous.comp (g := fun p : LatticeConfig 2 L × SUN 2 => held β l p.1 p.2) (f := fun a : (LatticeConfig 2 L × SUN 2) × SUN 2 => (a.1.1, a.1.2 * pass i.ahead a.2 * i.rest a.1.1)) ch c1
      have c4 := Continuous.comp (g := fun p : LatticeConfig 2 L × SUN 2 => linkW β i.link p.1 p.2) (f := fun a : (LatticeConfig 2 L × SUN 2) × SUN 2 => (a.1.1, a.2)) (continuous_linkW i.link) c2
      exact c3.mul c4
    have h1 : Continuous fun p : LatticeConfig 2 L × SUN 2 => ∫ v, held β l p.1 (p.2 * pass i.ahead v * i.rest p.1) * linkW β i.link p.1 v ∂(sunHaar 2) := by
      have := continuous_parametric_integral_of_continuous (μ := sunHaar 2) (f := fun (p : LatticeConfig 2 L × SUN 2) v => held β l p.1 (p.2 * pass i.ahead v * i.rest p.1) * linkW β i.link p.1 v) cn isCompact_univ
      simpa only [Measure.restrict_univ] using this
    have h2 : Continuous fun U : LatticeConfig 2 L => ∫ v, linkW β i.link U v ∂(sunHaar 2) := by
      have := continuous_parametric_integral_of_continuous (μ := sunHaar 2) (f := fun (U : LatticeConfig 2 L) v => linkW β i.link U v) (continuous_linkW i.link) isCompact_univ
      simpa only [Measure.restrict_univ] using this
    exact h1.div (h2.comp continuous_fst) fun p => (linkW_int_pos i.link p.1).ne'

/-- The means do not read a link that shares no plaquette with the links of the path. -/
lemma held_blind {l : List (Pass L)} {e : Link L} (hs : ∀ i ∈ l, ∀ (U : LatticeConfig 2 L) v, staple (updateLink U e.1 e.2 v) i.link.1 i.link.2 = staple U i.link.1 i.link.2)
    (hr : ∀ i ∈ l, Held e.1 e.2 i.rest) (U : LatticeConfig 2 L) (v : SUN 2) (q : SUN 2) : held β l (updateLink U e.1 e.2 v) q = held β l U q := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    have e1 : ∀ w, linkW β i.link (updateLink U e.1 e.2 v) w = linkW β i.link U w := fun w => by rw [linkW, linkW, hs i (List.mem_cons_self ..)]
    simp only [held, e1, hr i (List.mem_cons_self ..) U v]
    simp only [ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) (fun a ha => hr a (List.mem_cons_of_mem _ ha))]

/-- **The mean of a loose loop is the mean over the other links of what its links leave.** -/
theorem mean_held (hL : 2 ≤ L) {l : List (Pass L)} (h : Loose l) {Q : LatticeConfig 2 L → SUN 2} (cQ : Continuous Q) (hQ : ∀ i ∈ l, Held i.link.1 i.link.2 Q) :
    ∫ U, c0 (Q U * path l U) ∂(wilsonLaw L β) = ∫ U, held β l U (Q U) ∂(wilsonLaw L β) := by
  induction l generalizing Q with
  | nil => simp [path, held]
  | cons i l ih =>
    have hi := List.mem_cons_self (a := i) (l := l)
    have ap := (List.pairwise_cons.1 h.apart).1
    have ci := h.cont i hi
    have cQ' : Continuous fun U : LatticeConfig 2 L => Q U * pass i.ahead (U i.link.1 i.link.2) * i.rest U := (cQ.mul ((continuous_pass _).comp (continuous_link _ _))).mul ci
    have h1 := ih h.tail cQ' fun j hj U v => by
      have hj' := List.mem_cons_of_mem i hj
      have hne : ¬(i.link.1 = j.link.1 ∧ i.link.2 = j.link.2) := fun hc => (ap j hj).2.2 (Prod.ext hc.1 hc.2)
      simp only [hQ j hj' U v, h.between i hi j hj' U v, updateLink_of_ne U v hne]
    have e1 : ∀ U, c0 (Q U * path (i :: l) U) = c0 (Q U * pass i.ahead (U i.link.1 i.link.2) * i.rest U * path l U) := fun U => by rw [path]; simp only [mul_assoc]
    simp only [e1]
    rw [h1]
    have cG : Continuous fun U : LatticeConfig 2 L => held β l U (Q U * pass i.ahead (U i.link.1 i.link.2) * i.rest U) :=
      (continuous_held (β := β) fun a ha => h.cont a (List.mem_cons_of_mem _ ha)).comp (continuous_id.prodMk cQ')
    have h2 := mean_link (β := β) hL i.link (χ := fun _ => 1) measurable_const (c := 1) (fun _ => by simp) (fun _ _ => rfl) cG
    simp only [one_mul] at h2
    rw [h2]
    congr 1; ext U
    rw [linkMean, held]
    have bl := held_blind (β := β) (l := l) (e := i.link) (fun j hj => (ap j hj).2.1) fun j hj => h.between j (List.mem_cons_of_mem _ hj) i hi
    simp only [bl, hQ i hi U _, h.between i hi i hi U _, updateLink_same]

/-- **A loop through `n` links that share no plaquette**: `⟨½tr⟩² ≤ ((6β + 1)/(6β + 4))ⁿ`, at every coupling and on every size of lattice. -/
theorem loose_loop (hL : 2 ≤ L) (hβ : 0 < β) {l : List (Pass L)} (h : Loose l) {Q : LatticeConfig 2 L → SUN 2} (cQ : Continuous Q) (hQ : ∀ i ∈ l, Held i.link.1 i.link.2 Q) :
    (∫ U, c0 (Q U * path l U) ∂(wilsonLaw L β)) ^ 2 ≤ rate β ^ l.length := by
  have := wilsonLaw_prob (L := L) β
  rw [mean_held hL h cQ hQ]
  have hb : ∀ U, held β l U (Q U) ^ 2 ≤ rate β ^ l.length := fun U => by
    obtain ⟨m, V, hm, hV⟩ := held_eq hβ l U
    rw [hV, mul_pow]
    have h1 : c0 (Q U * V) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact abs_c0_le _
    exact (mul_le_of_le_one_right (sq_nonneg m) h1).trans hm
  have cH : Continuous fun U => held β l U (Q U) := (continuous_held (β := β) h.cont).comp (continuous_id.prodMk cQ)
  have cs := sq_integral_mul_le (memLp_cfg (β := β) cH) (memLp_const (μ := wilsonLaw L β) (p := 2) (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at cs
  refine cs.trans ((integral_mono (ic (cH.pow 2)) (integrable_const _) hb).trans (le_of_eq ?_))
  simp

/-! ### A straight stretch -/

/-- The links of a straight line. -/
def straight (ν : Fin 4) : ℕ → LatticeSite L → List (Pass L)
  | 0, _ => []
  | n + 1, x => ⟨(x, ν), true, fun _ => 1⟩ :: straight ν n (latticeShift x ν)

lemma straight_length (ν : Fin 4) (n : ℕ) (x : LatticeSite L) : (straight ν n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [straight, List.length_cons, ih]

lemma path_straight (ν : Fin 4) (n : ℕ) (x : LatticeSite L) (U : LatticeConfig 2 L) : path (straight ν n x) U = lineHol U ν n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [straight, path, ih, lineHol]; simp [pass]

lemma straight_mem {ν : Fin 4} {n : ℕ} {x : LatticeSite L} {i : Pass L} (h : i ∈ straight ν n x) : ∃ t < n, i.link = (along x ν t, ν) ∧ i.rest = fun _ => 1 := by
  induction n generalizing x with
  | zero => simp [straight] at h
  | succ n ih =>
    rcases List.mem_cons.1 h with h | h
    · exact ⟨0, n.succ_pos, by rw [h]; simp [along], by rw [h]⟩
    · obtain ⟨t, ht, h1, h2⟩ := ih h
      exact ⟨t + 1, Nat.succ_lt_succ ht, by rw [h1, along_shift], h2⟩

/-- Two links of one straight line share no plaquette. -/
lemma line_far (hL : 2 ≤ L) (x : LatticeSite L) (ν : Fin 4) (s t : ℕ) (U : LatticeConfig 2 L) (v : SUN 2) :
    staple (updateLink U (along x ν t) ν v) (along x ν s) ν = staple U (along x ν s) ν := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine staple_far (fun k hc => ?_) (fun k hc => ?_) U v
  · have h := congrFun hc (otherDir ν k)
    rw [along_ne _ (otherDir_ne ν k), latticeShift, Pi.add_apply, along_ne _ (otherDir_ne ν k), Pi.single_eq_same] at h
    exact one_ne_zero (add_eq_left.1 h)
  · have h0 : latticeShift (along x ν t) (otherDir ν k) = along x ν s := by rw [← hc, latticeShift_shiftBack]
    have h := congrFun h0 (otherDir ν k)
    rw [along_ne _ (otherDir_ne ν k), latticeShift, Pi.add_apply, along_ne _ (otherDir_ne ν k), Pi.single_eq_same] at h
    exact one_ne_zero (add_eq_left.1 h)

lemma straight_loose (hL : 2 ≤ L) (ν : Fin 4) {n : ℕ} (hn : n ≤ L) (x : LatticeSite L) : Loose (straight ν n x) where
  apart := by
    induction n generalizing x with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      refine List.pairwise_cons.2 ⟨fun j hj => ?_, ih (by omega) _⟩
      obtain ⟨t, ht, h1, -⟩ := straight_mem hj
      rw [along_shift] at h1
      have e0 : along x ν 0 = x := by simp [along]
      refine ⟨fun U v => ?_, fun U v => ?_, fun hc => ?_⟩
      · rw [h1]; have := line_far hL x ν 0 (t + 1) U v; rwa [e0] at this
      · rw [h1]; have := line_far hL x ν (t + 1) 0 U v; rwa [e0] at this
      · rw [h1] at hc
        have h2 : x ν = along x ν (t + 1) ν := congrFun (congrArg Prod.fst hc) ν
        rw [along_self] at h2
        exact cast_ne_zero' (L := L) t.succ_pos (by omega) (left_eq_add.1 h2)
  between i hi j _ := by obtain ⟨_, _, _, h⟩ := straight_mem hi; rw [h]; exact fun _ _ => rfl
  cont i hi := by obtain ⟨_, _, _, h⟩ := straight_mem hi; rw [h]; exact continuous_const

/-- **A loop with a straight stretch of `n` links**, whatever the rest of it is, as long as it does not go back over the stretch: `⟨½tr⟩² ≤ ((6β + 1)/(6β + 4))ⁿ`. -/
theorem straight_loop (hL : 2 ≤ L) (hβ : 0 < β) {ν : Fin 4} {n : ℕ} (hn : n ≤ L) {x : LatticeSite L} {Q : LatticeConfig 2 L → SUN 2} (cQ : Continuous Q) (hQ : ∀ t < n, Held (along x ν t) ν Q) :
    (∫ U, c0 (Q U * lineHol U ν n x) ∂(wilsonLaw L β)) ^ 2 ≤ rate β ^ n := by
  have h := loose_loop (β := β) hL hβ (straight_loose hL ν hn x) cQ fun i hi => by
    obtain ⟨t, ht, h1, -⟩ := straight_mem hi
    rw [h1]; exact hQ t ht
  rw [straight_length] at h
  simpa only [path_straight] using h

/-- **Every average of such loops**, with any weights, has the same bound: many fine paths die where one does. -/
theorem mixed_loops {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {Q : ι → LatticeConfig 2 L → SUN 2} (cQ : ∀ i, Continuous (Q i)) {r : ℝ}
    (h : ∀ i, (∫ U, c0 (Q i U) ∂(wilsonLaw L β)) ^ 2 ≤ r) : (∫ U, ∑ i, w i * c0 (Q i U) ∂(wilsonLaw L β)) ^ 2 ≤ r := by
  have hi : ∀ i, Integrable (fun U => w i * c0 (Q i U)) (wilsonLaw L β) := fun i => ic (continuous_const.mul (continuous_c0.comp (cQ i)))
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul]
  have cs2 : (∑ i, w i * ∫ U, c0 (Q i U) ∂(wilsonLaw L β)) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (∫ U, c0 (Q i U) ∂(wilsonLaw L β)) ^ 2 := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun i => √(w i)) (fun i => √(w i) * ∫ U, c0 (Q i U) ∂(wilsonLaw L β))
    have e1 : ∀ i, √(w i) * (√(w i) * ∫ U, c0 (Q i U) ∂(wilsonLaw L β)) = w i * ∫ U, c0 (Q i U) ∂(wilsonLaw L β) := fun i => by rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
    simpa only [e1, mul_pow, Real.sq_sqrt (hw _)] using h2
  rw [h1, one_mul] at cs2
  refine cs2.trans ((Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, h1, one_mul]

/-! ### The big plaquette, and all the floors of the thin route together -/

/-- **The big plaquette of side `n` made of fine lines**: `M² ≤ ((6β + 1)/(6β + 4))ⁿ`. -/
theorem bigMean_sq_le (hL : 2 ≤ L) (hβ : 0 < β) {n : ℕ} (h0 : 1 ≤ n) (hn : n < L) : bigMean L β n ^ 2 ≤ rate β ^ n := by
  have hω : (1 : Fin 4) ≠ 0 := by decide
  have h := straight_loop (β := β) hL hβ (ν := 0) (x := (0 : LatticeSite L)) hn.le
    (Q := fun U => (lineHol U 1 n (along (back 0 1 n) 0 n))⁻¹ * (lineHol U 0 n (back 0 1 n))⁻¹ * lineHol U 1 n (back 0 1 n))
    (((continuous_lineHol _ _ _).inv.mul (continuous_lineHol _ _ _).inv).mul (continuous_lineHol _ _ _)) fun t _ U v => by
      have e1 : ∀ y, lineHol (updateLink U (along 0 0 t) 0 v) 1 n y = lineHol U 1 n y := fun y => lineHol_update U v 1 n y fun _ _ hc => hω hc.2
      have e2 : lineHol (updateLink U (along 0 0 t) 0 v) 0 n (back 0 1 n) = lineHol U 0 n (back 0 1 n) := lineHol_update U v 0 n _ fun s _ hc => by
        have h3 := congrFun hc.1 1
        rw [along_ne _ hω, along_ne _ hω, back_self hn.le, sub_eq_self] at h3
        exact cast_ne_zero' (L := L) (by omega) hn h3
      simp only [e1, e2]
  rw [← mean_bigB hn.le (0 : LatticeSite L) hω]
  exact h

lemma rate_pow_le (hβ : 0 < β) {K : ℕ} (hK : 2 * β + 2 ≤ 2 ^ K) (j : ℕ) : rate β ^ 2 ^ (K + j + 1) ≤ (1 / 2) ^ (j + 1) := by
  have h1 : rate β ≤ Real.exp (-(1 / 2 ^ K)) := by
    have h2 : 1 / (2 : ℝ) ^ K ≤ 3 / (6 * β + 4) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h3 : rate β = 1 - 3 / (6 * β + 4) := by unfold rate; field_simp; ring
    rw [h3]
    linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ K))]
  have h4 : rate β ^ 2 ^ (K + j + 1) ≤ Real.exp (-(2 ^ (j + 1) : ℝ)) := by
    refine (pow_le_pow_left₀ (rate_pos hβ).le h1 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1
    push_cast; rw [show K + j + 1 = K + (j + 1) by ring, pow_add]; field_simp
  refine h4.trans ?_
  have h5 : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := j + 1)).le
  have h6 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith)
  calc Real.exp (-(2 ^ (j + 1) : ℝ)) ≤ Real.exp (((j + 1 : ℕ) : ℝ) * -1) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-1) ^ (j + 1) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h6 _

/-- **All the doublings together**: `∑ M² ≤ K + 1`, where `2ᴷ ≥ 2β + 2`. The number of doublings does not enter. -/
theorem thin_total (hβ : 0 < β) {n : ℕ} (hn : 2 ^ n < L) {K : ℕ} (hK : 2 * β + 2 ≤ 2 ^ K) : ∑ k ∈ range n, bigMean L β (2 ^ (k + 1)) ^ 2 ≤ K + 1 := by
  have := wilsonLaw_prob (L := L) β
  set g : ℕ → ℝ := fun k => if k < K then 1 else (1 / 2) ^ (k - K + 1) with hg
  have g0 : ∀ k, 0 ≤ g k := fun k => by simp only [hg]; split_ifs <;> positivity
  have hb : ∀ k ∈ range n, bigMean L β (2 ^ (k + 1)) ^ 2 ≤ g k := fun k hk => by
    have hkn := mem_range.1 hk
    have hlt : 2 ^ (k + 1) < L := lt_of_le_of_lt (Nat.pow_le_pow_right two_pos hkn) hn
    have h2 : 2 ≤ 2 ^ (k + 1) := by calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    have h := bigMean_sq_le (β := β) (L := L) (by omega) hβ (by omega) hlt
    refine h.trans ?_
    simp only [hg]
    split_ifs with hc
    · exact pow_le_one₀ (rate_pos hβ).le (rate_lt_one hβ).le
    · have h3 := rate_pow_le hβ hK (k - K)
      rwa [show K + (k - K) + 1 = k + 1 by omega] at h3
  refine (Finset.sum_le_sum hb).trans ?_
  calc ∑ k ∈ range n, g k ≤ ∑ k ∈ range (K + n), g k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => g0 k
    _ = ∑ k ∈ range K, g k + ∑ j ∈ range n, g (K + j) := Finset.sum_range_add _ _ _
    _ ≤ K + 1 := by
      have e1 : ∑ k ∈ range K, g k = K := by
        rw [Finset.sum_congr rfl fun k hk => show g k = 1 from if_pos (mem_range.1 hk)]; simp
      have e2 : ∑ j ∈ range n, g (K + j) = 1 - (1 / 2) ^ n := by
        have e3 : ∀ j, g (K + j) = (1 / 2) ^ (j + 1) := fun j => by
          simp only [hg]; rw [if_neg (by omega), show K + j - K = j by omega]
        simp only [e3]
        have : ∀ p : ℕ, ∑ j ∈ range p, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2) ^ p := fun p => by
          induction p with
          | zero => simp
          | succ p ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        exact this n
      rw [e1, e2]
      have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      linarith

/-- **So the floors of `one_twist` add up to at most `(2/9)(K + 1)`** over all the doublings, about `(2/9) log₂ β`. -/
theorem thin_floors (hβ : 0 < β) {n : ℕ} (hn : 2 ^ n < L) {K : ℕ} (hK : 2 * β + 2 ≤ 2 ^ K) :
    ∑ k ∈ range n, bigMean L β (2 ^ (k + 1)) ^ 2 / (9 / 2 + 6 / β) ≤ 2 / 9 * ((K : ℝ) + 1) := by
  have h := thin_total hβ hn hK
  have h1 : ∀ k ∈ range n, bigMean L β (2 ^ (k + 1)) ^ 2 / (9 / 2 + 6 / β) ≤ 2 / 9 * bigMean L β (2 ^ (k + 1)) ^ 2 := fun k _ => by
    have h2 : 0 < 6 / β := by positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (bigMean L β (2 ^ (k + 1))), mul_nonneg (sq_nonneg (bigMean L β (2 ^ (k + 1)))) h2.le]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  linarith

end Lattice

end RH.WallDrop
