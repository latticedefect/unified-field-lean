import Vendor.Whole.Dec31.ExactRipple.Polarized

/-!
# Energy that has escaped does not fade

`Fw.ripple_light` asks that no energy escapes from the states (`Tight`). Here is what happens without it.

* `bB`, `totE_comb`, `bB_sq_le`: the energy of a sum of two vectors of the form domain.
* **`exists_escape`**, **`escape_exists`**: for every energy `A` there are unit states of bounded energy that follow the universe that stands still, whose energy beyond it tends to `A` at every time: it does not fall at all. They are the states of the still universe with a small part, of norm `ε`, that follows a universe expanding at the speed `√(2A/L)/ε`.
* For `A > 0` energy has escaped from them (`¬ Tight`). So the condition of `Fw.ripple_light` cannot be left out.

**What it says.** The escaped energy is all motion and no bonds, so the first law takes nothing from it. Light falls as `e^(−t)`, and this falls as `1`, the other end of `Fw.ripple_between`.

**Not here.** That escaped energy is a mass: it has no place at which it rests.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace ComplexConjugate

universe u

/-! ## 1. The energy of a sum -/

/-- The product that belongs to the energy. -/
def bB {N : ℕ} (ε : ℝ) (u v : QN N) : ℝ := (⟪u, v⟫_ℂ).re - (⟪embN N u, embN N v⟫_ℂ).re + ε * (⟪u, coupOp N v⟫_ℂ).re

theorem energyN_comb {N : ℕ} (ε r s : ℝ) (u v : QN N) : energyN N ε ((r : ℂ) • u + (s : ℂ) • v) = r ^ 2 * energyN N ε u + s ^ 2 * energyN N ε v + 2 * (r * s) * bB ε u v := by
  have sq : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a b : H), ‖(r : ℂ) • a + (s : ℂ) • b‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 + s ^ 2 * ‖b‖ ^ 2 + 2 * (r * s) * (⟪a, b⟫_ℂ).re := fun {H} _ _ a b => by
    rw [← re_inner_self', inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, re_inner_self', re_inner_comm' b a]
    ring
  have bil : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a b c d : H), (⟪(r : ℂ) • a + (s : ℂ) • b, (r : ℂ) • c + (s : ℂ) • d⟫_ℂ).re = r ^ 2 * (⟪a, c⟫_ℂ).re + s ^ 2 * (⟪b, d⟫_ℂ).re + r * s * (⟪a, d⟫_ℂ).re + r * s * (⟪b, c⟫_ℂ).re := fun {H} _ _ a b c d => by
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
    ring
  have hc : (⟪v, coupOp N u⟫_ℂ).re = (⟪u, coupOp N v⟫_ℂ).re := by
    have := congrArg Complex.re (coupOp_symm v u)
    rwa [Complex.conj_re] at this
  rw [energyN_form, energyN_form, energyN_form, bB, sq u v, map_add, map_smul, map_smul, sq (embN N u) (embN N v), map_add, map_smul, map_smul, bil u v (coupOp N u) (coupOp N v), hc]
  ring

theorem bB_sq_le {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (u v : QN N) : bB ε u v ^ 2 ≤ energyN N ε u * energyN N ε v := by
  have h : ∀ x : ℝ, 0 ≤ energyN N ε u * (x * x) + 2 * bB ε u v * x + energyN N ε v := fun x => by
    have := energyN_pos hε ((x : ℂ) • u + ((1 : ℝ) : ℂ) • v)
    rw [energyN_comb] at this
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- The energy of a sum, in the units of the classical lattice, up to the product of the roots. -/
theorem totE_comb {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (t r s : ℝ) {n : ℕ} (u v : QN (n + 1)) :
    |totE L ħ t ((r : ℂ) • u + (s : ℂ) • v) - (r ^ 2 * totE L ħ t u + s ^ 2 * totE L ħ t v)| ≤ 2 * |r * s| * √(totE L ħ t u * totE L ħ t v) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB, gRen_rate n (by simpa using hħ) hL]; positivity
  have hε : 0 ≤ eps (gRen (fun _ _ => 1) ħ) n t := by rw [gRen_eps n (by simpa using hħ.le)]; positivity
  have h1 := bB_sq_le hε u v
  simp only [totE, ← hB]
  rw [energyN_comb]
  have e1 : B * (r ^ 2 * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) u + s ^ 2 * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) v + 2 * (r * s) * bB (eps (gRen (fun _ _ => 1) ħ) n t) u v) -
      (r ^ 2 * (B * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) u) + s ^ 2 * (B * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) v)) = 2 * (r * s) * (B * bB (eps (gRen (fun _ _ => 1) ħ) n t) u v) := by ring
  rw [e1, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) (by positivity)
  calc _ = B ^ 2 * bB (eps (gRen (fun _ _ => 1) ħ) n t) u v ^ 2 := by ring
    _ ≤ B ^ 2 * (energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) u * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) v) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := by ring

theorem totE_nonneg {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (t : ℝ) {n : ℕ} (u : QN (n + 1)) : 0 ≤ totE L ħ t u := by
  rw [totE_split hL hħ]; exact add_nonneg (motE_nonneg hL ħ u) (bonE_nonneg hL t _)

/-! ## 2. Energies at all times -/

variable {κ : Type u} {L : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {T : WaveSystem κ} {wH : ℝ × ℝ → ℍ} {x : ∀ ħ, HN (ptsN ħ + 1)} {E : ℝ}

/-- The energy does not grow. -/
theorem totE_anti (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) {n : ℕ} {W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hW : IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n W) {y : HN (n + 1)} (hy : ‖y‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ s, embN (n + 1) (q s) = W s 0 y) :
    Antitone fun s => totE L ħ s (q s) :=
  antitone_of_hasDerivAt_nonpos (fun s => totE_deriv hL hħ hW hy hq s) fun s => by have := bonE_nonneg hL s (W s 0 y); show _ ≤ (0 : ℝ); linarith

/-- If a wave keeps its energy, so do the states that follow it with that energy. -/
theorem steady {a b : ℝ} (h : Fw T L a b V wH x E) (hL : 0 < L) (hab : a < b) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)} (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) {B : ℝ} (hB : ∀ t ∈ Icc a b, waveE L (cw wH) t = B)
    (h0 : Tendsto (fun ħ => totE L ħ a (q ħ a)) (𝓝[>] 0) (𝓝 B)) {t : ℝ} (ht : t ∈ Ico a b) : Tendsto (fun ħ => totE L ħ t (q ħ t)) (𝓝[>] 0) (𝓝 B) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have low := ((h.mono ht.1 le_rfl).form_limit hL ht.2 (q := fun ħ => q ħ t) (hq.mono fun ħ h => h t)).1 (η / 2) (by positivity)
  rw [hB t (Ico_subset_Icc_self ht)] at low
  filter_upwards [self_mem_nhdsWithin, hq, low, h0.eventually (gt_mem_nhds (show B < B + η by linarith))] with ħ hħ h1 h2 h3
  have h4 := totE_anti hL hħ (h.flow ħ hħ (ptsN ħ)) (h.unit ħ hħ) h1 ht.1
  simp only at h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A wave system and evolutions of all the lattices. -/
theorem exists_lattices (hL : 0 < L) : ∃ (T : WaveSystem ℕ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n) := by
  classical
  obtain ⟨T⟩ := exists_waveSystem
  have key : ∀ (ħ : ℝ) (n : ℕ), ∃ W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1), 0 < ħ → IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n W := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨W, hW⟩ := exists_gowdyFlow T (Z := fun _ _ => 1) (ħ := ħ) (L := L) n (by simpa using hħ) hL
      exact ⟨W, fun _ => hW⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  exact ⟨T, V, fun ħ h n => hV ħ n h⟩

/-! ## 3. Energy that escapes -/

set_option maxHeartbeats 1000000 in
/-- **States that follow the still universe and carry an energy that does not fade.** -/
theorem exists_escape (T : WaveSystem κ) (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {a b A : ℝ} (hab : a < b) (hA : 0 ≤ A) :
    ∃ (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)) (E : ℝ), Fw T L a b V (fun _ => stillH) x E ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧
      ∀ t ∈ Icc a b, Tendsto (fun ħ => exE L ħ (cw fun _ => stillH) t (q ħ t)) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨hcW, hcE⟩ := isWave_const (L := L) (c := still) still_mem.2.2.2 (a - 1)
  have ha1 : a - 1 < a := by linarith
  have hab' : a < b + 1 := by linarith
  have aI : a ∈ Ico a (b + 1) := ⟨le_rfl, hab'⟩
  have bI : b ∈ Ico a (b + 1) := ⟨hab.le, by linarith⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(2 * A / L) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Real.sqrt_nonneg _
  have hc2 : 1 / 2 * L * c ^ 2 = A := by rw [hc, Real.sq_sqrt (by positivity)]; field_simp
  -- the states of the still universe
  obtain ⟨x₀, q₀, hF₀, hq₀, hl₀, hfar₀⟩ := wave_states T hL hV (wH := fun _ => stillH) hcW ha1 hab' (fun _ _ _ => still_mem)
  have hs₀ : ∀ t ∈ Ico a (b + 1), Tendsto (fun ħ => totE L ħ t (q₀ ħ t)) (𝓝[>] 0) (𝓝 0) := fun t ht => steady hF₀ hL hab' hq₀ (fun t _ => hcE t) (by rw [show waveE L (cw fun _ => stillH) a = 0 from hcE a] at hl₀; exact hl₀) ht
  -- for each small part, states
  obtain ⟨m, hm, hmP⟩ := diagonal_nat (P := fun _ k ħ => ∃ x : HN (ptsN ħ + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ‖indV (measurableSet_far (4 / ((k : ℝ) + 2)) (smp L (ptsN ħ) (fun _ => still) t)) (V ħ (ptsN ħ) t 0 x)‖ ≤ 4 / ((k : ℝ) + 2)) ∧
      ∃ q : ℝ → QN (ptsN ħ + 1), (∀ t, embN (ptsN ħ + 1) (q t) = V ħ (ptsN ħ) t 0 x) ∧ |totE L ħ a (q a) - A| ≤ (10 * A + 4) / ((k : ℝ) + 2) ∧ |totE L ħ b (q b) - A| ≤ (10 * A + 4) / ((k : ℝ) + 2)) fun _ => ⟨0, fun k _ => by
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / ((k : ℝ) + 2) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    have he2 : e ≤ 1 / 2 := by rw [he]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have e4 : 4 / ((k : ℝ) + 2) = 4 * e := by rw [he]; ring
    have e8 : (10 * A + 4) / ((k : ℝ) + 2) = (10 * A + 4) * e := by rw [he]; ring
    rw [e4, e8]
    -- the fast universe
    have hK := steadyU L (a - 1) a (c / e)
    have hKin : ∀ t ∈ Icc a (b + 1), ∀ θ, cw (polH fun t _ => Real.log 2 + c / e * (t - a)) (t, θ) ∈ tileC := fun t ht θ => pol_mem (by
      have h1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 : 0 ≤ c / e * (t - a) := mul_nonneg (by positivity) (by linarith [ht.1])
      show 0 < Real.log 2 + c / e * (t - a)
      linarith)
    obtain ⟨x₁, q₁, hF₁, hq₁, hl₁, -⟩ := wave_states T hL hV (wH := polH fun t _ => Real.log 2 + c / e * (t - a)) hK.wave ha1 hab' hKin
    have hKE : ∀ t ∈ Icc a (b + 1), waveE L (cw (polH fun t _ => Real.log 2 + c / e * (t - a))) t = 1 / 2 * L * (c / e) ^ 2 := fun t ht => steadyU_energy L (a - 1) a (c / e) (ha1.trans_le ht.1)
    rw [hKE a (Ico_subset_Icc_self aI)] at hl₁
    have hs₁ := fun t ht => steady hF₁ hL hab' hq₁ hKE hl₁ (t := t) ht
    have hval : e ^ 2 * (1 / 2 * L * (c / e) ^ 2) = A := by rw [div_pow, ← hc2]; field_simp
    -- the energy of the sum, before it is normed
    have hsum : ∀ t ∈ Ico a (b + 1), Tendsto (fun ħ => totE L ħ t (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t)) (𝓝[>] 0) (𝓝 A) := fun t ht => by
      have l1 := (hs₀ t ht).const_mul ((1 : ℝ) ^ 2) |>.add ((hs₁ t ht).const_mul (e ^ 2))
      have l2 := (((hs₀ t ht).mul (hs₁ t ht)).sqrt).const_mul (2 * |1 * e|)
      rw [hval, mul_zero, zero_add] at l1
      rw [zero_mul, Real.sqrt_zero, mul_zero] at l2
      refine tendsto_of_tendsto_of_dist l1 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ l2)
      filter_upwards [self_mem_nhdsWithin] with ħ hħ
      rw [dist_comm, Real.dist_eq]
      exact totE_comb hL hħ t 1 e _ _
    filter_upwards [self_mem_nhdsWithin, hq₀, hq₁, hfar₀ e he0, (hsum a aI).eventually (Metric.ball_mem_nhds A he0), (hsum b bI).eventually (Metric.ball_mem_nhds A he0)] with ħ hħ h1 h2 h3 h4 h5
    have hħ : 0 < ħ := hħ
    have u0 := hF₀.unit ħ hħ
    have u1 := hF₁.unit ħ hħ
    obtain ⟨y, hy⟩ : ∃ y : HN (ptsN ħ + 1), y = x₀ ħ + (e : ℂ) • x₁ ħ := ⟨_, rfl⟩
    have ne : ‖(e : ℂ) • x₁ ħ‖ = e := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg he0.le, u1, mul_one]
    have n1 : 1 - e ≤ ‖y‖ := by
      have := norm_sub_le y ((e : ℂ) • x₁ ħ)
      rw [hy, add_sub_cancel_right, u0, ne] at this
      rw [hy]; linarith
    have n2 : ‖y‖ ≤ 1 + e := by rw [hy]; exact (norm_add_le _ _).trans (by rw [u0, ne])
    have n0 : 0 < ‖y‖ := by linarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖y‖⁻¹ := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; positivity
    have hr2 : r ≤ 2 := by rw [hr, inv_le_comm₀ n0 (by norm_num)]; linarith
    have hr3 : |r ^ 2 - 1| ≤ 10 * e := by
      have h6 : r ^ 2 - 1 = r ^ 2 * (1 - ‖y‖ ^ 2) := by rw [hr]; field_simp
      have h7 : |1 - ‖y‖ ^ 2| ≤ 5 / 2 * e := by
        have k1 := mul_self_le_mul_self (show 0 ≤ 1 - e by linarith) n1
        have k2 := mul_self_le_mul_self n0.le n2
        have k3 := mul_le_mul_of_nonneg_left he2 he0.le
        rw [abs_le]; constructor <;> nlinarith only [k1, k2, k3, he0]
      rw [h6, abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc _ ≤ 2 ^ 2 * (5 / 2 * e) := by gcongr
        _ = _ := by ring
    have en : ∀ t, |totE L ħ t (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t) - A| < e → |totE L ħ t ((r : ℂ) • (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t)) - A| ≤ (10 * A + 4) * e := fun t h6 => by
      have h7 : totE L ħ t ((r : ℂ) • (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t)) = r ^ 2 * totE L ħ t (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t) := by
        rw [totE, totE]
        have := energyN_comb (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) r 0 (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t) 0
        rw [smul_zero, add_zero] at this
        rw [this]; ring
      have h8 : r ^ 2 * totE L ħ t (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t) - A = r ^ 2 * (totE L ħ t (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t) - A) + (r ^ 2 - 1) * A := by ring
      rw [h7, h8]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg hA]
      have h9 : r ^ 2 * |totE L ħ t (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t) - A| ≤ 2 ^ 2 * e := by gcongr
      have h10 := mul_le_mul_of_nonneg_right hr3 hA
      linarith
    have hemb : ∀ t, embN (ptsN ħ + 1) ((r : ℂ) • (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t)) = V ħ (ptsN ħ) t 0 ((r : ℂ) • y) := fun t => by
      rw [map_smul, map_add, map_smul, map_smul, h1, h2, hy, map_smul, map_add, map_smul, Complex.ofReal_one, one_smul]
    refine ⟨(r : ℂ) • y, by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hr, inv_mul_cancel₀ n0.ne'], fun t ht => ?_, fun t => (r : ℂ) • (((1 : ℝ) : ℂ) • q₀ ħ t + (e : ℂ) • q₁ ħ t), hemb, en a (by rw [← Real.dist_eq]; exact h4), en b (by rw [← Real.dist_eq]; exact h5)⟩
    refine (norm_indV_mono (measurableSet_far (4 * e) _) (measurableSet_far e _) (far_mono (by linarith) _) _).trans ?_
    have h6 := h3 t ⟨ht.1, by linarith [ht.2]⟩
    have h7 : ‖indV (measurableSet_far e (smp L (ptsN ħ) (fun _ => still) t)) (V ħ (ptsN ħ) t 0 ((e : ℂ) • x₁ ħ))‖ ≤ e := (norm_ind_le _ _).trans (by rw [LinearIsometryEquiv.norm_map, ne])
    rw [map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hy, map_add, map_add]
    have h8 : ‖indV (measurableSet_far e (smp L (ptsN ħ) (fun _ => still) t)) (V ħ (ptsN ħ) t 0 (x₀ ħ)) + indV (measurableSet_far e (smp L (ptsN ħ) (fun _ => still) t)) (V ħ (ptsN ħ) t 0 ((e : ℂ) • x₁ ħ))‖ ≤ e + e := (norm_add_le _ _).trans (add_le_add h6 h7)
    calc _ ≤ 2 * (e + e) := mul_le_mul hr2 h8 (norm_nonneg _) (by norm_num)
      _ = _ := by ring⟩
  have hmP := hmP 0
  have hm1 : Tendsto (fun ħ => 1 / ((m ħ : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ħ => (m ħ : ℝ) + 2) (𝓝[>] 0) atTop := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm)
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have hm4 : Tendsto (fun ħ => 4 / ((m ħ : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by simpa [div_eq_mul_inv] using hm1.const_mul 4
  have hm8 : Tendsto (fun ħ => (10 * A + 4) / ((m ħ : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by simpa [div_eq_mul_inv] using hm1.const_mul (10 * A + 4)
  obtain ⟨x, q, hFw, hq, hgood⟩ := follow_family T hL hV (wH := fun _ => stillH) (b := b) (E := A + 1) hcW ha1 (fun _ _ _ => still_mem)
    (fun ħ q => 0 < ħ ∧ ∃ p : ℝ → QN (ptsN ħ + 1), (∀ t, embN (ptsN ħ + 1) (p t) = V ħ (ptsN ħ) t a (embN (ptsN ħ + 1) q)) ∧ |totE L ħ a (p a) - A| ≤ (10 * A + 4) / ((m ħ : ℝ) + 2) ∧ |totE L ħ b (p b) - A| ≤ (10 * A + 4) / ((m ħ : ℝ) + 2))
    (by
      filter_upwards [hm8.eventually (gt_mem_nhds one_pos)] with ħ h1 q h2
      obtain ⟨hħ, p, p1, p2, -⟩ := h2
      have e1 : p a = q := embN_injective (by rw [p1, (hV ħ hħ (ptsN ħ)).refl]; rfl)
      rw [e1] at p2
      linarith [(abs_le.1 p2).2]) fun η hη => by
      filter_upwards [self_mem_nhdsWithin, hmP, hm4.eventually (gt_mem_nhds hη)] with ħ hħ h1 h2
      obtain ⟨x, x1, x2, p, p1, p2, p3⟩ := h1
      refine ⟨x, x1, fun t ht => ((norm_indV_mono _ (measurableSet_far _ _) (far_mono h2.le _) _).trans (x2 t ht)).trans h2.le, p a, p1 a, hħ, p, fun t => ?_, p2, p3⟩
      rw [p1, p1]
      exact (congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S x) ((hV ħ hħ (ptsN ħ)).comp 0 a t)).symm
  refine ⟨x, q, A + 1, hFw, hq, fun t ht => Metric.tendsto_nhds.2 fun η hη => ?_⟩
  filter_upwards [hq, hgood, hm8.eventually (gt_mem_nhds hη)] with ħ h1 h2 h3
  obtain ⟨hħ, p, p1, p2, p3⟩ := h2
  have e1 : ∀ s, p s = q ħ s := fun s => embN_injective (by
    rw [p1, h1, h1]
    exact congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) ((hV ħ hħ (ptsN ħ)).comp 0 a s))
  rw [e1] at p2 p3
  have anti := totE_anti hL hħ (hV ħ hħ (ptsN ħ)) (hFw.unit ħ hħ) h1
  have k1 : totE L ħ t (q ħ t) ≤ totE L ħ a (q ħ a) := anti ht.1
  have k2 : totE L ħ b (q ħ b) ≤ totE L ħ t (q ħ t) := anti ht.2
  have e2 : waveE L (cw fun _ => stillH) t = 0 := hcE t
  rw [Real.dist_eq, exE, e2, sub_zero, abs_lt]
  constructor <;> linarith [(abs_le.1 p2).2, (abs_le.1 p3).1]

/-- **Escaped energy does not fade, so the condition of the rate of light is needed.** There are lattices, evolutions and states of bounded energy that follow the universe that stands still, whose energy beyond it tends to `A > 0` at every time. Energy has escaped from them. No hypothesis. -/
theorem escape_exists (hL : 0 < L) {a b A : ℝ} (hab : a < b) (hA : 0 < A) : ∃ (T : WaveSystem ℕ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)) (E : ℝ),
    Fw T L a b V (fun _ => stillH) x E ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ (¬Tight L a fun ħ => q ħ a) ∧
      ∀ t ∈ Icc a b, Tendsto (fun ħ => exE L ħ (cw fun _ => stillH) t (q ħ t)) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨T, V, hV⟩ := exists_lattices hL
  obtain ⟨x, q, E, hFw, hq, hlim⟩ := exists_escape T hL hV hab hA.le
  have hcW := (isWave_const (L := L) (c := still) still_mem.2.2.2 (a - 1)).1
  refine ⟨T, V, x, q, E, hFw, hq, fun hT => ?_, hlim⟩
  have h1 := hFw.ripple_light_limit hL hab hcW (by linarith) hq hT (hlim a (left_mem_Icc.2 hab.le)) (right_mem_Icc.2 hab.le)
  have h2 := tendsto_nhds_unique h1 (hlim b (right_mem_Icc.2 hab.le))
  have h3 : Real.exp (-(b - a)) < 1 := (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero
  nlinarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_escape
#print axioms RH.GravityLaw.EinsteinLimit.escape_exists
