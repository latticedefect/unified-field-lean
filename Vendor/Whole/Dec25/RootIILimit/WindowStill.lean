import Vendor.Whole.Dec25.RootIILimit.SpeedGowdy

/-!
# A field with light cones needs `ħ Z · slope² · heat` not to vanish

The insertions here may have a slope `S v n` that depends on the number of points. The heat is the energy above the lowest one, times the rate (`UniformEnergyUpTo`, `SpeedGowdy.lean`).

* `Quiet`: along the lattices `r`, `S² · rate² · enN/(n + 1) → 0` for the states made by insertions, uniformly on bounded intervals of times. **`still_of_quiet`**: then, if also `S² · rate/(n + 1) → 0`,
  no insertion depends on the time in the limit. `W_const_of_quiet`, `not_clauses_of_const`: so a limit field with dense states stands still, all its fields commute and the clause `signal` fails.
* **`no_field_of_heat`**: for the Gowdy couplings: if the heat is at most of the size `ℓ n`, `1 ≤ ℓ`, and `ħ Z ħ n · S² · ℓ n → 0` along the lattices, no limit has the clauses. `FlipGap.heat_unbounded_of_field` is the
  statement for `Z` bounded below and `ℓ = 1`; here `Z → 0`, where that theorem says nothing.
* **`heat_square`**: with nothing assumed about the interacting theory the heat is at most of the size `(n + 1)²` where `ħ Z ħ n` is bounded. So `still_weak` is the instance `ℓ n = (n + 1)²`.
* **`static_still`**: for a coupling that does not depend on the time, `rate/(n + 1) → 0` is enough: the insertions stand still, with nothing assumed. (`uniformTimes_static` gives the limit; this says what it is.)

Used by name: `speed_le`, `latU_sub_sq_le`, `act_weighted` (`SpeedEnergy.lean`), `insertion_energy`, `act_energy_static`, `flow_energy_static` (`TimesEnergy.lean`), `UniformEnergyUpTo`, `logBound_gowdy`, `size_gowdy`
(`SpeedGowdy.lean`), `ext_dense`, `eq_of_inner` (`Gram.lean`). The proof of `still_of_quiet` is that of `still_of_size` with the energy as the hypothesis and the slope kept. New: the statements above.
What is the table's own here is only `Slope`; the argument holds for any chain whose insertions raise the energy by at most `slope²/(n + 1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. Any couplings -/

/-- **The weighted heat of the states made by insertions vanishes along the lattices `r`**, against the square of the slope of the field number `v`. -/
def Quiet (L : ℝ) (g c : ℕ → ℝ → ℝ) (B : ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (S : ℕ → ℝ) (r : ℕ → ℕ) : Prop :=
  ∀ (w : List (Insertion L)) (R η : ℝ), 0 < η → ∀ᶠ k in atTop, ∀ t ∈ Icc (-R) R, ∃ q : QN (r k + 1),
    embN (r k + 1) q = V (r k) t 0 (act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w) ∧
      S (r k) ^ 2 * (rate L g c (r k) t ^ 2 / ((r k : ℝ) + 1) * enN T (r k) (eps g (r k) t) q) ≤ η

section general

variable {g c : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {B : ℕ → ℕ → Obs} {S : ℕ → ℝ} {r : ℕ → ℕ} {v : ℕ}
  (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n))
  (hV : ∀ n, IsLatticeFlow T L g c n (V n)) (hL : 0 < L) (hS : ∀ n, 0 < S n) (hB : ∀ n, Slope (S n) (B n v))
include hd hr hV hL hS hB

/-- **Where the weighted heat vanishes the insertions stand still.** -/
theorem still_of_quiet (hq : Quiet T L g c B V S r)
    (ha : ∀ R η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ t ∈ Icc (-R) R, S (r k) ^ 2 * (|rate L g c (r k) t| / ((r k : ℝ) + 1)) ≤ η) (w : List (Insertion L))
    (h : Test L) (τ τ' : ℝ) : Tendsto (fun k => ‖latU (r k) (fun _ => B) (V (r k)) (τ', v, h) (act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w) -
      latU (r k) (fun _ => B) (V (r k)) (τ, v, h) (act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w)‖) atTop (𝓝 0) := by
  set R := max |τ| |τ'| with hR
  have ms : τ ∈ Icc (-R) R := abs_le.1 (le_max_left _ _)
  have mt : τ' ∈ Icc (-R) R := abs_le.1 (le_max_right _ _)
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  set G := 2 * (L ^ 2 * b ^ 2) with hG
  have hG0 : 0 ≤ G := by positivity
  set D := 2 + 8 * G with hD
  have hD0 : 0 ≤ D := by positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η ^ 2 / (4 * (D * |τ' - τ| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hq w R (δ ^ 2) (by positivity), hq ((τ, v, h) :: w) R (δ ^ 2) (by positivity), ha R δ hδ0] with k h1 h2 h3
  obtain ⟨ε', hd', hc'⟩ := hd (r k)
  have hS0 := hS (r k)
  have key := latU_sub_sq_le T hd' hc' (hr (r k)) (hV (r k)) (hB (r k)) h (x := act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w) (τ := τ) (τ' := τ')
    (K := D * δ) fun t ht => by
      have htR := uIcc_subset_Icc ms mt ht
      obtain ⟨m, m', -, -, -, hm, hm', -⟩ := insertion_energy T (hB (r k)) h hb
      obtain ⟨q, hq, k2⟩ := h1 t htR
      obtain ⟨p, hp, k4⟩ := h2 t htR
      refine ⟨p, q, m' p, m q, hp, hq, hm' p, hm q, ?_⟩
      have x1 := (le_div_iff₀' (pow_pos hS0 2)).2 k2
      have x2 := (le_div_iff₀' (pow_pos hS0 2)).2 k4
      refine (speed_le T hd' hc' (hr (r k)) (hB (r k)) h hb (div_pos hδ0 (pow_pos hS0 2)) t (by rw [hp, LinearIsometryEquiv.norm_map, norm_act]; exact (norm_vac _ _ _).le)
        (by rw [hq, LinearIsometryEquiv.norm_map, norm_act]; exact (norm_vac _ _ _).le) (hm' p) (hm q) x2 x1).trans ?_
      have e1 : 2 * (δ ^ 2 / S (r k) ^ 2) / (δ / S (r k) ^ 2) = 2 * δ := by field_simp
      have e2 : 2 * (2 * S (r k) ^ 2 * (L ^ 2 * b ^ 2)) * (δ / S (r k) ^ 2 + 3 * (|rate L g c (r k) t| / ((r k : ℝ) + 1))) =
          2 * G * (δ + 3 * (S (r k) ^ 2 * (|rate L g c (r k) t| / ((r k : ℝ) + 1)))) := by rw [hG]; field_simp
      rw [e1, e2]
      have h5 := h3 t htR
      calc _ ≤ 2 * δ + 2 * G * (δ + 3 * δ) := by gcongr
        _ = D * δ := by rw [hD]; ring
  rw [dist_zero_right, norm_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hη.le (key.trans_lt ?_)
  have e : 2 * (D * δ * |τ' - τ|) = η ^ 2 * (D * |τ' - τ| / (2 * (D * |τ' - τ| + 1))) := by rw [hδ]; field_simp; ring
  rw [e]
  have h3 : 0 ≤ D * |τ' - τ| := by positivity
  refine mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (by linarith))

/-- **A limit field with dense states stands still there.** -/
theorem W_const_of_quiet (hq : Quiet T L g c B V S r)
    (ha : ∀ R η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ t ∈ Icc (-R) R, S (r k) ^ 2 * (|rate L g c (r k) t| / ((r k : ℝ) + 1)) ≤ η) {Q : GowdyField L}
    (hQ : Q.IsLimit T g (fun _ => B) V r) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))) (h : Test L) (τ σ : ℝ) :
    Q.W τ v h = Q.W σ v h := by
  refine ext_dense hc fun w' => eq_of_inner hc fun w => ?_
  have h1 := still_of_quiet T hd hr hV hL hS hB hq ha w' h σ τ
  have h2 := (hQ w ((τ, v, h) :: w')).sub (hQ w ((σ, v, h) :: w'))
  refine sub_eq_zero.1 (tendsto_nhds_unique h2 (squeeze_zero_norm (fun k => ?_) h1))
  rw [← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  simp only [latState_eq_act]
  rw [norm_act, norm_vac, one_mul]
  rfl

end general

/-- **A field that stands still has no light cones**: at one time the fields are multiplications, so all fields commute and `signal` fails. -/
theorem not_clauses_of_const {g : ℕ → ℝ → ℝ} {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) {r : ℕ → ℕ} {Q : GowdyField L}
    (hQ : Q.IsLimit T g (fun _ => A) V r) (hc : ∀ v h τ σ, Q.W τ v h = Q.W σ v h) : ¬ Q.Clauses := fun H => by
  obtain ⟨v, u, h, k, τ, σ, -, hn⟩ := H.signal (1 / 2) (by norm_num) (by norm_num)
  refine hn ?_
  rw [hc v h τ σ]
  refine ext_dense H.cyclic fun w' => eq_of_inner H.cyclic fun w => ?_
  refine tendsto_nhds_unique (hQ w ((σ, v, h) :: (σ, u, k) :: w')) ((hQ w ((σ, u, k) :: (σ, v, h) :: w')).congr fun n => ?_)
  congr 1
  have e : ∀ y, V (r n) σ 0 (V (r n) 0 σ y) = y := fun y => by
    have := congrArg (fun S : HN (r n + 1) ≃ₗᵢ[ℂ] HN (r n + 1) => S y) (hV.2 (r n) σ 0 σ)
    rw [hV.1] at this
    exact this
  simp only [latState, latField]
  rw [e, e, phaseOp_add, phaseOp_add, add_comm (smear L A (r n) u k)]

/-! ## 2. The Gowdy couplings -/

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
include hħ hZ hL hV

/-- **Heat of the size `ℓ` makes no field where `ħ Z · slope² · ℓ → 0`.** -/
theorem no_field_of_heat {S : ℕ → ℕ → ℝ} (hS : ∀ v n, 0 < S v n) (hA : ∀ v n, Slope (S v n) (A n v)) {ℓ : ℕ → ℝ} (hℓ : ∀ n, 1 ≤ ℓ n)
    (HE : UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) ℓ) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hlim : ∀ v, Tendsto (fun k => ħ * Z ħ (r k) * S v (r k) ^ 2 * ℓ (r k)) atTop (𝓝 0)) {Q : GowdyField L}
    (hQ : Q.IsLimit T (gRen Z ħ) (fun _ => A) V r) : ¬ Q.Clauses := fun H => by
  have hn := fun n => mul_pos hħ (hZ n)
  have hw : ∀ n t, |rate L (gRen Z ħ) (cCl ħ) n t| / ((n : ℝ) + 1) = ħ * Z ħ n / (2 * L) := fun n t => by
    have h0 := hn n
    rw [gRen_rate n h0 hL, abs_of_nonneg (by positivity)]; field_simp
  refine not_clauses_of_const T (laws_of_flow hV) hQ (fun v h τ σ => ?_) H
  refine W_const_of_quiet T (S := S v) (fun n => ⟨_, (gRen_data n (hn n) hL).1, (gRen_data n (hn n) hL).2.1⟩) (fun n => (gRen_data n (hn n) hL).2.2) hV hL (hS v)
    (fun n => hA v n) (fun w R η hη => ?_) (fun R η hη => ?_) hQ H.cyclic h τ σ
  · obtain ⟨E, hE⟩ := HE () w R
    have h1 : Tendsto (fun k => |E| / (2 * L) * (ħ * Z ħ (r k) * S v (r k) ^ 2 * ℓ (r k))) atTop (𝓝 0) := by simpa using (hlim v).const_mul (|E| / (2 * L))
    filter_upwards [hr.eventually hE, h1.eventually_le_const hη] with k e1 e2 t ht
    obtain ⟨q, a, b⟩ := e1 t ht
    refine ⟨q, a, le_trans ?_ e2⟩
    have h0 := hn (r k)
    have hℓ0 : 0 ≤ ℓ (r k) := zero_le_one.trans (hℓ _)
    calc _ = S v (r k) ^ 2 * (|rate L (gRen Z ħ) (cCl ħ) (r k) t| / ((r k : ℝ) + 1) *
            (|rate L (gRen Z ħ) (cCl ħ) (r k) t| * enN T (r k) (eps (gRen Z ħ) (r k) t) q)) := by rw [← sq_abs (rate L (gRen Z ħ) (cCl ħ) (r k) t)]; ring
      _ ≤ S v (r k) ^ 2 * (ħ * Z ħ (r k) / (2 * L) * (|E| * ℓ (r k))) := by
          rw [hw]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right (le_abs_self E) hℓ0)) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  · have h1 : Tendsto (fun k => 1 / (2 * L) * (ħ * Z ħ (r k) * S v (r k) ^ 2 * ℓ (r k))) atTop (𝓝 0) := by simpa using (hlim v).const_mul (1 / (2 * L))
    filter_upwards [h1.eventually_le_const hη] with k e2 t _
    refine le_trans ?_ e2
    rw [hw]
    have h0 := hn (r k)
    calc S v (r k) ^ 2 * (ħ * Z ħ (r k) / (2 * L)) = 1 / (2 * L) * (ħ * Z ħ (r k) * S v (r k) ^ 2 * 1) := by ring
      _ ≤ _ := by have := hℓ (r k); gcongr

/-- **The heat is at most of the size `(n + 1)²`, with nothing assumed about the interacting theory**, where `ħ Z ħ n` is bounded. -/
theorem heat_square (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {M : ℝ} (hM : ∀ n, ħ * Z ħ n ≤ M) :
    UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) fun n => ((n : ℝ) + 1) ^ 2 := by
  rintro ⟨⟩ w R
  have hn := fun n => mul_pos hħ (hZ n)
  obtain ⟨C, hC0, hC⟩ := act_weighted T (fun n => ⟨_, (gRen_data n (hn n) hL).1, (gRen_data n (hn n) hL).2.1⟩) (fun n => (gRen_data n (hn n) hL).2.2) hV hL
    (logBound_gowdy hħ hZ) hA w R
  refine ⟨C * (M + 1) / (2 * L), Eventually.of_forall fun n t ht => ?_⟩
  obtain ⟨q, h1, h2⟩ := hC n t ht
  refine ⟨q, h1, ?_⟩
  have h0 := hn n
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [size_gowdy hħ hZ hL, gRen_rate n h0 hL] at h2
  rw [gRen_rate n h0 hL, abs_of_nonneg (by positivity)]
  set z := ħ * Z ħ n
  set e := enN T n (eps (gRen Z ħ) n t) q
  have h3 : z / (2 * L) * (z * ((n : ℝ) + 1) / (2 * L) * e) ≤ z / (2 * L) * (C * (z + 1) / (2 * L) * ((n : ℝ) + 1) ^ 2) := by
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · field_simp
    · field_simp; ring
  refine (le_of_mul_le_mul_left h3 (by positivity)).trans ?_
  have := hM n
  gcongr

end gowdy

/-! ## 3. A coupling that does not depend on the time -/

/-- **With a coupling that does not depend on the time the insertions stand still as soon as `rate/(n + 1) → 0`**: nothing is assumed about the interacting theory. -/
theorem static_still {g : ℕ → ℝ} {c : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {B : ℕ → ℕ → Obs} {r : ℕ → ℕ}
    (hr : ∀ n, Continuous (rate L (fun n _ => g n) c n)) (hV : ∀ n, IsLatticeFlow T L (fun n _ => g n) c n (V n)) (hL : 0 < L)
    (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
    (ha : ∀ R η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ t ∈ Icc (-R) R, |rate L (fun n _ => g n) c (r k) t| / ((r k : ℝ) + 1) ≤ η) {Q : GowdyField L}
    (hQ : Q.IsLimit T (fun n _ => g n) (fun _ => B) V r) : ¬ Q.Clauses := fun H => by
  refine not_clauses_of_const T (laws_of_flow hV) hQ (fun v h τ σ => ?_) H
  obtain ⟨C, hC⟩ := hB v
  have hC' : ∀ n, Slope (|C| + 1) (B n v) := fun n => by
    obtain ⟨a, h1, h2, h3⟩ := hC n
    have : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
    exact ⟨a, h1, h2, fun z => ⟨(h3 z).1.trans this, (h3 z).2.trans this⟩⟩
  set D := (|C| + 1) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  refine W_const_of_quiet T (S := fun _ => |C| + 1) (fun n => ⟨fun _ => 0, eps_static n, continuous_const⟩) hr hV hL (fun _ => by positivity) hC' (fun w R η hη => ?_)
    (fun R η hη => ?_) hQ H.cyclic h τ σ
  · obtain ⟨E, hE⟩ := act_energy_static T hr hV hB hL w
    filter_upwards [ha R (√(η / (D * (|E| + 1)))) (by positivity)] with k h1 t ht
    obtain ⟨q, h2, h3⟩ := hE (r k)
    obtain ⟨q', h4, h5⟩ := flow_energy_static T (hr (r k)) (hV (r k)) 0 t q
    refine ⟨q', by rw [h4, h2], ?_⟩
    have hm : (0 : ℝ) < (r k : ℝ) + 1 := by positivity
    set a := |rate L (fun n _ => g n) c (r k) t| / ((r k : ℝ) + 1) with hadef
    have h6 : a ^ 2 ≤ η / (D * (|E| + 1)) := by
      have := pow_le_pow_left₀ (by positivity) (h1 t ht) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h7 : ((r k : ℝ) + 1) * enN T (r k) (epsL g (r k)) q' ≤ |E| + 1 :=
      (mul_le_mul_of_nonneg_left h5 hm.le).trans (h3.trans ((le_abs_self E).trans (by linarith)))
    have h8 : 0 ≤ ((r k : ℝ) + 1) * enN T (r k) (epsL g (r k)) q' := mul_nonneg hm.le (enN_nonneg T _ (epsL_nonneg g _) _)
    calc _ = D * (a ^ 2 * (((r k : ℝ) + 1) * enN T (r k) (epsL g (r k)) q')) := by
            rw [hadef, div_pow, sq_abs]
            show D * (_ / _ * enN T (r k) (epsL g (r k)) q') = _
            field_simp
      _ ≤ D * (η / (D * (|E| + 1)) * (|E| + 1)) := by gcongr
      _ = η := by field_simp
  · filter_upwards [ha R (η / D) (by positivity)] with k h1 t ht
    have := mul_le_mul_of_nonneg_left (h1 t ht) hD0.le
    rwa [mul_div_cancel₀ _ hD0.ne'] at this

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.still_of_quiet
#print axioms RH.GravityLaw.RootIILimit.not_clauses_of_const
#print axioms RH.GravityLaw.RootIILimit.no_field_of_heat
#print axioms RH.GravityLaw.RootIILimit.heat_square
#print axioms RH.GravityLaw.RootIILimit.static_still
