import Vendor.Whole.Dec30.FreeString.Approx

/-!
# The two uniform bounds, and one vacuum

For the couplings `Tuned` and the insertions `insA`:

* `two_pt`: `⟪ψ_c, e^{−tH} ψ_c'⟫` is, up to `2 errN n`, the two-point function `flat` of the string: `exp(−s P²/N − q(c)/2 − q(c')/2 + quad (e^{−2sν}/(2ν)) c c')` for equal momenta `P`,
  `0` otherwise, `s = t(n + 1)/(2L)`.
* **`uniformTime`**, **`uniformField`**: the two bounds of `ContinuumCore`.
* **`clustering`**: every limit has one vacuum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. The two-point function -/

/-- The part of the Green function that is left after the time `s`: `e^{−2sν}/(2ν)`. -/
def decF (s ν : ℝ) : ℝ := covF ν * dampF s ν

section flat

variable {N : ℕ} [NeZero N]

/-- The two-point function of the string at the time `s`. -/
def flat (s : ℝ) (c c' : Fin N → ℝ) : ℝ :=
  if ∑ j, c j = ∑ j, c' j then Real.exp (-(s * (∑ j, c' j) ^ 2 / N) - quad covF c c / 2 - quad covF c' c' / 2 + quad (decF s) c c') else 0

theorem covF_zero : covF 0 = 0 := if_pos rfl

/-- The form of the function that is `1` at frequency zero and `0` elsewhere. -/
theorem quad_delta (c : Fin N → ℝ) : quad (fun ν => if ν = 0 then 1 else 0) c c = (∑ j, c j) ^ 2 / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [quad_eq, Finset.sum_eq_single 0]
  · rw [nu_zero, if_pos rfl, coefC_zero, coefS_zero]; field_simp; ring
  · intro k hk hk0
    have := lt_of_lt_of_le (four_div_pos (N := N)) (nu_ge (Nat.one_le_iff_ne_zero.2 hk0) (Finset.mem_range.1 hk))
    rw [if_neg this.ne', zero_mul]
  · exact fun h => absurd (Finset.mem_range.2 (NeZero.pos N)) h

theorem costF_split (s ν : ℝ) (hν : 0 ≤ ν) : costF s ν = s * (if ν = 0 then 1 else 0) + (1 / 2) * covF ν + -(1 / 2) * (dampF s ν * covF ν * dampF s ν) := by
  rcases eq_or_lt_of_le hν with h | h
  · subst h; simp [costF, covF]
  · rw [costF, covF, dampF, if_neg h.ne', if_neg h.ne', if_neg h.ne', show -(4 * s * ν) = -(2 * s * ν) + -(2 * s * ν) by ring, Real.exp_add]
    field_simp; ring

/-- The exponent of the two-point function. -/
theorem exponent_eq (s : ℝ) (c c' : Fin N → ℝ) :
    -quad (costF s) c' c' + -(quad covF (act (dampF s) c' - c) (act (dampF s) c' - c) / 2) =
      -(s * (∑ j, c' j) ^ 2 / N) - quad covF c c / 2 - quad covF c' c' / 2 + quad (decF s) c c' := by
  have h1 : quad (costF s) c' c' = s * ((∑ j, c' j) ^ 2 / N) + 1 / 2 * quad covF c' c' + -(1 / 2) * quad covF (act (dampF s) c') (act (dampF s) c') := by
    rw [quad_act, ← quad_delta, ← quad_mul_const, ← quad_mul_const, ← quad_mul_const, ← quad_add_fun, ← quad_add_fun]
    exact quad_congr (fun k hk => costF_split s _ (nu_nonneg hk)) _ _
  have h2 : quad covF (act (dampF s) c' - c) (act (dampF s) c' - c) =
      quad covF (act (dampF s) c') (act (dampF s) c') - 2 * quad (decF s) c c' + quad covF c c := by
    have e1 : quad covF c (act (dampF s) c') = quad (decF s) c c' := by
      have h := quad_act covF (fun _ => 1) (dampF s) c c'
      rw [act_one] at h
      rw [h]; exact quad_congr (fun k _ => by rw [one_mul, decF]) _ _
    rw [quad_sub_left, quad_sub_right, quad_sub_right, quad_symm covF (act (dampF s) c') c, e1]; ring
  rw [h1, h2]; ring

theorem abs_decF_le {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν) : |decF s ν| ≤ covF ν := by
  rw [decF, abs_mul, abs_of_nonneg (covF_nonneg hν), dampF, Real.abs_exp]
  exact mul_le_of_le_one_right (covF_nonneg hν) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

/-- For a positive function the form satisfies the inequality of the means. -/
theorem quad_le_half {f h : ℝ → ℝ} (hf : ∀ k < N, |f (nu N k)| ≤ h (nu N k)) (c c' : Fin N → ℝ) : quad f c c' ≤ quad h c c / 2 + quad h c' c' / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [quad_eq, quad_eq, quad_eq, ← mul_div_assoc', ← mul_div_assoc', ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1 := hf k (Finset.mem_range.1 hk)
  have h2 := abs_le.1 h1
  have h0 := (abs_nonneg _).trans h1
  nlinarith [mul_nonneg h0 (sq_nonneg (coefC c k - coefC c' k)), mul_nonneg h0 (sq_nonneg (coefC c k + coefC c' k)),
    mul_nonneg h0 (sq_nonneg (coefS c k - coefS c' k)), mul_nonneg h0 (sq_nonneg (coefS c k + coefS c' k)),
    mul_nonneg (sub_nonneg.2 h2.2) (sq_nonneg (coefC c k + coefC c' k)), mul_nonneg (sub_nonneg.2 h2.2) (sq_nonneg (coefS c k + coefS c' k)),
    mul_nonneg (show 0 ≤ h (nu N k) + f (nu N k) by linarith) (sq_nonneg (coefC c k - coefC c' k)),
    mul_nonneg (show 0 ≤ h (nu N k) + f (nu N k) by linarith) (sq_nonneg (coefS c k - coefS c' k))]

theorem flat_nonneg (s : ℝ) (c c' : Fin N → ℝ) : 0 ≤ flat s c c' := by
  unfold flat; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem flat_le {s : ℝ} (hs : 0 ≤ s) (c c' : Fin N → ℝ) : flat s c c' ≤ Real.exp (-(s * (∑ j, c' j) ^ 2 / N)) := by
  unfold flat; split_ifs
  · refine Real.exp_le_exp.2 ?_
    have := quad_le_half (f := decF s) (h := covF) (fun k hk => abs_decF_le hs (nu_nonneg hk)) c c'
    linarith
  · exact (Real.exp_pos _).le

theorem flat_le_one {s : ℝ} (hs : 0 ≤ s) (c c' : Fin N → ℝ) : flat s c c' ≤ 1 := by
  refine (flat_le hs c c').trans (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
  positivity

end flat

section lattice

variable {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ} (hg : Tuned T errN g)
include hg

/-- The momenta of allowed kicks are equal or well apart. -/
theorem Adm.sep {Q : ℝ} {D n : ℕ} (hD : 0 < D) (hn : (D : ℝ) ≤ sz n) {c c' : Fin (n + 1) → ℝ} (h : Adm Q D n c) (h' : Adm Q D n c') :
    ∑ j, (c' - c) j = 0 ∨ (sz n)⁻¹ ≤ |∑ j, (c' - c) j| := by
  obtain ⟨k, hk⟩ := h.2
  obtain ⟨k', hk'⟩ := h'.2
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have e : ∑ j, (c' - c) j = ((k' - k : ℤ) : ℝ) / D := by
    simp only [Pi.sub_apply]; rw [Finset.sum_sub_distrib, hk, hk']; push_cast; ring
  rw [e]
  rcases eq_or_ne (k' - k) 0 with h0 | h0
  · left; rw [h0]; simp
  · right
    rw [abs_div, abs_of_pos hD']
    have h1 : (1 : ℝ) ≤ |((k' - k : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    calc (sz n)⁻¹ ≤ (D : ℝ)⁻¹ := inv_anti₀ hD' hn
      _ ≤ |((k' - k : ℤ) : ℝ)| / D := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right h1 hD'.le

/-- **The two-point function of the kicks on the lattice is that of the string.** -/
theorem two_pt {L : ℝ} (hL : 0 < L) (t : ℝ≥0) (Q : ℝ) (D : ℕ) (hD : 0 < D) : ∀ᶠ n : ℕ in atTop, ∀ c c' : Fin (n + 1) → ℝ, Adm Q D n c → Adm Q D n c' →
    ‖⟪kick T (n + 1) (g n) c, heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (kick T (n + 1) (g n) c')⟫_ℂ - ((flat (tst hL n t) c c' : ℝ) : ℂ)‖ ≤ 2 * errN n := by
  filter_upwards [heat_kick hg hL t Q D, sz_tendsto.eventually_ge_atTop (2 * √Q), sz_tendsto.eventually_ge_atTop (D : ℝ)] with n h1 h2 h3 c c' hc hc'
  set s : ℝ := (tst hL n t : ℝ)
  have hs : 0 ≤ s := (tst hL n t).2
  have hd := hc'.act_damp hs
  set E : ℂ := ((Real.exp (-quad (costF s) c' c') : ℝ) : ℂ)
  have hE : ‖E‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact quad_nonneg (fun k hk => costF_nonneg hs (nu_nonneg hk)) _
  have hb : ∀ j, |(act (dampF s) c' - c) j| ≤ sz n := fun j => by
    have hj : ∀ {d : Fin (n + 1) → ℝ}, Adm Q D n d → |d j| ≤ √Q := fun {d} hd' =>
      Real.abs_le_sqrt ((Finset.single_le_sum (f := fun i => d i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hd'.sum_sq)
    rw [Pi.sub_apply]
    have := abs_sub (act (dampF s) c' j) (c j)
    linarith [hj hd, hj hc]
  have hm := Adm.sep hg hD h3 hc hd
  have a1 := omg_close T hg hb hm
  have a2 := h1 c' hc'
  have hsum : ∑ j, act (dampF s) c' j = ∑ j, c' j := by rw [sum_act, dampF, mul_zero, neg_zero, Real.exp_zero, one_mul]
  have e1 : ((flat s c c' : ℝ) : ℂ) = E * (if ∑ j, (act (dampF s) c' - c) j = 0 then ((Real.exp (-(quad covF (act (dampF s) c' - c) (act (dampF s) c' - c) / 2)) : ℝ) : ℂ) else 0) := by
    have hiff : ∑ j, (act (dampF s) c' - c) j = 0 ↔ ∑ j, c j = ∑ j, c' j := by
      simp only [Pi.sub_apply]; rw [Finset.sum_sub_distrib, hsum, sub_eq_zero, eq_comm]
    unfold flat
    by_cases h : ∑ j, c j = ∑ j, c' j
    · rw [if_pos h, if_pos (hiff.2 h), ← exponent_eq, Real.exp_add, Complex.ofReal_mul]
    · rw [if_neg h, if_neg fun h' => h (hiff.1 h'), mul_zero, Complex.ofReal_zero]
  have e2 : ⟪kick T (n + 1) (g n) c, heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (kick T (n + 1) (g n) c')⟫_ℂ - ((flat s c c' : ℝ) : ℂ) =
      ⟪kick T (n + 1) (g n) c, heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (kick T (n + 1) (g n) c') - E • kick T (n + 1) (g n) (act (dampF s) c')⟫_ℂ +
        E * (omg T (g n) (act (dampF s) c' - c) - (if ∑ j, (act (dampF s) c' - c) j = 0 then ((Real.exp (-(quad covF (act (dampF s) c' - c) (act (dampF s) c' - c) / 2)) : ℝ) : ℂ) else 0)) := by
    rw [e1, inner_sub_right, inner_smul_right, inner_kick]; ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  have b1 := (norm_inner_le_norm (𝕜 := ℂ) (kick T (n + 1) (g n) c) (heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (kick T (n + 1) (g n) c') - E • kick T (n + 1) (g n) (act (dampF s) c')))
  rw [norm_kick, one_mul] at b1
  have b2 : ‖E * (omg T (g n) (act (dampF s) c' - c) - (if ∑ j, (act (dampF s) c' - c) j = 0 then ((Real.exp (-(quad covF (act (dampF s) c' - c) (act (dampF s) c' - c) / 2)) : ℝ) : ℂ) else 0))‖ ≤ errN n := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hE).trans a1
  linarith [b1.trans a2]

/-- Combinations of kicks: matrix elements of an operator from those of the kicks. -/
theorem comb_inner_le {n : ℕ} {P P' : (Fin (n + 1) → ℝ) → Prop} {B B' M : ℝ} {x y : HN (n + 1)} (hx : InComb T (g n) P B x) (hy : InComb T (g n) P' B' y) (hM : 0 ≤ M)
    (Λ : HN (n + 1) → HN (n + 1) → ℂ) (h1 : ∀ (ι : Type) [Fintype ι] (β : ι → ℂ) (u : ι → HN (n + 1)) (v : HN (n + 1)), Λ (∑ j, β j • u j) v = ∑ j, conj (β j) * Λ (u j) v)
    (h2 : ∀ (ι : Type) [Fintype ι] (β : ι → ℂ) (u : HN (n + 1)) (v : ι → HN (n + 1)), Λ u (∑ j, β j • v j) = ∑ j, β j * Λ u (v j))
    (h : ∀ c c', P c → P' c' → ‖Λ (kick T (n + 1) (g n) c) (kick T (n + 1) (g n) c')‖ ≤ M) : ‖Λ x y‖ ≤ B * B' * M := by
  obtain ⟨ι, i, β, c, a1, a2, rfl⟩ := hx
  obtain ⟨ι', i', β', c', b1, b2, rfl⟩ := hy
  rw [h1]
  have hB' : 0 ≤ B' := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans b2
  have k : ∀ j ∈ (Finset.univ : Finset ι), ‖conj (β j) * Λ (kick T (n + 1) (g n) (c j)) (∑ l, β' l • kick T (n + 1) (g n) (c' l))‖ ≤ ‖β j‖ * (B' * M) := fun j _ => by
    rw [norm_mul, RCLike.norm_conj, h2]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    refine (Finset.sum_le_sum fun l _ => ?_).trans (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm) (mul_le_mul_of_nonneg_right b2 hM))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h _ _ (a1 j) (b1 l)) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum k).trans ?_)
  rw [← Finset.sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right a2 (by positivity)

/-! ## 2. The bound in time -/

/-- A kick is moved little by a short evolution. -/
theorem kick_time {L : ℝ} (hL : 0 < L) (Q : ℝ) (D : ℕ) (hD : 0 < D) (t : ℝ≥0) : ∀ᶠ n : ℕ in atTop, ∀ c : Fin (n + 1) → ℝ, Adm Q D n c →
    ‖heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (kick T (n + 1) (g n) c) - kick T (n + 1) (g n) c‖ ^ 2 ≤ 2 * (t * Q / (2 * L)) + 4 * errN n := by
  filter_upwards [two_pt hg hL t Q D hD] with n h1 c hc
  set U := heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t
  set ψ := kick T (n + 1) (g n) c
  set s : ℝ := (tst hL n t : ℝ) with hs'
  have hs : 0 ≤ s := (tst hL n t).2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : ‖U ψ - ψ‖ ^ 2 ≤ 2 - 2 * (⟪ψ, U ψ⟫_ℂ).re := by
    have h := @norm_sub_sq ℂ _ _ _ _ ψ (U ψ)
    rw [norm_sub_rev, h, norm_kick]
    have h3 : ‖U ψ‖ ≤ 1 := (norm_heat_le _ _ _ _ _ _).trans (norm_kick T (g n) c).le
    show 1 ^ 2 - 2 * (⟪ψ, U ψ⟫_ℂ).re + ‖U ψ‖ ^ 2 ≤ _
    have := pow_le_one₀ (n := 2) (norm_nonneg _) h3
    linarith
  have h2 := (Complex.abs_re_le_norm _).trans (h1 c c hc hc)
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  -- the string's two-point function is at least `1 − s|c|²`
  have h3 : 1 - s * ∑ j, c j ^ 2 ≤ flat s c c := by
    rw [flat, if_pos rfl]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have k1 : quad covF c c - quad (decF s) c c + s * ((∑ j, c j) ^ 2 / ((n + 1 : ℕ) : ℝ)) ≤ s * ∑ j, c j ^ 2 := by
      have e1 : ∑ j, c j ^ 2 = quad (fun _ => 1) c c := by rw [quad_one]; exact Finset.sum_congr rfl fun j _ => sq _
      have e2 : quad covF c c - quad (decF s) c c + s * ((∑ j, c j) ^ 2 / ((n + 1 : ℕ) : ℝ)) =
          quad (fun ν => (covF ν + -1 * decF s ν) + s * (if ν = 0 then 1 else 0)) c c := by
        rw [quad_add_fun, quad_add_fun, quad_mul_const, quad_mul_const, quad_delta]; ring
      rw [e2, e1, ← quad_mul_const]
      refine quad_mono (fun k hk => ?_) c
      have hν := nu_nonneg hk
      show covF (nu (n + 1) k) + -1 * decF s (nu (n + 1) k) + s * (if nu (n + 1) k = 0 then 1 else 0) ≤ s * 1
      rcases eq_or_lt_of_le hν with h | h
      · rw [← h, if_pos rfl, decF, covF_zero]; simp
      · rw [if_neg h.ne', decF, covF, if_neg h.ne', dampF]
        have k2 := Real.add_one_le_exp (-(2 * s * nu (n + 1) k))
        have k3 : 1 / (2 * nu (n + 1) k) * (1 - Real.exp (-(2 * s * nu (n + 1) k))) ≤ 1 / (2 * nu (n + 1) k) * (2 * s * nu (n + 1) k) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have k4 : 1 / (2 * nu (n + 1) k) * (2 * s * nu (n + 1) k) = s := by field_simp
        nlinarith
    have k5 : s * (∑ j, c j) ^ 2 / ((n + 1 : ℕ) : ℝ) = s * ((∑ j, c j) ^ 2 / ((n + 1 : ℕ) : ℝ)) := by ring
    rw [k5]
    linarith
  have h4 : s * ∑ j, c j ^ 2 ≤ t * Q / (2 * L) := by
    have := mul_le_mul_of_nonneg_left hc.1 (show 0 ≤ (t : ℝ) / (2 * L) by positivity)
    rw [hs', tst_coe]
    calc (t : ℝ) * (((n : ℝ) + 1) / (2 * L)) * ∑ j, c j ^ 2 = t / (2 * L) * (((n : ℝ) + 1) * ∑ j, c j ^ 2) := by ring
      _ ≤ t / (2 * L) * Q := this
      _ = t * Q / (2 * L) := by ring
  have h5 := (abs_le.1 h2).1
  linarith

omit hg in
/-- A bound for all large `n`, and one for each `n`, give one for all. -/
theorem uniform_of_eventually {p : ℕ → ℝ≥0 → Prop} (hm : ∀ n s t, s ≤ t → p n t → p n s) (h1 : ∀ n, ∃ δ : ℝ≥0, 0 < δ ∧ p n δ) (h2 : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n in atTop, p n δ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n, p n δ := by
  obtain ⟨δ, hδ, h2⟩ := h2
  obtain ⟨n₀, h2⟩ := eventually_atTop.1 h2
  have key : ∀ m : ℕ, ∃ δ' : ℝ≥0, 0 < δ' ∧ δ' ≤ δ ∧ ∀ n < m, p n δ' := fun m => by
    induction m with
    | zero => exact ⟨δ, hδ, le_rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ m ih =>
      obtain ⟨a, ha, hle, h⟩ := ih
      obtain ⟨b, hb, h'⟩ := h1 m
      refine ⟨min a b, lt_min ha hb, (min_le_left _ _).trans hle, fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h3 | h3
      · exact hm n _ _ (min_le_left _ _) (h n h3)
      · subst h3; exact hm n _ _ (min_le_right _ _) h'
  obtain ⟨a, ha, hle, h⟩ := key n₀
  exact ⟨a, ha, fun n => (lt_or_ge n n₀).elim (h n) fun hn => hm n _ _ hle (h2 n hn)⟩

/-- **A word is moved little by a short evolution, for all large `n`.** -/
theorem word_time {L : ℝ} (hL : 0 < L) {x : ∀ n, HN (n + 1)} (hx : FinApprox T g x) (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ‖heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) δ (x n) - x n‖ ≤ η := by
  obtain ⟨Q, B, D, hQ, hB, hD, h1⟩ := hx (η / 4) (by positivity)
  set ε := η / (2 * (B + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hpos : 0 < ε ^ 2 / 2 * (L / (Q + 1)) := by positivity
  refine ⟨⟨ε ^ 2 / 2 * (L / (Q + 1)), hpos.le⟩, hpos, ?_⟩
  set δ : ℝ≥0 := ⟨ε ^ 2 / 2 * (L / (Q + 1)), hpos.le⟩
  have h2 : Tendsto (fun n => 4 * errN n) atTop (𝓝 (4 * 0)) := errN_tendsto.const_mul 4
  rw [mul_zero] at h2
  filter_upwards [h1, kick_time hg hL Q D hD δ, h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 2 by positivity))] with n ⟨y, ⟨ι, i, β, c, c1, c2, c3⟩, hy⟩ h3 h4
  set U := heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) δ
  have k1 : ∀ j, ‖U (kick T (n + 1) (g n) (c j)) - kick T (n + 1) (g n) (c j)‖ ≤ ε := fun j => by
    refine le_of_sq_le_sq ((h3 (c j) (c1 j)).trans ?_) hε0.le
    have k2 : 2 * ((δ : ℝ) * Q / (2 * L)) ≤ ε ^ 2 / 2 := by
      show 2 * (ε ^ 2 / 2 * (L / (Q + 1)) * Q / (2 * L)) ≤ _
      have : 2 * (ε ^ 2 / 2 * (L / (Q + 1)) * Q / (2 * L)) = ε ^ 2 / 2 * (Q / (Q + 1)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    linarith
  have k3 : ‖U y - y‖ ≤ B * ε := by
    have e : U y - y = ∑ j, β j • (U (kick T (n + 1) (g n) (c j)) - kick T (n + 1) (g n) (c j)) := by
      rw [c3, map_sum]; simp only [map_smul, smul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm) (mul_le_mul_of_nonneg_right c2 hε0.le)))
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (k1 j) (norm_nonneg _)
  have k4 : B * ε ≤ η / 2 := by
    rw [hε]
    have : B * (η / (2 * (B + 1))) = η / 2 * (B / (B + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have e : U (x n) - x n = U (x n - y) + (U y - y) - (x n - y) := by rw [map_sub]; abel
  rw [e]
  have a1 : ‖U (x n - y)‖ ≤ η / 4 := (norm_heat_le _ _ _ _ _ _).trans hy
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (U (x n - y)) (U y - y)
  linarith

omit hg in
/-- The change by the evolution grows with the time. -/
theorem heat_sub_mono {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (b : ℝ≥0) {s t : ℝ≥0} (h : s ≤ t) (x : HN (n + 1)) :
    ‖heat T (n + 1) hε b s x - x‖ ≤ ‖heat T (n + 1) hε b t x - x‖ := by
  have key : ∀ (r : ℝ≥0) (k : ℕ), ‖⟪eigB T (n + 1) hε k, heat T (n + 1) hε b r x - x⟫_ℂ‖ ^ 2 =
      (1 - Real.exp (-(r * b * (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε)))) ^ 2 * ‖⟪eigB T (n + 1) hε k, x⟫_ℂ‖ ^ 2 := fun r k => by
    rw [inner_sub_right, inner_eigB_heat, ← sub_one_mul, norm_mul, mul_pow, decay, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  refine hasSum_le (fun k => ?_) (hasSum_sq (eigB T (n + 1) hε) (heat T (n + 1) hε b s x - x)) (hasSum_sq (eigB T (n + 1) hε) (heat T (n + 1) hε b t x - x))
  rw [key, key]
  have h0 : 0 ≤ lamN T (n + 1) k ε - lamN T (n + 1) 0 ε := sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k))
  have h1 : (s : ℝ) ≤ t := h
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) ?_ 2) (sq_nonneg _)
  refine sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) 1
  gcongr

/-- **The first bound of `ContinuumCore`.** -/
theorem uniformTime {L : ℝ} (hL : 0 < L) : UniformTime T g (insA g) L := fun w η hη => by
  have hle : ∀ (n : ℕ) (t : ℝ≥0), ‖latK T L g (insA g) n w (Letter.evolve t :: w) - latK T L g (insA g) n w w‖ ≤
      ‖heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (word T L g (insA g) n w) - word T L g (insA g) n w‖ := fun n t => by
    have e : latK T L g (insA g) n w (Letter.evolve t :: w) - latK T L g (insA g) n w w =
        ⟪word T L g (insA g) n w, heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (word T L g (insA g) n w) - word T L g (insA g) n w⟫_ℂ := by
      rw [inner_sub_right]; rfl
    rw [e]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_word_le T L g (insA g) n w))
  obtain ⟨δ, hδ, h⟩ := uniform_of_eventually (p := fun n δ => ∀ t : ℝ≥0, t ≤ δ → ‖latK T L g (insA g) n w (Letter.evolve t :: w) - latK T L g (insA g) n w w‖ ≤ η)
    (fun n s t hst h r hr => h r (hr.trans hst)) (fun n => by
      have h := (Metric.tendsto_nhds.1 (lat_time_continuous T g (insA g) (L := L) n w)) η hη
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
      refine ⟨⟨δ / 2, (half_pos hδ).le⟩, half_pos hδ, fun t ht => ?_⟩
      have ht' : (t : ℝ) ≤ δ / 2 := ht
      have h1 := h (y := t) (by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]; exact ht'.trans_lt (half_lt_self hδ))
      rw [dist_eq_norm] at h1; exact h1.le) (by
      obtain ⟨δ, hδ, h⟩ := word_time hg hL (finApprox_word hg hL w) η hη
      exact ⟨δ, hδ, h.mono fun n hn t ht => (hle n t).trans ((heat_sub_mono (epsL_nonneg g n) _ ht _).trans hn)⟩)
  exact ⟨δ, hδ, h⟩

/-! ## 3. The bound in the test function -/

/-- **The second bound of `ContinuumCore`.** -/
theorem uniformField {L : ℝ} (hL : 0 < L) : UniformField T g (insA g) L := by
  rw [uniformField_iff_vacuum]
  intro v η hη
  obtain ⟨C, hC, h1⟩ := vop_size hg
  -- finitely many small lattices
  have key : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n < m, ∀ h : Test L, Test.Small 0 δ h → ‖latK T L g (insA g) n [] [Letter.weyl v h] - 1‖ ≤ η := fun m => by
    induction m with
    | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ m ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      have hp : 0 < L * (‖(insA g m v).1‖ + 1) := by positivity
      refine ⟨min δ (η / (L * (‖(insA g m v).1‖ + 1))), lt_min hδ (by positivity), fun n hn h' hh => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h3 | h3
      · exact h n h3 h' fun j hj x => (hh j hj x).trans (min_le_left _ _)
      · subst h3
        have h4 := latK_field_sub_le T g (insA g) hL.le n v h' (δ := η / (L * (‖(insA g n v).1‖ + 1))) (fun x => by
          simpa using (hh 0 le_rfl x).trans (min_le_right _ _)) [] []
        rw [(latK_axioms T L g (insA g) n).normalised] at h4
        refine h4.trans ?_
        have h5 : L * (η / (L * (‖(insA g n v).1‖ + 1))) * ‖(insA g n v).1‖ = η * (‖(insA g n v).1‖ / (‖(insA g n v).1‖ + 1)) := by field_simp
        rw [h5]
        exact mul_le_of_le_one_right hη.le (div_le_one_of_le₀ (by linarith) (by positivity))
  obtain ⟨δ, hδ, h2⟩ := key (v + 1)
  refine ⟨0, min δ (η / (C * L)), lt_min hδ (by positivity), fun n h hh => ?_⟩
  rcases lt_or_ge n (v + 1) with hn | hn
  · exact h2 n hn h fun j hj x => (hh j hj x).trans (min_le_left _ _)
  · have hb : ∀ x, |h.1 x| ≤ η / (C * L) := fun x => by simpa using (hh 0 le_rfl x).trans (min_le_right _ _)
    have h3 := h1 v n _ (wgt L n h) hn (wb_wgt hL hb n)
    have e : latK T L g (insA g) n [] [Letter.weyl v h] - 1 = ⟪Om T g n, phaseOp (smear L (insA g) n v h) (Om T g n) - Om T g n⟫_ℂ := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, norm_vac]; simp [latK, word]; rfl
    rw [e]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_vac, one_mul]
    have h4 := phase_sub_le (smear L (insA g) n v h) 0 (x := Om T g n) (o := Om T g n) (d := vop (g n) (pv v) pt (wgt L n h) (Om T g n)) (ae_of_all _ fun _ => le_rfl) (by
      filter_upwards [vop_ae (g n) (pv v) pt (wgt L n h) (Om T g n), smear_eq_vtx L (g := g) n v h] with z e1 e2
      rw [e1, e2]; simp)
    rw [phaseOp_zero] at h4
    refine h4.trans (h3.trans (le_of_eq ?_))
    field_simp

/-! ## 4. One vacuum -/

/-- The two-point function factorises at large times, uniformly in the number of points. -/
theorem flat_cluster {L : ℝ} (hL : 0 < L) (Q : ℝ) (D : ℕ) (hQ : 0 ≤ Q) (hD : 0 < D) (η : ℝ) (hη : 0 < η) : ∀ᶠ t : ℝ≥0 in atTop, ∀ (n : ℕ) (c c' : Fin (n + 1) → ℝ),
    Adm Q D n c → Adm Q D n c' → |flat (tst hL n t) c c' - flat 0 c 0 * flat 0 0 c'| ≤ η := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : Tendsto (fun t : ℝ≥0 => Real.exp (-((t : ℝ) * (1 / (2 * L * D ^ 2))))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_mul_const (by positivity) ?_)
    exact NNReal.tendsto_coe_atTop.2 tendsto_id
  have h2 : Tendsto (fun t : ℝ≥0 => Q * Real.exp (-((t : ℝ) * (4 / L)))) atTop (𝓝 (Q * 0)) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_mul_const (by positivity) ?_)).const_mul Q
    exact NNReal.tendsto_coe_atTop.2 tendsto_id
  rw [mul_zero] at h2
  filter_upwards [h1.eventually (gt_mem_nhds hη), h2.eventually (gt_mem_nhds hη)] with t k1 k2 n c c' hc hc'
  set s : ℝ := (tst hL n t : ℝ) with hsd
  have hs : 0 ≤ s := (tst hL n t).2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have z1 : quad covF (0 : Fin (n + 1) → ℝ) 0 = 0 := by simp [quad]
  have z2 : ∀ f (d : Fin (n + 1) → ℝ), quad f (0 : Fin (n + 1) → ℝ) d = 0 := fun f d => by simp [quad]
  have z3 : ∀ f (d : Fin (n + 1) → ℝ), quad f d (0 : Fin (n + 1) → ℝ) = 0 := fun f d => by rw [quad_symm]; exact z2 f d
  by_cases h0 : ∑ j, c' j = 0
  · by_cases h0' : ∑ j, c j = 0
    · -- no momentum: the string's oscillations
      have e1 : flat s c c' = Real.exp (-(quad covF c c / 2 + quad covF c' c' / 2) + quad (decF s) c c') := by
        rw [flat, if_pos (h0'.trans h0.symm), h0]; congr 1; ring
      have e2 : flat 0 c 0 * flat 0 0 c' = Real.exp (-(quad covF c c / 2 + quad covF c' c' / 2)) := by
        rw [flat, flat, if_pos (by simp [h0']), if_pos (by simp [h0]), ← Real.exp_add, z1, z2, z3, h0]; congr 1; simp; ring
      have hB : 0 ≤ Real.exp (-((t : ℝ) * (4 / L))) * (((n : ℝ) + 1) / 8) := by positivity
      have h3 := abs_quad_le_of_sum (f := decF s) h0' hB (fun k hk hk' => by
        have h4 := nu_ge hk hk'
        have h5 : 0 < nu (n + 1) k := lt_of_lt_of_le (four_div_pos (N := n + 1)) h4
        push_cast at h4
        rw [decF, covF, if_neg h5.ne', dampF, abs_of_nonneg (by positivity), mul_comm]
        refine mul_le_mul (Real.exp_le_exp.2 (neg_le_neg ?_)) ?_ (by positivity) (Real.exp_pos _).le
        · rw [hsd, tst_coe]
          have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * ((t : ℝ) * (((n : ℝ) + 1) / (2 * L))) by positivity)
          refine le_trans (le_of_eq ?_) h6
          field_simp
        · rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          rw [div_le_iff₀ hn] at h4
          linarith) c'
      have h4 : Real.exp (-((t : ℝ) * (4 / L))) * (((n : ℝ) + 1) / 8) * (√(∑ i, c i ^ 2) * √(∑ i, c' i ^ 2)) ≤ Q * Real.exp (-((t : ℝ) * (4 / L))) := by
        have a1 : √(∑ i, c i ^ 2) * √(∑ i, c' i ^ 2) ≤ Q / ((n : ℝ) + 1) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [sq]
          exact mul_le_mul ((le_div_iff₀' hn).2 hc.1) ((le_div_iff₀' hn).2 hc'.1) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have a2 := mul_le_mul_of_nonneg_left a1 hB
        refine a2.trans ?_
        have : Real.exp (-((t : ℝ) * (4 / L))) * (((n : ℝ) + 1) / 8) * (Q / ((n : ℝ) + 1)) = Q * Real.exp (-((t : ℝ) * (4 / L))) / 8 := by field_simp
        rw [this]
        have : 0 ≤ Q * Real.exp (-((t : ℝ) * (4 / L))) := by positivity
        linarith
      rw [e1, e2]
      have h5 := (h3.trans h4).trans k2.le
      have h6 := abs_le.1 (h3.trans h4)
      set a := quad covF c c / 2 + quad covF c' c' / 2
      have h7 : quad (decF s) c c' ≤ a := quad_le_half (f := decF s) (h := covF) (fun k hk => abs_decF_le hs (nu_nonneg hk)) c c'
      have ha : 0 ≤ a := by
        have := quad_nonneg (f := covF) (fun k hk => covF_nonneg (nu_nonneg hk)) c
        have := quad_nonneg (f := covF) (fun k hk => covF_nonneg (nu_nonneg hk)) c'
        positivity
      have h8 := abs_exp_neg_sub_le (a := a - quad (decF s) c c') (b := a) (by linarith) ha
      rw [show -(a - quad (decF s) c c') = -a + quad (decF s) c c' by ring, show a - quad (decF s) c c' - a = -quad (decF s) c c' by ring, abs_neg] at h8
      exact h8.trans h5
    · have e1 : flat s c c' = 0 := by rw [flat, if_neg fun h => h0' (h.trans h0)]
      have e2 : flat 0 c 0 = 0 := by rw [flat, if_neg fun h => h0' (by simpa using h)]
      rw [e1, e2]; simpa using hη.le
  · have e2 : flat 0 0 c' = 0 := by rw [flat, if_neg fun h => h0 (by simpa using h.symm)]
    rw [e2, mul_zero, sub_zero, abs_of_nonneg (flat_nonneg _ _ _)]
    refine (flat_le hs c c').trans (le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) k1.le)
    obtain ⟨k, hk⟩ := hc'.2
    have hk0 : k ≠ 0 := fun h => h0 (by rw [hk, h]; simp)
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Int.one_le_abs hk0 |>.trans (by nlinarith [abs_nonneg k, sq_abs k, Int.one_le_abs hk0]) 
    rw [hk, hsd, tst_coe]
    have e : (t : ℝ) * (((n : ℝ) + 1) / (2 * L)) * ((k : ℝ) / D) ^ 2 / ((n + 1 : ℕ) : ℝ) = t * (1 / (2 * L * D ^ 2)) * (k : ℝ) ^ 2 := by
      push_cast; field_simp
    rw [e]
    exact le_mul_of_one_le_right (by positivity) h1

/-- **Every limit has one vacuum.** -/
theorem clustering {L : ℝ} (hL : 0 < L) {p : ℕ → ℕ} (hp : StrictMono p) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g (insA g) p K) : Clustering K := fun w w' => by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨Q, B, D, hQ, hB, hD, h1⟩ := finApprox_word hg hL w (min 1 (η / 32)) (by positivity)
  obtain ⟨Q', B', D', hQ', hB', hD', h1'⟩ := finApprox_word hg hL w' (min 1 (η / 32)) (by positivity)
  have hη' : 0 < η / (32 * (B * B' + 1)) := by positivity
  filter_upwards [flat_cluster hg hL (max Q Q') (D * D') (hQ.trans (le_max_left _ _)) (Nat.mul_pos hD hD') _ hη'] with t ht
  have h2 : Tendsto (fun n => 6 * B * B' * errN n) atTop (𝓝 (6 * B * B' * 0)) := errN_tendsto.const_mul _
  rw [mul_zero] at h2
  -- the bound on the lattice
  have key : ∀ᶠ n : ℕ in atTop, ‖latK T L g (insA g) n w (Letter.evolve t :: w') - latK T L g (insA g) n w [] * latK T L g (insA g) n [] w'‖ ≤ η / 2 := by
    filter_upwards [h1, h1', two_pt hg hL t (max Q Q') (D * D') (Nat.mul_pos hD hD'), two_pt hg hL 0 (max Q Q') (D * D') (Nat.mul_pos hD hD'),
      h2.eventually (gt_mem_nhds (show (0 : ℝ) < η / 32 by positivity))] with n ⟨y, hy, hxy⟩ ⟨y', hy', hxy'⟩ k1 k2 k3
    set x := word T L g (insA g) n w
    set x' := word T L g (insA g) n w'
    set U := heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t
    set Λ : HN (n + 1) → HN (n + 1) → ℂ := fun u v => ⟪u, U v⟫_ℂ - ⟪u, Om T g n⟫_ℂ * ⟪Om T g n, v⟫_ℂ with hΛ
    have hO : ‖Om T g n‖ = 1 := norm_vac _ _ _
    have b0 : ∀ u v, ‖Λ u v‖ ≤ 2 * (‖u‖ * ‖v‖) := fun u v => by
      have c1 : ‖⟪u, U v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_heat_le _ _ _ _ _ _) (norm_nonneg _))
      have c2 : ‖⟪u, Om T g n⟫_ℂ * ⟪Om T g n, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
        rw [norm_mul]
        have d1 := norm_inner_le_norm (𝕜 := ℂ) u (Om T g n)
        have d2 := norm_inner_le_norm (𝕜 := ℂ) (Om T g n) v
        rw [hO] at d1 d2; rw [mul_one] at d1; rw [one_mul] at d2
        exact mul_le_mul d1 d2 (norm_nonneg _) (norm_nonneg _)
      have := norm_sub_le ⟪u, U v⟫_ℂ (⟪u, Om T g n⟫_ℂ * ⟪Om T g n, v⟫_ℂ)
      show ‖⟪u, U v⟫_ℂ - _‖ ≤ _
      linarith
    have hx1 : ‖x‖ ≤ 1 := norm_word_le T L g (insA g) n w
    have hx1' : ‖x'‖ ≤ 1 := norm_word_le T L g (insA g) n w'
    have e1 : (min 1 (η / 32) : ℝ) ≤ 1 := min_le_left _ _
    have e2 : (min 1 (η / 32) : ℝ) ≤ η / 32 := min_le_right _ _
    have hy1 : ‖y‖ ≤ 2 := by
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this; linarith
    have a1 : ‖Λ (x - y) x'‖ ≤ 2 * (η / 32) := (b0 _ _).trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul (hxy.trans e2) hx1' (norm_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))) (by norm_num))
    have a2 : ‖Λ y (x' - y')‖ ≤ 4 * (η / 32) := (b0 _ _).trans (by
      have := mul_le_mul hy1 (hxy'.trans e2) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      linarith)
    have hP : ∀ c : Fin (n + 1) → ℝ, Adm Q D n c → Adm (max Q Q') (D * D') n c := fun c hc => (hc.mul hD').mono (le_max_left _ _)
    have hP' : ∀ c : Fin (n + 1) → ℝ, Adm Q' D' n c → Adm (max Q Q') (D * D') n c := fun c hc => by
      rw [mul_comm]; exact (hc.mul hD).mono (le_max_right _ _)
    have hA0 : Adm (max Q Q') (D * D') n (0 : Fin (n + 1) → ℝ) := ⟨by simp [hQ], 0, by simp⟩
    have a3 : ‖Λ y y'‖ ≤ B * B' * (η / (32 * (B * B' + 1)) + 6 * errN n) := by
      refine comb_inner_le hg (hy.mono hP le_rfl) (hy'.mono hP' le_rfl) (by have := errN_pos n; positivity) Λ (fun ι _ β u v => ?_) (fun ι _ β u v => ?_) fun c c' hc hc' => ?_
      · simp only [hΛ, sum_inner, inner_smul_left, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp only [hΛ, map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      · have m1 := k1 c c' hc hc'
        have t0 : ((tst hL n 0 : ℝ≥0) : ℝ) = 0 := by rw [tst_coe]; simp
        have m2 := k2 c 0 hc hA0
        have m3 := k2 0 c' hA0 hc'
        rw [heat_zero, kick_zero, t0] at m2
        rw [heat_zero, kick_zero, t0] at m3
        have m4 := ht n c c' hc hc'
        have r1 : ‖⟪kick T (n + 1) (g n) c, Om T g n⟫_ℂ * ⟪Om T g n, kick T (n + 1) (g n) c'⟫_ℂ - ((flat 0 c 0 * flat 0 0 c' : ℝ) : ℂ)‖ ≤ 4 * errN n := by
          have q1 : ⟪kick T (n + 1) (g n) c, Om T g n⟫_ℂ * ⟪Om T g n, kick T (n + 1) (g n) c'⟫_ℂ - ((flat 0 c 0 * flat 0 0 c' : ℝ) : ℂ) =
              (⟪kick T (n + 1) (g n) c, Om T g n⟫_ℂ - ((flat 0 c 0 : ℝ) : ℂ)) * ⟪Om T g n, kick T (n + 1) (g n) c'⟫_ℂ +
                ((flat 0 c 0 : ℝ) : ℂ) * (⟪Om T g n, kick T (n + 1) (g n) c'⟫_ℂ - ((flat 0 0 c' : ℝ) : ℂ)) := by push_cast; ring
          have q2 : ‖⟪Om T g n, kick T (n + 1) (g n) c'⟫_ℂ‖ ≤ 1 := norm_omg_le T (g n) c'
          have q3 : ‖((flat 0 c 0 : ℝ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (flat_nonneg _ _ _)]; exact flat_le_one le_rfl _ _
          rw [q1]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have q4 := (mul_le_of_le_one_right (norm_nonneg _) q2).trans m2
          have q5 := (mul_le_of_le_one_left (norm_nonneg _) q3).trans m3
          linarith
        have r2 : ‖((flat (tst hL n t) c c' : ℝ) : ℂ) - ((flat 0 c 0 * flat 0 0 c' : ℝ) : ℂ)‖ ≤ η / (32 * (B * B' + 1)) := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact m4
        have e : Λ (kick T (n + 1) (g n) c) (kick T (n + 1) (g n) c') =
            (⟪kick T (n + 1) (g n) c, U (kick T (n + 1) (g n) c')⟫_ℂ - ((flat (tst hL n t) c c' : ℝ) : ℂ)) +
              (((flat (tst hL n t) c c' : ℝ) : ℂ) - ((flat 0 c 0 * flat 0 0 c' : ℝ) : ℂ)) -
              (⟪kick T (n + 1) (g n) c, Om T g n⟫_ℂ * ⟪Om T g n, kick T (n + 1) (g n) c'⟫_ℂ - ((flat 0 c 0 * flat 0 0 c' : ℝ) : ℂ)) := by
          simp only [hΛ]; ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have := norm_add_le (⟪kick T (n + 1) (g n) c, U (kick T (n + 1) (g n) c')⟫_ℂ - ((flat (tst hL n t) c c' : ℝ) : ℂ))
          (((flat (tst hL n t) c c' : ℝ) : ℂ) - ((flat 0 c 0 * flat 0 0 c' : ℝ) : ℂ))
        linarith
    have a4 : B * B' * (η / (32 * (B * B' + 1)) + 6 * errN n) ≤ 2 * (η / 32) := by
      have hBB : 0 ≤ B * B' := mul_nonneg hB hB'
      have q1 : B * B' * (η / (32 * (B * B' + 1))) ≤ η / 32 := by
        have : B * B' * (η / (32 * (B * B' + 1))) = η / 32 * (B * B' / (B * B' + 1)) := by field_simp
        rw [this]
        exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
      rw [mul_add]
      have q2 : B * B' * (6 * errN n) = 6 * B * B' * errN n := by ring
      rw [q2]; linarith
    have e : latK T L g (insA g) n w (Letter.evolve t :: w') - latK T L g (insA g) n w [] * latK T L g (insA g) n [] w' = Λ (x - y) x' + Λ y (x' - y') + Λ y y' := by
      have : latK T L g (insA g) n w (Letter.evolve t :: w') - latK T L g (insA g) n w [] * latK T L g (insA g) n [] w' = Λ x x' := rfl
      rw [this]
      simp only [hΛ, map_sub, inner_sub_left, inner_sub_right]; ring
    rw [e]
    refine norm_add₃_le.trans ?_
    linarith
  have h3 : Tendsto (fun k => latK T L g (insA g) (p k) w (Letter.evolve t :: w') - latK T L g (insA g) (p k) w [] * latK T L g (insA g) (p k) [] w') atTop
      (𝓝 (K w (Letter.evolve t :: w') - K w [] * K [] w')) := (hK _ _).sub ((hK _ _).mul (hK _ _))
  have h4 := le_of_tendsto h3.norm (hp.tendsto_atTop.eventually key)
  rw [dist_eq_norm]
  linarith

end lattice

end RH.GravityLaw.FreeString
