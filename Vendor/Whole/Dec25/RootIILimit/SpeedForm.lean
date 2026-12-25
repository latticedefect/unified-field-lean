import Vendor.Whole.Dec25.RootIILimit.TimesForm

/-!
# The velocity of an insertion is of the size of the root of the energy, and the energy while the coupling changes

Nothing here speaks of gravity: the statements hold for any `Y : Root.Sys Q H`.

* `chord`: a sequence `f ≥ 0` with `f(j+2) + f(j) ≤ 2 f(j+1) + 2c` cannot fall faster at the start than `f(0)/k + c(k − 1)`, for any `k ≥ 1`.
* **`comm_le_root`**: under the hypotheses of `comm_le` (`TimesForm.lean`), for every `k ≥ 1` the matrix element of the commutator is at most
  `(en u + en v)/k + γ (k + 2)(‖u‖² + ‖v‖²)`. `comm_le` has no `k`. With `k` of the size `√(en/γ)` this is a multiple of `√(γ · en) + γ`: an insertion with a small `γ` moves slowly
  even in a state with much energy. The proof applies the hypothesis of `comm_le` along the powers of the unitary operator.
* `gronwall_sym`: `|E'| ≤ Λ E` on an interval gives `E(t) ≤ e^{Λ|t − s|} E(s)` in both directions of the time.
* **`Sys.exists_form_log`**: where `|ε'| ≤ Λ ε`, the whole form `⟪q, (1 + ε(t) B) q⟫` (nothing subtracted) grows along the evolution by at most `e^{Λ|t − s|}`, forward and
  backward. `BilliardForm.Sys.exists_form_all` has the factor `e^{cε(t)}(1 + cε(s))`, which is of no use when the coupling is large; here the size of the coupling does not enter.

Used by name: `polar`, `en`, `hop`, `hop_symm`, `weak_tendsto` (`TimesForm.lean`), `energy_deriv`, `Sys.energy`, `tail` (`Root/Galerkin.lean`), `lim_spec`, `sol_solves`
(`Root/Propagator.lean`), `Sys.exists_form` (`FlowUnique.lean`). The passage to the limit in `exists_form_log` is that of `energy_frozen`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys

open scoped Topology InnerProductSpace ComplexConjugate

universe w

/-! ## 1. Sequences with a bounded second difference -/

/-- A nonnegative sequence whose second difference is at most `2c` cannot fall fast at the start. -/
theorem chord {f : ℕ → ℝ} {c : ℝ} (h0 : ∀ j, 0 ≤ f j) (h : ∀ j, f (j + 2) + f j ≤ 2 * f (j + 1) + 2 * c) {k : ℕ} (hk : 1 ≤ k) :
    f 0 - f 1 ≤ f 0 / k + c * (k - 1) := by
  have h1 : ∀ j : ℕ, f (j + 1) - f j ≤ f 1 - f 0 + 2 * c * j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => have := h j; push_cast; linarith
  have h2 : ∀ j : ℕ, f j ≤ f 0 + j * (f 1 - f 0) + c * (j * (j - 1)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => have := h1 j; push_cast; linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 := (h0 k).trans (h2 k)
  have h4 : (f 0 - f 1) * k ≤ (f 0 / k + c * (k - 1)) * k := by
    rw [add_mul, div_mul_cancel₀ _ hk0.ne']; linarith
  exact le_of_mul_le_mul_right h4 hk0

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-! ## 2. The commutator -/

section comm

variable {W : H ≃ₗᵢ[ℂ] H} {m m' : Q →L[ℂ] Q} (hm : ∀ q, Y.j.emb (m q) = W (Y.j.emb q)) (hm' : ∀ q, Y.j.emb (m' q) = W.symm (Y.j.emb q))
include hm hm'

/-- One direction: the energy cannot fall fast under the unitary operator. -/
theorem en_fall {t γ : ℝ} (hpos : ∀ q, 0 ≤ en Y t q) (hW : ∀ q, en Y t (m q) + en Y t (m' q) ≤ 2 * en Y t q + 2 * γ * ‖Y.j.emb q‖ ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (q : Q) : en Y t q - en Y t (m q) ≤ en Y t q / k + γ * ‖Y.j.emb q‖ ^ 2 * (k - 1) := by
  have hmm : ∀ x, m' (m x) = x := fun x => Y.j.inj (by rw [hm', hm, LinearIsometryEquiv.symm_apply_apply])
  have hn : ∀ j, ‖Y.j.emb (m^[j] q)‖ = ‖Y.j.emb q‖ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hm, LinearIsometryEquiv.norm_map, ih]
  refine chord (f := fun j => en Y t (m^[j] q)) (fun j => hpos _) (fun j => ?_) hk
  have h := hW (m^[j + 1] q)
  rw [hn] at h
  have e : m' (m^[j + 1] q) = m^[j] q := by rw [Function.iterate_succ_apply', hmm]
  rw [e, ← Function.iterate_succ_apply' m] at h
  linarith

/-- **The energy changes little under a unitary operator that raises it little in the mean over the two signs.** -/
theorem en_change {t γ : ℝ} (hγ : 0 ≤ γ) (hpos : ∀ q, 0 ≤ en Y t q) (hW : ∀ q, en Y t (m q) + en Y t (m' q) ≤ 2 * en Y t q + 2 * γ * ‖Y.j.emb q‖ ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (q : Q) : |en Y t q - en Y t (m q)| ≤ en Y t q / k + γ * (k + 1) * ‖Y.j.emb q‖ ^ 2 := by
  have h1 := en_fall Y hm hm' hpos hW hk q
  have h2 := en_fall Y (W := W.symm) (m := m') (m' := m) hm' (fun q => by rw [hm, LinearIsometryEquiv.symm_symm]) hpos
    (fun q => by rw [add_comm]; exact hW q) hk q
  have h3 := hW q
  have h4 : 0 ≤ γ * ‖Y.j.emb q‖ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **The commutator of the Hamiltonian with an insertion is of the size of the root of the energy**: for every `k ≥ 1`. -/
theorem comm_le_root {t γ : ℝ} (hγ : 0 ≤ γ) (hpos : ∀ q, 0 ≤ en Y t q)
    (hW : ∀ q, en Y t (m q) + en Y t (m' q) ≤ 2 * en Y t q + 2 * γ * ‖Y.j.emb q‖ ^ 2) {k : ℕ} (hk : 1 ≤ k) (p q : Q) :
    ‖⟪m' p, hop Y t q⟫_ℂ - ⟪p, hop Y t (m q)⟫_ℂ‖ ≤ (en Y t p + en Y t q) / k + γ * (k + 2) * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmm : m (m' p) = p := Y.j.inj (by rw [hm, hm', LinearIsometryEquiv.apply_symm_apply])
  set K : Q →L[ℂ] Q := hop Y t - ContinuousLinearMap.adjoint m ∘L hop Y t ∘L m with hK
  set D : Q →L[ℂ] Q := ((1 / k : ℝ) : ℂ) • hop Y t + ((γ * (k + 1) : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Y.j.emb ∘L Y.j.emb) with hD
  have iK : ∀ x y, ⟪x, K y⟫_ℂ = ⟪x, hop Y t y⟫_ℂ - ⟪m x, hop Y t (m y)⟫_ℂ := fun x y => by
    rw [hK, sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply]
  have iD : ∀ x, (⟪x, D x⟫_ℂ).re = en Y t x / k + γ * (k + 1) * ‖Y.j.emb x‖ ^ 2 := fun x => by
    have h : (⟪Y.j.emb x, Y.j.emb x⟫_ℂ).re = ‖Y.j.emb x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hD, add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right, inner_smul_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h, en]
    ring
  have sK : ∀ x y, ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := fun x y => by
    rw [← inner_conj_symm, iK, iK, map_sub, ← hop_symm, ← hop_symm, inner_conj_symm, inner_conj_symm]
  have key := polar sK (D := D) (fun x => by
    rw [iK, iD, Complex.sub_re]
    exact en_change Y hm hm' hγ hpos hW hk x) (m' p) q
  rw [iK, hmm, iD, iD] at key
  refine key.trans ?_
  have h1 := hW p
  have h2 := hpos (m p)
  have h3 : ‖Y.j.emb (m' p)‖ = ‖Y.j.emb p‖ := by rw [hm', LinearIsometryEquiv.norm_map]
  have h5 : 0 ≤ γ * ‖Y.j.emb p‖ ^ 2 := by positivity
  have h6 : 0 ≤ γ * ‖Y.j.emb q‖ ^ 2 := by positivity
  have h7 : en Y t (m' p) / k ≤ (2 * en Y t p + 2 * γ * ‖Y.j.emb p‖ ^ 2) / k := by gcongr; linarith
  have h8 : γ * ‖Y.j.emb p‖ ^ 2 / k ≤ γ * ‖Y.j.emb p‖ ^ 2 := div_le_self h5 hk1
  have h9 : 0 ≤ en Y t q / k := div_nonneg (hpos q) hk0.le
  have e : (2 * en Y t p + 2 * γ * ‖Y.j.emb p‖ ^ 2) / k = 2 * (en Y t p / k) + 2 * (γ * ‖Y.j.emb p‖ ^ 2 / k) := by ring
  rw [h3, add_div (en Y t p)]
  rw [e] at h7
  have h10 := mul_nonneg h5 hk0.le
  have h11 := mul_nonneg h6 hk0.le
  nlinarith

end comm

end RH.GravityLaw.RootIILimit

/-! ## 3. The whole form while the coupling changes -/

namespace RH.GravityLaw.Root.Sys

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace

universe w

/-- **Gronwall in both directions of the time.** -/
theorem gronwall_sym {E E' : ℝ → ℝ} {T Λ : ℝ} (hd : ∀ t ∈ Icc (-T) T, HasDerivWithinAt E (E' t) (Icc (-T) T) t) (h : ∀ t ∈ Icc (-T) T, |E' t| ≤ Λ * E t)
    {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : E t ≤ Real.exp (Λ * |t - s|) * E s := by
  have hexp : ∀ κ t : ℝ, HasDerivAt (fun t => Real.exp (κ * t)) (Real.exp (κ * t) * κ) t := fun κ t =>
    (((hasDerivAt_id t).const_mul κ).exp).congr_deriv (by simp)
  have hD : ∀ κ, ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun t => Real.exp (κ * t) * E t)
      (Real.exp (κ * t) * κ * E t + Real.exp (κ * t) * E' t) (Icc (-T) T) t := fun κ t ht => (hexp κ t).hasDerivWithinAt.mul (hd t ht)
  have hint : interior (Icc (-T) T) ⊆ Icc (-T) T := interior_subset
  rcases le_total s t with hst | hst
  · have h1 : AntitoneOn (fun t => Real.exp (-Λ * t) * E t) (Icc (-T) T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun t ht => (hD _ t ht).continuousWithinAt)
        (fun t ht => (hD _ t (hint ht)).mono hint) fun t ht => by
          have := (abs_le.1 (h t (hint ht))).2
          have h2 := Real.exp_pos (-Λ * t)
          nlinarith
    have h2 := h1 hs ht hst
    beta_reduce at h2
    calc E t = Real.exp (Λ * t) * (Real.exp (-Λ * t) * E t) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (Λ * t) * (Real.exp (-Λ * s) * E s) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, abs_of_nonneg (sub_nonneg.2 hst)]; congr 2; ring
  · have h1 : MonotoneOn (fun t => Real.exp (Λ * t) * E t) (Icc (-T) T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun t ht => (hD _ t ht).continuousWithinAt)
        (fun t ht => (hD _ t (hint ht)).mono hint) fun t ht => by
          have := (abs_le.1 (h t (hint ht))).1
          have h2 := Real.exp_pos (Λ * t)
          nlinarith
    have h2 := h1 ht hs hst
    beta_reduce at h2
    calc E t = Real.exp (-Λ * t) * (Real.exp (Λ * t) * E t) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-Λ * t) * (Real.exp (Λ * s) * E s) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]; congr 2; ring

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-- **The whole form along the evolution, where the logarithmic derivative of the coupling is at most `Λ`**: forward and backward in the time, whatever the size of the coupling. -/
theorem exists_form_log {T Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ t ∈ Icc (-T) T, |Y.ε' t| ≤ Λ * Y.ε t) {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) (q : Q) :
    ∃ q', Y.j.emb q' = Y.V t s (Y.j.emb q) ∧ (⟪q', Y.M t q'⟫_ℂ).re ≤ Real.exp (Λ * |t - s|) * (⟪q, Y.M s q⟫_ℂ).re := by
  obtain ⟨C, hC0, hC⟩ := Y.energy T
  obtain ⟨_, _, hform⟩ := Y.exists_form T
  obtain ⟨q', e1, -⟩ := hform s hs t ht q
  refine ⟨q', e1, ?_⟩
  set K := Real.exp (Λ * |t - s|) with hK
  set x : ℕ → Q := fun N => Y.J N (Y.sol N s (Y.j.emb q) t) with hx
  have h1 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), (⟪x N, Y.M t (x N)⟫_ℂ).re ≤ K * (⟪Y.J N (Y.j.emb q), Y.M s (Y.J N (Y.j.emb q))⟫_ℂ).re := by
    filter_upwards [ev_mem s, ev_mem T] with N hsN hTN
    have hsub : Icc (-T) T ⊆ Icc (-(N : ℝ)) N := Icc_subset_Icc (neg_le_neg hTN.2) hTN.2
    have h2 := gronwall_sym (Λ := Λ) (fun r hr => (energy_deriv (Y := Y) (sol_solves hsN (Y.j.emb q)) (hsub hr)).mono hsub) (fun r hr => by
      set y := Y.J N (Y.sol N s (Y.j.emb q) r)
      have k1 : 0 ≤ (⟪y, Y.B y⟫_ℂ).re := Y.posB.re_inner_nonneg_right _
      have k2 : (⟪y, Y.M r y⟫_ℂ).re = ‖y‖ ^ 2 + Y.ε r * (⟪y, Y.B y⟫_ℂ).re := re_inner_pert _ _ _
      rw [abs_mul, abs_of_nonneg k1, k2]
      have k3 := mul_le_mul_of_nonneg_right (hΛ r hr) k1
      have k4 : 0 ≤ Λ * ‖y‖ ^ 2 := by positivity
      linarith) hs ht
    beta_reduce at h2
    rw [sol_start hsN] at h2
    exact h2
  have h2 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ‖x N‖ ≤ C * ‖q‖ := by
    filter_upwards [ev_mem T, ev_mem s] with N hTN hsN
    exact hC N N _ s q hTN.2 (sol_solves hsN _) hs (sol_start hsN _) t ht
  have h3 : Tendsto (fun N => Y.j.emb (x N)) (ulf : Filter ℕ) (𝓝 (Y.j.emb q')) := by
    rw [e1]
    have k1 := Y.lim_spec t s (Y.j.emb q)
    have k2 : Tendsto (fun N => Y.sol N s (Y.j.emb q) t - Y.P N (Y.sol N s (Y.j.emb q) t)) (ulf : Filter ℕ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have k3 : Tendsto (fun N => ‖Y.j.emb q - Y.P N (Y.j.emb q)‖) (ulf : Filter ℕ) (𝓝 0) := by
        have := ((tendsto_const_nhds (x := Y.j.emb q)).sub (Y.P_tendsto (Y.j.emb q))).norm.mono_left ulf_le
        simpa using this
      refine k3.congr' ?_
      filter_upwards [ev_mem s, ev_mem t] with N hsN htN
      rw [tail (sol_solves hsN _) hsN htN, sol_start hsN]
    have k4 := k1.sub k2
    rw [sub_zero] at k4
    exact k4.congr fun N => by rw [sub_sub_cancel]; rfl
  have h4 := weak_tendsto Y h2 h3 (Y.M t q')
  have h5 : ∀ y : Q, 2 * (⟪Y.M t q', y⟫_ℂ).re - (⟪q', Y.M t q'⟫_ℂ).re ≤ (⟪y, Y.M t y⟫_ℂ).re := fun y => by
    have k1 := (sq_nonneg ‖y - q'‖).trans (norm_sq_le_inner (Y.oneM t) (y - q'))
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← symm_of_one_le (Y.oneM t) q' y, ← inner_conj_symm y (Y.M t q')] at k1
    simp only [Complex.sub_re, Complex.conj_re] at k1
    linarith
  have h6 : Tendsto (fun N => (⟪Y.J N (Y.j.emb q), Y.M s (Y.J N (Y.j.emb q))⟫_ℂ).re) (ulf : Filter ℕ) (𝓝 (⟪q, Y.M s q⟫_ℂ).re) :=
    ((Complex.continuous_re.tendsto _).comp ((Y.J_emb_tendsto q).inner (((Y.M s).continuous.tendsto _).comp (Y.J_emb_tendsto q)))).mono_left ulf_le
  have h7 : 2 * (⟪Y.M t q', q'⟫_ℂ).re - (⟪q', Y.M t q'⟫_ℂ).re ≤ K * (⟪q, Y.M s q⟫_ℂ).re := by
    refine le_of_tendsto_of_tendsto ((((Complex.continuous_re.tendsto _).comp h4).const_mul 2).sub_const _) (h6.const_mul K) ?_
    filter_upwards [h1] with N hN
    exact (h5 _).trans hN
  rw [symm_of_one_le (Y.oneM t)] at h7
  linarith

end RH.GravityLaw.Root.Sys

#print axioms RH.GravityLaw.RootIILimit.comm_le_root
#print axioms RH.GravityLaw.Root.Sys.exists_form_log
