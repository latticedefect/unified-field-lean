import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterSigned

/-!
# Conditional mean given the links outside a finite link set (lane P1)

Exact identities for the Wilson law on the periodic 4D SU(2) lattice. For a finite link set `A`
the conditional mean resamples the `A`-links from a second Haar copy with the Wilson weight of the
mixed configuration. Nothing here is a decay estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open MeasureTheory StatementsV3 R35.Cut R35.Spokes YMIRBasin.ConcreteLink

noncomputable section
namespace R35.P1

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L
local notation "H" => latticeHaar 2 L

/-! ## Splicing and supports -/

theorem splice_in (A : Finset (Link L)) (U V : Ω) {x : LatticeSite L} {d : Fin 4}
    (h : (x, d) ∈ A) : splice A U V x d = V x d := if_pos h

theorem splice_out (A : Finset (Link L)) (U V : Ω) {x : LatticeSite L} {d : Fin 4}
    (h : (x, d) ∉ A) : splice A U V x d = U x d := if_neg h

theorem splice_congr (A : Finset (Link L)) {U U' : Ω}
    (h : ∀ k : Link L, k ∉ A → U k.1 k.2 = U' k.1 k.2) (V : Ω) :
    splice A U V = splice A U' V := by
  funext x d
  by_cases hk : (x, d) ∈ A
  · rw [splice_in A U V hk, splice_in A U' V hk]
  · rw [splice_out A U V hk, splice_out A U' V hk]
    exact h (x, d) hk

/-- Resampling a smaller set after a larger one is resampling inside the second copy. -/
theorem splice_nest {A B : Finset (Link L)} (h : A ⊆ B) (U V W : Ω) :
    splice A (splice B U V) W = splice B U (splice A V W) := by
  funext x d
  by_cases ha : (x, d) ∈ A
  · rw [splice_in A _ W ha, splice_in B U _ (h ha), splice_in A V W ha]
  · rw [splice_out A _ W ha]
    by_cases hb : (x, d) ∈ B
    · rw [splice_in B U V hb, splice_in B U _ hb, splice_out A V W ha]
    · rw [splice_out B U V hb, splice_out B U _ hb]

theorem splice_cont (A : Finset (Link L)) : Continuous (fun p : Pair L => splice A p.1 p.2) :=
  continuous_fst.comp (exchange_cont A)

theorem splice_fst_cont (A : Finset (Link L)) (V : Ω) : Continuous (fun U : Ω => splice A U V) := by
  have h : Continuous (fun U : Ω => ((U, V) : Pair L)) := continuous_id.prodMk continuous_const
  exact (splice_cont A).comp h

theorem splice_snd_cont (A : Finset (Link L)) (U : Ω) : Continuous (fun V : Ω => splice A U V) := by
  have h : Continuous (fun V : Ω => ((U, V) : Pair L)) := continuous_const.prodMk continuous_id
  exact (splice_cont A).comp h

theorem supports_mono {A B : Finset (Link L)} (h : A ⊆ B) {F : Ω → ℝ} (hF : Supports A F) :
    Supports B F := fun U V hk => hF U V fun k ha => hk k (h ha)

theorem supports_const (A : Finset (Link L)) (c : ℝ) : Supports A (fun _ : Ω => c) :=
  fun _ _ _ => rfl

theorem supports_sub {A : Finset (Link L)} {F G : Ω → ℝ} (hF : Supports A F)
    (hG : Supports A G) : Supports A (fun U => F U - G U) := by
  intro U V h
  change F U - G U = F V - G V
  rw [hF U V h, hG U V h]

theorem supports_mul {A : Finset (Link L)} {F G : Ω → ℝ} (hF : Supports A F)
    (hG : Supports A G) : Supports A (fun U => F U * G U) := by
  intro U V h
  change F U * G U = F V * G V
  rw [hF U V h, hG U V h]

/-- Freezing some links and reading the rest from `V` keeps every support set. -/
theorem supports_splice {A : Finset (Link L)} {G : Ω → ℝ} (hG : Supports A G)
    (B : Finset (Link L)) (U : Ω) : Supports A (fun V => G (splice B U V)) := by
  intro V V' h
  change G (splice B U V) = G (splice B U V')
  apply hG
  intro k hk
  by_cases hb : (k.1, k.2) ∈ B
  · rw [splice_in B U V hb, splice_in B U V' hb]
    exact h k hk
  · rw [splice_out B U V hb, splice_out B U V' hb]

/-! ## Fubini from the measure-preserving exchange -/

variable [NeZero L]

theorem integral_fun_congr {f g : Ω → ℝ} (h : ∀ U, f U = g U) :
    (∫ U, f U ∂H) = ∫ U, g U ∂H :=
  integral_congr_ae (Filter.Eventually.of_forall h)

/-- Replacing the `A`-links by those of an independent Haar copy preserves the Haar integral.
This is Codex's `exchange_integral` read on the first component. -/
theorem splice_integral (A : Finset (Link L)) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U, ∫ V, f (splice A U V) ∂H ∂H) = ∫ U, f U ∂H := by
  have hi : Integrable (fun p : Pair L => f (splice A p.1 p.2)) (pairHaar L) :=
    (hf.comp (splice_cont A)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ p : Pair L, f (splice A p.1 p.2) ∂pairHaar L) =
      ∫ p : Pair L, f p.1 ∂pairHaar L :=
    exchange_integral A (fun p => f p.1) (hf.comp continuous_fst)
  rw [integral_prod _ hi, integral_fun_fst (μ := H) (ν := H) f, probReal_univ, one_smul] at he
  exact he

/-- Haar average of `g` over a second copy placed on the links of `A`. -/
def fiber (A : Finset (Link L)) (g : Ω → ℝ) (U : Ω) : ℝ := ∫ V, g (splice A U V) ∂H

theorem fiber_cont (A : Finset (Link L)) {g : Ω → ℝ} (hg : Continuous g) :
    Continuous (fiber A g) := by
  have hc : Continuous (Function.uncurry fun U V : Ω => g (splice A U V)) :=
    hg.comp (splice_cont A)
  have h := continuous_parametric_integral_of_continuous (μ := H) hc isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

theorem fiber_supports (A : Finset (Link L)) (g : Ω → ℝ) : Supports Aᶜ (fiber A g) := by
  intro U U' h
  have hk : ∀ k : Link L, k ∉ A → U k.1 k.2 = U' k.1 k.2 :=
    fun k hn => h k (Finset.mem_compl.mpr hn)
  change (∫ V, g (splice A U V) ∂H) = ∫ V, g (splice A U' V) ∂H
  simp only [splice_congr A hk]

/-- Disintegration against a factor that does not read the links of `A`. -/
theorem splice_weight (A : Finset (Link L)) {G f : Ω → ℝ} (hG : Continuous G)
    (hf : Continuous f) (hs : Supports Aᶜ G) :
    (∫ U, G U * fiber A f U ∂H) = ∫ U, G U * f U ∂H := by
  have hk (U V : Ω) : G (splice A U V) = G U :=
    hs (splice A U V) U fun k hn => splice_out A U V (Finset.mem_compl.mp hn)
  have h := splice_integral A (f := fun U => G U * f U) (hG.mul hf)
  simp only [hk, integral_const_mul] at h
  exact h

/-! ## The conditional mean -/

variable (β : ℝ)

theorem weight_cont : Continuous (fun U : Ω => Real.exp (-wilsonAction 2 L β U)) :=
  Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg

theorem mass_pos (A : Finset (Link L)) (U : Ω) :
    0 < fiber A (fun W => Real.exp (-wilsonAction 2 L β W)) U := by
  have hi : Integrable (fun V : Ω => Real.exp (-wilsonAction 2 L β (splice A U V))) H :=
    integrable_config_of_continuous ((weight_cont β).comp (splice_snd_cont A U))
  exact integral_exp_pos hi

/-- Conditional mean of `F` given the links outside `A`: the `A`-links are integrated over a
second Haar copy `V` with the Wilson weight of the mixed configuration `splice A U V`. -/
def condMean (A : Finset (Link L)) (F : Ω → ℝ) (U : Ω) : ℝ :=
  fiber A (fun W => F W * Real.exp (-wilsonAction 2 L β W)) U /
    fiber A (fun W => Real.exp (-wilsonAction 2 L β W)) U

theorem condMean_apply (A : Finset (Link L)) (F : Ω → ℝ) (U : Ω) :
    condMean β A F U =
      (∫ V, F (splice A U V) * Real.exp (-wilsonAction 2 L β (splice A U V)) ∂H) /
        ∫ V, Real.exp (-wilsonAction 2 L β (splice A U V)) ∂H := rfl

theorem condMean_mul (A : Finset (Link L)) (F : Ω → ℝ) (U : Ω) :
    condMean β A F U * fiber A (fun W => Real.exp (-wilsonAction 2 L β W)) U =
      fiber A (fun W => F W * Real.exp (-wilsonAction 2 L β W)) U :=
  div_mul_cancel₀ _ (mass_pos β A U).ne'

/-- T1a. -/
theorem condMean_cont (A : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    Continuous (condMean β A F) := by
  have hn : Continuous (fiber A fun W => F W * Real.exp (-wilsonAction 2 L β W)) :=
    fiber_cont A (hF.mul (weight_cont β))
  have hd : Continuous (fiber A fun W => Real.exp (-wilsonAction 2 L β W)) :=
    fiber_cont A (weight_cont β)
  exact hn.div₀ hd fun U => (mass_pos β A U).ne'

/-- T1b. -/
theorem condMean_supports (A : Finset (Link L)) (F : Ω → ℝ) :
    Supports Aᶜ (condMean β A F) := by
  intro U U' h
  unfold condMean
  rw [fiber_supports A _ U U' h, fiber_supports A _ U U' h]

/-! ## Expectation helpers -/

theorem expect_nonneg {G : Ω → ℝ} (h : ∀ U, 0 ≤ G U) : 0 ≤ E β G :=
  div_nonneg (integral_nonneg fun U => mul_nonneg (h U) (Real.exp_pos _).le)
    (wilsonPartitionFunction_pos 2 L β).le

theorem expect_congr {G K : Ω → ℝ} (h : ∀ U, G U = K U) : E β G = E β K :=
  congrArg (wilsonExpectation 2 L β) (funext h)

theorem expect_pythagoras {X Y : Ω → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (h : E β (fun U => X U * Y U) = E β (fun U => Y U ^ 2)) :
    E β (fun U => (X U - Y U) ^ 2) = E β (fun U => X U ^ 2) - E β (fun U => Y U ^ 2) := by
  have hx : Continuous (fun U => X U ^ 2) := hX.pow 2
  have hy : Continuous (fun U => Y U ^ 2) := hY.pow 2
  have hm : Continuous (fun U => 2 * (X U * Y U)) := continuous_const.mul (hX.mul hY)
  have he : E β (fun U => (X U - Y U) ^ 2) =
      E β (fun U => X U ^ 2 - 2 * (X U * Y U) + Y U ^ 2) := expect_congr β fun U => by ring
  have e1 : E β (fun U => X U ^ 2 - 2 * (X U * Y U) + Y U ^ 2) =
      E β (fun U => X U ^ 2 - 2 * (X U * Y U)) + E β (fun U => Y U ^ 2) :=
    expect_add β (hx.sub hm) hy
  have e2 : E β (fun U => X U ^ 2 - 2 * (X U * Y U)) =
      E β (fun U => X U ^ 2) - E β (fun U => 2 * (X U * Y U)) := expect_sub β hx hm
  have e3 : E β (fun U => 2 * (X U * Y U)) = 2 * E β (fun U => X U * Y U) :=
    expect_const_mul β 2 _
  linarith

theorem expect_shift_sq {G : Ω → ℝ} (hG : Continuous G) (m : ℝ) :
    E β (fun U => (G U - m) ^ 2) = E β (fun U => G U ^ 2) - 2 * m * E β G + m ^ 2 := by
  have hx : Continuous (fun U => G U ^ 2) := hG.pow 2
  have hm : Continuous (fun U => 2 * m * G U) := continuous_const.mul hG
  have hk : Continuous (fun _ : Ω => m ^ 2) := continuous_const
  have he : E β (fun U => (G U - m) ^ 2) = E β (fun U => G U ^ 2 - 2 * m * G U + m ^ 2) :=
    expect_congr β fun U => by ring
  have e1 : E β (fun U => G U ^ 2 - 2 * m * G U + m ^ 2) =
      E β (fun U => G U ^ 2 - 2 * m * G U) + E β (fun _ : Ω => m ^ 2) :=
    expect_add β (hx.sub hm) hk
  have e2 : E β (fun U => G U ^ 2 - 2 * m * G U) =
      E β (fun U => G U ^ 2) - E β (fun U => 2 * m * G U) := expect_sub β hx hm
  have e3 : E β (fun U => 2 * m * G U) = 2 * m * E β G := expect_const_mul β (2 * m) G
  have e4 : E β (fun _ : Ω => m ^ 2) = m ^ 2 := wilsonExpectation_const 2 L β (m ^ 2)
  linarith

theorem average_sq_nonneg (f : Pair L → ℝ) : 0 ≤ Cut.average β (fun p => f p ^ 2) := by
  unfold R35.Cut.average
  exact div_nonneg (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (by positivity)

/-- Codex's `average_iter` with the first copy integrated first. -/
theorem average_iter_snd {f : Pair L → ℝ} (hf : Continuous f) :
    Cut.average β f = E β (fun V => E β (fun U => f (U, V))) / 2 := by
  have hs : Continuous (fun p : Pair L => f p.swap) := hf.comp continuous_swap
  have h1 : Cut.average β (fun p : Pair L => f p.swap) = Cut.average β f := average_swap β f
  have h2 : Cut.average β (fun p : Pair L => f p.swap) =
      E β (fun V => E β (fun U => f (U, V))) / 2 := average_iter β hs
  exact h1.symm.trans h2

/-! ## T2: projection identity -/

theorem condMean_integral (A : Finset (Link L)) {F J : Ω → ℝ} (hF : Continuous F)
    (hJ : Continuous J) (hs : Supports Aᶜ J) :
    (∫ U, condMean β A F U * J U * Real.exp (-wilsonAction 2 L β U) ∂H) =
      ∫ U, F U * J U * Real.exp (-wilsonAction 2 L β U) ∂H := by
  have hw := weight_cont (L := L) β
  have hc := condMean_cont β A hF
  have h1 := splice_weight A (G := fun U => condMean β A F U * J U)
    (f := fun U => Real.exp (-wilsonAction 2 L β U)) (hc.mul hJ) hw
    (supports_mul (condMean_supports β A F) hs)
  have h2 := splice_weight A (G := J) (f := fun U => F U * Real.exp (-wilsonAction 2 L β U))
    hJ (hF.mul hw) hs
  have h3 (U : Ω) :
      condMean β A F U * J U * fiber A (fun W => Real.exp (-wilsonAction 2 L β W)) U =
        J U * fiber A (fun W => F W * Real.exp (-wilsonAction 2 L β W)) U := by
    rw [← condMean_mul β A F U]
    ring
  have h4 (U : Ω) : J U * (F U * Real.exp (-wilsonAction 2 L β U)) =
      F U * J U * Real.exp (-wilsonAction 2 L β U) := by ring
  calc (∫ U, condMean β A F U * J U * Real.exp (-wilsonAction 2 L β U) ∂H)
      = ∫ U, condMean β A F U * J U *
          fiber A (fun W => Real.exp (-wilsonAction 2 L β W)) U ∂H := h1.symm
    _ = ∫ U, J U * fiber A (fun W => F W * Real.exp (-wilsonAction 2 L β W)) U ∂H :=
        integral_fun_congr h3
    _ = ∫ U, J U * (F U * Real.exp (-wilsonAction 2 L β U)) ∂H := h2
    _ = ∫ U, F U * J U * Real.exp (-wilsonAction 2 L β U) ∂H := integral_fun_congr h4

/-- T2. Tests that do not read the links of `A` see `F` only through its conditional mean. -/
theorem condMean_project (A : Finset (Link L)) {F J : Ω → ℝ} (hF : Continuous F)
    (hJ : Continuous J) (hs : Supports Aᶜ J) :
    E β (fun U => F U * J U) = E β (fun U => condMean β A F U * J U) := by
  change (∫ U, F U * J U * Real.exp (-wilsonAction 2 L β U) ∂H) /
      wilsonPartitionFunction 2 L β =
    (∫ U, condMean β A F U * J U * Real.exp (-wilsonAction 2 L β U) ∂H) /
      wilsonPartitionFunction 2 L β
  rw [condMean_integral β A hF hJ hs]

/-- T2, first corollary. -/
theorem condMean_mean (A : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    E β (condMean β A F) = E β F := by
  have h := condMean_project β A hF (J := fun _ => (1 : ℝ)) continuous_const
    (supports_const Aᶜ 1)
  simp only [mul_one] at h
  exact h.symm

/-- T2, second corollary. -/
theorem condMean_cross (A : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    E β (fun U => F U * condMean β A F U) = E β (fun U => condMean β A F U ^ 2) := by
  have h := condMean_project β A hF (condMean_cont β A hF) (condMean_supports β A F)
  have he : E β (fun U => condMean β A F U ^ 2) =
      E β (fun U => condMean β A F U * condMean β A F U) := expect_congr β fun U => sq _
  rw [he]
  exact h

/-! ## T3: the gain is a second moment -/

/-- T3. -/
theorem condMean_gain (A : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    E β (fun U => F U ^ 2) - E β (fun U => condMean β A F U ^ 2) =
      E β (fun U => (F U - condMean β A F U) ^ 2) :=
  (expect_pythagoras β hF (condMean_cont β A hF) (condMean_cross β A hF)).symm

theorem condMean_gain_nonneg (A : Finset (Link L)) (F : Ω → ℝ) :
    0 ≤ E β (fun U => (F U - condMean β A F U) ^ 2) :=
  expect_nonneg β fun _ => sq_nonneg _

/-- T3, sign. -/
theorem condMean_sq_le (A : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    E β (fun U => condMean β A F U ^ 2) ≤ E β (fun U => F U ^ 2) := by
  have h := condMean_gain β A hF
  have hn := condMean_gain_nonneg β A F
  linarith

/-! ## T4: the visible component of the signed predictor -/

/-- The centred conditional mean `E[F | links outside D] - E F`. -/
def rstar (D : Finset (Link L)) (F : Ω → ℝ) (U : Ω) : ℝ := condMean β D F U - E β F

theorem rstar_cont (D : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    Continuous (rstar β D F) := by
  have h : Continuous (fun U => condMean β D F U - E β F) :=
    (condMean_cont β D hF).sub continuous_const
  exact h

theorem rstar_supports (D : Finset (Link L)) (F : Ω → ℝ) : Supports Dᶜ (rstar β D F) := by
  intro U V h
  change condMean β D F U - E β F = condMean β D F V - E β F
  rw [condMean_supports β D F U V h]

theorem rstar_mean (D : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    E β (rstar β D F) = 0 := by
  have h : E β (fun U => condMean β D F U - E β F) =
      E β (condMean β D F) - E β (fun _ : Ω => E β F) :=
    expect_sub β (condMean_cont β D hF) continuous_const
  have hc : E β (fun _ : Ω => E β F) = E β F := wilsonExpectation_const 2 L β (E β F)
  change E β (fun U => condMean β D F U - E β F) = 0
  rw [h, hc, condMean_mean β D hF, sub_self]

theorem rstar_cross (D : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    E β (fun U => F U * rstar β D F U) = E β (fun U => rstar β D F U ^ 2) := by
  have hc := condMean_cont β D hF
  have hv := rstar_cont β D hF
  have h1 := condMean_project β D hF hv (rstar_supports β D F)
  have he : E β (fun U => rstar β D F U ^ 2) =
      E β (fun U => condMean β D F U * rstar β D F U - E β F * rstar β D F U) :=
    expect_congr β fun U => by
      simp only [rstar]
      ring
  have e1 : E β (fun U => condMean β D F U * rstar β D F U - E β F * rstar β D F U) =
      E β (fun U => condMean β D F U * rstar β D F U) -
        E β (fun U => E β F * rstar β D F U) :=
    expect_sub β (hc.mul hv) (continuous_const.mul hv)
  have e2 : E β (fun U => E β F * rstar β D F U) = E β F * E β (rstar β D F) :=
    expect_const_mul β (E β F) (rstar β D F)
  rw [rstar_mean β D hF, mul_zero] at e2
  linarith

section Predictor

variable {n : ℕ} (A : Fin n → Finset (Link L))
  (hd : ∀ i j, i ≠ j → Disjoint (Cut.boundary (A i)) (Cut.boundary (A j)))
include hd

/-- The predictor and the centred conditional mean have the same pairing with the latter. -/
theorem predictor_rstar {D : Finset (Link L)} (hD : ∀ i, A i ⊆ D) {F : Ω → ℝ}
    (hF : Continuous F) (hs : ∀ i, Supports (A i) F) :
    E β (fun U => predictor β A F U * rstar β D F U) = E β (fun U => rstar β D F U ^ 2) := by
  have hi := predictor_identity β A hd hF (rstar_cont β D hF) hs
    (fun i => supports_mono (Finset.compl_subset_compl.mpr (hD i)) (rstar_supports β D F))
  rw [rstar_mean β D hF, mul_zero, sub_zero, rstar_cross β D hF] at hi
  exact hi.symm

theorem score_rstar {D : Finset (Link L)} (hD : ∀ i, A i ⊆ D) {F : Ω → ℝ}
    (hF : Continuous F) (hs : ∀ i, Supports (A i) F) :
    score β A F = E β (fun U => rstar β D F U ^ 2) +
      E β (fun U => (predictor β A F U - rstar β D F U) ^ 2) := by
  have hp : Continuous (predictor β A F) := expect_cont β (signed_cont β A hF)
  have hq := expect_pythagoras β hp (rstar_cont β D hF) (predictor_rstar β A hd hD hF hs)
  have hsq := predictor_square β A hF
  linarith

/-- T4. Exact loss of Codex's signed predictor against the centred conditional mean. -/
theorem score_split {D : Finset (Link L)} (hD : ∀ i, A i ⊆ D) {F : Ω → ℝ}
    (hF : Continuous F) (hs : ∀ i, Supports (A i) F) :
    score β A F = E β (fun U => (condMean β D F U - E β F) ^ 2) +
      E β (fun U => (predictor β A F U - (condMean β D F U - E β F)) ^ 2) :=
  score_rstar β A hd hD hF hs

/-- T4, inequality. -/
theorem rstar_le_score {D : Finset (Link L)} (hD : ∀ i, A i ⊆ D) {F : Ω → ℝ}
    (hF : Continuous F) (hs : ∀ i, Supports (A i) F) :
    E β (fun U => (condMean β D F U - E β F) ^ 2) ≤ score β A F := by
  have h := score_split β A hd hD hF hs
  have hn : 0 ≤ E β (fun U => (predictor β A F U - (condMean β D F U - E β F)) ^ 2) :=
    expect_nonneg β fun _ => sq_nonneg _
  linarith

end Predictor

/-! ## T8: minimization and the raw independent jump -/

/-- T8a. Among continuous functions that do not read the links of `A`, the conditional mean is
the closest to `F`, with the exact excess. -/
theorem condMean_minimizes (A : Finset (Link L)) {F g : Ω → ℝ} (hF : Continuous F)
    (hg : Continuous g) (hs : Supports Aᶜ g) :
    E β (fun U => (F U - g U) ^ 2) =
      E β (fun U => (F U - condMean β A F U) ^ 2) +
        E β (fun U => (condMean β A F U - g U) ^ 2) := by
  have hc := condMean_cont β A hF
  have hJ : Continuous (fun U => condMean β A F U - g U) := hc.sub hg
  have hp := condMean_project β A hF hJ (supports_sub (condMean_supports β A F) hs)
  have h1 : Continuous (fun U => (F U - condMean β A F U) ^ 2) := (hF.sub hc).pow 2
  have h2 : Continuous (fun U => (condMean β A F U - g U) ^ 2) := hJ.pow 2
  have h5 : Continuous (fun U => 2 * (F U * (condMean β A F U - g U))) :=
    continuous_const.mul (hF.mul hJ)
  have h6 : Continuous (fun U => 2 * (condMean β A F U * (condMean β A F U - g U))) :=
    continuous_const.mul (hc.mul hJ)
  have he : E β (fun U => (F U - g U) ^ 2) =
      E β (fun U => (F U - condMean β A F U) ^ 2 + (condMean β A F U - g U) ^ 2 +
        (2 * (F U * (condMean β A F U - g U)) -
          2 * (condMean β A F U * (condMean β A F U - g U)))) :=
    expect_congr β fun U => by ring
  have h12 : Continuous (fun U =>
      (F U - condMean β A F U) ^ 2 + (condMean β A F U - g U) ^ 2) := h1.add h2
  have h56 : Continuous (fun U => 2 * (F U * (condMean β A F U - g U)) -
      2 * (condMean β A F U * (condMean β A F U - g U))) := h5.sub h6
  have e1 := expect_add β h12 h56
  have e2 := expect_add β h1 h2
  have e3 := expect_sub β h5 h6
  have e4 : E β (fun U => 2 * (F U * (condMean β A F U - g U))) =
      2 * E β (fun U => F U * (condMean β A F U - g U)) := expect_const_mul β 2 _
  have e5 : E β (fun U => 2 * (condMean β A F U * (condMean β A F U - g U))) =
      2 * E β (fun U => condMean β A F U * (condMean β A F U - g U)) :=
    expect_const_mul β 2 _
  linarith

/-- T8a, sign. -/
theorem condMean_closest (A : Finset (Link L)) {F g : Ω → ℝ} (hF : Continuous F)
    (hg : Continuous g) (hs : Supports Aᶜ g) :
    E β (fun U => (F U - condMean β A F U) ^ 2) ≤ E β (fun U => (F U - g U) ^ 2) := by
  have h := condMean_minimizes β A hF hg hs
  have hn : 0 ≤ E β (fun U => (condMean β A F U - g U) ^ 2) :=
    expect_nonneg β fun _ => sq_nonneg _
  linarith

/-- T8. The raw jump `F p.1 - F (exchange A p).1` under two independent Wilson copies, in
Codex's normalization `Cut.average` (half the two-copy expectation). The last term is kept. -/
theorem jump_split (A : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    Cut.average β (fun p : Pair L => (F p.1 - F (exchange A p).1) ^ 2) =
      1 / 2 * E β (fun U => (F U - condMean β A F U) ^ 2) +
        Cut.average β (fun p : Pair L => (condMean β A F p.1 - F (exchange A p).1) ^ 2) := by
  have hc := condMean_cont β A hF
  have hx : Continuous (fun p : Pair L => F (exchange A p).1) :=
    hF.comp (continuous_fst.comp (exchange_cont A))
  have hf : Continuous (fun p : Pair L => (F p.1 - F (exchange A p).1) ^ 2) :=
    ((hF.comp continuous_fst).sub hx).pow 2
  have hh : Continuous (fun p : Pair L => (condMean β A F p.1 - F (exchange A p).1) ^ 2) :=
    ((hc.comp continuous_fst).sub hx).pow 2
  have hv (V : Ω) : E β (fun U => (F U - F (exchange A (U, V)).1) ^ 2) =
      E β (fun U => (F U - condMean β A F U) ^ 2) +
        E β (fun U => (condMean β A F U - F (exchange A (U, V)).1) ^ 2) :=
    condMean_minimizes β A hF (g := fun U => F (exchange A (U, V)).1)
      (hF.comp (splice_fst_cont A V))
      (fun U U' h => congrArg F
        (splice_congr A (fun k hn => h k (Finset.mem_compl.mpr hn)) V))
  have hm0 := expect_cont β (hh.comp continuous_swap)
  have hm : Continuous (fun V : Ω =>
      E β (fun U => (condMean β A F U - F (exchange A (U, V)).1) ^ 2)) := hm0
  have h1 : E β (fun V => E β (fun U => (F U - F (exchange A (U, V)).1) ^ 2)) =
      E β (fun _ : Ω => E β (fun U => (F U - condMean β A F U) ^ 2)) +
        E β (fun V => E β (fun U => (condMean β A F U - F (exchange A (U, V)).1) ^ 2)) :=
    (expect_congr β hv).trans (expect_add β continuous_const hm)
  have h2 := wilsonExpectation_const 2 L β (E β (fun U => (F U - condMean β A F U) ^ 2))
  have e1 : Cut.average β (fun p : Pair L => (F p.1 - F (exchange A p).1) ^ 2) =
      E β (fun V => E β (fun U => (F U - F (exchange A (U, V)).1) ^ 2)) / 2 :=
    average_iter_snd β hf
  have e2 : Cut.average β (fun p : Pair L => (condMean β A F p.1 - F (exchange A p).1) ^ 2) =
      E β (fun V => E β (fun U => (condMean β A F U - F (exchange A (U, V)).1) ^ 2)) / 2 :=
    average_iter_snd β hh
  linarith

/-- T8, inequality. -/
theorem jump_lower (A : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) :
    E β (fun U => (F U - condMean β A F U) ^ 2) ≤
      2 * Cut.average β (fun p : Pair L => (F p.1 - F (exchange A p).1) ^ 2) := by
  have h := jump_split β A hF
  have hn : 0 ≤ Cut.average β
      (fun p : Pair L => (condMean β A F p.1 - F (exchange A p).1) ^ 2) :=
    average_sq_nonneg β _
  linarith

/-- T8, composition with any lower bound `c * average (jump ^ 2) ≤ κ`. -/
theorem jump_compose (A : Finset (Link L)) {F : Ω → ℝ} (hF : Continuous F) {c κ : ℝ}
    (hc : 0 ≤ c)
    (h : c * Cut.average β (fun p : Pair L => (F p.1 - F (exchange A p).1) ^ 2) ≤ κ) :
    c / 2 * E β (fun U => (F U - condMean β A F U) ^ 2) ≤ κ :=
  calc c / 2 * E β (fun U => (F U - condMean β A F U) ^ 2)
      ≤ c / 2 * (2 * Cut.average β (fun p : Pair L => (F p.1 - F (exchange A p).1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (jump_lower β A hF) (div_nonneg hc zero_le_two)
    _ = c * Cut.average β (fun p : Pair L => (F p.1 - F (exchange A p).1) ^ 2) := by ring
    _ ≤ κ := h

/-! ## T5: tower property and additive losses for nested sets -/

/-- `splice_weight` with the links outside `B` frozen at `U`. -/
theorem nested_weight {A B : Finset (Link L)} (h : A ⊆ B) (U : Ω) {G f : Ω → ℝ}
    (hG : Continuous G) (hf : Continuous f) (hs : Supports Aᶜ G) :
    (∫ V, G (splice B U V) * fiber A f (splice B U V) ∂H) =
      ∫ V, G (splice B U V) * f (splice B U V) ∂H := by
  have hS := splice_snd_cont B U
  have hn (V : Ω) : fiber A (fun W => f (splice B U W)) V = fiber A f (splice B U V) := by
    change (∫ W, f (splice B U (splice A V W)) ∂H) = ∫ W, f (splice A (splice B U V) W) ∂H
    simp only [splice_nest h]
  have h1 := splice_weight A (G := fun V => G (splice B U V)) (f := fun V => f (splice B U V))
    (hG.comp hS) (hf.comp hS) (supports_splice hs B U)
  calc (∫ V, G (splice B U V) * fiber A f (splice B U V) ∂H)
      = ∫ V, G (splice B U V) * fiber A (fun W => f (splice B U W)) V ∂H :=
        integral_fun_congr fun V => congrArg (fun t => G (splice B U V) * t) (hn V).symm
    _ = ∫ V, G (splice B U V) * f (splice B U V) ∂H := h1

theorem tower_fiber {A B : Finset (Link L)} (h : A ⊆ B) {F : Ω → ℝ} (hF : Continuous F)
    (U : Ω) :
    fiber B (fun W => condMean β A F W * Real.exp (-wilsonAction 2 L β W)) U =
      fiber B (fun W => F W * Real.exp (-wilsonAction 2 L β W)) U := by
  have hw := weight_cont (L := L) β
  have h1 := nested_weight h U (condMean_cont β A hF) hw (condMean_supports β A F)
  have h2 := nested_weight h U (G := fun _ => (1 : ℝ))
    (f := fun W => F W * Real.exp (-wilsonAction 2 L β W)) continuous_const (hF.mul hw)
    (supports_const Aᶜ 1)
  have h3 (V : Ω) : condMean β A F (splice B U V) *
      fiber A (fun W => Real.exp (-wilsonAction 2 L β W)) (splice B U V) =
      1 * fiber A (fun W => F W * Real.exp (-wilsonAction 2 L β W)) (splice B U V) := by
    rw [condMean_mul β A F (splice B U V), one_mul]
  have h4 (V : Ω) :
      (1 : ℝ) * (F (splice B U V) * Real.exp (-wilsonAction 2 L β (splice B U V))) =
        F (splice B U V) * Real.exp (-wilsonAction 2 L β (splice B U V)) := one_mul _
  calc fiber B (fun W => condMean β A F W * Real.exp (-wilsonAction 2 L β W)) U
      = ∫ V, condMean β A F (splice B U V) *
          Real.exp (-wilsonAction 2 L β (splice B U V)) ∂H := rfl
    _ = ∫ V, condMean β A F (splice B U V) *
          fiber A (fun W => Real.exp (-wilsonAction 2 L β W)) (splice B U V) ∂H := h1.symm
    _ = ∫ V, 1 * fiber A (fun W => F W * Real.exp (-wilsonAction 2 L β W))
          (splice B U V) ∂H := integral_fun_congr h3
    _ = ∫ V, 1 * (F (splice B U V) * Real.exp (-wilsonAction 2 L β (splice B U V))) ∂H := h2
    _ = ∫ V, F (splice B U V) * Real.exp (-wilsonAction 2 L β (splice B U V)) ∂H :=
        integral_fun_congr h4
    _ = fiber B (fun W => F W * Real.exp (-wilsonAction 2 L β W)) U := rfl

/-- T5, tower property. -/
theorem condMean_tower {A B : Finset (Link L)} (h : A ⊆ B) {F : Ω → ℝ} (hF : Continuous F) :
    condMean β B (condMean β A F) = condMean β B F := by
  funext U
  change fiber B (fun W => condMean β A F W * Real.exp (-wilsonAction 2 L β W)) U /
      fiber B (fun W => Real.exp (-wilsonAction 2 L β W)) U =
    fiber B (fun W => F W * Real.exp (-wilsonAction 2 L β W)) U /
      fiber B (fun W => Real.exp (-wilsonAction 2 L β W)) U
  rw [tower_fiber β h hF U]

/-- T5, additive losses. -/
theorem condMean_nested_loss {A B : Finset (Link L)} (h : A ⊆ B) {F : Ω → ℝ}
    (hF : Continuous F) :
    E β (fun U => (F U - condMean β B F U) ^ 2) =
      E β (fun U => (F U - condMean β A F U) ^ 2) +
        E β (fun U => (condMean β A F U - condMean β B F U) ^ 2) := by
  have h1 := condMean_gain β B hF
  have h2 := condMean_gain β A hF
  have h3 := condMean_gain β B (condMean_cont β A hF)
  rw [condMean_tower β h hF] at h3
  linarith

/-! ## T6: a smaller test class sees less -/

/-- T6, exact form. -/
theorem rstar_nested {A B : Finset (Link L)} (h : A ⊆ B) {F : Ω → ℝ} (hF : Continuous F) :
    E β (fun U => (condMean β A F U - E β F) ^ 2) =
      E β (fun U => (condMean β B F U - E β F) ^ 2) +
        E β (fun U => (condMean β A F U - condMean β B F U) ^ 2) := by
  have hc := condMean_cont β A hF
  have h1 := expect_shift_sq β hc (E β F)
  have h2 := expect_shift_sq β (condMean_cont β B hF) (E β F)
  rw [condMean_mean β A hF] at h1
  rw [condMean_mean β B hF] at h2
  have h3 := condMean_gain β B hc
  rw [condMean_tower β h hF] at h3
  linarith

/-- T6. -/
theorem rstar_antitone {A B : Finset (Link L)} (h : A ⊆ B) {F : Ω → ℝ} (hF : Continuous F) :
    E β (fun U => (condMean β B F U - E β F) ^ 2) ≤
      E β (fun U => (condMean β A F U - E β F) ^ 2) := by
  have h1 := rstar_nested β h hF
  have hn : 0 ≤ E β (fun U => (condMean β A F U - condMean β B F U) ^ 2) :=
    expect_nonneg β fun _ => sq_nonneg _
  linarith

end R35.P1
