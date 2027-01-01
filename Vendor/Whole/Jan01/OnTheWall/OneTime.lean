import Vendor.Whole.Jan01.OnTheWall.ForceMean

/-!
# The observable and its current along a wall, at one value of Planck's constant

Twelfth file on universes that lie on a wall. `gT` is the mean of `log|z − c|` along the circle, tested with `h`, in the smoothed states; `mT` is the current along the wall.

* **`one_time`**: `gT' = mT` and `mT' = e^{−2t} gT` with `h''` in place of `h`, up to a constant times `erW`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.EinsteinLimit (dens₀)
open RH.GravityLaw.RootIILimit (test_bound)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {L : ℝ} {c : ℝ} {σ : W} {D : Set ℍ} {χ χ₂ η : ℂ → ℝ} {K K₂ K₃ K' : Set ℍ} {s₀ C : ℝ} {U₁ U₃ : Set ℂ}

/-- The mean of the observable along the circle, tested with `h`. -/
def gT (h : ℝ → ℝ) {n : ℕ} {Bf : ℝ} (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) (L : ℝ) (u : QU n 1) : ℝ := L / ((n : ℝ) + 1) * ∑ j, h (pls L n j) * ps (hk j) u

/-- The current along the wall, tested with `h`. -/
def mT (h : ℝ → ℝ) {n : ℕ} {B Bf Cc : ℝ} (hj : ∀ j : Fin (n + 1), Inv (fun z : Cf n => rt D χ (z j)) B) (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) (cr : Continuous (eO c D η)) (hcc : ∀ (j : Fin (n + 1)) b z, ‖fkk cr hk j b z‖ ≤ Cc) (L ħ : ℝ) (u : QU n 1) : ℝ :=
  ∑ j, h (pls L n j) * (ħ * cw j (hj j) (hcc j) u)

/-- The error at one time. -/
def erW (n : ℕ) (e₀ N s : ℝ) : ℝ := e₀ + 1 / ((n : ℝ) + 1) + N + s + s ^ 2

variable (S : Sit c σ D χ χ₂ η K K₂ K₃ s₀ C K' U₁ U₃)
include S

set_option maxHeartbeats 1600000 in
/-- **The observable and the current at one time.** -/
theorem one_time (hL : 0 < L) (h : Test L) {E X₀ : ℝ} (hE0 : 0 ≤ E) (hX₀ : 0 ≤ X₀) {B B' Bf Be Cc : ℝ} (hB' : 0 ≤ B') (cr : Continuous (eO c D η)) (hBe : ∀ z, |eO c D η z| ≤ Be) (hBf : 0 ≤ Bf) (hCc : 0 ≤ Cc) (hB : 0 ≤ B) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {n : ℕ} (hj : ∀ j : Fin (n + 1), Inv (fun z : Cf n => rt D χ (z j)) B) (_ : ∀ j i z, ‖(hj j).lp i z‖ ≤ B') (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) (hcc : ∀ (j : Fin (n + 1)) b z, ‖fkk cr hk j b z‖ ≤ Cc)
      {ħ μ e₀ G e a' b' t : ℝ} {ϑ : Cf n → ℝ} {Bϑ : ℝ} {hϑ : Far ϑ Bϑ} {Sn : Set ℍ} (hħ : 0 < ħ) {q : ℝ → QU n 1}, 1 ≤ n → kap L ħ n ≤ 1 → 1 ≤ μ → 0 ≤ e₀ → Real.exp (-2 * t) ≤ X₀ → t ∈ Ioo a' b' → (sysU hL hħ n).SolOn q a' b' → ‖embU n 1 (q t)‖ = 1 → kap L ħ n * en (epl ħ t) (q t) ≤ E →
        (∀ i b' z, ‖DD (dir b') i (fun z => (ϑ z : ℂ)) z‖ ≤ G) → ‖hϑ.cut (embU n 1 (q t))‖ ^ 2 ≤ e → Sn ⊆ Near c D η U₁ e₀ → (∀ p ∈ Sn, ∀ q ∈ Sn, dist p q ≤ 1) →
        (∀ z, ϑ z ≠ 1 → ∃ g : W, ∀ i, (h.1 (pls L n i) ≠ 0 ∨ h.1 (pls L n (finRotate (n + 1) i)) ≠ 0) → g • z i ∈ Sn ∧ g • z (finRotate (n + 1) i) ∈ Sn) →
          ∃ m' g' : ℝ, HasDerivAt (fun s => mT h.1 hj hk cr hcc L ħ (uS hL hħ μ q s)) m' t ∧ HasDerivAt (fun s => gT h.1 hk L (uS hL hħ μ q s)) g' t ∧
            |m' - Real.exp (-2 * t) * gT (Test.D (Test.D h)).1 hk L (uS hL hħ μ q t)| ≤ Kc * erW n e₀ √((E + 1) / μ) √(farN L ħ n μ G e) ∧
            |g' - mT h.1 hj hk cr hcc L ħ (uS hL hħ μ q t)| ≤ Kc * erW n e₀ √((E + 1) / μ) √(farN L ħ n μ G e) := by
  obtain ⟨H, hH0, hH⟩ := test_bound hL h
  obtain ⟨Q, hQ, force⟩ := w_force S hL h (B := B) (Bf := Bf) X₀ (E + 1) hX₀ (by positivity) hBf
  have Be0 : 0 ≤ Be := (abs_nonneg _).trans (hBe UpperHalfPlane.I)
  obtain ⟨b₁, hb₁⟩ : ∃ x, x = √(8 * Cc ^ 2 * B ^ 2) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ x, x = √(2 * B' ^ 2 + 16 * B ^ 2) := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ x, x = √(E + 1) := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ x, x = √(2 * L) := ⟨_, rfl⟩
  obtain ⟨r₃, hr₃⟩ : ∃ x, x = √(2 * (E + 1)) := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := hb₁ ▸ Real.sqrt_nonneg _
  have hb₂0 : 0 ≤ b₂ := hb₂ ▸ Real.sqrt_nonneg _
  have hr₁0 : 0 ≤ r₁ := hr₁ ▸ Real.sqrt_nonneg _
  have hr₂0 : 0 ≤ r₂ := hr₂ ▸ Real.sqrt_nonneg _
  have hr₃0 : 0 ≤ r₃ := hr₃ ▸ Real.sqrt_nonneg _
  obtain ⟨T₁, hT₁⟩ : ∃ x, x = Q + 2 * H * (b₁ * b₂ * (r₁ + 1)) + 2 * H * B * (r₂ * b₁ * (r₁ + r₁)) := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ x, x = H * (Bf + Bf * (1 + Be)) * (r₂ * r₃) + L * H * (2 * Bf) := ⟨_, rfl⟩
  have hT₁0 : 0 ≤ T₁ := by rw [hT₁]; positivity
  have hT₂0 : 0 ≤ T₂ := by rw [hT₂]; positivity
  refine ⟨T₁ + T₂, by positivity, fun {n} hj h' hk hcc {ħ μ e₀ G e a' b' t ϑ Bϑ hϑ Sn} hħ {q} hn hκ hμ he₀ hX ht' hq hq1 hqE hG he hSn hS2 near => ?_⟩
  have hμ0 : 0 < μ := by linarith
  have hkp := kap_pos hL hħ n
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e0 : 0 ≤ e := (sq_nonneg _).trans he
  obtain ⟨F, hF⟩ : ∃ F, F = farN L ħ n μ G e := ⟨_, rfl⟩
  have km : 0 < kap L ħ n * ((n : ℝ) + 1) := by positivity
  have hF0 : 0 ≤ F := by rw [hF, farN]; positivity
  have hS0 := snap hL hħ hμ0 t hϑ hG hq1.le hqE he
  have hfle : (2 + 2 / μ) * (μ / 2 * e + 2 * G ^ 2 * (kap L ħ n * ((n : ℝ) + 1))) + (1 + 4 * G ^ 2) * (kap L ħ n * ((n : ℝ) + 1)) ≤ F := by
    have h1 : 2 / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    have h2 : 0 ≤ μ / 2 * e + 2 * G ^ 2 * (kap L ħ n * ((n : ℝ) + 1)) := by positivity
    rw [hF, farN]
    nlinarith
  have hS := hS0.mono (show E + kap L ħ n ≤ E + 1 by linarith) hfle (div_le_div_of_nonneg_right (show E + kap L ħ n ≤ E + 1 by linarith) hμ0.le)
  obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ t (embU n 1 (q t)) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = dsU hL hħ μ t u := ⟨_, rfl⟩
  rw [← hu, ← hp] at hS
  have huS : uS hL hħ μ q t = u := by rw [hu]; rfl
  rw [← hF, huS]
  obtain ⟨s, hs⟩ : ∃ s, s = √F := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = F := by rw [hs]; exact Real.sq_sqrt hF0
  obtain ⟨N, hN⟩ : ∃ N, N = √((E + 1) / μ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Real.sqrt_nonneg _
  have hN1 : N ≤ r₁ := by rw [hN, hr₁]; exact Real.sqrt_le_sqrt (div_le_self (by linarith) hμ)
  rw [← hs, ← hN]
  obtain ⟨er, her⟩ : ∃ x, x = erW n e₀ N s := ⟨_, rfl⟩
  have i0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have s20 := sq_nonneg s
  have er0 : 0 ≤ er := by rw [her, erW]; positivity
  have er1 : e₀ + 1 / ((n : ℝ) + 1) + F ≤ er := by rw [her, erW, hs2]; linarith
  have er2 : N ≤ er := by rw [her, erW]; linarith
  have er3 : s ≤ er := by rw [her, erW]; linarith
  have er4 : s ^ 2 ≤ er := by rw [her, erW]; linarith
  have er6 : e₀ ≤ er := by rw [her, erW]; linarith
  rw [← her]
  have hHj : ∀ j : Fin (n + 1), |h.1 (pls L n j)| ≤ H := fun j => hH _
  have near1 : ∀ j, h.1 (pls L n j) ≠ 0 → ∀ z, ϑ z ≠ 1 → ∃ g : W, g • z j ∈ Near c D η U₁ e₀ := fun j hne z hz => by
    obtain ⟨g, hg⟩ := near z hz
    exact ⟨g, hSn (hg j (Or.inl hne)).1⟩
  have root : ∀ x : ℝ, 0 ≤ x → √(x * (E + 1 + F)) ≤ √x * (r₁ + s) := fun x hx => by
    rw [Real.sqrt_mul hx]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [hr₁, hs]
    exact ar_root (add_nonneg hE0 zero_le_one) hF0
  -- the current
  have dm := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_cw hL hħ S.ct j (hj j) (hcc j) (fun F z => field_eq S.ct.wl S.ct.one S.cη S.KU j (hk j) cr F z) (h' j) hq hμ0 ht').const_mul (h.1 (pls L n j))
  refine ⟨_, _, dm, HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ => (hasDerivAt_ps hL hħ (hk j) hq hμ0 ht').const_mul (h.1 (pls L n j))), ?_, ?_⟩
  · rw [← hu, ← hp]
    have c1 := force hj hk hn hħ hX hS he₀ hSn hS2 near
    have c2 := w_cut S hj h' hk cr hcc hkp hS hB' hHj near1
    have c3 := w_p hj hk cr hcc hL hħ hS hHj
    have e1 : ∑ j, h.1 (pls L n j) * (kap L ħ n * (-(epl ħ t * wq (wV S.ct j) _ (wV_le S.ct j) ((hj j).mulQ u)) - 2 * (⟪dU j (hj j) (hcc j) u, (hj j).cm (h' j) u⟫_ℂ).re) - 2 * ħ * (⟪embU n 1 ((hj j).mulQ p), dU j (hj j) (hcc j) u⟫_ℂ).im) - Real.exp (-2 * t) * gT (Test.D (Test.D h)).1 hk L u =
        -(∑ j, h.1 (pls L n j) * (kap L ħ n * (epl ħ t * wq (wV S.ct j) _ (wV_le S.ct j) ((hj j).mulQ u))) + Real.exp (-2 * t) * (L / ((n : ℝ) + 1) * ∑ j, (Test.D (Test.D h)).1 (pls L n j) * ps (hk j) u)) -
          (∑ j, h.1 (pls L n j) * (kap L ħ n * (2 * (⟪dU j (hj j) (hcc j) u, (hj j).cm (h' j) u⟫_ℂ).re))) - (∑ j, h.1 (pls L n j) * (2 * ħ * (⟪embU n 1 ((hj j).mulQ p), dU j (hj j) (hcc j) u⟫_ℂ).im)) := by
      rw [gT]
      simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    refine le_trans (le_of_eq (congrArg abs e1)) ?_
    have q1 := root (8 * Cc ^ 2 * B ^ 2) (by positivity)
    have q2 : √((2 * B' ^ 2 + 16 * B ^ 2) * F) = b₂ * s := by rw [Real.sqrt_mul (by positivity), hb₂, hs]
    rw [← hb₁] at q1
    rw [q2] at c2
    rw [← hN, ← hr₂] at c3
    have c1' := c1.trans (mul_le_mul_of_nonneg_left er1 hQ)
    have c2' : 2 * H * (√(8 * Cc ^ 2 * B ^ 2 * (E + 1 + F)) * (b₂ * s)) ≤ 2 * H * (b₁ * b₂ * (r₁ + 1)) * er := by
      have a1 : (r₁ + s) * s ≤ (r₁ + 1) * er := ar_one hr₁0 er3 er4
      calc _ ≤ 2 * H * (b₁ * (r₁ + s) * (b₂ * s)) := by gcongr
        _ = 2 * H * (b₁ * b₂) * ((r₁ + s) * s) := by ring
        _ ≤ 2 * H * (b₁ * b₂) * ((r₁ + 1) * er) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = _ := by ring
    have c3' : 2 * H * B * N * (r₂ * √(8 * Cc ^ 2 * B ^ 2 * (E + 1 + F))) ≤ 2 * H * B * (r₂ * b₁ * (r₁ + r₁)) * er := by
      have a1 : N * (r₁ + s) ≤ (r₁ + r₁) * er := ar_two hr₁0 hs0 er2 hN1 er3
      calc _ ≤ 2 * H * B * N * (r₂ * (b₁ * (r₁ + s))) := by gcongr
        _ = 2 * H * B * (r₂ * b₁) * (N * (r₁ + s)) := by ring
        _ ≤ 2 * H * B * (r₂ * b₁) * ((r₁ + r₁) * er) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = _ := by ring
    have f := ar_four (d := 0) (D := 0) c1' (c2.trans c2') (c3.trans c3') (by rw [abs_zero])
    rw [add_zero] at f
    refine f.trans ?_
    have g : Q * er + 2 * H * (b₁ * b₂ * (r₁ + 1)) * er + 2 * H * B * (r₂ * b₁ * (r₁ + r₁)) * er + 0 = T₁ * er := by rw [hT₁]; ring
    rw [g]; exact mul_le_mul_of_nonneg_right (by linarith) er0
  · rw [← hu, ← hp]
    have v1 := w_vel S hj hk cr hcc hL hħ hS hHj hBe he₀ near1
    have v3 : |L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (2 * (⟪embU n 1 p, bmul (hk j).fn Bf (hk j).fn_le (embU n 1 u)⟫_ℂ).re)| ≤ L * H * (2 * Bf * N) :=
      sum_pl hL hH0 hHj (fun j _ => by rw [hN]; exact pos_p hS (hk j)) (by positivity)
    have e3 : L / ((n : ℝ) + 1) * (2 * kap L ħ n / ħ) = ħ := by rw [kap, dens₀]; field_simp
    have e4 : L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (2 * kap L ħ n / ħ * (∑ i, ∑ b, ⟪bmul ((hk j).gr i b) Bf ((hk j).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - 2 * (⟪embU n 1 p, bmul (hk j).fn Bf (hk j).fn_le (embU n 1 u)⟫_ℂ).re) - mT h.1 hj hk cr hcc L ħ u =
        ∑ j, h.1 (pls L n j) * (ħ * (gcW (hk j) u - cw j (hj j) (hcc j) u)) - L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (2 * (⟪embU n 1 p, bmul (hk j).fn Bf (hk j).fn_le (embU n 1 u)⟫_ℂ).re) := by
      have a1 : ∀ j, (∑ i, ∑ b, ⟪bmul ((hk j).gr i b) Bf ((hk j).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im = gcW (hk j) u := fun j => by simp only [gcW, Complex.im_sum]
      simp only [a1, mul_sub, Finset.sum_sub_distrib, mT]
      have a2 : L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (2 * kap L ħ n / ħ * gcW (hk j) u) = ∑ j, h.1 (pls L n j) * (ħ * gcW (hk j) u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by linear_combination (h.1 (pls L n j) * gcW (hk j) u) * e3
      rw [a2]; ring
    refine le_trans (le_of_eq (congrArg abs e4)) ((abs_sub _ _).trans ?_)
    rw [← hs, ← hr₂, ← hr₃] at v1
    have v1' : H * (Bf * e₀ + Bf * (1 + Be) * s) * (r₂ * r₃) ≤ H * (Bf + Bf * (1 + Be)) * (r₂ * r₃) * er := by
      have a1 : Bf * e₀ + Bf * (1 + Be) * s ≤ (Bf + Bf * (1 + Be)) * er := ar_three hBf (by positivity) er6 er3
      calc _ ≤ H * ((Bf + Bf * (1 + Be)) * er) * (r₂ * r₃) := by gcongr
        _ = _ := by ring
    have v3' : L * H * (2 * Bf * N) ≤ L * H * (2 * Bf) * er := by
      calc _ = L * H * (2 * Bf) * N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left er2 (by positivity)
    have f := add_le_add (v1.trans v1') (v3.trans v3')
    refine f.trans ?_
    have g : H * (Bf + Bf * (1 + Be)) * (r₂ * r₃) * er + L * H * (2 * Bf) * er = T₂ * er := by rw [hT₂]; ring
    rw [g]; exact mul_le_mul_of_nonneg_right (by linarith) er0

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.one_time
