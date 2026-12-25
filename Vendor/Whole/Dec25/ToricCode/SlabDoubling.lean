import Vendor.Whole.Dec23.OneBox.Doubling

/-!
# The slab: doubling both sides of the twist plane raises the flux weight to the fourth power

Tom, 2026-12-25: "look at the slab". `RH.OneBox.Box Z` is a partition function of four periods, a sum of powers in each and
unchanged when two periods are exchanged. A flux sector `F` of it (`FluxBox Z F`) is nonnegative, less than half of `Z`,
a sum of powers in the first period (so doubling that period at most squares it), and unchanged when the first two periods,
the two sides of the twist plane, are exchanged. Write `φ = F / Z` for the weight of the flux (`frac`) and call
`Z(2t, …) / Z(t, …)²` the purity.

* `FluxBox.frac_double`: with purity at least `1 − v`, `φ(2t, a, b, c) ≤ φ(t, a, b, c)² / (1 − v)`.
* `FluxBox.plane_step`: on a box `N × 2N × b × c` with purity at least `1 − v`, `v ≤ 1/16`, doubling both sides gives
  `φ(2N, 4N, b, c) ≤ φ(N, 2N, b, c)⁴ / (1 − v)³`, and the purity on the new box is again at least `1 − v`
  (`RH.OneBox.Spectral.double`, `RH.OneBox.Box.side`).
* **`FluxBox.slab_area`**: so from one box `M × 2M × b × c`, after `k` doublings of both sides,
  `φ(2^k M, 2^{k+1} M, b, c) ≤ (1 − v) (φ(M, 2M, b, c) / (1 − v))^{4^k}`: the exponent is the area of the twist plane in
  units of the first box, at fixed transverse sides `b, c`.
* **`FluxBox.slab_area_le`**: since `φ < ½` always and `1 − v ≥ 15/16`, this is at most `(8/15)^{4^k}`. No smallness of the
  flux is asked, only one box that is nearly pure.

The transverse sides, with `W = Z − 2F` the twisted partition function (`twisted`), so that `1 − 2φ = W / Z`:

* **`FluxBox.transverse_identity`**: doubling a transverse side is exact,
  `1 − 2φ(t, a, 2b, c) = (W(2b)/W(b)²) / (Z(2b)/Z(b)²) · (1 − 2φ(t, a, b, c))²`: the square, times the ratio of the
  twisted purity to the untwisted one. It is the definition multiplied out.
* `FluxBox.transverse_double`: if that ratio is at least `1 − δ`, then `φ(2b) ≤ 2 φ(b) + δ/2`: the flux weight at most
  doubles, as the number of places for the flux does, up to `δ`.

What is not here: a bound on that ratio. In the slab the transverse sides `b, c` do not move; the rate for each unit of
area is `log (15/8)` over the area `2M²` of the first box, and the first box has to be nearly pure, which for thicker slabs
asks for a larger `M`. So `slab_area` is an area law in the twist plane on a slab of fixed thickness. For the full
four-dimensional box, where all four sides grow together, `transverse_double` shows what is missing: the twisted purity
against the untwisted one in the transverse directions, to an error `δ` as small as the flux weight itself.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open RH.OneBox

/-- A box `Z` with a flux sector `F`: nonnegative, less than half of `Z`, at most squared when the first period is doubled,
and unchanged when the first two periods are exchanged. -/
structure FluxBox (Z F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  box : Box Z
  nonneg : ∀ t a b c, 2 ≤ t → 0 ≤ F t a b c
  lt_half : ∀ t a b c, 2 ≤ t → 2 * F t a b c < Z t a b c
  sq_le : ∀ t a b c, 2 ≤ t → F (2 * t) a b c ≤ F t a b c ^ 2
  swap₁ : ∀ t a b c, 2 ≤ t → 2 ≤ a → F t a b c = F a t b c

/-- The weight of the flux sector. -/
def frac (Z F : ℕ → ℕ → ℕ → ℕ → ℝ) (t a b c : ℕ) : ℝ := F t a b c / Z t a b c

namespace FluxBox

variable {Z F : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem frac_nonneg (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) : 0 ≤ frac Z F t a b c :=
  div_nonneg (h.nonneg t a b c ht) (h.box.pos t a b c).le

theorem frac_lt_half (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) : frac Z F t a b c < 1 / 2 := by
  unfold frac
  rw [div_lt_iff₀ (h.box.pos t a b c)]
  linarith [h.lt_half t a b c ht]

theorem frac_swap (h : FluxBox Z F) {t a : ℕ} (ht : 2 ≤ t) (ha : 2 ≤ a) (b c : ℕ) :
    frac Z F t a b c = frac Z F a t b c := by
  unfold frac
  rw [h.swap₁ t a b c ht ha, h.box.swap₁ t a b c]

/-- **Doubling the period**: the flux weight is at most its square over the purity. -/
theorem frac_double (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {v : ℝ} (hv : v < 1)
    (hp : 1 - v ≤ Z (2 * t) a b c / Z t a b c ^ 2) :
    frac Z F (2 * t) a b c ≤ frac Z F t a b c ^ 2 / (1 - v) := by
  have hZ := h.box.pos t a b c
  have hZ2 := h.box.pos (2 * t) a b c
  have hF := h.sq_le t a b c ht
  have hv1 : (0 : ℝ) < 1 - v := by linarith
  rw [le_div_iff₀ (by positivity)] at hp
  unfold frac
  rw [div_pow, div_div, div_le_div_iff₀ hZ2 (mul_pos (pow_pos hZ 2) hv1)]
  calc F (2 * t) a b c * (Z t a b c ^ 2 * (1 - v)) ≤ F t a b c ^ 2 * (Z t a b c ^ 2 * (1 - v)) :=
        mul_le_mul_of_nonneg_right hF (mul_nonneg (sq_nonneg _) hv1.le)
    _ = F t a b c ^ 2 * ((1 - v) * Z t a b c ^ 2) := by ring
    _ ≤ F t a b c ^ 2 * Z (2 * t) a b c := mul_le_mul_of_nonneg_left hp (sq_nonneg _)

/-- **One step**: both sides of the twist plane doubled. The flux weight is at most its fourth power over `(1 − v)³`, and
the new box is again pure to `1 − v`. -/
theorem plane_step (h : FluxBox Z F) {N b c : ℕ} (hN : 2 ≤ N) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 16)
    (hp : 1 - v ≤ Z (2 * N) (2 * N) b c / Z N (2 * N) b c ^ 2) :
    frac Z F (2 * N) (2 * (2 * N)) b c ≤ frac Z F N (2 * N) b c ^ 4 / (1 - v) ^ 3 ∧
      1 - v ≤ Z (2 * (2 * N)) (2 * (2 * N)) b c / Z (2 * N) (2 * (2 * N)) b c ^ 2 := by
  have hb := h.box
  -- the purity after one doubling of the period
  have d0 := (hb.spec (2 * N) b c).double hN (hb.pos _ _ _ _) (hb.pos _ _ _ _) (by linarith) hp
  -- the purity on the box with the other side doubled, and after doubling the period there
  have s1 := hb.side hN hv0 (by linarith) hp
  have d1 := (hb.spec (2 * (2 * N)) b c).double hN (hb.pos _ _ _ _) (hb.pos _ _ _ _) (by linarith) s1
  have hv1 : (0 : ℝ) < 1 - v := by linarith
  refine ⟨?_, by nlinarith⟩
  -- first the period, then the other side
  have f1 := h.frac_double hN (2 * N) b c (by linarith : v < 1) hp
  have p2 : 1 - v ≤ Z (2 * (2 * N)) (2 * N) b c / Z (2 * N) (2 * N) b c ^ 2 := by nlinarith
  have f2 := h.frac_double (t := 2 * N) (by omega) (2 * N) b c (by linarith : v < 1) p2
  rw [h.frac_swap (t := 2 * (2 * N)) (a := 2 * N) (by omega) (by omega)] at f2
  have h0 := h.frac_nonneg (t := 2 * N) (by omega) (2 * N) b c
  calc frac Z F (2 * N) (2 * (2 * N)) b c ≤ frac Z F (2 * N) (2 * N) b c ^ 2 / (1 - v) := f2
    _ ≤ (frac Z F N (2 * N) b c ^ 2 / (1 - v)) ^ 2 / (1 - v) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 f1 2) hv1.le
    _ = frac Z F N (2 * N) b c ^ 4 / (1 - v) ^ 3 := by field_simp

/-- **The slab.** One box `M × 2M × b × c` whose doubling defect is at most `v ≤ 1/16` gives, after `k` doublings of both
sides of the twist plane, the flux weight at most `(1 − v) (φ / (1 − v))^(4^k)`; the box reached is again pure to
`1 − v`. -/
theorem slab_area (h : FluxBox Z F) {M b c : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 16)
    (hp : 1 - v ≤ Z (2 * M) (2 * M) b c / Z M (2 * M) b c ^ 2) (k : ℕ) :
    frac Z F (2 ^ k * M) (2 * (2 ^ k * M)) b c ≤ (1 - v) * (frac Z F M (2 * M) b c / (1 - v)) ^ (4 ^ k) ∧
      1 - v ≤ Z (2 * (2 ^ k * M)) (2 * (2 ^ k * M)) b c / Z (2 ^ k * M) (2 * (2 ^ k * M)) b c ^ 2 := by
  have hv1 : (0 : ℝ) < 1 - v := by linarith
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    exact ⟨by rw [mul_div_cancel₀ _ hv1.ne'], hp⟩
  | succ k ih =>
    obtain ⟨ihf, ihp⟩ := ih
    have hN : 2 ≤ 2 ^ k * M := le_trans hM (Nat.le_mul_of_pos_left M (Nat.two_pow_pos k))
    have e : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    obtain ⟨sf, sp⟩ := h.plane_step hN hv0 hv ihp
    rw [e]
    refine ⟨?_, sp⟩
    have h0 := h.frac_nonneg hN (2 * (2 ^ k * M)) b c
    calc frac Z F (2 * (2 ^ k * M)) (2 * (2 * (2 ^ k * M))) b c
        ≤ frac Z F (2 ^ k * M) (2 * (2 ^ k * M)) b c ^ 4 / (1 - v) ^ 3 := sf
      _ ≤ ((1 - v) * (frac Z F M (2 * M) b c / (1 - v)) ^ (4 ^ k)) ^ 4 / (1 - v) ^ 3 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 ihf 4) (by positivity)
      _ = (1 - v) * (frac Z F M (2 * M) b c / (1 - v)) ^ (4 ^ (k + 1)) := by
          rw [mul_pow, ← pow_mul, pow_succ 4 k]
          field_simp

/-- **The same in numbers**: the flux weight is at most `(8/15)^(4^k)`. -/
theorem slab_area_le (h : FluxBox Z F) {M b c : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 16)
    (hp : 1 - v ≤ Z (2 * M) (2 * M) b c / Z M (2 * M) b c ^ 2) (k : ℕ) :
    frac Z F (2 ^ k * M) (2 * (2 ^ k * M)) b c ≤ ((8 : ℝ) / 15) ^ (4 ^ k) := by
  have hv1 : (0 : ℝ) < 1 - v := by linarith
  have h0 := h.frac_nonneg hM (2 * M) b c
  have h1 := h.frac_lt_half hM (2 * M) b c
  have hψ0 : 0 ≤ frac Z F M (2 * M) b c / (1 - v) := div_nonneg h0 hv1.le
  have hψ : frac Z F M (2 * M) b c / (1 - v) ≤ 8 / 15 := by
    rw [div_le_iff₀ hv1]
    nlinarith
  refine (h.slab_area hM hv0 hv hp k).1.trans ?_
  calc (1 - v) * (frac Z F M (2 * M) b c / (1 - v)) ^ (4 ^ k)
      ≤ 1 * (frac Z F M (2 * M) b c / (1 - v)) ^ (4 ^ k) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hψ0 _)
    _ ≤ (8 / 15 : ℝ) ^ (4 ^ k) := by rw [one_mul]; exact pow_le_pow_left₀ hψ0 hψ _

end FluxBox

/-! ## A transverse side -/

/-- The twisted partition function of a box with a flux sector: `Z − 2F`. -/
def twisted (Z F : ℕ → ℕ → ℕ → ℕ → ℝ) (t a b c : ℕ) : ℝ := Z t a b c - 2 * F t a b c

namespace FluxBox

variable {Z F : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem twisted_pos (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) : 0 < twisted Z F t a b c := by
  unfold twisted
  linarith [h.lt_half t a b c ht]

theorem one_sub_two_frac (h : FluxBox Z F) (t a b c : ℕ) :
    1 - 2 * frac Z F t a b c = twisted Z F t a b c / Z t a b c := by
  have hZ := h.box.pos t a b c
  unfold frac twisted
  field_simp

/-- **A transverse side doubled, exactly**: `1 − 2φ` is squared and multiplied by the ratio of the twisted purity to the
untwisted one. -/
theorem transverse_identity (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) :
    1 - 2 * frac Z F t a (2 * b) c =
      (twisted Z F t a (2 * b) c / twisted Z F t a b c ^ 2) / (Z t a (2 * b) c / Z t a b c ^ 2) *
        (1 - 2 * frac Z F t a b c) ^ 2 := by
  have hZ := h.box.pos t a b c
  have hZ2 := h.box.pos t a (2 * b) c
  have hW := h.twisted_pos ht a b c
  rw [h.one_sub_two_frac, h.one_sub_two_frac]
  field_simp

/-- **A transverse side doubled, as a bound**: if the twisted purity is at least `1 − δ` of the untwisted one, the flux
weight at most doubles, up to `δ/2`. -/
theorem transverse_double (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hq : (1 - δ) * (Z t a (2 * b) c / Z t a b c ^ 2) ≤ twisted Z F t a (2 * b) c / twisted Z F t a b c ^ 2) :
    frac Z F t a (2 * b) c ≤ 2 * frac Z F t a b c + δ / 2 := by
  have hZ := h.box.pos t a b c
  have hZ2 := h.box.pos t a (2 * b) c
  have hp : 0 < Z t a (2 * b) c / Z t a b c ^ 2 := by positivity
  have hφ := h.frac_nonneg ht a b c
  have e := h.transverse_identity ht a b c
  have hr : 1 - δ ≤ (twisted Z F t a (2 * b) c / twisted Z F t a b c ^ 2) / (Z t a (2 * b) c / Z t a b c ^ 2) := by
    rw [le_div_iff₀ hp]; exact hq
  have h2 : (1 - δ) * (1 - 2 * frac Z F t a b c) ^ 2 ≤ 1 - 2 * frac Z F t a (2 * b) c := by
    rw [e]; exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  nlinarith [sq_nonneg (frac Z F t a b c), mul_nonneg hδ0 hφ, mul_nonneg (sub_nonneg.2 hδ) (sq_nonneg (frac Z F t a b c))]

end FluxBox

end RH.ToricCode
