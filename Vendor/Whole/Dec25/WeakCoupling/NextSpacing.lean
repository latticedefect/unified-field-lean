import Vendor.Whole.Dec25.WeakCoupling.BigLink
import Vendor.Whole.Dec25.ToricCode.SheetBridge

/-!
# The next spacing: a drop of the same size at every one of the first doublings

Tom, 2026-12-25: "Go to next spacing"; "look at it like miller planes on a node".

Wilson's SU(2) state on `(ℤ/L)⁴`, every plaquette in the weight. After blocking to the spacing `r = 2ᵏ` the straight lines of `r` links are left (`grid`), and the big plaquettes made of them.
The current here is the twist current of the coarse lattice at one big link, `β (c₁(P₊) − c₁(P₋))`, `P±` the two big plaquettes of a plane that meet there, read at its end (`BigLink.bigCur`).

* `bigCur_seen`: it is seen at its own spacing with nothing lost, so all of its drop comes at the doubling from `2ᵏ` to `2ᵏ⁺¹`.
* **`step_floor`**: that drop is at least `M²/(18 + 6/β)`, `M` the mean of the big plaquette: the same closing on itself as for one small link (`DropSquare`), with the small plaquette
  replaced by the big one.
* **`big_mean_ge`**: `|M| ≥ m^(4ᵏ)`, `m` the mean plaquette. Used by name: ym_gap's `time_doubling`, `space_doubling` (reflection positivity) through `RH.ToricCode.wilsonExpectation_rect`.
* **`doubling_floor`**: so the drop at the doubling `k` is at least `m^(2·4ᵏ)/(18 + 6/β)`, at every coupling and on every size of lattice.
* **`fixed_drop`**: at least `1/73` at every doubling with `256 · 16ᵏ ≤ β`: about `¼ log₂(β/256)` doublings, more and more as the coupling weakens.

Computed on `8⁴`: averaging one fine link of the big link already removes 0.29, 0.74, 1.23 at the spacings 1, 2, 4 (`β = 256`), and 0.31, 0.72, 1.19 at `β = 8`.

What is not here. Each spacing has its own current, the twist of the coarse lattice at that spacing with the factor `β` of the fine one. For `k ≥ 1` it is not the derivative of Wilson's action,
so these drops are not yet the drops of one twist on the walls of a block; that needs what the wall twist looks like after `k` steps. And the number of doublings is of the size `log β`,
while weak coupling needs of the size `β` of them. So no gap follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink)
open YMIRBasin.ConcreteLink (Link)
open YMCentre.Compactified (halfReTr)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)
open RH.ToricCode (rowHol rectHol wilsonExpectation_rect re_rect_pubEquiv)

/-! ### The step from the spacing `r` to `2r` -/

section Step

variable {L : ℕ} [NeZero L] {β : ℝ} {x : LatticeSite L} {ρ σ : Fin 4} {r : ℕ}

/-- The rotation of all the frames keeps what the coarse lattice shows. -/
lemma grid_turn (r : ℕ) : Measurable[grid L r, grid L r] (gaugeTransform fun _ => turn : LatticeConfig 2 L → LatticeConfig 2 L) := by
  have hc : Measurable fun u : SUN 2 => turn * u * turn⁻¹ := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hφ : Measurable fun (V : {y : LatticeSite L // Coarse r y} × Fin 4 → SUN 2) (l : {y : LatticeSite L // Coarse r y} × Fin 4) => turn * V l * turn⁻¹ :=
    measurable_pi_lambda _ fun l => hc.comp (measurable_pi_apply l)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨_, hφ ht, ?_⟩
  ext U
  simp only [Set.mem_preimage, lineHol_gauge]

lemma coarse_back (hr : r ∣ L) (hx : Coarse r x) : Coarse r (back x σ r) := fun i => by
  by_cases hi : i = σ
  · subst hi
    rw [back, along_self, ZMod.val_add, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hr).mpr (dvd_add (hx i) ((Nat.dvd_mod_iff hr).mpr (Nat.dvd_sub hr dvd_rfl)))
  · rw [back_ne hi]; exact hx i

/-- **The current at a big link is seen at its own spacing, with nothing lost.** -/
lemma bigCur_seen (hr : r ∣ L) (hx : Coarse r x) : StronglyMeasurable[grid L r] (bigCur c1 x ρ σ r) := by
  have hb := coarse_back (σ := σ) hr hx
  have hF : Measurable[grid L r] (bigF x ρ σ r) :=
    (((line_seen (coarse_along hr hx ρ) σ).mul (line_seen (coarse_along hr hx σ) ρ).inv).mul (line_seen hx σ).inv).mul (line_seen hx ρ)
  have hB : Measurable[grid L r] (bigB x ρ σ r) :=
    (((line_seen (coarse_along hr hb ρ) σ).inv.mul (line_seen hb ρ).inv).mul (line_seen hb σ)).mul (line_seen hx ρ)
  exact ((continuous_c1.measurable.comp hF).sub (continuous_c1.measurable.comp hB)).stronglyMeasurable

/-- **The doubling from the spacing `2ᵏ` to `2ᵏ⁺¹`**: for the twist current at a big link that the doubling averages away, the drop is at least `M²/(18 + 6/β)`, `M` the mean of the big
plaquette of side `2ᵏ`. -/
theorem step_floor (hβ : 0 < β) {k : ℕ} (hL : 2 ^ (k + 1) ∣ L) (hσ : σ ≠ ρ) (hx : Coarse (2 ^ k) x) {i : Fin 4} (hi : i ≠ ρ) (hxi : ¬ 2 ^ (k + 1) ∣ (x i).val) :
    (∫ U, c0 (bigB x ρ σ (2 ^ k) U) ∂(wilsonLaw L β)) ^ 2 / (18 + 6 / β) ≤
      drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * bigCur c1 x ρ σ (2 ^ k) U) k := by
  have := wilsonLaw_prob (L := L) β
  have hk : 2 ^ k ∣ L := (pow_dvd_pow 2 k.le_succ).trans hL
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hLe : 2 ^ (k + 1) ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  have hlt : 2 ^ k < L := by rw [pow_succ] at hLe; omega
  have hb : Blind (grid L (2 ^ (k + 1))) (last x ρ (2 ^ k)) ρ := grid_blind_link hi (by rw [last, along_ne _ hi]; exact hxi)
  have h := big_floor (β := β) (x := x) (ρ := ρ) (σ := σ) (r := 2 ^ k) (m := grid L (2 ^ (k + 1))) (by omega) hβ (grid_le _) (grid_turn _) hσ h1 hlt hb
  refine h.trans (le_of_eq ?_)
  have cZ : Continuous (bigCur (L := L) c1 x ρ σ (2 ^ k)) := continuous_bigCur continuous_c1
  have sZ : StronglyMeasurable[grid L (2 ^ k)] fun U => β * bigCur c1 x ρ σ (2 ^ k) U := (bigCur_seen hk hx).const_mul β
  have e : (wilsonLaw L β)[fun U => β * bigCur c1 x ρ σ (2 ^ k) U | grid L (2 ^ k)] = fun U => β * bigCur c1 x ρ σ (2 ^ k) U :=
    condExp_of_stronglyMeasurable (grid_le _) sZ (ic (continuous_const.mul cZ))
  rw [drop, e, ← integral_const_mul]
  refine (integral_congr_ae ?_).symm
  filter_upwards [condVar_smul (μ := wilsonLaw L β) (m := grid L (2 ^ (k + 1))) β (bigCur c1 x ρ σ (2 ^ k))] with U hU
  exact hU

end Step

/-! ### The mean of the big plaquette -/

section Loop

open YangMills (timeAxis Axis)
open YangMills.WilsonDoubling (coreHaar rect loopValue time_doubling space_doubling integral_rect_corner integral_rect_perm perm)
open RH.OpenaiLawBridge RH.ToricCode

lemma rowHol_eq_line {L : ℕ} [NeZero L] (U : LatticeConfig 2 L) (y : LatticeSite L) (ν : Fin 4) (k : ℕ) : rowHol U y ν k = lineHol U ν k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rowHol, ih, lineHol_add]
    have e : y + Pi.single ν (k : ZMod L) = along y ν k := by
      funext i
      by_cases hi : i = ν
      · subst hi; rw [along_self]; simp
      · rw [along_ne _ hi]; simp [Pi.single_eq_of_ne hi]
    rw [e]; simp [lineHol]

lemma halfReTr_c0 (U : SUN 2) : halfReTr U = c0 U := halfReTr_eq U

variable {l : ℕ+} {β : ℝ}

lemma exists_perm : ∀ μ ν : Fin 4, μ ≠ ν → ∃ s : Equiv.Perm (Fin 4), s 0 = μ ∧ s 3 = ν := by decide

/-- The mean of the loop does not depend on its corner or its plane. -/
lemma loop_any (x : Fin 4 → ZMod (l : ℕ)) {μ ν : Fin 4} (h : μ ≠ ν) (R : ℕ) :
    ∫ U, rect (g := suGroup 1) (l := l) U x μ ν R R ∂YangMills.wilsonLaw (suGroup 1) l β (coreHaar (suGroup 1)) =
      ∫ U, rect (g := suGroup 1) (l := l) U 0 0 timeAxis R R ∂YangMills.wilsonLaw (suGroup 1) l β (coreHaar (suGroup 1)) := by
  obtain ⟨s, h0, h3⟩ := exists_perm μ ν h
  have hp := integral_rect_perm (g := suGroup 1) (l := l) β s 0 0 timeAxis R R
  rw [← hp, integral_rect_corner (coreHaar (suGroup 1)) β x, integral_rect_corner (coreHaar (suGroup 1)) β ((perm s).act 0)]
  have e3 : s timeAxis = ν := h3
  rw [h0, e3]

/-- The value of the loop of side `R` in the plane of `μ`, `ν`: the same at every corner and in every plane. -/
lemma loop_mean (x : LatticeSite (l : ℕ)) {μ ν : Fin 4} (h : μ ≠ ν) (R : ℕ) :
    |∫ U, c0 (rectHol U x μ ν R R) ∂(wilsonLaw (l : ℕ) β)| = loopValue l (coreHaar (suGroup 1)) β 0 timeAxis R R := by
  have e0 : ∫ U, c0 (rectHol U x μ ν R R) ∂(wilsonLaw (l : ℕ) β) = wilsonExpectation 2 (l : ℕ) β (fun U => halfReTr (rectHol U x μ ν R R)) := by
    rw [wilsonLaw_mean]; simp only [halfReTr_eq]
  rw [e0, wilsonExpectation_rect, loop_any x h R, loopValue]
  set J := ∫ U, rect (g := suGroup 1) (l := l) U 0 0 timeAxis R R ∂YangMills.wilsonLaw (suGroup 1) l β (coreHaar (suGroup 1)) with hJ
  have hc : (starRingEnd ℂ) J = J := by
    have h1 := loop_any (l := l) (β := β) 0 (μ := timeAxis) (ν := 0) (by decide) R
    rw [hJ, ← integral_conj, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    exact (YangMills.WilsonDoubling.rect_reverse U 0 0 timeAxis R R).symm
  have hre : ((J.re : ℝ) : ℂ) = J := Complex.conj_eq_iff_re.mp hc
  conv_rhs => rw [← hre]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- **Doubling both sides of a loop at most takes its value to the fourth power** (`time_doubling`, `space_doubling`). -/
lemma loop_double {L' : ℕ} (hl : l.val = 2 * L') (R : ℕ) (hR : R ≤ L') :
    loopValue l (coreHaar (suGroup 1)) β 0 timeAxis R R ^ 4 ≤ loopValue l (coreHaar (suGroup 1)) β 0 timeAxis (2 * R) (2 * R) := by
  have h1 := time_doubling (g := suGroup 1) hl (coreHaar (suGroup 1)) β (i := 0) (by decide) R R hR
  have h2 := space_doubling (g := suGroup 1) hl β (i := 0) (by decide) R (2 * R) hR
  have h0 : 0 ≤ loopValue l (coreHaar (suGroup 1)) β 0 timeAxis R R := norm_nonneg _
  calc _ = (loopValue l (coreHaar (suGroup 1)) β 0 timeAxis R R ^ 2) ^ 2 := by ring
    _ ≤ (loopValue l (coreHaar (suGroup 1)) β 0 timeAxis R (2 * R)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ _ := h2

lemma loop_pow {L' : ℕ} (hl : l.val = 2 * L') (k : ℕ) (hk : 2 ^ k ≤ 2 * L') :
    loopValue l (coreHaar (suGroup 1)) β 0 timeAxis 1 1 ^ 4 ^ k ≤ loopValue l (coreHaar (suGroup 1)) β 0 timeAxis (2 ^ k) (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by rw [pow_succ] at hk; omega)
    have h0 : 0 ≤ loopValue l (coreHaar (suGroup 1)) β 0 timeAxis 1 1 := norm_nonneg _
    have h2 := loop_double (β := β) hl (2 ^ k) (by rw [pow_succ] at hk; omega)
    calc _ = (loopValue l (coreHaar (suGroup 1)) β 0 timeAxis 1 1 ^ 4 ^ k) ^ 4 := by rw [← pow_mul, ← pow_succ]
      _ ≤ (loopValue l (coreHaar (suGroup 1)) β 0 timeAxis (2 ^ k) (2 ^ k)) ^ 4 := pow_le_pow_left₀ (pow_nonneg h0 _) h1 4
      _ ≤ _ := by rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, mul_comm]]; exact h2

/-- The big plaquette is a rectangle walked round. -/
lemma c0_bigB {L : ℕ} [NeZero L] {r : ℕ} (hr : r ≤ L) (x : LatticeSite L) (ρ σ : Fin 4) (U : LatticeConfig 2 L) :
    c0 (bigB x ρ σ r U) = c0 (rectHol U (back x σ r) ρ σ r r) := by
  have e1 : ∀ (y : LatticeSite L) (ν : Fin 4) (k : ℕ), y + Pi.single ν (k : ZMod L) = along y ν k := fun y ν k => by
    funext i
    by_cases hi : i = ν
    · subst hi; rw [along_self]; simp
    · rw [along_ne _ hi]; simp [Pi.single_eq_of_ne hi]
  rw [← c0_inv (rectHol U (back x σ r) ρ σ r r), rectHol, e1, e1, back_along hr]
  simp only [rowHol_eq_line]
  rw [bigB, mul_assoc, half_comm]
  congr 1; group

/-- **The mean of the big plaquette of side `2ᵏ` is at least `m^(4ᵏ)`**, `m` the mean plaquette. -/
theorem big_mean_ge {k : ℕ} (hk : 2 ^ (k + 1) ∣ (l : ℕ)) (x : LatticeSite (l : ℕ)) {ρ σ : Fin 4} (hσ : σ ≠ ρ) :
    |meanFull (l : ℕ) β 0 0 1| ^ 4 ^ k ≤ |∫ U, c0 (bigB x ρ σ (2 ^ k) U) ∂(wilsonLaw (l : ℕ) β)| := by
  have hle : 2 ^ (k + 1) ≤ (l : ℕ) := Nat.le_of_dvd l.pos hk
  obtain ⟨L', hL'⟩ : 2 ∣ (l : ℕ) := (dvd_pow_self 2 k.succ_ne_zero).trans hk
  have h := loop_pow (l := l) (β := β) hL' k (by rw [← hL']; exact (Nat.pow_le_pow_right two_pos k.le_succ).trans hle)
  have e1 : |meanFull (l : ℕ) β 0 0 1| = loopValue l (coreHaar (suGroup 1)) β 0 timeAxis 1 1 := by
    rw [← loop_mean (l := l) (β := β) 0 (show (0 : Fin 4) ≠ 1 by decide) 1, meanFull]
    simp only [rectHol_one]
  simp only [c0_bigB ((Nat.pow_le_pow_right two_pos k.le_succ).trans hle)]
  rw [e1, loop_mean _ hσ.symm]
  exact h

/-- **The floor at every doubling**: for the twist current at a big link of side `2ᵏ` that the doubling to `2ᵏ⁺¹` averages away, the drop is at least `m^(2·4ᵏ)/(18 + 6/β)`, `m` the mean
plaquette, at every coupling `β > 0` and on every size of lattice that the doublings divide. -/
theorem doubling_floor (hβ : 0 < β) {k : ℕ} (hk : 2 ^ (k + 1) ∣ (l : ℕ)) {x : LatticeSite (l : ℕ)} {ρ σ i : Fin 4} (hσ : σ ≠ ρ) (hx : Coarse (2 ^ k) x) (hi : i ≠ ρ)
    (hxi : ¬ 2 ^ (k + 1) ∣ (x i).val) :
    meanFull (l : ℕ) β 0 0 1 ^ (2 * 4 ^ k) / (18 + 6 / β) ≤
      drop (wilsonLaw (l : ℕ) β) (fun j => grid (l : ℕ) (2 ^ j)) (fun U => β * bigCur c1 x ρ σ (2 ^ k) U) k := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (step_floor hβ hk hσ hx hi hxi)
  have h := pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) (big_mean_ge (β := β) hk x hσ) 2
  rw [sq_abs, ← pow_mul, mul_comm (4 ^ k) 2, pow_mul, sq_abs, ← pow_mul] at h
  exact h

/-- **A drop of the same size at every one of the first doublings**: at least `1/73` at the doubling `k`, as long as `256 · 16ᵏ ≤ β`. -/
theorem fixed_drop {k : ℕ} (hβ : 256 * 16 ^ k ≤ β) (hk : 2 ^ (k + 1) ∣ (l : ℕ)) {x : LatticeSite (l : ℕ)} {ρ σ i : Fin 4} (hσ : σ ≠ ρ) (hx : Coarse (2 ^ k) x) (hi : i ≠ ρ)
    (hxi : ¬ 2 ^ (k + 1) ∣ (x i).val) :
    1 / 73 ≤ drop (wilsonLaw (l : ℕ) β) (fun j => grid (l : ℕ) (2 ^ j)) (fun U => β * bigCur c1 x ρ σ (2 ^ k) U) k := by
  have h16 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  have hβ1 : 256 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  refine le_trans ?_ (doubling_floor hβ0 hk hσ hx hi hxi)
  set N : ℝ := (4 : ℝ) ^ k with hN
  have N1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hs : 16 * N ≤ √β := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (16 * N) ^ 2 = 256 * 16 ^ k := by rw [hN, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [this]; exact hβ
  have hm := meanPlaquette_ge (L := (l : ℕ)) hβ0 0 (show (0 : Fin 4) ≠ 1 by decide)
  have hq : 8 / √β ≤ 1 / (2 * N) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  set m := meanFull (l : ℕ) β 0 0 1
  have hb := one_add_mul_le_pow (a := m - 1) (by have : 1 / (2 * N) ≤ 1 := by { rw [div_le_one (by linarith)]; linarith }
                                                 linarith) (4 ^ k)
  have e : ((4 ^ k : ℕ) : ℝ) = N := by push_cast; rfl
  rw [e, add_sub_cancel] at hb
  have h2 : N * (m - 1) ≥ -(1 / 2) := by
    have h3 : -(1 / (2 * N)) ≤ m - 1 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ N)
    have h5 : N * -(1 / (2 * N)) = -(1 / 2) := by field_simp
    linarith
  have h6 : 1 / 2 ≤ m ^ 4 ^ k := by linarith
  have h7 : 1 / 4 ≤ m ^ (2 * 4 ^ k) := by rw [mul_comm, pow_mul]; nlinarith
  have h8 : 6 / β ≤ 1 / 4 := by rw [div_le_iff₀ hβ0]; linarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

end Loop

end RH.SharedLink

end
