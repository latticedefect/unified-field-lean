import Vendor.Whole.Dec27.WallDrop.SlipDrop
import Vendor.Whole.Dec24.OSFields.WilsonSymmetry
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.Symmetry

/-!
# One corner of the wall: the fine flux against the big plaquettes, exactly

Tom, 2026-12-27: "Start the wall twist. Prove its drop at the fourth doubling; the full 4β count stays open".

At a site `y` a line of `n` links of direction `d` ends. Six plaquettes of side `n` have that line as an edge and are read at `y`: for each other direction `σ` one ahead (`bigF`) and one behind (`bigB`). `six y d c n` is the sum of a coordinate `c` over the six.

* `six_perm`, `six_reflect`, `six_shift`: the state does not change when the axes are permuted, one of them is reflected, or the lattice is shifted, and the six only change places.
* `mean_six`: so each of the six has the same mean of `½tr`, `bigMean`; `corner_same`: and each fine plaquette at `y` the same mean against the six big ones.
* **`corner_flux`**: `β` times the mean of the flux of one fine plaquette at `y`, in one colour, against the six big plaquettes of side `n` in the same colour, is exactly the mean of `½tr` over a big plaquette. For every `β`, `L`, `n < L`. It is the integration by parts at the last fine link, and the symmetry.
* `six_sq_le`: the six together have a mean square of at most `36 (1 − M²)`.

This holds for light as well: nothing here uses that the colours do not commute.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WallDrop

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit RH.SharedLink Filter Topology Finset
open YMCentre.StrongCoupling (updateLink otherDir otherDir_ne shiftBack forwardStaple backwardStaple)
open YMCentre.Reflection (siteReflectSite siteReflectConfig siteReflectConfig_of_ne siteReflectConfig_zero siteReflectSite_latticeShift_of_ne siteReflectSite_zero siteReflectSite_of_ne
  siteReflectConfig_involutive wilsonExpectation_siteReflect)
open RH.OSFields (sitePerm permConfig sitePerm_apply sitePerm_latticeShift)
open YMIRBasin.ConcreteLink (Link)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {d σ ρ : Fin 4} {n : ℕ}

/-! ### Lines under the symmetries -/

lemma along_add_site (x z : LatticeSite L) (ν : Fin 4) (t : ℕ) : along x ν t + z = along (x + z) ν t := by
  funext i
  simp only [along, Pi.add_apply, Function.update_apply]
  by_cases h : i = ν
  · subst h; simp; ring
  · simp [h]

lemma line_shift (z : LatticeSite L) (U : LatticeConfig 2 L) (ν : Fin 4) (t : ℕ) (x : LatticeSite L) : lineHol (configShift z U) ν t x = lineHol U ν t (x + z) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have h : latticeShift x ν + z = latticeShift (x + z) ν := by unfold latticeShift; abel
    rw [lineHol, ih, h, lineHol]; rfl

lemma bigF_shift (z x : LatticeSite L) (U : LatticeConfig 2 L) : bigF x ρ σ n (configShift z U) = bigF (x + z) ρ σ n U := by
  simp only [bigF, line_shift, along_add_site]

lemma bigB_shift (z x : LatticeSite L) (U : LatticeConfig 2 L) : bigB x ρ σ n (configShift z U) = bigB (x + z) ρ σ n U := by
  simp only [bigB, back, line_shift, along_add_site]

lemma line_perm (π : Equiv.Perm (Fin 4)) (U : LatticeConfig 2 L) (ν : Fin 4) (t : ℕ) (x : LatticeSite L) :
    lineHol (permConfig π U) ν t x = lineHol U (π ν) t (sitePerm π x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [lineHol, ih, sitePerm_latticeShift, lineHol]; rfl

lemma perm_along (π : Equiv.Perm (Fin 4)) (x : LatticeSite L) (ν : Fin 4) (t : ℕ) : sitePerm π (along x ν t) = along (sitePerm π x) (π ν) t := by
  funext i
  show Function.update x ν (x ν + (t : ZMod L)) (π.symm i) = Function.update (sitePerm π x) (π ν) (sitePerm π x (π ν) + (t : ZMod L)) i
  rw [Function.update_apply, Function.update_apply]
  have h : (π.symm i = ν) ↔ (i = π ν) := by rw [Equiv.symm_apply_eq]
  by_cases hi : i = π ν
  · rw [if_pos (h.2 hi), if_pos hi, sitePerm_apply]; simp
  · rw [if_neg (mt h.1 hi), if_neg hi, sitePerm_apply]

lemma perm_zero (π : Equiv.Perm (Fin 4)) : sitePerm π (0 : LatticeSite L) = 0 := rfl

lemma bigF_perm (π : Equiv.Perm (Fin 4)) (x : LatticeSite L) (U : LatticeConfig 2 L) : bigF x ρ σ n (permConfig π U) = bigF (sitePerm π x) (π ρ) (π σ) n U := by
  simp only [bigF, line_perm, perm_along]

lemma bigB_perm (π : Equiv.Perm (Fin 4)) (x : LatticeSite L) (U : LatticeConfig 2 L) : bigB x ρ σ n (permConfig π U) = bigB (sitePerm π x) (π ρ) (π σ) n U := by
  simp only [bigB, back, line_perm, perm_along]

lemma line_reflect_ne (U : LatticeConfig 2 L) {ν : Fin 4} (hν : ν ≠ 0) (t : ℕ) (x : LatticeSite L) : lineHol (siteReflectConfig U) ν t x = lineHol U ν t (siteReflectSite x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [lineHol, ih, siteReflectSite_latticeShift_of_ne _ hν, lineHol, siteReflectConfig_of_ne _ _ hν]

lemma line_reflect_zero (U : LatticeConfig 2 L) (t : ℕ) (x : LatticeSite L) : lineHol (siteReflectConfig U) 0 t x = (lineHol U 0 t (siteReflectSite (along x 0 t)))⁻¹ := by
  induction t generalizing x with
  | zero => simp [lineHol]
  | succ t ih =>
    have e1 : along (siteReflectSite (along x 0 (t + 1))) 0 t = siteReflectSite (latticeShift x 0) := by
      funext i
      by_cases h : i = 0
      · subst h
        rw [along_self, siteReflectSite_zero, siteReflectSite_zero, along_self]
        simp [latticeShift]; ring
      · rw [along_ne _ h, siteReflectSite_of_ne _ h, siteReflectSite_of_ne _ h, along_ne _ h]
        simp [latticeShift, Pi.single_eq_of_ne h]
    rw [lineHol, ih, along_shift, siteReflectConfig_zero, lineHol_add, e1]
    simp [lineHol]

/-- A site on the mirror stays. -/
lemma reflect_fix {x : LatticeSite L} (h : x 0 = 0) : siteReflectSite x = x := by
  funext i
  by_cases hi : i = 0
  · subst hi; rw [siteReflectSite_zero, h, neg_zero]
  · exact siteReflectSite_of_ne _ hi

/-- **In the mirror the plaquette ahead is the one behind.** -/
lemma bigF_reflect (hn : n ≤ L) (hρ : ρ ≠ 0) {x : LatticeSite L} (hx : x 0 = 0) (U : LatticeConfig 2 L) : bigF x ρ 0 n (siteReflectConfig U) = bigB x ρ 0 n U := by
  have e1 : siteReflectSite (along x 0 n) = back x 0 n := by
    funext i
    by_cases h : i = 0
    · subst h; rw [siteReflectSite_zero, along_self, back_self hn, hx]; ring
    · rw [siteReflectSite_of_ne _ h, along_ne _ h, back_ne h]
  have e2 : siteReflectSite (along (along x ρ n) 0 n) = along (back x 0 n) ρ n := by
    funext i
    by_cases h : i = 0
    · subst h; rw [siteReflectSite_zero, along_self, along_ne _ hρ.symm, along_ne _ hρ.symm, back_self hn, hx]; ring
    · rw [siteReflectSite_of_ne _ h, along_ne _ h]
      by_cases h2 : i = ρ
      · subst h2; rw [along_self, along_self, back_ne h]
      · rw [along_ne _ h2, along_ne _ h2, back_ne h]
  rw [bigF, bigB, line_reflect_zero, line_reflect_zero, line_reflect_ne _ hρ, line_reflect_ne _ hρ, e1, e2, reflect_fix hx, inv_inv]

lemma bigB_reflect (hn : n ≤ L) (hρ : ρ ≠ 0) {x : LatticeSite L} (hx : x 0 = 0) (U : LatticeConfig 2 L) : bigB x ρ 0 n (siteReflectConfig U) = bigF x ρ 0 n U := by
  rw [← bigF_reflect hn hρ hx, siteReflectConfig_involutive]

lemma bigF_reflect_ne (hρ : ρ ≠ 0) (hσ : σ ≠ 0) {x : LatticeSite L} (hx : x 0 = 0) (U : LatticeConfig 2 L) : bigF x ρ σ n (siteReflectConfig U) = bigF x ρ σ n U := by
  have h1 : (along x ρ n) 0 = 0 := by rw [along_ne _ hρ.symm, hx]
  have h2 : (along x σ n) 0 = 0 := by rw [along_ne _ hσ.symm, hx]
  rw [bigF, line_reflect_ne _ hσ, line_reflect_ne _ hσ, line_reflect_ne _ hρ, line_reflect_ne _ hρ, reflect_fix hx, reflect_fix h1, reflect_fix h2, bigF]

lemma bigB_reflect_ne (hρ : ρ ≠ 0) (hσ : σ ≠ 0) {x : LatticeSite L} (hx : x 0 = 0) (U : LatticeConfig 2 L) : bigB x ρ σ n (siteReflectConfig U) = bigB x ρ σ n U := by
  have h1 : (back x σ n) 0 = 0 := by rw [back_ne hσ.symm, hx]
  have h2 : (along (back x σ n) ρ n) 0 = 0 := by rw [along_ne _ hρ.symm, h1]
  rw [bigB, line_reflect_ne _ hσ, line_reflect_ne _ hσ, line_reflect_ne _ hρ, line_reflect_ne _ hρ, reflect_fix hx, reflect_fix h1, reflect_fix h2, bigB]

/-! ### The six plaquettes at the end of a line -/

/-- The plaquette of side `n` ahead (`true`) or behind (`false`) in the direction `σ`, at the line of direction `d` that ends at `y`, read there. -/
def side (b : Bool) (y : LatticeSite L) (d σ : Fin 4) (n : ℕ) (U : LatticeConfig 2 L) : SUN 2 := if b then bigF (back y d n) d σ n U else bigB (back y d n) d σ n U

lemma continuous_side (b : Bool) (y : LatticeSite L) : Continuous (side b y d σ n) := by
  cases b
  · exact continuous_bigB
  · exact continuous_bigF

/-- The sum of `c` over the six. -/
def six (y : LatticeSite L) (d : Fin 4) (c : SUN 2 → ℝ) (n : ℕ) (U : LatticeConfig 2 L) : ℝ := ∑ σ : Fin 4, if σ = d then 0 else c (side true y d σ n U) + c (side false y d σ n U)

lemma continuous_six {c : SUN 2 → ℝ} (hc : Continuous c) (y : LatticeSite L) : Continuous (six y d c n) := by
  refine continuous_finsetSum _ fun σ _ => ?_
  split_ifs
  · exact continuous_const
  · exact (hc.comp (continuous_side _ y)).add (hc.comp (continuous_side _ y))

lemma side_shift (b : Bool) (y : LatticeSite L) (U : LatticeConfig 2 L) : side b 0 d σ n (configShift y U) = side b y d σ n U := by
  have h : back (0 : LatticeSite L) d n + y = back y d n := by rw [back, along_add_site, zero_add, back]
  cases b
  · show bigB _ d σ n _ = bigB _ d σ n _
    rw [bigB_shift, h]
  · show bigF _ d σ n _ = bigF _ d σ n _
    rw [bigF_shift, h]

lemma side_perm (π : Equiv.Perm (Fin 4)) (b : Bool) (U : LatticeConfig 2 L) : side b 0 d σ n (permConfig π U) = side b 0 (π d) (π σ) n U := by
  have h : sitePerm π (back (0 : LatticeSite L) d n) = back 0 (π d) n := by rw [back, perm_along, perm_zero, back]
  cases b
  · show bigB _ d σ n _ = bigB _ (π d) (π σ) n _
    rw [bigB_perm, h]
  · show bigF _ d σ n _ = bigF _ (π d) (π σ) n _
    rw [bigF_perm, h]

lemma side_reflect_zero (hn : n ≤ L) (hd : d ≠ 0) (b : Bool) (U : LatticeConfig 2 L) : side b 0 d 0 n (siteReflectConfig U) = side (!b) 0 d 0 n U := by
  have hx : back (0 : LatticeSite L) d n 0 = 0 := by rw [back_ne hd.symm]; rfl
  cases b
  · exact bigB_reflect hn hd hx U
  · exact bigF_reflect hn hd hx U

lemma side_reflect_ne (hd : d ≠ 0) (hσ : σ ≠ 0) (b : Bool) (U : LatticeConfig 2 L) : side b 0 d σ n (siteReflectConfig U) = side b 0 d σ n U := by
  have hx : back (0 : LatticeSite L) d n 0 = 0 := by rw [back_ne hd.symm]; rfl
  cases b
  · exact bigB_reflect_ne hd hσ hx U
  · exact bigF_reflect_ne hd hσ hx U

lemma six_shift (y : LatticeSite L) (c : SUN 2 → ℝ) (U : LatticeConfig 2 L) : six 0 d c n (configShift y U) = six y d c n U := by simp only [six, side_shift]

lemma six_perm (π : Equiv.Perm (Fin 4)) (c : SUN 2 → ℝ) (U : LatticeConfig 2 L) : six 0 d c n (permConfig π U) = six 0 (π d) c n U := by
  simp only [six, side_perm]
  rw [← Equiv.sum_comp π fun σ => if σ = π d then 0 else c (side true 0 (π d) σ n U) + c (side false 0 (π d) σ n U)]
  simp only [EmbeddingLike.apply_eq_iff_eq]

lemma six_reflect (hn : n ≤ L) (hd : d ≠ 0) (c : SUN 2 → ℝ) (U : LatticeConfig 2 L) : six 0 d c n (siteReflectConfig U) = six 0 d c n U := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ = d
  · rw [if_pos hσ, if_pos hσ]
  rw [if_neg hσ, if_neg hσ]
  by_cases h0 : σ = 0
  · subst h0; rw [side_reflect_zero hn hd, side_reflect_zero hn hd]; exact add_comm _ _
  · rw [side_reflect_ne hd h0, side_reflect_ne hd h0]

/-- The mean does not change under the symmetries. -/
lemma mean_shift (y : LatticeSite L) (F : LatticeConfig 2 L → ℝ) : ∫ U, F (configShift y U) ∂(wilsonLaw L β) = ∫ U, F U ∂(wilsonLaw L β) := by
  rw [wilsonLaw_mean, wilsonLaw_mean]; exact R35.Block.Reflected.wilsonExpectation_configShift 2 L β y F
lemma mean_perm (π : Equiv.Perm (Fin 4)) (F : LatticeConfig 2 L → ℝ) : ∫ U, F (permConfig π U) ∂(wilsonLaw L β) = ∫ U, F U ∂(wilsonLaw L β) := by
  rw [wilsonLaw_mean, wilsonLaw_mean]; exact RH.OSFields.wilsonExpectation_perm 2 L β π F
lemma mean_reflect (F : LatticeConfig 2 L → ℝ) : ∫ U, F (siteReflectConfig U) ∂(wilsonLaw L β) = ∫ U, F U ∂(wilsonLaw L β) := by
  rw [wilsonLaw_mean, wilsonLaw_mean]; exact wilsonExpectation_siteReflect 2 L β F

/-- **Whatever is symmetric in the six does not tell them apart**: a quantity `Φ` made of one plaquette and of the six has the same mean at every site, for every line and every one of the six. -/
theorem same_mean {n' : ℕ} (hn : n ≤ L) (hn' : n' ≤ L) (Φ : SUN 2 → ℝ → ℝ) (c : SUN 2 → ℝ) (y : LatticeSite L) (hσ : σ ≠ d) (b : Bool) :
    ∫ U, Φ (side b y d σ n' U) (six y d c n U) ∂(wilsonLaw L β) = ∫ U, Φ (side true 0 1 0 n' U) (six 0 1 c n U) ∂(wilsonLaw L β) := by
  have hex : ∀ d σ : Fin 4, σ ≠ d → ∃ π : Equiv.Perm (Fin 4), π 1 = d ∧ π 0 = σ := by decide
  obtain ⟨π, p1, p0⟩ := hex d σ hσ
  have h1 : ∫ U, Φ (side b y d σ n' U) (six y d c n U) ∂(wilsonLaw L β) = ∫ U, Φ (side b 0 d σ n' U) (six 0 d c n U) ∂(wilsonLaw L β) := by
    rw [← mean_shift y fun U => Φ (side b 0 d σ n' U) (six 0 d c n U)]
    simp only [side_shift, six_shift]
  have h2 : ∫ U, Φ (side b 0 d σ n' U) (six 0 d c n U) ∂(wilsonLaw L β) = ∫ U, Φ (side b 0 1 0 n' U) (six 0 1 c n U) ∂(wilsonLaw L β) := by
    rw [← mean_perm π fun U => Φ (side b 0 1 0 n' U) (six 0 1 c n U)]
    simp only [side_perm, six_perm, p1, p0]
  rw [h1, h2]
  cases b
  · rw [← mean_reflect fun U => Φ (side false 0 1 0 n' U) (six 0 1 c n U)]
    simp only [side_reflect_zero hn' one_ne_zero, six_reflect hn one_ne_zero, Bool.not_false]
  · rfl

/-! ### The means -/

/-- The mean of `½tr` over a big plaquette of side `n`. -/
def bigMean (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) : ℝ := ∫ U, c0 (side true (0 : LatticeSite L) 1 0 n U) ∂(wilsonLaw L β)

lemma mean_side (hn : n ≤ L) (y : LatticeSite L) (hσ : σ ≠ d) (b : Bool) : ∫ U, c0 (side b y d σ n U) ∂(wilsonLaw L β) = bigMean L β n :=
  same_mean (n := n) hn hn (fun Q _ => c0 Q) c0 y hσ b

/-- Every big plaquette has that mean. -/
theorem mean_bigB (hn : n ≤ L) (x : LatticeSite L) (hσ : σ ≠ ρ) : ∫ U, c0 (bigB x ρ σ n U) ∂(wilsonLaw L β) = bigMean L β n := by
  have h : back (along x ρ n) ρ n = x := by
    funext i
    by_cases hi : i = ρ
    · subst hi; rw [back_self hn, along_self]; ring
    · rw [back_ne hi, along_ne _ hi]
  have := mean_side (β := β) hn (along x ρ n) hσ false
  simpa only [side, h, if_false, Bool.false_eq_true] using this

lemma sum_six {f : Fin 4 → ℝ} {c : ℝ} (h : ∀ σ, σ ≠ d → f σ = c) : (∑ σ, if σ = d then 0 else f σ) = 3 * c := by
  have e : ∀ σ, (if σ = d then 0 else f σ) = if σ = d then 0 else c := fun σ => by split_ifs with hs; exacts [rfl, h σ hs]
  simp only [e]
  have := Finset.add_sum_erase (Finset.univ) (fun σ : Fin 4 => if σ = d then 0 else c) (Finset.mem_univ d)
  rw [← this, if_pos rfl, zero_add, Finset.sum_congr rfl fun σ hσ => if_neg (Finset.ne_of_mem_erase hσ), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d)]
  simp

theorem mean_six (hn : n ≤ L) (y : LatticeSite L) : ∫ U, six y d c0 n U ∂(wilsonLaw L β) = 6 * bigMean L β n := by
  have := wilsonLaw_prob (L := L) β
  have c : ∀ b σ, Integrable (fun U => c0 (side b y d σ n U)) (wilsonLaw L β) := fun b σ => ic (continuous_c0.comp (continuous_side b y))
  unfold six
  rw [integral_finsetSum _ fun σ _ => by split_ifs; exacts [integrable_const _, (c true σ).add (c false σ)]]
  have e : ∀ σ, ∫ U, (if σ = d then 0 else c0 (side true y d σ n U) + c0 (side false y d σ n U)) ∂(wilsonLaw L β) = if σ = d then 0 else ∫ U, (c0 (side true y d σ n U) + c0 (side false y d σ n U)) ∂(wilsonLaw L β) := fun σ => by
    split_ifs <;> simp
  simp only [e]
  rw [sum_six (c := 2 * bigMean L β n) fun σ hσ => by rw [integral_add (c true σ) (c false σ), mean_side hn y hσ, mean_side hn y hσ]; ring]
  ring

lemma along_one (x : LatticeSite L) (ν : Fin 4) : along x ν 1 = latticeShift x ν := by
  funext i; by_cases h : i = ν
  · subst h; simp [along, latticeShift]
  · simp [along, latticeShift, h]

lemma back_one (hL : 1 ≤ L) (x : LatticeSite L) (ν : Fin 4) : back x ν 1 = shiftBack x ν := by
  funext i; by_cases h : i = ν
  · subst h; rw [back_self hL]; simp [shiftBack]
  · rw [back_ne h]; simp [shiftBack, Pi.single_eq_of_ne h]

/-- The fine plaquette ahead of the last fine link, read at its end. -/
lemma pf_side (y : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) : pf d (back y d 1) k U = side true y d (otherDir d k) 1 U := by
  show forwardStaple U _ d _ * U _ d = bigF _ d _ 1 U
  simp only [bigF, forwardStaple, lineHol, mul_one, along_one]

lemma pb_side (hL : 1 ≤ L) (y : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) : pb d (back y d 1) k U = side false y d (otherDir d k) 1 U := by
  show backwardStaple U _ d _ * U _ d = bigB _ d _ 1 U
  simp only [bigB, backwardStaple, lineHol, mul_one, along_one, back_one hL _ (otherDir d k)]

/-- The energy's derivative at the last fine link is the sum over the six fine plaquettes there. -/
lemma En_six (y : LatticeSite L) (hL : 1 ≤ L) (a : Fin 3) (U : LatticeConfig 2 L) : En (back y d 1) d σ (axis a) U = six y d (cv a) 1 U := by
  rw [En_eq, six, Fin.sum_univ_succAbove _ d, if_pos rfl, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pf_side, pb_side hL, if_neg (Fin.succAbove_ne d k)]; rfl

/-- **The fine flux at a corner against the big plaquettes there**: `β` times the mean of their product is the mean of `½tr` over a big plaquette. Exact, at every coupling. -/
theorem corner_flux (hL : 2 ≤ L) (hn : 1 ≤ n) (hnL : n < L) (y : LatticeSite L) (hσ : σ ≠ d) (b : Bool) (a : Fin 3) :
    β * ∫ U, cv a (side b y d σ 1 U) * six y d (cv a) n U ∂(wilsonLaw L β) = bigMean L β n := by
  have := wilsonLaw_prob (L := L) β
  -- the last fine link
  have el : last (back y d n) d n = back y d 1 := by
    funext i
    by_cases h : i = d
    · subst h; rw [last, along_self, back_self hnL.le, back_self (by omega), Nat.cast_sub hn]; push_cast; ring
    · rw [last, along_ne _ h, back_ne h, back_ne h]
  have cS : ∀ m : ℕ, Continuous (six (L := L) y d (cv a) m) := fun m => continuous_six (continuous_cv a) y
  have hd : ∀ U, HasDerivAt (fun s => six y d (cv a) n (turnR (back y d 1) d (axis a) s U)) (six y d c0 n U) 0 := fun U => by
    unfold six
    refine HasDerivAt.fun_sum fun σ _ => ?_
    by_cases hs : σ = d
    · simp only [if_pos hs]; exact hasDerivAt_const _ _
    simp only [if_neg hs]
    have t : ∀ (b : Bool) s, side b y d σ n (turnR (back y d 1) d (axis a) s U) = side b y d σ n U * rot (axis a) s := fun b s => by
      rw [← el]
      cases b
      · exact bigB_turn hs hn hnL (axis a) s U
      · exact bigF_turn hs hn hnL (axis a) s U
    have e0 : ∀ Q : SUN 2, cv a (Q * unit a) = c0 Q := fun Q => by fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> colours <;> ring
    simp only [t]
    have d1 := (deriv_mid a a (side true y d σ n U) 1).fun_add (deriv_mid a a (side false y d σ n U) 1)
    simp only [mul_one, e0] at d1
    exact d1
  have h := pull_stein (β := β) (σ := σ) hL (off_le ({(back y d 1, d)} : Set (Link L))) (off_blind (Set.mem_singleton _)) (axis a) (h := fun _ => 1) stronglyMeasurable_const (C := 1)
    (Eventually.of_forall fun _ => by simp) (cS n) (continuous_six continuous_c0 y) hd
  simp only [one_mul, En_six y (by omega)] at h
  rw [mean_six hnL.le] at h
  -- the six fine plaquettes all count the same
  have hs : ∀ (b : Bool) σ, σ ≠ d → ∫ U, cv a (side b y d σ 1 U) * six y d (cv a) n U ∂(wilsonLaw L β) = ∫ U, cv a (side true 0 1 0 1 U) * six 0 1 (cv a) n U ∂(wilsonLaw L β) := fun b σ hσ =>
    same_mean (n := n) (n' := 1) hnL.le (by omega) (fun Q t => cv a Q * t) (cv a) y hσ b
  set I := ∫ U, cv a (side true (0 : LatticeSite L) 1 0 1 U) * six 0 1 (cv a) n U ∂(wilsonLaw L β) with hI
  have c : ∀ b σ, Integrable (fun U => cv a (side b y d σ 1 U) * six y d (cv a) n U) (wilsonLaw L β) := fun b σ => ic (((continuous_cv a).comp (continuous_side b y)).mul (cS n))
  have e2 : ∫ U, six y d (cv a) n U * six y d (cv a) 1 U ∂(wilsonLaw L β) = 6 * I := by
    have e3 : ∀ U, six y d (cv a) n U * six y d (cv a) 1 U = ∑ σ, if σ = d then 0 else cv a (side true y d σ 1 U) * six y d (cv a) n U + cv a (side false y d σ 1 U) * six y d (cv a) n U := fun U => by
      rw [mul_comm, six, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
    simp only [e3]
    rw [integral_finsetSum _ fun σ _ => by split_ifs; exacts [integrable_const _, (c true σ).add (c false σ)]]
    have e4 : ∀ σ, ∫ U, (if σ = d then 0 else cv a (side true y d σ 1 U) * six y d (cv a) n U + cv a (side false y d σ 1 U) * six y d (cv a) n U) ∂(wilsonLaw L β) =
        if σ = d then 0 else ∫ U, (cv a (side true y d σ 1 U) * six y d (cv a) n U + cv a (side false y d σ 1 U) * six y d (cv a) n U) ∂(wilsonLaw L β) := fun σ => by split_ifs <;> simp
    simp only [e4]
    rw [sum_six (c := 2 * I) fun σ hσ => by rw [integral_add (c true σ) (c false σ), hs true σ hσ, hs false σ hσ]; ring]
    ring
  rw [e2] at h
  rw [hs b σ hσ]
  linarith

/-- **The six together**: their mean square is at most `36 (1 − M²)`. -/
theorem six_sq_le (hn : n ≤ L) (y : LatticeSite L) (a : Fin 3) : ∫ U, six y d (cv a) n U ^ 2 ∂(wilsonLaw L β) ≤ 36 * (1 - bigMean L β n ^ 2) := by
  have := wilsonLaw_prob (L := L) β
  have h1 : ∀ b σ, σ ≠ d → ∫ U, (1 - c0 (side b y d σ n U) ^ 2) ∂(wilsonLaw L β) ≤ 1 - bigMean L β n ^ 2 := fun b σ hσ => by
    have cc : Continuous fun U => c0 (side b y d σ n U) := continuous_c0.comp (continuous_side b y)
    have cs := sq_integral_mul_le (memLp_cfg (β := β) cc) (memLp_const (μ := wilsonLaw L β) (p := 2) (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at cs
    rw [mean_side hn y hσ] at cs
    have i2 : Integrable (fun U => c0 (side b y d σ n U) ^ 2) (wilsonLaw L β) := ic (cc.pow 2)
    rw [integral_sub (integrable_const _) i2]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith
  have hp : ∀ U : LatticeConfig 2 L, six y d (cv a) n U ^ 2 ≤ ∑ σ, if σ = d then 0 else 6 * ((1 - c0 (side true y d σ n U) ^ 2) + (1 - c0 (side false y d σ n U) ^ 2)) := fun U => by
    have h2 : ∀ Q : SUN 2, cv a Q ^ 2 ≤ 1 - c0 Q ^ 2 := fun Q => by
      rw [← cv_sq]; exact Finset.single_le_sum (f := fun a => cv a Q ^ 2) (fun a _ => sq_nonneg _) (mem_univ a)
    set t : Fin 4 → ℝ := fun σ => cv a (side true y d σ n U) + cv a (side false y d σ n U) with ht
    have e1 : six y d (cv a) n U = ∑ σ ∈ univ.erase d, t σ := by
      rw [six, ← Finset.add_sum_erase _ _ (mem_univ d), if_pos rfl, zero_add]
      exact Finset.sum_congr rfl fun σ hσ => if_neg (Finset.ne_of_mem_erase hσ)
    have e2 : (∑ σ, if σ = d then 0 else 6 * ((1 - c0 (side true y d σ n U) ^ 2) + (1 - c0 (side false y d σ n U) ^ 2))) =
        ∑ σ ∈ univ.erase d, 6 * ((1 - c0 (side true y d σ n U) ^ 2) + (1 - c0 (side false y d σ n U) ^ 2)) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ d), if_pos rfl, zero_add]
      exact Finset.sum_congr rfl fun σ hσ => if_neg (Finset.ne_of_mem_erase hσ)
    rw [e1, e2]
    refine (sq_sum_le_card_mul_sum_sq (s := univ.erase d) (f := t)).trans ?_
    rw [Finset.card_erase_of_mem (mem_univ d), Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have a1 := h2 (side true y d σ n U)
    have a2 := h2 (side false y d σ n U)
    push_cast
    nlinarith [sq_nonneg (cv a (side true y d σ n U) - cv a (side false y d σ n U))]
  have c : ∀ b σ, Continuous fun U => 1 - c0 (side b y d σ n U) ^ 2 := fun b σ => continuous_const.sub ((continuous_c0.comp (continuous_side b y)).pow 2)
  have c6 : ∀ σ, Continuous fun U => if σ = d then 0 else 6 * ((1 - c0 (side true y d σ n U) ^ 2) + (1 - c0 (side false y d σ n U) ^ 2)) := fun σ => by
    split_ifs; exacts [continuous_const, continuous_const.mul ((c true σ).add (c false σ))]
  refine (integral_mono (ic ((continuous_six (continuous_cv a) y).pow 2)) (ic (continuous_finsetSum _ fun σ _ => c6 σ)) hp).trans ?_
  rw [integral_finsetSum _ fun σ _ => ic (c6 σ)]
  calc _ ≤ ∑ σ, if σ = d then 0 else 12 * (1 - bigMean L β n ^ 2) := Finset.sum_le_sum fun σ _ => by
        by_cases hs : σ = d
        · simp [hs]
        · simp only [if_neg hs]
          rw [integral_const_mul, integral_add (ic (c true σ)) (ic (c false σ))]
          linarith [h1 true σ hs, h1 false σ hs]
    _ = _ := by rw [sum_six fun _ _ => rfl]; ring

end Lattice

end RH.WallDrop

end
