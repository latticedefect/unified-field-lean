import Vendor.Whole.Dec30.ShannonGravity.RingAllFluxes
import Vendor.Whole.Dec24.GravityLaw.RelabelDistance

/-!
# The neighbours flip the mirror

Tom, 2026-12-30: "what flips the mirror is it enighbor", then "Prove in Lean that neighbours alone make a wound ring lose its turns; drops κ".

In `RingAllFluxes.lean` a term `κ`, put in by hand, changes the flux of a ring. Here there is no such term. Each spring takes hold of the image of its neighbour that is nearest: its energy is the square of the
tree's `orbDist z w`, the least of `d(z, g w)` over the relabellings `g`. The tree has the step at one wall: the mirror image of the neighbour is nearer exactly when the wall is between the two
(`RelabelDistance.dist_swap_lt_iff`).

* **`orb_isLeast`**: the energy `orbCoupling y` is the least of the energies of the ring over all links.
* **`nearest_is_flat`**: for **every** ring there are nearest links whose flux is `1`. **`off_walls_flat`**: if no point is on a wall, all nearest links have the flux `1`. So when the neighbours decide, there are no turns.
* **`wound_loses`**: a ring that holds links with any flux but `1`, no point on a wall, has a spring with a nearer image to take: its energy is strictly above that of the nearest links.
* **`slide`**, **`no_barrier`**: from every ring a path leads to a ring of energy `0`, and along it the energy only goes down.
* **`no_trap`**: the only local minima are the rings of energy `0`. With the links held the least energy of `r` turns is `(2r log φ)²/N` (`RingFlux.half_loop_cost`).
* **The quantum ring.** `nearH ε`: the Hamiltonian with the springs of strength `ε` at the nearest images, with no `κ`; **`nearH_isSelfAdjoint`**. **`nearE_le`**: its lowest energy is at most that of the ring with any links held.
  **`nearE_over`**: over `ε` it tends to `0`. **`near_gap`**: the ring that holds `r ≥ 1` turns is above it by an amount that goes to infinity with `ε`.

**What it teaches.** A turn is in the links and not in the shapes. If the springs see only the shapes, up to relabelling, a wound ring is a flat ring with some of its springs on the wrong image, and there is nothing to hold it. This
is the tree's lattice with its points in the table (`RelabelDistance.coupling_fold`): it never had turns. For turns to last, something must hold the links; only then can the area ratio `φ^(2r)` of a
hole be read as a number of turns.

**Used by name.** `orbDist`, `orbDist_attained`, `orbDist_smul_smul`, `orbDist_eq_dist`, `orbDist_triangle`, `nearest_mem_closure` (`RelabelDistance`), `copy_unique`, `exists_smul_mem_closure` (`WallCrossing`), `prod_links`
(`UnfoldedLattice`), `ham`, `ground_over`, `ground_scale_le` (`RingQuantum`).

**Triviality check.** `nearest_is_flat` is the folding of each point into the table, whose links telescope. `no_barrier` moves every folded point on a straight line of the half-plane to the shape `2i`, which brings any two of them
nearer (`slide_lt`). New is that together they leave no turn and no trap.

What is not here: the motion in time. `no_barrier` gives a way down and `no_trap` says there is nowhere to stop; that a ring left to itself goes that way is not proved. Nor what in nature could hold the links.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.Neighbours

open Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.UnfoldedLattice RH.GravityLaw.RelabelDistance RH.FluxQuantum
open RH.GravityLaw.WallCrossing (exists_smul_mem_closure copy_unique closure_tile closedTile)
open RH.RingFlux (half)
open scoped Topology

variable {n : ℕ}

/-! ## 1. The nearest links -/

theorem orb_le (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : orbCoupling y ≤ couplingLink ℓ y :=
  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (orbDist_nonneg _ _) (orbDist_le _ _ (ℓ i)) 2

/-- The links are nearest: each spring holds the image of its neighbour that is nearest. -/
def Nearest (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : Prop := ∀ i, dist (y i) (ℓ i • y (finRotate (n + 1) i)) = orbDist (y i) (y (finRotate (n + 1) i))

theorem Nearest.energy {ℓ : Fin (n + 1) → W} {y : Fin (n + 1) → ℍ} (h : Nearest ℓ y) : couplingLink ℓ y = orbCoupling y := Finset.sum_congr rfl fun i _ => by rw [h i]

/-- Links with the least energy are nearest. -/
theorem nearest_of_energy {ℓ : Fin (n + 1) → W} {y : Fin (n + 1) → ℍ} (h : couplingLink ℓ y = orbCoupling y) : Nearest ℓ y := fun i => by
  have h1 := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => pow_le_pow_left₀ (orbDist_nonneg _ _) (orbDist_le (y i) (y (finRotate (n + 1) i)) (ℓ i)) 2).1 h.symm i (Finset.mem_univ i)
  exact ((pow_left_inj₀ (orbDist_nonneg _ _) dist_nonneg two_ne_zero).1 h1).symm

/-- **For every ring there are nearest links without a flux.** -/
theorem nearest_is_flat (y : Fin (n + 1) → ℍ) : ∃ ℓ : Fin (n + 1) → W, Nearest ℓ y ∧ RH.RingFlux.flux ℓ = 1 := by
  choose h hh using fun i => exists_smul_mem_closure (y i)
  refine ⟨links fun i => (h i)⁻¹, fun i => ?_, prod_links _⟩
  rw [links, inv_inv, mul_smul, ← dist_smul (h i), smul_inv_smul, ← orbDist_eq_dist (hh _) (hh _), orbDist_smul_smul]

/-- **The energy is the least over all links.** -/
theorem orb_isLeast (y : Fin (n + 1) → ℍ) : IsLeast {E | ∃ ℓ : Fin (n + 1) → W, couplingLink ℓ y = E} (orbCoupling y) := by
  obtain ⟨ℓ, h, -⟩ := nearest_is_flat y
  exact ⟨⟨ℓ, h.energy⟩, by rintro _ ⟨ℓ, rfl⟩; exact orb_le ℓ y⟩

/-- **If no point is on a wall, nearest links have no flux.** -/
theorem off_walls_flat {y : Fin (n + 1) → ℍ} (hy : ∀ i, ∃ g : W, g • y i ∈ tile) {ℓ : Fin (n + 1) → W} (h : Nearest ℓ y) : RH.RingFlux.flux ℓ = 1 := by
  choose k hk using hy
  have e : ℓ = links fun i => (k i)⁻¹ := by
    funext i
    set j := finRotate (n + 1) i with hj
    have h1 : ∀ g : W, dist (k i • y i) ((k i * ℓ i * (k j)⁻¹) • k j • y j) ≤ dist (k i • y i) (g • k j • y j) := fun g => by
      rw [mul_smul, inv_smul_smul, mul_smul, dist_smul, h i, ← orbDist_smul_smul (k i) (k j)]
      exact orbDist_le _ _ g
    have h2 := copy_unique (g := 1) (by rw [one_smul]; exact hk j) (nearest_mem_closure (hk i) h1)
    rw [links, inv_inv, ← hj]
    have h3 : ℓ i = (k i)⁻¹ * (k i * ℓ i * (k j)⁻¹) * k j := by group
    rw [h3, h2, mul_one]
  rw [e]
  exact prod_links _

/-- **A wound ring has a nearer image to take**: with any flux but `1`, and no point on a wall, the energy of the held links is strictly above that of the nearest ones. -/
theorem wound_loses {y : Fin (n + 1) → ℍ} (hy : ∀ i, ∃ g : W, g • y i ∈ tile) {ℓ : Fin (n + 1) → W} (h : RH.RingFlux.flux ℓ ≠ 1) : orbCoupling y < couplingLink ℓ y :=
  lt_of_le_of_ne (orb_le ℓ y) fun e => h (off_walls_flat hy (nearest_of_energy e.symm))

/-- No number of turns is no flux. -/
theorem half_pow_ne {r : ℕ} (hr : 1 ≤ r) : half ^ r ≠ 1 := fun h => by
  have h1 := RH.RingFlux.half_moves r UpperHalfPlane.I
  rw [h, one_smul, dist_self] at h1
  have h2 := Real.log_pos Real.one_lt_goldenRatio
  have h3 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

/-! ## 2. The slide -/

/-- The point a share `t` of the way from `z` to `p` on the straight line of the half-plane. -/
def slide (p z : ℍ) (t : unitInterval) : ℍ := ⟨⟨(1 - t) * z.re + t * p.re, (1 - t) * z.im + t * p.im⟩, by
  have h0 := t.2.1
  have h1 := t.2.2
  exact (convex_Ioi (0 : ℝ)) z.im_pos p.im_pos (sub_nonneg.2 h1) h0 (by ring)⟩

theorem slide_re (p z : ℍ) (t : unitInterval) : (slide p z t).re = (1 - t) * z.re + t * p.re := rfl
theorem slide_im (p z : ℍ) (t : unitInterval) : (slide p z t).im = (1 - t) * z.im + t * p.im := rfl

theorem slide_zero (p z : ℍ) : slide p z 0 = z := UpperHalfPlane.ext_re_im (by rw [slide_re]; simp) (by rw [slide_im]; simp)
theorem slide_one (p z : ℍ) : slide p z 1 = p := UpperHalfPlane.ext_re_im (by rw [slide_re]; simp) (by rw [slide_im]; simp)

theorem continuous_slide (p z : ℍ) : Continuous (slide p z) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have h : (UpperHalfPlane.coe ∘ slide p z) = fun t : unitInterval => ((((1 - t) * z.re + t * p.re : ℝ) : ℂ) + (((1 - t) * z.im + t * p.im : ℝ) : ℂ) * Complex.I) := by
    funext t
    refine Complex.ext ?_ ?_
    · show (1 - (t : ℝ)) * z.re + t * p.re = _; simp
    · show (1 - (t : ℝ)) * z.im + t * p.im = _; simp
  rw [h]
  fun_prop

/-- **The slide brings any two points nearer**, all the way. -/
theorem slide_lt (p : ℍ) {z w : ℍ} (hne : z ≠ w) {s t : unitInterval} (hst : s < t) : dist (slide p z t) (slide p w t) < dist (slide p z s) (slide p w s) := by
  have hst' : (s : ℝ) < t := hst
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hz := z.im_pos
  have hw := w.im_pos
  have hp := p.im_pos
  have a1 := (slide p z s).im_pos
  have a2 := (slide p w s).im_pos
  have b1 := (slide p z t).im_pos
  have b2 := (slide p w t).im_pos
  have hD : 0 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rcases eq_or_ne z.re w.re with h | h
    · have h2 : z.im ≠ w.im := fun h2 => hne (UpperHalfPlane.ext_re_im h h2)
      have := sq_pos_of_ne_zero (sub_ne_zero.2 h2)
      positivity
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
      positivity
  have hc : ∀ u : unitInterval, Real.cosh (dist (slide p z u) (slide p w u)) = 1 + (1 - u) ^ 2 * ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * (slide p z u).im * (slide p w u).im) := fun u => by
    have c1 := (slide p z u).im_pos
    have c2 := (slide p w u).im_pos
    rw [UpperHalfPlane.cosh_dist', slide_re, slide_re, div_eq_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), slide_im, slide_im]
    ring
  rw [← abs_of_nonneg (dist_nonneg (x := slide p z t)), ← abs_of_nonneg (dist_nonneg (x := slide p z s)), ← Real.cosh_lt_cosh, hc, hc]
  have key : ∀ v : ℍ, (1 - (t : ℝ)) * (slide p v s).im < (1 - s) * (slide p v t).im := fun v => by
    rw [slide_im, slide_im]
    nlinarith [mul_pos (sub_pos.2 hst') hp]
  have k1 := key z
  have k2 := key w
  have n1 : 0 ≤ (1 - (t : ℝ)) * (slide p z s).im := mul_nonneg (by linarith) a1.le
  have n2 : 0 ≤ (1 - (t : ℝ)) * (slide p w s).im := mul_nonneg (by linarith) a2.le
  have k3 := mul_lt_mul'' k1 k2 n1 n2
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left k3 hD]

theorem slide_le (p z w : ℍ) {s t : unitInterval} (hst : s ≤ t) : dist (slide p z t) (slide p w t) ≤ dist (slide p z s) (slide p w s) := by
  rcases eq_or_ne z w with rfl | hne
  · rw [dist_self, dist_self]
  · rcases hst.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (slide_lt p hne h).le

/-- The shape `2i`, on the wall `Re z = 0` of the table. -/
def foot : ℍ := ⟨⟨0, 2⟩, by show (0 : ℝ) < 2; norm_num⟩

/-- **The slide to `2i` stays in the closed table.** -/
theorem slide_mem {z : ℍ} (hz : z ∈ closure tile) (t : unitInterval) : slide foot z t ∈ closure tile := by
  rw [closure_tile] at hz ⊢
  obtain ⟨h1, h2, h3⟩ := hz
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h4 : (t : ℝ) ≤ 1 := t.2.2
  have f1 : foot.re = 0 := rfl
  have f2 : foot.im = 2 := rfl
  have hy := z.im_pos
  rw [RH.GravityLaw.HoleTable.normSq_eq] at h3
  have h5 : 1 / 2 ≤ z.im := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [slide_re, f1]; nlinarith
  · rw [slide_re, f1]; nlinarith
  · rw [RH.GravityLaw.HoleTable.normSq_eq, slide_re, slide_im, f1, f2]
    have e : ((1 - (t : ℝ)) * z.re + t * 0) ^ 2 + ((1 - t) * z.im + t * 2) ^ 2 = (1 - t) ^ 2 * (z.re ^ 2 + z.im ^ 2) + 4 * (t * (1 - t)) * z.im + 4 * t ^ 2 := by ring
    rw [e]
    have h6 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg h0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 - (t : ℝ))), mul_le_mul_of_nonneg_left h5 h6, sq_nonneg (t : ℝ)]

/-- **There is no barrier.** From every ring a path leads to a ring of energy `0`; along it the energy never goes up, and it goes down at once unless it is `0` already. -/
theorem no_barrier (y : Fin (n + 1) → ℍ) : ∃ γ : unitInterval → Fin (n + 1) → ℍ, Continuous γ ∧ γ 0 = y ∧ orbCoupling (γ 1) = 0 ∧ Antitone (fun t => orbCoupling (γ t)) ∧
    (0 < orbCoupling y → StrictAnti fun t => orbCoupling (γ t)) := by
  choose h hh using fun i => exists_smul_mem_closure (y i)
  let γ : unitInterval → Fin (n + 1) → ℍ := fun t i => (h i)⁻¹ • slide foot (h i • y i) t
  have e : ∀ t i, orbDist (γ t i) (γ t (finRotate (n + 1) i)) = dist (slide foot (h i • y i) t) (slide foot (h (finRotate (n + 1) i) • y (finRotate (n + 1) i)) t) := fun t i => by
    show orbDist ((h i)⁻¹ • _) ((h _)⁻¹ • _) = _
    rw [orbDist_smul_smul, orbDist_eq_dist (slide_mem (hh _) t) (slide_mem (hh _) t)]
  have h0 : γ 0 = y := by
    funext i
    show (h i)⁻¹ • slide foot (h i • y i) 0 = y i
    rw [slide_zero, inv_smul_smul]
  refine ⟨γ, continuous_pi fun i => (continuous_const_smul _).comp (continuous_slide _ _), h0, ?_, fun s t hst => ?_, fun hpos s t hst => ?_⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [e, slide_one, slide_one, dist_self]; norm_num
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [e, e]
    exact pow_le_pow_left₀ dist_nonneg (slide_le _ _ _ hst) 2
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hne : h i • y i ≠ h (finRotate (n + 1) i) • y (finRotate (n + 1) i) := fun h1 => hi (by
      rw [← orbDist_smul_smul (h i) (h (finRotate (n + 1) i)), h1, orbDist_eq_dist (hh _) (hh _), dist_self]; norm_num)
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [e, e]
      exact pow_le_pow_left₀ dist_nonneg (slide_le _ _ _ hst.le) 2
    · rw [e, e]
      exact pow_lt_pow_left₀ (slide_lt _ hne hst) dist_nonneg two_ne_zero

theorem orb_nonneg (y : Fin (n + 1) → ℍ) : 0 ≤ orbCoupling y := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **There is no trap**: a ring from which no small motion lowers the energy has the energy `0`. -/
theorem no_trap {y : Fin (n + 1) → ℍ} (hy : IsLocalMin orbCoupling y) : orbCoupling y = 0 := by
  by_contra hne
  obtain ⟨γ, hc, h0, -, -, hs⟩ := no_barrier y
  have hlt := hs (lt_of_le_of_ne (orb_nonneg y) (Ne.symm hne))
  have h1 : ∀ᶠ t in 𝓝 (0 : unitInterval), orbCoupling y ≤ orbCoupling (γ t) := by
    have h2 : Tendsto γ (𝓝 0) (𝓝 y) := by
      have := hc.tendsto 0
      rwa [h0] at this
    exact h2.eventually hy
  have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : unitInterval), t ∈ Ioi 0)).exists
  have h3 := hlt ht0
  simp only [h0] at h3
  exact absurd ht (not_le.2 h3)

/-! ## 3. The quantum ring with the neighbours alone -/

attribute [local irreducible] orbDist

theorem continuous_orbDist : Continuous fun p : ℍ × ℍ => orbDist p.1 p.2 := by
  refine Metric.continuous_iff.2 fun p ε hε => ⟨ε / 2, by linarith, fun q hq => ?_⟩
  have h1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
  have h2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
  have a1 := orbDist_triangle q.1 p.1 q.2
  have a2 := orbDist_triangle p.1 p.2 q.2
  have b1 := orbDist_triangle p.1 q.1 p.2
  have b2 := orbDist_triangle q.1 q.2 p.2
  have c1 := orbDist_le_dist q.1 p.1
  have c2 := orbDist_le_dist p.2 q.2
  have c3 := orbDist_le_dist p.1 q.1
  have c4 := orbDist_le_dist q.2 p.2
  rw [dist_comm p.2 q.2] at c2
  rw [dist_comm p.1 q.1] at c3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem continuous_orbDist' {X : Type*} [TopologicalSpace X] {f g : X → ℍ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => orbDist (f x) (g x) := by
  have h1 : Continuous fun x => (f x, g x) := hf.prodMk hg
  have h2 := Continuous.comp continuous_orbDist h1
  rw [Function.comp_def] at h2
  dsimp only at h2
  exact h2

theorem continuous_orb (n : ℕ) : Continuous (orbCoupling : (Fin (n + 1) → ℍ) → ℝ) := by
  unfold orbCoupling
  exact continuous_finsetSum _ fun i _ => (continuous_orbDist' (f := fun y : Fin (n + 1) → ℍ => y i) (g := fun y : Fin (n + 1) → ℍ => y (finRotate (n + 1) i)) (continuous_apply _) (continuous_apply _)).pow 2

/-- The energy of the springs at the nearest images. -/
def near (n : ℕ) : C(Fin (n + 1) → ℍ, ℝ) := ⟨orbCoupling, continuous_orb n⟩

/-- **The Hamiltonian of the ring whose neighbours decide**: `∑_i −y_i² Δ_i + ε ∑_i orbDist(y_i, y_{i+1})²`. There is no `κ`. -/
def nearH (n : ℕ) (ε : ℝ) : HS (n + 1) →ₗ.[ℂ] HS (n + 1) := RH.FluxQuantum.ham (scale ε (near n))

/-- **It is self-adjoint.** -/
theorem nearH_isSelfAdjoint (n : ℕ) (ε : ℝ) : IsSelfAdjoint (nearH n ε) := RH.FluxQuantum.ham_isSelfAdjoint _

/-- **It does not see the labels**: a relabelling of each point by itself keeps the energy of the springs. -/
theorem near_smul (g : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : near n (fun i => g i • y i) = near n y := orbCoupling_smul g y

/-- Its lowest energy. -/
def nearE (n : ℕ) (ε : ℝ) : ℝ := ground (scale ε (near n))

/-- A larger potential has a larger lowest energy. -/
theorem ground_mono {M : ℕ} {V V' : C(Fin M → ℍ, ℝ)} (hV : ∀ z, 0 ≤ V z) (h : ∀ z, V z ≤ V' z) : ground V ≤ ground V' := by
  have hV' : ∀ z, 0 ≤ V' z := fun z => (hV z).trans (h z)
  have key : ∀ u : QV V', ground V * ‖emb V' u‖ ^ 2 ≤ energy u := fun u => by
    refine QV_induction (P := fun u : RH.FluxQuantum.GS M => ground V * ‖u (Sum.inl none)‖ ^ 2 ≤
      ∑ i, (‖u (Sum.inl (some (i, true)))‖ ^ 2 + ‖u (Sum.inl (some (i, false)))‖ ^ 2) + ‖u (Sum.inr ())‖ ^ 2) ?_ (fun F => ?_) u
    · refine isClosed_le (continuous_const.mul ((continuous_cmp _).norm.pow 2)) ?_
      exact (continuous_finsetSum _ fun i _ => ((continuous_cmp _).norm.pow 2).add ((continuous_cmp _).norm.pow 2)).add ((continuous_cmp _).norm.pow 2)
    · have h1 : ground V * ‖st F‖ ^ 2 ≤ energy (toQV V F) := by
        by_cases h0 : st F = 0
        · rw [h0, norm_zero]
          simpa using energy_nonneg (toQV V F)
        · have h2 := ground_le (u := toQV V F) h0
          rwa [le_div_iff₀ (pow_pos (norm_pos_iff.2 (show emb V (toQV V F) ≠ 0 from h0)) 2)] at h2
      refine h1.trans (add_le_add_right ?_ _)
      show ‖cv V (Sum.inr ()) F‖ ^ 2 ≤ ‖cv V' (Sum.inr ()) F‖ ^ 2
      rw [norm_pot hV, norm_pot hV']
      exact MeasureTheory.integral_mono (int_pot F).1 (int_pot F).1 fun z => mul_le_mul_of_nonneg_right (h z) (sq_nonneg _)
  obtain ⟨v, hv⟩ := exists_unit V' fun _ => UpperHalfPlane.I
  refine le_csInf ⟨_, v, hv, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have := key u
  rwa [hu, one_pow, mul_one] at this

/-- **With the neighbours alone the lowest energy is at most that of the ring with any links held.** -/
theorem nearE_le (ℓ : Fin (n + 1) → W) {ε : ℝ} (hε : 0 ≤ ε) : nearE n ε ≤ ringE ℓ ε :=
  ground_mono (fun z => mul_nonneg hε (orb_nonneg z)) fun z => mul_le_mul_of_nonneg_left (orb_le ℓ z) hε

/-- It is at least `N/4`. -/
theorem nearE_ge {ε : ℝ} (hε : 0 ≤ ε) : ((n : ℝ) + 1) / 4 ≤ nearE n ε := by
  have h := ground_scale_ge (C := near n) orb_nonneg (c := 0) orb_nonneg hε
  push_cast at h
  rwa [mul_zero, add_zero] at h

theorem near_const (z : ℍ) : near n (fun _ => z) = 0 := by
  show orbCoupling (fun _ : Fin (n + 1) => z) = 0
  unfold orbCoupling
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(orbDist_eq_zero_iff z z).2 ⟨1, one_smul _ _⟩]; norm_num

/-- **Over the strength of the springs it tends to `0`.** -/
theorem nearE_over (n : ℕ) : Tendsto (fun ε => nearE n ε / ε) atTop (𝓝 0) :=
  ground_over (C := near n) orb_nonneg ⟨by rintro _ ⟨y, rfl⟩; exact orb_nonneg y, fun b hb => by
    have := hb ⟨fun _ => UpperHalfPlane.I, rfl⟩
    rwa [near_const] at this⟩

/-- **Holding a turn costs more and more**: the ring that holds `r ≥ 1` turns of the half loop is above the ring whose neighbours decide by an amount that goes to infinity with the strength of the springs. -/
theorem near_gap {ℓ : Fin (n + 1) → W} {r : ℕ} (hr : 1 ≤ r) (hℓ : RH.RingFlux.flux ℓ = half ^ r) : Tendsto (fun ε => ringE ℓ ε - nearE n ε) atTop atTop := by
  have hφ := Real.log_pos Real.one_lt_goldenRatio
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hb : 0 < (2 * r * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1) := by positivity
  set b := (2 * r * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1) with hb'
  obtain ⟨K, hK⟩ := ground_scale_le (C := near n) orb_nonneg (fun _ => UpperHalfPlane.I) (show 0 < b / 2 by linarith)
  rw [near_const, zero_add] at hK
  have h1 : Tendsto (fun ε : ℝ => ε * (b / 2) + (((n : ℝ) + 1) / 4 - K)) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const (by linarith))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 0] with ε hε
  have h2 := quantum_floor hℓ hε
  rw [← hb'] at h2
  have h3 : nearE n ε ≤ ε * (b / 2) + K := hK ε hε
  linarith

end RH.Neighbours
