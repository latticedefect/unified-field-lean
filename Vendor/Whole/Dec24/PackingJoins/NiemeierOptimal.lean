import Vendor.Whole.Dec24.PackingJoins.LeechOptimal
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierTheorem
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierLeech
import Vendor.Whole.Dec24.NiemeierClasses.AllRootClasses

/-!
# The Leech packing's uniqueness and Niemeier's classification: of the 24 classes only the rootless one is optimal

What the Lean states.

* The lattice packings. `latPacking A hA s`: for an even unimodular lattice `A` of `ℚ²⁴` (`RH.NiemeierClasses.GoodLatN`), the
  periodic packing of Math Inc's copy whose centres and lattice are `latR A` (the tree's real form of `A`,
  `x ↦ x/√2`) and whose separation is any `s` up to the minimal distance. `latPacking_density`: its density is
  `vol(ball(0, s/2))` (one orbit, covolume 1 by `unimodular_latR`).
* The norms. `sqrt_two_le_norm_latR`: every nonzero vector of `latR A` has norm at least `√2`;
  `two_le_norm_latR`: at least `2` when `A` has no roots (`rL A 1 = 0`); `exists_root_latR`: when `A` has roots, one of them
  has norm exactly `√2`.
* The densities. **`volume_ball_one_eq`**: `vol(ball(0, 1))` in `ℝ²⁴` is `SpherePackingConstant 24` (Math Inc's constant,
  through the Leech packing). **`rootless_density_eq`**: the packing of a rootless `latR A` at separation 2 has the optimal
  density. **`rooted_density_eq`**: the packing of any `latR A` at separation `√2` has density `2⁻¹² · SpherePackingConstant 24`.
  **`density_lt_of_rooted`**: when `A` has roots, *every* packing with centres `latR A` has density at most that, so below
  the optimum.
* The join with Niemeier. **`optimal_iff_rootless`**: an even unimodular `A` carries a packing of the optimal density exactly
  when it has no roots. **`optimal_iff_class23`**: exactly when `A` is isometric to `classLat 23`, Niemeier's rootless class
  (`niemeier_class23`, `rL_eq_of_isIsom`). **`niemeier_optimal_iff`**: of the 24 Niemeier lattices `classLat i`, the
  lattice packing reaches `SpherePackingConstant 24` exactly for `i = 23` (`all_classes_rootSystem`, `coxeter_pos`: the
  other 23 have `24 h > 0` roots).
* The uniqueness. `latR_classLat23`: `latR (classLat 23)` is Math Inc's `LeechLattice` (`mem_leech_iff`).
  `class23Packing_eq_leechPacking`: the packing of class 23 at separation 2 is Math Inc's `LeechPacking`.
  **`optimal_isometric_scaled_class23`**: every periodic packing of `ℝ²⁴` of the optimal density is isometric to a scaled
  copy of the class-23 packing (Math Inc's `Dim24.MainTheorem`); **`openai_optimal_isometric_scaled_class23`**: the same for
  OpenAI's periodic packings of upper density `SpherePackingConstant 24`.

What it joins. Math Inc's proof that the Leech packing is the unique optimal periodic packing in dimension 24
(`SPPort.SpherePacking.Dim24.MainTheorem`, moved into the build on 2026-12-25) and the tree's Niemeier classification
(`RH.NiemeierClasses.niemeier`, `niemeierR`: an even unimodular lattice of rank 24 is isometric to exactly one of
`classLat 0, …, classLat 23`). The rootless case of Niemeier was already Math Inc's lattice uniqueness used by name
(`niemeier_class23` from the 196560-vector shell and BS81's kissing uniqueness); this file joins the packing side. Among the 24
Niemeier lattices the density of the lattice packing sees the root system: with roots the balls have radius `√2/2` and the
density is `2⁻¹²` of the optimum, without roots radius `1` and the optimum itself. So the optimal periodic packings are the
scaled copies of the one rootless Niemeier lattice, the class the tree's codes and theta series single out.

Names. Math Inc's names are written with `SPPort.`, the tree's Niemeier names with `RH.NiemeierClasses.`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PackingJoins

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

open RH.NiemeierClasses (V24 GoodLatN latR emb mem_latR emb_mem_latR norm_emb_sq evenNormSq_latR discreteTopology_latR
  isZLattice_latR unimodular_latR rootless_latR rootsOf24 classLat)

variable {A : AddSubgroup V24}

/-! ## The lattice packings of the Niemeier lattices -/

/-- **The lattice packing of `latR A`** with separation `s` (any `s` up to the minimal distance): centres and lattice
`latR A`, Math Inc's `PeriodicSpherePacking`. -/
def latPacking (A : AddSubgroup V24) (hA : GoodLatN A) (s : ℝ) (hs : 0 < s)
    (hmin : ∀ v : ℝ²⁴, v ∈ latR A → v ≠ 0 → s ≤ ‖v‖) : SPPort.PeriodicSpherePacking 24 where
  centers := (latR A : Set ℝ²⁴)
  separation := s
  separation_pos := hs
  centers_dist := by
    intro x y hxy
    have hne : (x : ℝ²⁴) - y ≠ 0 := sub_ne_zero.2 fun h => hxy (Subtype.ext h)
    have hmem : (x : ℝ²⁴) - y ∈ latR A := (latR A).sub_mem x.2 y.2
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hmin _ hmem hne
  lattice := latR A
  lattice_action := fun _ _ hx hy => (latR A).add_mem hx hy
  lattice_discrete := discreteTopology_latR hA
  lattice_isZLattice := isZLattice_latR hA

/-- Two sphere packings of Math Inc's copy with the same centres and separation are equal. -/
theorem spherePacking_ext {S T : SPPort.SpherePacking 24} (hc : S.centers = T.centers)
    (hs : S.separation = T.separation) : S = T := by
  obtain ⟨c, s, sp, cd⟩ := S
  obtain ⟨c', s', sp', cd'⟩ := T
  simp only at hc hs
  subst hc hs
  rfl

/-- Two periodic packings of Math Inc's copy with the same centres, separation and lattice are equal. -/
theorem periodicSpherePacking_ext {S T : SPPort.PeriodicSpherePacking 24} (hc : S.centers = T.centers)
    (hs : S.separation = T.separation) (hl : S.lattice = T.lattice) : S = T := by
  obtain ⟨⟨c, s, sp, cd⟩, l, la, ld, lz⟩ := S
  obtain ⟨⟨c', s', sp', cd'⟩, l', la', ld', lz'⟩ := T
  simp only at hc hs hl
  subst hc hs hl
  rfl

/-- **The density of the lattice packing** of `latR A` at separation `s` is `vol(ball(0, s/2))`: one orbit of centres and
covolume 1. -/
theorem latPacking_density (hA : GoodLatN A) (s : ℝ) (hs : 0 < s)
    (hmin : ∀ v : ℝ²⁴, v ∈ latR A → v ≠ 0 → s ≤ ‖v‖) :
    (latPacking A hA s hs hmin).density = volume (ball (0 : ℝ²⁴) (s / 2)) := by
  have := discreteTopology_latR hA
  have := isZLattice_latR hA
  have hcov : ZLattice.covolume (latR A) volume = 1 := unimodular_latR hA
  rw [SPPort.PeriodicSpherePacking.density_eq' _ (by norm_num : 0 < 24),
    SPPort.PeriodicSpherePacking.numReps_eq_one (S := latPacking A hA s hs hmin) rfl]
  change _ * _ / ((ZLattice.covolume (latR A) volume).toNNReal : ℝ≥0∞) = _
  rw [hcov]
  simp
  rfl

/-! ## The norms of the Niemeier lattices -/

/-- Every nonzero vector of `latR A` has norm at least `√2` (`A` is even). -/
theorem sqrt_two_le_norm_latR (hA : GoodLatN A) :
    ∀ v : ℝ²⁴, v ∈ latR A → v ≠ 0 → Real.sqrt 2 ≤ ‖v‖ := by
  intro v hv hv0
  obtain ⟨n, hn⟩ := evenNormSq_latR hA v hv
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hn; nlinarith [hpos]
    · exact h
  have h2 : (2 : ℝ) ≤ ‖v‖ ^ 2 := by
    rw [hn]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  calc Real.sqrt 2 ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)

/-- Every nonzero vector of `latR A` has norm at least `2` when `A` has no roots. -/
theorem two_le_norm_latR (hA : GoodLatN A) (h0 : RH.PlaneJoins.rL A 1 = 0) :
    ∀ v : ℝ²⁴, v ∈ latR A → v ≠ 0 → (2 : ℝ) ≤ ‖v‖ := by
  intro v hv hv0
  obtain ⟨n, hn⟩ := evenNormSq_latR hA v hv
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hR := rootless_latR hA h0 v hv hv0
  have hn2 : 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    interval_cases n
    · have : ‖v‖ ^ 2 = 0 := by rw [hn]; norm_num
      nlinarith [hpos]
    · exact hR (by rw [hn]; norm_num)
  have h4 : (4 : ℝ) ≤ ‖v‖ ^ 2 := by
    rw [hn]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  nlinarith [norm_nonneg v]

/-- When `A` has roots, `latR A` has a vector of norm exactly `√2`. -/
theorem exists_root_latR (h1 : RH.PlaneJoins.rL A 1 ≠ 0) :
    ∃ v : ℝ²⁴, v ∈ latR A ∧ v ≠ 0 ∧ ‖v‖ = Real.sqrt 2 := by
  have hne : (rootsOf24 A).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [RH.NiemeierClasses.ncard_rootsOf24 (A := A)]; exact h1)
  obtain ⟨r, hrA, hr4⟩ := hne
  have hsq : ‖emb r‖ ^ 2 = 2 := by
    rw [norm_emb_sq, hr4]; norm_num
  have hv0 : emb r ≠ 0 := by
    intro h; rw [h, norm_zero] at hsq; norm_num at hsq
  refine ⟨emb r, emb_mem_latR hrA, hv0, ?_⟩
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ## The densities -/

/-- `latR (classLat 23)` is Math Inc's Leech lattice (`RH.PlaneJoins.mem_leech_iff`: `q ↦ q/√2` carries `leechQ` onto `Λ`). -/
theorem latR_classLat23 : latR (classLat 23) = SPPort.SpherePacking.Dim24.LeechLattice := by
  ext v
  rw [mem_latR]
  have h := RH.PlaneJoins.mem_leech_iff v
  simp only [RH.NiemeierClasses.emb_eq_toR24]
  exact h.symm

/-- `classLat 23`, the Leech class, has no roots. -/
theorem rL_classLat23 : RH.PlaneJoins.rL (classLat 23) 1 = 0 :=
  (RH.NiemeierClasses.all_classes_rootSystem 23).2.2.2.2.2 rfl

/-- **The lattice packing of Niemeier's class 23**, at separation 2. -/
def class23Packing : SPPort.PeriodicSpherePacking 24 :=
  latPacking (classLat 23) (RH.NiemeierClasses.classLat_goodLatN 23) 2 two_pos
    (two_le_norm_latR (RH.NiemeierClasses.classLat_goodLatN 23) rL_classLat23)

/-- **The packing of class 23 is Math Inc's Leech packing.** -/
theorem class23Packing_eq_leechPacking : class23Packing = SPPort.SpherePacking.Dim24.LeechPacking := by
  refine periodicSpherePacking_ext ?_ rfl latR_classLat23
  show (latR (classLat 23) : Set ℝ²⁴) = (SPPort.SpherePacking.Dim24.LeechLattice : Set ℝ²⁴)
  rw [latR_classLat23]

/-- **The volume of the unit ball of `ℝ²⁴` is Math Inc's packing constant**, through the Leech packing. -/
theorem volume_ball_one_eq : volume (ball (0 : ℝ²⁴) 1) = SPPort.SpherePackingConstant 24 := by
  have h := latPacking_density (RH.NiemeierClasses.classLat_goodLatN 23) 2 two_pos
    (two_le_norm_latR (RH.NiemeierClasses.classLat_goodLatN 23) rL_classLat23)
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at h
  rw [← h, SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density]
  exact congrArg (fun T : SPPort.PeriodicSpherePacking 24 => T.density) class23Packing_eq_leechPacking

/-- **A rootless Niemeier lattice is optimal**: its packing at separation 2 has density `SpherePackingConstant 24`. -/
theorem rootless_density_eq (hA : GoodLatN A) (h0 : RH.PlaneJoins.rL A 1 = 0) :
    (latPacking A hA 2 two_pos (two_le_norm_latR hA h0)).density = SPPort.SpherePackingConstant 24 := by
  rw [latPacking_density, show (2 : ℝ) / 2 = 1 by norm_num, volume_ball_one_eq]

/-- `vol(ball(0, √2/2)) = 2⁻¹² · vol(ball(0, 1))` in `ℝ²⁴`. -/
theorem volume_ball_sqrt_two_half :
    volume (ball (0 : ℝ²⁴) (Real.sqrt 2 / 2)) = ENNReal.ofReal (1 / 4096) * SPPort.SpherePackingConstant 24 := by
  rw [Measure.addHaar_ball volume (0 : ℝ²⁴) (by positivity), finrank_euclideanSpace, Fintype.card_fin,
    volume_ball_one_eq]
  congr 2
  rw [div_pow, show Real.sqrt 2 ^ 24 = (Real.sqrt 2 ^ 2) ^ 12 by ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Every Niemeier lattice at separation `√2`**: density `2⁻¹² · SpherePackingConstant 24`. -/
theorem rooted_density_eq (hA : GoodLatN A) :
    (latPacking A hA (Real.sqrt 2) (by positivity) (sqrt_two_le_norm_latR hA)).density =
      ENNReal.ofReal (1 / 4096) * SPPort.SpherePackingConstant 24 := by
  rw [latPacking_density, volume_ball_sqrt_two_half]

/-- The packing constant of Math Inc's copy in dimension 24 is neither 0 nor infinite. -/
theorem spherePackingConstant_ne_zero_ne_top :
    SPPort.SpherePackingConstant 24 ≠ 0 ∧ SPPort.SpherePackingConstant 24 ≠ ⊤ := by
  rw [← volume_ball_one_eq]
  exact ⟨(measure_ball_pos volume (0 : ℝ²⁴) one_pos).ne', measure_ball_lt_top.ne⟩

/-- **A Niemeier lattice with roots is not optimal**: every periodic packing whose centres are `latR A` has density at most
`2⁻¹² · SpherePackingConstant 24`, so below `SpherePackingConstant 24`. -/
theorem density_lt_of_rooted (hA : GoodLatN A) (h1 : RH.PlaneJoins.rL A 1 ≠ 0) (S : SPPort.PeriodicSpherePacking 24)
    (hc : S.centers = (latR A : Set ℝ²⁴)) : S.density < SPPort.SpherePackingConstant 24 := by
  have hmin : ∀ v : ℝ²⁴, v ∈ latR A → v ≠ 0 → S.separation ≤ ‖v‖ := by
    intro v hv hv0
    have h := SPPort.SpherePacking.centers_dist' S.toSpherePacking v 0 (by rw [hc]; exact hv)
      (by rw [hc]; exact (latR A).zero_mem) hv0
    rwa [dist_zero_right] at h
  obtain ⟨r, hr, hr0, hrn⟩ := exists_root_latR h1
  have hsep : S.separation ≤ Real.sqrt 2 := hrn ▸ hmin r hr hr0
  have hS : S.density = (latPacking A hA S.separation S.separation_pos hmin).density :=
    congrArg SPPort.SpherePacking.density (spherePacking_ext hc rfl)
  rw [hS, latPacking_density]
  obtain ⟨h0, htop⟩ := spherePackingConstant_ne_zero_ne_top
  calc volume (ball (0 : ℝ²⁴) (S.separation / 2))
      ≤ volume (ball (0 : ℝ²⁴) (Real.sqrt 2 / 2)) :=
        measure_mono (ball_subset_ball (by linarith))
    _ = ENNReal.ofReal (1 / 4096) * SPPort.SpherePackingConstant 24 := volume_ball_sqrt_two_half
    _ < 1 * SPPort.SpherePackingConstant 24 :=
        ENNReal.mul_lt_mul_left h0 htop (ENNReal.ofReal_lt_one.2 (by norm_num))
    _ = SPPort.SpherePackingConstant 24 := one_mul _

/-! ## The join with Niemeier's classification -/

/-- **An even unimodular lattice of rank 24 carries an optimal packing exactly when it has no roots.** -/
theorem optimal_iff_rootless (hA : GoodLatN A) :
    (∃ S : SPPort.PeriodicSpherePacking 24, S.centers = (latR A : Set ℝ²⁴) ∧
      S.density = SPPort.SpherePackingConstant 24) ↔ RH.PlaneJoins.rL A 1 = 0 := by
  constructor
  · rintro ⟨S, hc, hd⟩
    by_contra h1
    exact (density_lt_of_rooted hA h1 S hc).ne hd
  · intro h0
    exact ⟨latPacking A hA 2 two_pos (two_le_norm_latR hA h0), rfl, rootless_density_eq hA h0⟩

/-- **An even unimodular lattice of rank 24 carries an optimal packing exactly when it is isometric to `classLat 23`**,
Niemeier's rootless class. -/
theorem optimal_iff_class23 (hA : GoodLatN A) :
    (∃ S : SPPort.PeriodicSpherePacking 24, S.centers = (latR A : Set ℝ²⁴) ∧
      S.density = SPPort.SpherePackingConstant 24) ↔ RH.D16Rung.IsIsom A (classLat 23) := by
  rw [optimal_iff_rootless hA]
  constructor
  · intro h0
    exact RH.NiemeierClasses.niemeier_class23 hA h0
  · intro h
    rw [RH.PlaneJoins.rL_eq_of_isIsom h 1]
    exact rL_classLat23

/-- **Of the 24 Niemeier lattices, only class 23 is optimal**: the lattice `latR (classLat i)` carries a packing of density
`SpherePackingConstant 24` exactly when `i = 23`; the other 23 classes have `24 h > 0` roots. -/
theorem niemeier_optimal_iff (i : Fin 24) :
    (∃ S : SPPort.PeriodicSpherePacking 24, S.centers = (latR (classLat i) : Set ℝ²⁴) ∧
      S.density = SPPort.SpherePackingConstant 24) ↔ i = 23 := by
  rw [optimal_iff_rootless (RH.NiemeierClasses.classLat_goodLatN i)]
  constructor
  · intro h0
    by_contra hi
    have h := (RH.NiemeierClasses.all_classes_rootSystem i).2.2.1
    have hc := RH.NiemeierClasses.coxeter_pos i hi
    omega
  · rintro rfl
    exact rL_classLat23

/-! ## The uniqueness of the optimal packing, in Niemeier's terms -/

/-- **Math Inc's uniqueness in Niemeier's terms**: every periodic packing of `ℝ²⁴` of density `SpherePackingConstant 24`
is isometric to a scaled copy of the lattice packing of Niemeier's class 23. -/
theorem optimal_isometric_scaled_class23 (S : SPPort.PeriodicSpherePacking 24)
    (hS : S.density = SPPort.SpherePackingConstant 24) :
    ∃ c : ℝ, ∃ hc : 0 < c, SPPort.SpherePacking.Dim24.PeriodicSpherePacking.Isometric S
      (SPPort.PeriodicSpherePacking.scale class23Packing hc) := by
  rw [class23Packing_eq_leechPacking]
  exact SPPort.SpherePacking.Dim24.MainTheorem.2 S
    (hS.trans SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density)

/-- **The same for OpenAI's periodic packings**: one of upper density `SpherePackingConstant 24` is, in Math Inc's copy,
isometric to a scaled copy of the packing of Niemeier's class 23. -/
theorem openai_optimal_isometric_scaled_class23 (S : _root_.PeriodicSpherePacking 24)
    (hS : S.upperPackingDensity = _root_.SpherePackingConstant 24) :
    ∃ c : ℝ, ∃ hc : 0 < c, SPPort.SpherePacking.Dim24.PeriodicSpherePacking.Isometric (toSPPortPeriodic S)
      (SPPort.PeriodicSpherePacking.scale class23Packing hc) :=
  optimal_isometric_scaled_class23 (toSPPortPeriodic S)
    (by rw [toSPPortPeriodic_density, hS, spPort_spherePackingConstant_eq])

end RH.PackingJoins
