import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.DensityFormula
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.Auxiliary
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MainTheorem
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MainTheorem
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Basis
import Vendor.Whole.Dec24.PackingJoins.NiemeierOptimal

/-!
# Hermite's constant in dimensions 8 and 24, from Math Inc's sphere-packing proofs

Tom 2026-12-30: "can we leverage the spehre packing proof more into our own we spent a shit ton of time porting it", then
"Build the Hermite join", and on the equality case: "yeah it add a lot of meat and proof that its a lattice".

Hermite's constant `γ_d` is the largest value of `min(L)² / covol(L)^{2/d}` over lattices `L ⊂ ℝ^d`, `min(L)` the length of a
shortest nonzero vector. Here, for **every** lattice `L` (discrete, of full rank), from the two main theorems of the port
(`SPPort.SpherePacking.Dim8.MainTheorem`, `SPPort.SpherePacking.Dim24.MainTheorem`):

* **`hermite_eight`**: some nonzero `v ∈ L ⊂ ℝ⁸` has `‖v‖⁸ ≤ 16 · covol(L)`; at covolume 1, **`hermite_eight_unimodular`**:
  `‖v‖² ≤ 2`. That is the bound `γ₈ ≤ 2`, and `E8` reaches it (`e8_covolume`, `e8_norm_ge`).
* **`hermite_twentyFour`**: some nonzero `v ∈ L ⊂ ℝ²⁴` has `‖v‖²⁴ ≤ 2²⁴ · covol(L)`; at covolume 1,
  **`hermite_twentyFour_unimodular`**: `‖v‖ ≤ 2`. That is the bound `γ₂₄ ≤ 4`, and Leech reaches it (`leech_extremal`).
  (`γ_d` itself, a supremum over lattices, is not defined in Lean; `γ₈ = 2` and `γ₂₄ = 4` are the bound and its attainment
  read together.)
* **`min_two_iff_leech`**: a lattice of `ℝ²⁴` of covolume 1 has every nonzero vector of length at least 2 **exactly when it is
  isometric to the Leech lattice**. The forward direction is Math Inc's uniqueness: the lattice packing at separation 2 has the
  optimal density, so it is a scaled Leech packing, and the separation fixes the scale at 1. **`exists_short_of_not_leech`**:
  every other lattice of covolume 1 has a nonzero vector shorter than 2.
* **`optimal_centers_lattice`**: the centres of **every** periodic packing of `ℝ²⁴` at the optimal density are one translate of a
  rotated, scaled Leech lattice, `{x₀ + A (c • y) : y ∈ Λ}`, by Math Inc's uniqueness and Mazur–Ulam. A periodic packing is in
  general a union of several translates of a lattice; at the optimum its centres are a single translate of one lattice. That
  lattice may be finer than the packing's own lattice of periods (centres `Λ`, periods `2Λ` is optimal with `2²⁴` orbits), so
  the statement is about the centres, not about `S.lattice`. The port proves the single-coset step inside its uniqueness proof
  (`centers_eq_translate_of_fullRankLattice_of_CE`, at separation 2 and with the Leech distance spectrum); here it is the
  corollary for every optimal packing at every scale.

The pieces: `latPack`, the lattice packing of any lattice at a separation up to its minimum (`latPack_density`: its density is
`vol(ball(s/2))/covol`); `exists_min`, a shortest nonzero vector, from discreteness; `pow_le_of_ball`, the volume comparison;
`spc_eight`, `spc_twentyFour`, the two packing constants as volumes of balls (`vol(ball(√2/2))`, and `vol(ball(1))`, which is
`RH.PackingJoins.volume_ball_one_eq` used by name). `latPack` generalises `RH.PackingJoins.latPacking` from the Niemeier lattices
to every lattice of every dimension.

**What it does not say.** In dimension 8 the port proves the density only, not uniqueness; that a lattice of covolume 1 with
minimum `√2` is isometric to `E8` (Blichfeldt; Vetčinkin) is proved in `E8Unique.lean`, from the port's equality-case lemma and
the tree's Mordell theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HermiteJoin

open MeasureTheory Metric
open scoped ENNReal Pointwise

variable {d : ℕ}

/-! ## 1. The lattice packing of any lattice, and its density -/

/-- **The lattice packing of `L`** at separation `s`, any `s` up to the length of a shortest nonzero vector: centres and
lattice `L`, as a periodic packing of Math Inc's copy. -/
def latPack (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (hs : 0 < s)
    (hmin : ∀ v ∈ L, v ≠ 0 → s ≤ ‖v‖) : SPPort.PeriodicSpherePacking d where
  centers := (L : Set (EuclideanSpace ℝ (Fin d)))
  separation := s
  separation_pos := hs
  centers_dist := by
    intro x y hxy
    have hne : (x : EuclideanSpace ℝ (Fin d)) - y ≠ 0 := sub_ne_zero.2 fun h => hxy (Subtype.ext h)
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hmin _ (L.sub_mem x.2 y.2) hne
  lattice := L
  lattice_action := fun _ _ hx hy => L.add_mem hx hy

/-- **The density of the lattice packing** is `vol(ball(0, s/2))/covol(L)`: one orbit of centres. -/
theorem latPack_density (hd : 0 < d) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (hmin : ∀ v ∈ L, v ≠ 0 → s ≤ ‖v‖) :
    (latPack L s hs hmin).density =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (s / 2)) / (Real.toNNReal (ZLattice.covolume L) : ℝ≥0∞) := by
  rw [SPPort.PeriodicSpherePacking.density_eq' _ hd,
    SPPort.PeriodicSpherePacking.numReps_eq_one (S := latPack L s hs hmin) rfl]
  simp only [Nat.cast_one, ENat.toENNReal_one, one_mul]
  rfl

/-- Every periodic packing has density at most the packing constant. -/
theorem density_le (S : SPPort.PeriodicSpherePacking d) : S.density ≤ SPPort.SpherePackingConstant d := by
  unfold SPPort.SpherePackingConstant
  exact le_iSup (fun T : SPPort.SpherePacking d => T.density) S.toSpherePacking

/-! ## 2. A shortest nonzero vector -/

/-- Lattice points in a closed ball form a finite set. -/
theorem finite_closedBall_inter (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] (R : ℝ) :
    (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩ (L : Set (EuclideanSpace ℝ (Fin d)))).Finite := by
  change (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩ (L.toAddSubgroup : Set (EuclideanSpace ℝ (Fin d)))).Finite
  have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  exact finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall AddSubgroup.isClosed_of_discrete

/-- A lattice of `ℝ^d`, `d > 0`, has a nonzero vector. -/
theorem exists_ne_zero (hd : 0 < d) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ u ∈ L, u ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : (L : Set (EuclideanSpace ℝ (Fin d))) ⊆ {0} := fun x hx => h x hx
  have htop : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := IsZLattice.span_top
  have hbot : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin d))) = ⊥ := by
    rw [eq_bot_iff, ← Submodule.span_zero_singleton (R := ℝ)]
    exact Submodule.span_mono hsub
  have hx : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [htop]; exact Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at hx
  have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x (⟨0, hd⟩ : Fin d)) hx
  simp at this

/-- **A shortest nonzero vector**: a lattice of `ℝ^d`, `d > 0`, has a nonzero vector at least as short as every other. -/
theorem exists_min (hd : 0 < d) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧ ∀ w ∈ L, w ≠ 0 → ‖v‖ ≤ ‖w‖ := by
  obtain ⟨u, huL, hu0⟩ := exists_ne_zero hd L
  set F : Set (EuclideanSpace ℝ (Fin d)) := {w | w ∈ L ∧ w ≠ 0 ∧ ‖w‖ ≤ ‖u‖} with hF
  have hFfin : F.Finite := (finite_closedBall_inter L ‖u‖).subset fun w hw => ⟨by simpa using hw.2.2, hw.1⟩
  have hFne : F.Nonempty := ⟨u, huL, hu0, le_rfl⟩
  obtain ⟨v, ⟨hvL, hv0, hvu⟩, hvmin⟩ := Set.exists_min_image F (fun w => ‖w‖) hFfin hFne
  refine ⟨v, hvL, hv0, fun w hwL hw0 => ?_⟩
  by_cases hwu : ‖w‖ ≤ ‖u‖
  · exact hvmin w ⟨hwL, hw0, hwu⟩
  · exact hvu.trans (le_of_lt (lt_of_not_ge hwu))

/-! ## 3. Comparing balls -/

/-- **The volume comparison**: if `vol(ball(0, s))/c ≤ vol(ball(0, r))` in `ℝ^d`, then `s^d ≤ c r^d`. -/
theorem pow_le_of_ball (hd : 0 < d) {s r c : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hc : 0 < c)
    (h : volume (ball (0 : EuclideanSpace ℝ (Fin d)) s) / (Real.toNNReal c : ℝ≥0∞) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) r)) : s ^ d ≤ c * r ^ d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0, fun h0 => ?_⟩⟩
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x (⟨0, hd⟩ : Fin d)) h0
    simp at this
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  rw [Measure.addHaar_ball volume 0 hs, Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin] at h
  have hc0 : (Real.toNNReal c : ℝ≥0∞) ≠ 0 := by simp [hc]
  rw [ENNReal.div_le_iff hc0 ENNReal.coe_ne_top, mul_assoc, mul_comm V, ← mul_assoc] at h
  have h2 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h
  have h3 : ENNReal.ofReal (s ^ d) ≤ ENNReal.ofReal (r ^ d * c) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h2
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  linarith

/-! ## 4. The two packing constants as balls -/

/-- **`E8` has covolume 1** (the port's `E8_Basis_volume`). -/
theorem e8_covolume : ZLattice.covolume SPPort.E8Lattice = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain SPPort.E8Lattice volume
    (ZLattice.isAddFundamentalDomain SPPort.E8_ℤBasis volume), measureReal_def, SPPort.E8_Basis_volume]
  simp

/-- **Every nonzero vector of `E8` has length at least `√2`.** -/
theorem e8_norm_ge (v : EuclideanSpace ℝ (Fin 8)) (hv : v ∈ SPPort.E8Lattice) (hv0 : v ≠ 0) : Real.sqrt 2 ≤ ‖v‖ := by
  have h := SPPort.SpherePacking.centers_dist' SPPort.E8Packing.toSpherePacking v 0 hv SPPort.E8Lattice.zero_mem hv0
  rwa [dist_zero_right] at h

/-- **The packing constant in dimension 8 is `vol(ball(0, √2/2))`**: Viazovska's theorem with `E8`'s covolume 1. -/
theorem spc_eight :
    SPPort.SpherePackingConstant 8 = volume (ball (0 : EuclideanSpace ℝ (Fin 8)) (Real.sqrt 2 / 2)) := by
  have hsep : SPPort.E8Packing.separation = Real.sqrt 2 := rfl
  have hlat : SPPort.E8Packing.lattice = SPPort.E8Lattice := rfl
  rw [SPPort.SpherePacking.Dim8.MainTheorem, SPPort.PeriodicSpherePacking.density_eq' _ (by norm_num),
    SPPort.E8Packing_numReps, hsep, hlat, e8_covolume]
  simp

/-- **The packing constant in dimension 24 is `vol(ball(0, 1))`**: the tree's `RH.PackingJoins.volume_ball_one_eq`. -/
theorem spc_twentyFour :
    SPPort.SpherePackingConstant 24 = volume (ball (0 : EuclideanSpace ℝ (Fin 24)) 1) :=
  RH.PackingJoins.volume_ball_one_eq.symm

/-! ## 5. Hermite's constant -/

/-- **Hermite in dimension 8**: every lattice `L ⊂ ℝ⁸` has a nonzero vector with `‖v‖⁸ ≤ 16 · covol(L)`. -/
theorem hermite_eight (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 8 ≤ 16 * ZLattice.covolume L := by
  obtain ⟨v, hvL, hv0, hmin⟩ := exists_min (by norm_num) L
  refine ⟨v, hvL, hv0, ?_⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hle := density_le (latPack L ‖v‖ hpos hmin)
  rw [latPack_density (by norm_num), spc_eight] at hle
  have h := pow_le_of_ball (by norm_num) (by positivity) (by positivity) (ZLattice.covolume_pos L volume) hle
  have h2 : (Real.sqrt 2 / 2) ^ 8 = 1 / 16 := by
    rw [div_pow, show Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 by ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [div_pow, h2] at h
  nlinarith

/-- **Hermite in dimension 24**: every lattice `L ⊂ ℝ²⁴` has a nonzero vector with `‖v‖²⁴ ≤ 2²⁴ · covol(L)`. -/
theorem hermite_twentyFour (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 24 ≤ 2 ^ 24 * ZLattice.covolume L := by
  obtain ⟨v, hvL, hv0, hmin⟩ := exists_min (by norm_num) L
  refine ⟨v, hvL, hv0, ?_⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hle := density_le (latPack L ‖v‖ hpos hmin)
  rw [latPack_density (by norm_num), spc_twentyFour] at hle
  have h := pow_le_of_ball (by norm_num) (by positivity) (by norm_num) (ZLattice.covolume_pos L volume) hle
  rw [div_pow, one_pow, mul_one] at h
  have h2 : (0 : ℝ) < 2 ^ 24 := by norm_num
  rw [div_le_iff₀ h2] at h
  linarith

/-- **At covolume 1 in dimension 8**: a nonzero vector with `‖v‖² ≤ 2`, so `γ₈ ≤ 2`. -/
theorem hermite_eight_unimodular (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1) : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ 2 := by
  obtain ⟨v, hvL, hv0, h⟩ := hermite_eight L
  refine ⟨v, hvL, hv0, ?_⟩
  rw [hU, mul_one] at h
  have h4 : (‖v‖ ^ 2) ^ 4 ≤ (2 : ℝ) ^ 4 := by rw [← pow_mul]; norm_num; linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h4

/-- **At covolume 1 in dimension 24**: a nonzero vector with `‖v‖ ≤ 2`, so `γ₂₄ ≤ 4`. -/
theorem hermite_twentyFour_unimodular (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1) : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ≤ 2 := by
  obtain ⟨v, hvL, hv0, h⟩ := hermite_twentyFour L
  refine ⟨v, hvL, hv0, ?_⟩
  rw [hU, mul_one] at h
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h

/-! ## 6. The equality case in dimension 24 is the Leech lattice -/

/-- **A lattice of `ℝ²⁴` of covolume 1 has minimum 2 exactly when it is isometric to the Leech lattice.** -/
theorem min_two_iff_leech (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1) :
    (∀ w ∈ L, w ≠ 0 → 2 ≤ ‖w‖) ↔
      ∃ e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24),
        e '' (L : Set (EuclideanSpace ℝ (Fin 24))) = (SPPort.SpherePacking.Dim24.LeechLattice : Set _) := by
  constructor
  · intro h
    have hd : (latPack L 2 two_pos h).density = SPPort.SpherePacking.Dim24.LeechPacking.density := by
      rw [latPack_density (by norm_num), hU, ← SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density,
        spc_twentyFour]
      norm_num
    obtain ⟨c, hc, hsep, e, he⟩ := SPPort.SpherePacking.Dim24.MainTheorem.2 _ hd
    have hsep' : (2 : ℝ) = c * 2 := hsep
    have hc1 : c = 1 := by linarith
    subst hc1
    refine ⟨e, ?_⟩
    rw [show (L : Set (EuclideanSpace ℝ (Fin 24))) = (latPack L 2 two_pos h).centers from rfl, he]
    change (1 : ℝ) • (SPPort.SpherePacking.Dim24.LeechLattice : Set (EuclideanSpace ℝ (Fin 24))) = _
    rw [one_smul]
  · rintro ⟨e, he⟩ w hw hw0
    have hew : e w ∈ (SPPort.SpherePacking.Dim24.LeechLattice : Set (EuclideanSpace ℝ (Fin 24))) := by
      rw [← he]; exact Set.mem_image_of_mem e hw
    have he0 : e 0 ∈ (SPPort.SpherePacking.Dim24.LeechLattice : Set (EuclideanSpace ℝ (Fin 24))) := by
      rw [← he]; exact Set.mem_image_of_mem e L.zero_mem
    have hne : e w - e 0 ≠ 0 := sub_ne_zero.2 fun h0 => hw0 (e.injective h0)
    have h2 := SPPort.SpherePacking.Dim24.leech_norm_lower_bound _
      (SPPort.SpherePacking.Dim24.LeechLattice.sub_mem hew he0) hne
    rwa [← dist_eq_norm, e.dist_eq, dist_zero_right] at h2

/-- **Every other lattice of covolume 1 has a nonzero vector shorter than 2.** -/
theorem exists_short_of_not_leech (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1)
    (hL : ¬ ∃ e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24),
        e '' (L : Set (EuclideanSpace ℝ (Fin 24))) = (SPPort.SpherePacking.Dim24.LeechLattice : Set _)) :
    ∃ w ∈ L, w ≠ 0 ∧ ‖w‖ < 2 := by
  rw [← min_two_iff_leech L hU] at hL
  push Not at hL
  exact hL

/-- **The Leech lattice reaches the bound**: covolume 1, and every nonzero vector of length at least 2. -/
theorem leech_extremal : ZLattice.covolume SPPort.SpherePacking.Dim24.LeechLattice = 1 ∧
    ∀ w ∈ SPPort.SpherePacking.Dim24.LeechLattice, w ≠ 0 → 2 ≤ ‖w‖ :=
  ⟨SPPort.SpherePacking.Dim24.leech_covolume, fun w hw hw0 => SPPort.SpherePacking.Dim24.leech_norm_lower_bound w hw hw0⟩

/-! ## 7. Optimality forces a lattice -/

/-- **The centres of every optimal periodic packing of `ℝ²⁴` are one translate of a rotated, scaled Leech lattice.** -/
theorem optimal_centers_lattice (S : SPPort.PeriodicSpherePacking 24)
    (hS : S.density = SPPort.SpherePackingConstant 24) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 24)) (A : EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24)) (c : ℝ), 0 < c ∧
      S.centers = (fun y => x₀ + A (c • y)) '' (SPPort.SpherePacking.Dim24.LeechLattice : Set _) := by
  obtain ⟨c, hc, -, e, he⟩ := SPPort.SpherePacking.Dim24.MainTheorem.2 S
    (hS.trans SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density)
  set f := e.symm.toRealAffineIsometryEquiv with hf
  refine ⟨e.symm 0, f.linearIsometryEquiv, c, hc, ?_⟩
  have hS' : S.centers = e.symm '' (c • (SPPort.SpherePacking.Dim24.LeechLattice : Set (EuclideanSpace ℝ (Fin 24)))) := by
    have he' : c • (SPPort.SpherePacking.Dim24.LeechLattice : Set (EuclideanSpace ℝ (Fin 24))) = e '' S.centers :=
      he.symm
    rw [he', Set.image_image]
    simp
  rw [hS', ← Set.image_smul, Set.image_image]
  refine Set.image_congr fun y _ => ?_
  have h1 := f.map_vadd 0 (c • y)
  have h2 : ∀ x, f x = e.symm x := fun x => rfl
  rw [vadd_eq_add, vadd_eq_add, add_zero, h2, h2] at h1
  rw [h1, add_comm]

end RH.HermiteJoin
