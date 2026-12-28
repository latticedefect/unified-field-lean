import Vendor.Whole.Dec28.CarriedColour.Carry
import Vendor.Whole.Dec28.CarriedColour.Ceiling
import Vendor.Whole.Dec28.CarriedColour.Speed
import Vendor.Whole.Dec25.WeakCoupling.LinkTurn
import Vendor.Whole.Dec27.OwnTorus.SliceLaw

/-!
# The ceiling on the current of a twist whose colours the field carries, on Wilson's lattice

Tom, 2026-12-28: "you sure we have this just in the math just look for it". `SU(N)`, `N ≥ 1`, every plaquette of `(ℤ/L)⁴` in the weight, every `β > 0`, every `L`.

* `Turn N`: a curve in `SU(N)` from `1` with a speed. `rotTurn`: for SU(2), an axis turned at any rate.
* `twist`: each link `l` of a list is turned by `W l U · R l t · (W l U)⁻¹`: the turn `R l` in the frame `W l U` that the field carries to it. `Frames`: each frame is blind to its own link and to the links after it in the list.
* **`carried_ceiling_of`**: if every plaquette's trace bends by at most `k p` along the twist, the current has Gaussian tails of width `√(Σ k / β)` in Wilson's state.
* **`carried_ceiling`**, **`carried_second_moment`**: with `price = Σ_p (Σ_{l ∈ ∂p} c l)²` this always holds, and `E J² ≤ price/β`.
* **`together`**: a plaquette whose two opposite links turn together, the colour of one carried to the other along the side between them, costs nothing. `pair_frames`: two such neighbours are an instance, with a frame that does read the field (`pair_shared`).

**What was there.** For colours fixed in advance the second moment is ym_gap's `current_moment` (2026-11-18); for one plane of plaquettes `RH.SharedLink.variance_flatTwist` is an equality. **What is added.** The colours may be read from the field, and the tails are Gaussian.
**What it is not.** A gap: it bounds fluctuations from above, and light satisfies the same bound.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CarriedColour

open MeasureTheory ProbabilityTheory StatementsV3 YMIRBasin.ConcreteLink
open scoped NNReal Matrix.Norms.L2Operator

/-! ## Turns in `SU(N)` -/

variable {N L : ℕ}

/-- A curve in `SU(N)` that starts at `1`, with a speed, together with its inverse. -/
structure Turn (N : ℕ) where
  R : ℝ → SUN N
  c : ℝ
  c_nonneg : 0 ≤ c
  start : R 0 = 1
  speed : Speed c fun t => (R t : Matrix (Fin N) (Fin N) ℂ)
  speed_inv : Speed c fun t => ((R t)⁻¹ : SUN N).1

/-- The turn that stands still. -/
def Turn.still [NeZero N] : Turn N where
  R := fun _ => 1
  c := 0
  c_nonneg := le_rfl
  start := rfl
  speed := Speed.const (by simp)
  speed_inv := Speed.const (by simp)

theorem norm_sun_le (g : SUN N) : ‖(g : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
  have h : star (g : Matrix (Fin N) (Fin N) ℂ) * g = 1 := Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
  have h1 : ‖(g : Matrix (Fin N) (Fin N) ℂ)‖ * ‖(g : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; rw [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℂ) 0, norm_zero]; exact zero_le_one
    · have : NeZero N := ⟨h0.ne'⟩; rw [norm_one]
  nlinarith [norm_nonneg (g : Matrix (Fin N) (Fin N) ℂ)]

/-! ## Turns of SU(2) -/

section su2

open RH.SharedLink

theorem coe_rot (a : Axis3) (s : ℝ) : (rot a s : Matrix (Fin 2) (Fin 2) ℂ) = Real.cos s • 1 + Real.sin s • (rot a (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [rot, su2, YMCentre.StrongCoupling.quatMat, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem rot_inv (a : Axis3) (s : ℝ) : (rot a s)⁻¹ = rot a (-s) := by
  rw [inv_eq_iff_mul_eq_one, ← rot_add, add_neg_cancel, rot_zero]

theorem hasDerivAt_rot (a : Axis3) (s : ℝ) : HasDerivAt (fun s => (rot a s : Matrix (Fin 2) (Fin 2) ℂ)) (rot a (s + Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) s := by
  have h := ((Real.hasDerivAt_cos s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add ((Real.hasDerivAt_sin s).smul_const (rot a (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ))
  rw [show (fun s => (rot a s : Matrix (Fin 2) (Fin 2) ℂ)) = fun s => Real.cos s • 1 + Real.sin s • (rot a (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) from funext (coe_rot a),
    coe_rot a (s + Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact h

theorem speed_rot (a : Axis3) (θ : ℝ) : Speed |θ| fun t => (rot a (θ * t) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have d : ∀ (u : ℝ) (t : ℝ), HasDerivAt (fun t => (rot a (θ * t + u) : Matrix (Fin 2) (Fin 2) ℂ)) (θ • (rot a (θ * t + u + Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)) t := fun u t => by
    have h1 : HasDerivAt (fun t : ℝ => θ * t + u) θ t := by simpa using ((hasDerivAt_id t).const_mul θ).add_const u
    exact (hasDerivAt_rot a (θ * t + u)).scomp t h1
  refine ⟨fun t => θ • (rot a (θ * t + Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ), fun t => θ • θ • (rot a (θ * t + Real.pi / 2 + Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ),
    fun t => by simpa using d 0 t, fun t => (d (Real.pi / 2) t).const_smul θ, fun t => ⟨norm_sun_le _, ?_, ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (norm_sun_le _)
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (norm_sun_le _)) (abs_nonneg _)

/-- The turn of SU(2) about an axis at the rate `θ`. -/
def rotTurn (a : Axis3) (θ : ℝ) : Turn 2 where
  R := fun t => rot a (θ * t)
  c := |θ|
  c_nonneg := abs_nonneg _
  start := by rw [mul_zero, rot_zero]
  speed := speed_rot a θ
  speed_inv := by
    have h := speed_rot a (-θ)
    rw [abs_neg] at h
    simpa only [rot_inv, neg_mul] using h

end su2

/-! ## The twist -/

section twist

variable [NeZero N]

/-- The turn of a link: `R l` on the list, none off it. -/
def eff (ls : List (Link L)) (R : Link L → Turn N) (l : Link L) : Turn N := if l ∈ ls then R l else Turn.still

/-- Every link of the list turned by its turn in the frame that the field carries to it. -/
def twist (ls : List (Link L)) (R : Link L → Turn N) (W : Link L → LatticeConfig N L → SUN N) (t : ℝ) : LatticeConfig N L → LatticeConfig N L :=
  carried (fun l U => W l U * (R l).R t * (W l U)⁻¹) ls

/-- Each frame is blind to its own link and to the links after it in the list. -/
structure Frames (ls : List (Link L)) (W : Link L → LatticeConfig N L → SUN N) : Prop where
  nodup : ls.Nodup
  meas : ∀ l ∈ ls, Measurable (W l)
  own : ∀ l ∈ ls, Blind (W l) l
  later : ls.Pairwise fun l m => Blind (W l) m

/-- Frames that read none of the turned links will do: for a twist of time links, any frames carried along paths in space. -/
theorem Frames.of_unread {ls : List (Link L)} {W : Link L → LatticeConfig N L → SUN N} (hn : ls.Nodup) (hm : ∀ l ∈ ls, Measurable (W l))
    (h : ∀ l ∈ ls, ∀ m ∈ ls, Blind (W l) m) : Frames ls W :=
  ⟨hn, hm, fun l hl => h l hl l hl, List.pairwise_iff_forall_sublist.2 fun {l m} hs => h l (hs.subset (by simp)) m (hs.subset (by simp))⟩

variable {ls : List (Link L)} {R : Link L → Turn N} {W : Link L → LatticeConfig N L → SUN N}

theorem blind_turn {l m : Link L} (h : Blind (W l) m) (g : SUN N) : Blind (fun U => W l U * g * (W l U)⁻¹) m := fun U v => by
  show W l _ * _ * (W l _)⁻¹ = _
  rw [h U v]

theorem twist_apply (hW : Frames ls W) (t : ℝ) (U : LatticeConfig N L) (m : Link L) :
    twist ls R W t U m.1 m.2 = W m U * (eff ls R m).R t * (W m U)⁻¹ * U m.1 m.2 := by
  rw [twist, carried_apply _ hW.nodup (hW.later.imp fun h => blind_turn h _)]
  unfold eff
  split_ifs
  · rfl
  · simp [Turn.still]

theorem twist_zero (hW : Frames ls W) (U : LatticeConfig N L) : twist ls R W 0 U = U := by
  funext x μ
  have h := twist_apply (R := R) hW 0 U (x, μ)
  rw [(eff ls R (x, μ)).start, mul_one, mul_inv_cancel, one_mul] at h
  exact h

theorem twist_preserving [NeZero L] (hW : Frames ls W) (t : ℝ) : MeasurePreserving (twist ls R W t) (latticeHaar N L) (latticeHaar N L) :=
  carried_preserving fun l hl => ⟨((hW.meas l hl).mul_const _).mul (hW.meas l hl).inv, blind_turn (hW.own l hl) _⟩

theorem link_speed (hW : Frames ls W) (U : LatticeConfig N L) (m : Link L) :
    Speed (eff ls R m).c fun t => (twist ls R W t U m.1 m.2 : Matrix (Fin N) (Fin N) ℂ) := by
  have h := (((Speed.const (norm_sun_le (W m U))).mul (eff ls R m).speed).mul (Speed.const (norm_sun_le (W m U)⁻¹))).mul (Speed.const (norm_sun_le (U m.1 m.2)))
  rw [show 0 + (eff ls R m).c + 0 + 0 = (eff ls R m).c by ring] at h
  convert h using 2 with t
  rw [twist_apply hW]; rfl

theorem link_speed_inv (hW : Frames ls W) (U : LatticeConfig N L) (m : Link L) :
    Speed (eff ls R m).c fun t => ((twist ls R W t U m.1 m.2)⁻¹ : SUN N).1 := by
  have h := (Speed.const (norm_sun_le (U m.1 m.2)⁻¹)).mul (((Speed.const (norm_sun_le (W m U))).mul (eff ls R m).speed_inv).mul (Speed.const (norm_sun_le (W m U)⁻¹)))
  rw [show 0 + (0 + (eff ls R m).c + 0) = (eff ls R m).c by ring] at h
  convert h using 2 with t
  rw [twist_apply hW, show (W m U * (eff ls R m).R t * (W m U)⁻¹ * U m.1 m.2)⁻¹ = (U m.1 m.2)⁻¹ * (W m U * ((eff ls R m).R t)⁻¹ * (W m U)⁻¹) by group]
  rfl

/-- The normalised trace round a plaquette. -/
def plaqTr (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) : ℝ := trL N (plaquetteHolonomy U x μ ν : Matrix (Fin N) (Fin N) ℂ)

/-- The four turns on the boundary of a plaquette. -/
def edge (ls : List (Link L)) (R : Link L → Turn N) (x : LatticeSite L) (μ ν : Fin 4) : ℝ :=
  (eff ls R (x, μ)).c + (eff ls R (latticeShift x μ, ν)).c + (eff ls R (latticeShift x ν, μ)).c + (eff ls R (x, ν)).c

/-- **Along the twist the trace of a plaquette bends by at most the square of the four turns**, whatever the field and the frames. -/
theorem plaq_bend (hW : Frames ls W) (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) :
    Bend (edge ls R x μ ν ^ 2) fun t => plaqTr (twist ls R W t U) x μ ν :=
  ((((link_speed hW U (x, μ)).mul (link_speed hW U (latticeShift x μ, ν))).mul (link_speed_inv hW U (latticeShift x ν, μ))).mul (link_speed_inv hW U (x, ν))).bend

/-- **Neighbours that turn together cost nothing**: if the sides in the direction `ν` do not turn, the two links in the direction `μ` turn alike, and the field carries the colour of the first to the second along the side between them, the trace of the plaquette does not
change at all. -/
theorem together (hW : Frames ls W) (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) (h1 : (latticeShift x μ, ν) ∉ ls) (h2 : (x, ν) ∉ ls)
    (hR : eff ls R (latticeShift x ν, μ) = eff ls R (x, μ)) (hc : W (latticeShift x ν, μ) U = (U x ν)⁻¹ * W (x, μ) U) :
    Bend 0 fun t => plaqTr (twist ls R W t U) x μ ν := by
  have e : ∀ t, plaqTr (twist ls R W t U) x μ ν = plaqTr U x μ ν := fun t => by
    have a1 := twist_apply (R := R) hW t U (x, μ)
    have a2 := twist_apply (R := R) hW t U (latticeShift x μ, ν)
    have a3 := twist_apply (R := R) hW t U (latticeShift x ν, μ)
    have a4 := twist_apply (R := R) hW t U (x, ν)
    rw [show eff ls R (latticeShift x μ, ν) = Turn.still from if_neg h1] at a2
    rw [show eff ls R (x, ν) = Turn.still from if_neg h2] at a4
    rw [hR, hc] at a3
    simp only [Turn.still, mul_one, mul_inv_cancel, one_mul] at a1 a2 a3 a4
    have hP : plaquetteHolonomy (twist ls R W t U) x μ ν =
        (W (x, μ) U * (eff ls R (x, μ)).R t * (W (x, μ) U)⁻¹) * plaquetteHolonomy U x μ ν * (W (x, μ) U * (eff ls R (x, μ)).R t * (W (x, μ) U)⁻¹)⁻¹ := by
      unfold plaquetteHolonomy
      rw [a1, a2, a3, a4]; group
    rw [plaqTr, plaqTr, hP, trL_apply, trL_apply]
    set g := W (x, μ) U * (eff ls R (x, μ)).R t * (W (x, μ) U)⁻¹
    have ht : Matrix.trace ((g * plaquetteHolonomy U x μ ν * g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) = Matrix.trace (plaquetteHolonomy U x μ ν : Matrix (Fin N) (Fin N) ℂ) := by
      calc _ = Matrix.trace (((g * plaquetteHolonomy U x μ ν : SUN N) : Matrix (Fin N) (Fin N) ℂ) * ((g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)) := rfl
        _ = Matrix.trace (((g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) * ((g * plaquetteHolonomy U x μ ν : SUN N) : Matrix (Fin N) (Fin N) ℂ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((g⁻¹ * (g * plaquetteHolonomy U x μ ν) : SUN N) : Matrix (Fin N) (Fin N) ℂ) := rfl
        _ = _ := by rw [inv_mul_cancel_left]
    rw [ht]
  simp only [e]
  exact Bend.const _

/-- **Two neighbours, the colour of the second carried by the field**: an instance whose frame reads the field. -/
theorem pair_frames (x : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) (hx : latticeShift x ν ≠ x) :
    Frames (N := N) [(x, μ), (latticeShift x ν, μ)] fun l U => if l = (latticeShift x ν, μ) then (U x ν)⁻¹ else 1 := by
  have hb : ∀ l m : Link L, m ≠ (x, ν) → Blind (fun U : LatticeConfig N L => if l = (latticeShift x ν, μ) then (U x ν)⁻¹ else 1) m := fun l m hm U v => by
    have := linkUpdate_of_ne U (x := m.1) (μ := m.2) v (show ((x, ν) : Link L) ≠ (m.1, m.2) from fun h => hm h.symm)
    simp only [this]
  refine Frames.of_unread (by simp [Ne.symm hx]) (fun l _ => ?_) fun l _ m hm => hb l m ?_
  · by_cases hl : l = (latticeShift x ν, μ)
    · simp only [hl, if_true]
      have hm : Measurable fun U : LatticeConfig N L => U x ν := (measurable_pi_apply ν).comp (measurable_pi_apply x)
      exact hm.inv
    · simp only [hl, if_false]; exact measurable_const
  · rintro rfl
    simp [Ne.symm h] at hm

/-- **The plaquette between the two neighbours costs nothing**, for any turn and any field: the hypotheses of `together` are met by a frame that reads the field. -/
theorem pair_shared (x : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) (hx : latticeShift x ν ≠ x) (T : Turn N) (U : LatticeConfig N L) :
    Bend 0 fun t => plaqTr (twist [(x, μ), (latticeShift x ν, μ)] (fun _ => T) (fun l U => if l = (latticeShift x ν, μ) then (U x ν)⁻¹ else 1) t U) x μ ν :=
  together (pair_frames x h hx) U x μ ν (by simp [Ne.symm h]) (by simp [Ne.symm h]) (by simp [eff]) (by simp [Ne.symm hx])

/-! ## The energy along the twist, and the ceiling -/

variable [NeZero L]

/-- Wilson's energy without the coupling: `wilsonAction N L β U = β · energy U`. -/
def energy (U : LatticeConfig N L) : ℝ := ∑ x : LatticeSite L, localWilsonDensity N L U x

/-- The current of the twist: the first derivative of the energy along it. -/
def current (ls : List (Link L)) (R : Link L → Turn N) (W : Link L → LatticeConfig N L → SUN N) (U : LatticeConfig N L) : ℝ :=
  deriv (fun t => energy (twist ls R W t U)) 0

/-- The sum over all plaquettes. -/
def total (k : LatticeSite L → Fin 4 → Fin 4 → ℝ) : ℝ := ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), k x μ ν

theorem energy_bend {k : LatticeSite L → Fin 4 → Fin 4 → ℝ} (U : LatticeConfig N L)
    (hk : ∀ x μ ν, μ < ν → Bend (k x μ ν) fun t => plaqTr (twist ls R W t U) x μ ν) : Bend (total k) fun t => energy (twist ls R W t U) :=
  Bend.sum fun x _ => Bend.sum fun μ _ => Bend.sum fun ν hν => (hk x μ ν (Finset.mem_filter.1 hν).2).const_sub 1

/-- **The energy along the twist is its value plus `t` times the current, up to half the total bend times `t²`.** -/
theorem energy_twist (hW : Frames ls W) {k : LatticeSite L → Fin 4 → Fin 4 → ℝ} (U : LatticeConfig N L)
    (hk : ∀ x μ ν, μ < ν → Bend (k x μ ν) fun t => plaqTr (twist ls R W t U) x μ ν) (t : ℝ) :
    |energy (twist ls R W t U) - energy U - t * current ls R W U| ≤ total k * t ^ 2 / 2 := by
  have h := (energy_bend U hk).tangent t
  simp only [twist_zero hW] at h
  exact h

theorem energy_continuous : Continuous (energy (N := N) (L := L)) := continuous_finsetSum _ fun x _ => localWilsonDensity_continuous N L x

/-- **Gaussian tails for the current of a twist whose colours the field carries**, from any bound on how far each plaquette bends. -/
theorem carried_ceiling_of {β : ℝ≥0} (hβ : 0 < β) (hW : Frames ls W) {k : LatticeSite L → Fin 4 → Fin 4 → ℝ} {K : ℝ≥0}
    (hk : ∀ U x μ ν, μ < ν → Bend (k x μ ν) fun t => plaqTr (twist ls R W t U) x μ ν) (hK : total k ≤ K) :
    HasSubgaussianMGF (current ls R W) (K / β) (RH.OwnTorus.law N L β) :=
  subgaussian_of_motion (S := energy) energy_continuous.measurable (twist_preserving hW) hβ (RH.OwnTorus.weight_int N L β) fun t U =>
    (energy_twist hW U (hk U) t).trans (by gcongr)

/-- The price of a twist: over the plaquettes, the square of the turns on the boundary. -/
def price (ls : List (Link L)) (R : Link L → Turn N) : ℝ≥0 :=
  ⟨total fun x μ ν => edge ls R x μ ν ^ 2, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

/-- **The ceiling**: whatever frames the field carries, the current has Gaussian tails of width `√(price/β)`, at every volume and every `β > 0`. -/
theorem carried_ceiling {β : ℝ≥0} (hβ : 0 < β) (hW : Frames ls W) : HasSubgaussianMGF (current ls R W) (price ls R / β) (RH.OwnTorus.law N L β) :=
  carried_ceiling_of hβ hW (fun U x μ ν _ => plaq_bend hW U x μ ν) le_rfl

/-- **Its second moment is at most `price/β`.** -/
theorem carried_second_moment {β : ℝ≥0} (hβ : 0 < β) (hW : Frames ls W) : ∫ U, current ls R W U ^ 2 ∂(RH.OwnTorus.law N L β) ≤ price ls R / β := by
  have := second_moment_le (carried_ceiling (R := R) hβ hW)
  simpa using this

end twist

end RH.CarriedColour

end

#print axioms RH.CarriedColour.rotTurn
#print axioms RH.CarriedColour.together
#print axioms RH.CarriedColour.pair_frames
#print axioms RH.CarriedColour.pair_shared
#print axioms RH.CarriedColour.carried_ceiling_of
#print axioms RH.CarriedColour.carried_ceiling
#print axioms RH.CarriedColour.carried_second_moment
