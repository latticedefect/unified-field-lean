import Vendor.Whole.Dec29.FractalFabric.ClogStep

/-!
# One blocking step on the twisted box: the flux sector is kept, the action never rises, and the price of a swap moves by at most `K/L^{1/4}`

Tom, 2026-12-30: "One blocking step: Build one exact blocking on our own twisted box that keeps the flux sector, then bound its error".

The fine lattice has side `2L`, the coarse one `L`. `blk o U` takes the links two by two, from the sites `2y − o`; the sixteen offsets `o` are the sixteen ways to lay the coarse lattice into the fine one.

* **`sign_kept`**: with these offsets the sign of a twist, on the fine face at the origin, falls in the coarse face at the origin and in no other. So a field of the twist class `n` on the side `2L` is blocked to a field of the class `n` on the side `L`.
* `blk_haar`: links drawn at random are blocked to links drawn at random. **`blocked_exact`**, `blocked_le`: so the theory in the sector `n` has an exact blocked theory, a measure on the coarse fields of the same total mass, at most Haar measure.
  `rare_blocked`: the weight of a swap is the ratio of two such masses.
* **`action_falls`**: in the mean over the offsets the coarse action is at most the fine one, in every sector and on every field. A coarse face opens by at most the sum of its four fine ones (`rect_le`).
* **`sector_le`**: `Z_n(2L) ≤ Z_n(L)` at every coupling and in every sector.
* **`price_mono`**: so the least cost of a swap does not fall when the block doubles. **`price_rate`**: it is at least `π² − K/L^{1/4}`, one `K` for every `L`. **`step_error`**: one doubling raises it by at most `K/L^{1/4}`, and so do all later doublings together
  (`later_error`).
* **`step_exponent`**: at a fixed `L`, `rare (2L)/rare L` falls like `e^{−eβ}` with `0 ≤ e ≤ K/L^{1/4}`.

**What it teaches.** The grid can make a swap dearer at a doubling and never cheaper, and all it can ever add from the size `L` on is `K/L^{1/4}`. In `RH.ClogStep.no_uniform_step` that rise is what makes the step fail. From a power of `β` on it costs less than any
fixed factor.

**What it is not.** The error that is bounded is that of the least action, the leading order in `β`. The other part, what the fluctuations add at a doubling, is not bounded here, and it is where the gain should come from. `sector_le` holds in the sector with a swap and
in the one without: two bounds from above do not bound the ratio, as `SignedTorus` says of the bond-moved lattice.

**Triviality check.** `action_falls` is Stokes and Cauchy–Schwarz. The rate `1/4` is read off the proof of `RH.ClogLimit.clog_low`, which had it and did not state it. By computed prices the true rise is about `17/L⁴`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SwapGrowth

open Finset Real MeasureTheory StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.Clog RH.ClogLimit RH.ClogStep Filter Topology

variable {L : ℕ} [NeZero L]

/-! ## The coarse lattice in the fine one -/

/-- Twice a place. -/
def dbl (L : ℕ) : ZMod L →+ ZMod (2 * L) := ZMod.lift L ⟨(AddMonoidHom.mulLeft (2 : ZMod (2 * L))).comp (Int.castAddHom _), by
  show (2 : ZMod (2 * L)) * ((L : ℤ) : ZMod (2 * L)) = 0
  have : ((2 * L : ℕ) : ZMod (2 * L)) = 0 := ZMod.natCast_self _
  push_cast at this ⊢; exact this⟩

lemma dbl_one : dbl L 1 = 2 := by
  have h : dbl L ((1 : ℤ) : ZMod L) = 2 * ((1 : ℤ) : ZMod (2 * L)) := ZMod.lift_coe _ _ _
  simpa using h

lemma dbl_val (z : ZMod L) : dbl L z = ((2 * z.val : ℕ) : ZMod (2 * L)) := by
  have h : dbl L ((z.val : ℤ) : ZMod L) = 2 * ((z.val : ℤ) : ZMod (2 * L)) := ZMod.lift_coe _ _ _
  have e : ((z.val : ℤ) : ZMod L) = z := by push_cast; exact ZMod.natCast_zmod_val z
  rw [e] at h; rw [h]; push_cast; rfl

/-- The parity of a place of the fine circle. -/
def par (L : ℕ) : ZMod (2 * L) →+* ZMod 2 := ZMod.castHom (Dvd.intro L rfl) (ZMod 2)

lemma par_dbl (z : ZMod L) : par L (dbl L z) = 0 := by rw [dbl_val, map_natCast]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

lemma dbl_zero {z : ZMod L} : dbl L z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [dbl_val, ZMod.natCast_eq_zero_iff] at h
    have h1 : L ∣ z.val := Nat.dvd_of_mul_dvd_mul_left two_pos h
    exact (ZMod.val_eq_zero z).1 (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt z))
  · rintro rfl; exact map_zero _

/-- The offset of one direction, `0` or `1`. -/
def bt (N : ℕ) (b : Bool) : ZMod N := if b then 1 else 0

lemma hit_zero (z : ZMod L) (b : Bool) : dbl L z - bt (2 * L) b = 0 ↔ z = 0 ∧ b = false := by
  cases b
  · simp [bt, dbl_zero]
  · refine iff_of_false (fun h => ?_) (by simp)
    have := congrArg (par L) h
    rw [map_sub, par_dbl, map_zero, bt, if_pos rfl, map_one] at this
    exact absurd this (by decide)

lemma hit_one (z : ZMod L) (b : Bool) : dbl L z - bt (2 * L) b + 1 = 0 ↔ z = 0 ∧ b = true := by
  cases b
  · refine iff_of_false (fun h => ?_) (by simp)
    have := congrArg (par L) h
    rw [map_add, map_sub, par_dbl, map_zero, bt, if_neg (by decide), map_zero, map_one] at this
    exact absurd this (by decide)
  · simp [bt, dbl_zero]

/-- **The coarse site `y` in the fine lattice**, with the offset `o`. -/
def emb (o : Fin 4 → Bool) (y : LatticeSite L) : LatticeSite (2 * L) := fun i => dbl L (y i) - bt (2 * L) (o i)

lemma emb_shift (o : Fin 4 → Bool) (y : LatticeSite L) (μ : Fin 4) : emb o (latticeShift y μ) = latticeShift (latticeShift (emb o y) μ) μ := by
  funext i
  unfold emb latticeShift
  by_cases h : i = μ
  · subst h; simp only [Pi.add_apply, Pi.single_eq_same, map_add, dbl_one]; ring
  · simp [h]

/-- Every fine site is one coarse site with one offset. -/
lemma emb_sum (F : LatticeSite (2 * L) → ℝ) : ∑ o : Fin 4 → Bool, ∑ y : LatticeSite L, F (emb o y) = ∑ x, F x := by
  have inj : Function.Injective fun p : Bool × ZMod L => dbl L p.2 - bt (2 * L) p.1 := fun ⟨b, z⟩ ⟨b', z'⟩ h => by
    simp only at h
    have h1 := congrArg (par L) h
    rw [map_sub, map_sub, par_dbl, par_dbl] at h1
    have hb : b = b' := by
      cases b <;> cases b' <;> simp [bt] at h1 ⊢
    subst hb
    have h2 : dbl L (z - z') = 0 := by rw [map_sub]; exact sub_eq_zero.2 (sub_left_injective h)
    rw [sub_eq_zero.1 (dbl_zero.1 h2)]
  have bij : Function.Bijective fun p : Bool × ZMod L => dbl L p.2 - bt (2 * L) p.1 := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_bool]
  set e : (Fin 4 → Bool) × LatticeSite L ≃ LatticeSite (2 * L) := (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => Bool) fun _ => ZMod L).symm.trans (Equiv.piCongrRight fun _ => Equiv.ofBijective _ bij) with he
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  rfl

/-! ## The blocking -/

/-- **The coarse field**: links taken two by two. -/
def blk (o : Fin 4 → Bool) (U : LatticeConfig 2 (2 * L)) : LatticeConfig 2 L := fun y μ => U (emb o y) μ * U (latticeShift (emb o y) μ) μ

theorem continuous_blk (o : Fin 4 → Bool) : Continuous (blk (L := L) o) := by unfold blk; fun_prop

/-- The two ways round a square of four faces differ by at most what its faces open by, with the sum of their signs. -/
theorem rect_le {N : ℕ} (U : LatticeConfig 2 N) (b : LatticeSite N → ZMod 2) (μ ν : Fin 4) (x : LatticeSite N) :
    far (U x μ * U (latticeShift x μ) μ * (U (latticeShift (latticeShift x μ) μ) ν * U (latticeShift (latticeShift (latticeShift x μ) μ) ν) ν))
        (cs (b x + b (latticeShift x μ) + (b (latticeShift x ν) + b (latticeShift (latticeShift x ν) μ))) *
          (U x ν * U (latticeShift x ν) ν * (U (latticeShift (latticeShift x ν) ν) μ * U (latticeShift (latticeShift (latticeShift x ν) ν) μ) μ))) ≤
      off U b μ ν x + off U b μ ν (latticeShift x μ) + (off U b μ ν (latticeShift x ν) + off U b μ ν (latticeShift (latticeShift x ν) μ)) := by
  have h := fun x => line_link_le U b μ ν 2 x
  simp only [line, steps_succ, show ∀ (x : LatticeSite N), steps μ 0 x = x from fun _ => rfl, mul_one, sum_range_succ, range_zero, sum_empty, zero_add] at h
  have h0 := h x
  have h1 := h (latticeShift x ν)
  set s0 := b x + b (latticeShift x μ)
  set s1 := b (latticeShift x ν) + b (latticeShift (latticeShift x ν) μ)
  have c1 : latticeShift (latticeShift (latticeShift x μ) μ) ν = latticeShift (latticeShift (latticeShift x ν) μ) μ := by
    unfold latticeShift; abel
  rw [c1, cs_add]
  set A1 := U (latticeShift x ν) μ * U (latticeShift (latticeShift x ν) μ) μ
  set B1 := U (latticeShift (latticeShift (latticeShift x ν) μ) μ) ν
  refine (far_tri _ (cs s0 * (U x ν * A1) * B1) _).trans (add_le_add ?_ ?_)
  · rw [← mul_assoc, far_right]; exact h0
  · have e1 : cs s0 * (U x ν * A1) * B1 = cs s0 * U x ν * (A1 * B1) := by simp only [mul_assoc]
    have e2 : cs s0 * cs s1 * (U x ν * U (latticeShift x ν) ν * (U (latticeShift (latticeShift x ν) ν) μ * U (latticeShift (latticeShift (latticeShift x ν) ν) μ) μ)) =
        cs s0 * U x ν * (cs s1 * (U (latticeShift x ν) ν * (U (latticeShift (latticeShift x ν) ν) μ * U (latticeShift (latticeShift (latticeShift x ν) ν) μ) μ))) := by
      have cz : cs s1 * U x ν = U x ν * cs s1 := cs_comm _ _
      have m : ∀ a z g h W : SUN 2, a * z * (g * h * W) = a * (z * g) * (h * W) := fun a z g h W => by group
      have m' : ∀ a z g V : SUN 2, a * (g * z) * V = a * g * (z * V) := fun a z g V => by group
      rw [m, cz, m']
    rw [e1, e2, far_left]; exact h1

omit [NeZero L] in
/-- **The sign is kept**: the signs of the four fine faces in a coarse face add to the sign of the coarse face, for every twist and every offset. -/
theorem sign_kept [NeZero L] (n : Tw) (o : Fin 4 → Bool) (y : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) :
    twBit n (emb o y) μ ν + twBit n (latticeShift (emb o y) μ) μ ν + (twBit n (latticeShift (emb o y) ν) μ ν + twBit n (latticeShift (latticeShift (emb o y) ν) μ) μ ν) = twBit n y μ ν := by
  have a0 := hit_zero (y μ) (o μ)
  have a1 := hit_one (y μ) (o μ)
  have b0 := hit_zero (y ν) (o ν)
  have b1 := hit_one (y ν) (o ν)
  unfold twBit latticeShift emb
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm, add_zero, a0, a1, b0, b1]
  by_cases h1 : y μ = 0 <;> by_cases h2 : y ν = 0 <;> cases o μ <;> cases o ν <;> simp [h1, h2]

/-- A face and its cost in the sector `n`. -/
def fcost {N : ℕ} (n : Tw) (U : LatticeConfig 2 N) (μ ν : Fin 4) (x : LatticeSite N) : ℝ := cost (twBit n x μ ν) (plaquetteHolonomy U x μ ν)

lemma action_eq {N : ℕ} [NeZero N] (n : Tw) (U : LatticeConfig 2 N) : twistedAction n U = ∑ x, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), fcost n U μ ν x := rfl

/-- **A coarse face costs at most four times its four fine ones.** -/
theorem face_falls (n : Tw) (o : Fin 4 → Bool) (U : LatticeConfig 2 (2 * L)) (y : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) :
    fcost n (blk o U) μ ν y ≤ 4 * (fcost n U μ ν (emb o y) + fcost n U μ ν (latticeShift (emb o y) μ) + (fcost n U μ ν (latticeShift (emb o y) ν) + fcost n U μ ν (latticeShift (latticeShift (emb o y) ν) μ))) := by
  set x := emb o y with hx
  have h1 := rect_le U (fun x => twBit n x μ ν) μ ν x
  rw [sign_kept n o y h] at h1
  have e : far (plaquetteHolonomy (blk o U) y μ ν) (cs (twBit n y μ ν)) = far (U x μ * U (latticeShift x μ) μ * (U (latticeShift (latticeShift x μ) μ) ν * U (latticeShift (latticeShift (latticeShift x μ) μ) ν) ν))
        (cs (twBit n y μ ν) * (U x ν * U (latticeShift x ν) ν * (U (latticeShift (latticeShift x ν) ν) μ * U (latticeShift (latticeShift (latticeShift x ν) ν) μ) μ))) := by
    rw [← far_right (U x ν * U (latticeShift x ν) ν * (U (latticeShift (latticeShift x ν) ν) μ * U (latticeShift (latticeShift (latticeShift x ν) ν) μ) μ))]
    congr 1
    unfold plaquetteHolonomy blk
    rw [emb_shift, emb_shift, ← hx]; group
  rw [← e] at h1
  unfold fcost
  simp only [cost_far]
  have h2 := pow_le_pow_left₀ (far_nonneg _ _) h1 2
  set p := off U (fun x => twBit n x μ ν) μ ν x
  set q := off U (fun x => twBit n x μ ν) μ ν (latticeShift x μ)
  set r := off U (fun x => twBit n x μ ν) μ ν (latticeShift x ν)
  set s := off U (fun x => twBit n x μ ν) μ ν (latticeShift (latticeShift x ν) μ)
  show _ ≤ 4 * (p ^ 2 / 2 + q ^ 2 / 2 + (r ^ 2 / 2 + s ^ 2 / 2))
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r), sq_nonneg (q - s), sq_nonneg (r - s)]

/-- **In the mean over the offsets the action never rises**, in every sector and on every field. -/
theorem action_falls (n : Tw) (U : LatticeConfig 2 (2 * L)) : ∑ o : Fin 4 → Bool, twistedAction n (blk o U) ≤ 16 * twistedAction n U := by
  have key : ∀ μ ν : Fin 4, μ ≠ ν → ∑ o : Fin 4 → Bool, ∑ y : LatticeSite L, fcost n (blk o U) μ ν y ≤ 16 * ∑ x, fcost n U μ ν x := fun μ ν h => by
    refine (sum_le_sum fun o _ => sum_le_sum fun y _ => face_falls n o U y h).trans (le_of_eq ?_)
    have sh : ∀ (ρ : Fin 4) (F : LatticeSite (2 * L) → ℝ), ∑ x, F (latticeShift x ρ) = ∑ x, F x := fun ρ F => Equiv.sum_comp (Equiv.addRight (Pi.single ρ 1)) F
    rw [emb_sum fun x => 4 * (fcost n U μ ν x + fcost n U μ ν (latticeShift x μ) + (fcost n U μ ν (latticeShift x ν) + fcost n U μ ν (latticeShift (latticeShift x ν) μ))),
      ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sh μ, sh ν, sh ν fun x => fcost n U μ ν (latticeShift x μ), sh μ]
    ring
  simp only [action_eq]
  have sw : ∀ {N : ℕ} [NeZero N] (G : Fin 4 → Fin 4 → LatticeSite N → ℝ), ∑ x, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), G μ ν x = ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), ∑ x, G μ ν x := fun G => by
    rw [sum_comm]; exact sum_congr rfl fun μ _ => sum_comm
  rw [sw, sum_congr rfl fun o _ => sw (fcost n (blk o U)), sum_comm, mul_sum]
  refine sum_le_sum fun μ _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun ν hν => key μ ν (mem_filter.1 hν).2.ne

/-! ## The blocked theory -/

/-- **Haar measure is blocked to Haar measure.** -/
theorem blk_haar (o : Fin 4 → Bool) : MeasurePreserving (blk (L := L) o) (latticeHaar 2 (2 * L)) (latticeHaar 2 L) := by
  classical
  have i0 : (sunHaar 2).IsHaarMeasure := by unfold sunHaar; infer_instance
  have i3 : (Measure.pi fun _ : Fin 4 => sunHaar 2).IsHaarMeasure := Measure.pi.isHaarMeasure _
  have i1 : (latticeHaar 2 L).IsHaarMeasure := Measure.pi.isHaarMeasure (fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2)
  have i2 : (latticeHaar 2 (2 * L)).IsHaarMeasure := Measure.pi.isHaarMeasure (fun _ : LatticeSite (2 * L) => Measure.pi fun _ : Fin 4 => sunHaar 2)
  have hm : Measurable (blk (L := L) o) := (continuous_blk o).measurable
  refine ⟨hm, ?_⟩
  have pr : IsProbabilityMeasure ((latticeHaar 2 (2 * L)).map (blk (L := L) o)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have einj : Function.Injective (emb (L := L) o) := fun y y' h => by
    funext i
    have h1 : dbl L (y i) = dbl L (y' i) := sub_left_injective (congrFun h i)
    have h2 : dbl L (y i - y' i) = 0 := by rw [map_sub, h1, sub_self]
    exact sub_eq_zero.1 (dbl_zero.1 h2)
  have odd : ∀ (y y' : LatticeSite L) (μ : Fin 4), emb o y' ≠ latticeShift (emb o y) μ := fun y y' μ h => by
    have h1 := congrArg (par L) (congrFun h μ)
    unfold emb latticeShift at h1
    rw [Pi.add_apply, Pi.single_eq_same, map_add, map_sub, map_sub, par_dbl, par_dbl, map_one] at h1
    have : (1 : ZMod 2) = 0 := by linear_combination -h1
    exact absurd this (by decide)
  have inv : ((latticeHaar 2 (2 * L)).map (blk (L := L) o)).IsMulLeftInvariant := ⟨fun g => by
    set G : LatticeConfig 2 (2 * L) := fun x μ => if h : ∃ y, emb o y = x then g h.choose μ else 1 with hG
    have g1 : ∀ y μ, G (emb o y) μ = g y μ := fun y μ => by
      have h : ∃ y', emb o y' = emb o y := ⟨y, rfl⟩
      show (if h : ∃ y', emb o y' = emb o y then g h.choose μ else 1) = _
      rw [dif_pos h, einj h.choose_spec]
    have g2 : ∀ y μ ν, G (latticeShift (emb o y) μ) ν = 1 := fun y μ ν => dif_neg fun ⟨y', h⟩ => odd y y' μ h
    have e : (fun V => g * V) ∘ blk (L := L) o = blk o ∘ fun U => G * U := by
      funext U y μ
      show g y μ * (U (emb o y) μ * U (latticeShift (emb o y) μ) μ) = G (emb o y) μ * U (emb o y) μ * (G (latticeShift (emb o y) μ) μ * U (latticeShift (emb o y) μ) μ)
      rw [g1, g2, one_mul, mul_assoc]
    rw [Measure.map_map (measurable_const_mul g) hm, e, ← Measure.map_map hm (measurable_const_mul G), map_mul_left_eq_self]⟩
  have hh : ((latticeHaar 2 (2 * L)).map (blk (L := L) o)).IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ (by simp) (by rw [measure_univ]; exact one_ne_zero) (by rw [measure_univ]; exact ENNReal.one_ne_top)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- **The blocked theory in the sector `n`**: the measure on the coarse fields. -/
def blocked (o : Fin 4 → Bool) (β : ℝ) (n : Tw) : Measure (LatticeConfig 2 L) := ((latticeHaar 2 (2 * L)).withDensity fun U => ENNReal.ofReal (exp (-(β * twistedAction n U)))).map (blk o)

/-- **It has the partition function of the fine theory in the same sector**, exactly. -/
theorem blocked_exact (o : Fin 4 → Bool) (β : ℝ) (n : Tw) : (blocked (L := L) o β n Set.univ).toReal = twistedZ (2 * L) β n := by
  have hm : Measurable (blk (L := L) o) := (continuous_blk o).measurable
  unfold blocked
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_weight (2 * L) β n) (Eventually.of_forall fun _ => (exp_pos _).le), ENNReal.toReal_ofReal (integral_nonneg fun _ => (exp_pos _).le)]
  rfl

/-- It is at most Haar measure. -/
theorem blocked_le (o : Fin 4 → Bool) {β : ℝ} (hβ : 0 ≤ β) (n : Tw) : blocked (L := L) o β n ≤ latticeHaar 2 L := by
  have hm : Measurable (blk (L := L) o) := (continuous_blk o).measurable
  rw [← (blk_haar (L := L) o).map_eq]
  refine Measure.map_mono ?_ hm
  refine (withDensity_mono (g := fun _ => 1) (Eventually.of_forall fun U => ?_)).trans (le_of_eq withDensity_one)
  rw [ENNReal.ofReal_le_one, exp_le_one_iff]
  exact neg_nonpos.2 (mul_nonneg hβ (twistedAction_nonneg n U))

/-- **The weight of a swap on the fine lattice is the ratio of two blocked masses.** -/
theorem rare_blocked (o : Fin 4 → Bool) (β : ℝ) : rare (2 * L) β = (blocked (L := L) o β crossed Set.univ).toReal / (blocked (L := L) o β 0 Set.univ).toReal := by
  rw [blocked_exact, blocked_exact]; rfl

/-- **Every sector shrinks**: `Z_n(2L) ≤ Z_n(L)` at every coupling. -/
theorem sector_le {β : ℝ} (hβ : 0 ≤ β) (n : Tw) : twistedZ (2 * L) β n ≤ twistedZ L β n := by
  have hc : ∀ o : Fin 4 → Bool, Integrable (fun U : LatticeConfig 2 (2 * L) => exp (-(β * twistedAction n (blk o U)))) (latticeHaar 2 (2 * L)) := fun o =>
    (blk_haar (L := L) o).integrable_comp_of_integrable (integrable_weight L β n)
  have h1 : ∀ U : LatticeConfig 2 (2 * L), exp (-(β * twistedAction n U)) ≤ ∑ o : Fin 4 → Bool, 1 / 16 * exp (-(β * twistedAction n (blk o U))) := fun U => by
    have hw : ∑ _o : Fin 4 → Bool, (1 / 16 : ℝ) = 1 := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
    have h := convexOn_exp.map_sum_le (t := univ) (w := fun _ : Fin 4 → Bool => (1 / 16 : ℝ)) (p := fun o => -(β * twistedAction n (blk o U))) (fun _ _ => by norm_num) hw fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul] at h
    refine le_trans (exp_le_exp.2 ?_) h
    rw [← mul_sum, sum_neg_distrib, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (action_falls n U) hβ
    linarith
  have h2 := integral_mono (integrable_weight (2 * L) β n) (integrable_finsetSum _ fun o _ => (hc o).const_mul (1 / 16)) h1
  rw [integral_finsetSum _ fun o _ => (hc o).const_mul (1 / 16)] at h2
  have h3 : ∀ o : Fin 4 → Bool, ∫ U, exp (-(β * twistedAction n (blk o U))) ∂latticeHaar 2 (2 * L) = twistedZ L β n := fun o => by
    have hcV : Continuous fun V : LatticeConfig 2 L => exp (-(β * twistedAction n V)) := by have := continuous_twistedAction (L := L) n; fun_prop
    have h := integral_map (μ := latticeHaar 2 (2 * L)) (blk_haar (L := L) o).measurable.aemeasurable (f := fun V => exp (-(β * twistedAction n V))) hcV.aestronglyMeasurable
    rw [(blk_haar (L := L) o).map_eq] at h
    exact h.symm
  simp only [integral_const_mul, h3] at h2
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h2
  refine (show twistedZ (2 * L) β n ≤ _ from h2).trans (le_of_eq ?_)
  push_cast; ring

/-! ## The price of a swap under one step -/

/-- **The price does not fall when the block doubles.** -/
theorem price_mono (L : ℕ) [NeZero L] : leastClog L ≤ leastClog (2 * L) := le_leastClog fun U => by
  have h := action_falls (L := L) crossed U
  obtain ⟨o, -, ho⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin 4 → Bool))) univ_nonempty (f := fun o => twistedAction crossed (blk o U)) (g := fun _ => twistedAction crossed U) (by
    refine h.trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; norm_num)
  exact (leastClog_le _).trans ho

lemma root4_split {C : ℝ} (hC : 0 ≤ C) (L : ℕ) : root4 C L = √√C * root4 1 L := by
  unfold root4
  rw [← sqrt_mul (sqrt_nonneg _), ← sqrt_mul hC]; congr 2; ring

lemma root4_one_pos (L : ℕ) [NeZero L] : 0 < root4 1 L := by
  have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  exact sqrt_pos.2 (sqrt_pos.2 (by positivity))

/-- **The price of a swap with a rate**: at least `π² − K/L^{1/4}`, with one `K` for every `L`. -/
theorem price_rate : ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) [NeZero L], π ^ 2 - K * root4 1 L ≤ leastClog L := by
  have hπ : 1 ≤ 64 * π ^ 2 := by nlinarith [pi_gt_three]
  have hS : ∀ (L : ℕ) [NeZero L], low L ≤ 64 * π ^ 2 := fun L _ => (low_lift (both L)).trans (by linarith [clog_ceiling (L := L)])
  obtain ⟨C, hC, L₁, _, hcalm⟩ := calm hπ hS fun L _ => ⟨lift (both L), 0, 0, lift_crossed _⟩
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  set B := |bigK (64 * π ^ 2) C'| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  set r := √√C' with hr
  have hr1 : 1 ≤ r := by rw [hr, one_le_sqrt, one_le_sqrt]; exact hC1
  -- below the size from which the estimate holds the price is positive, and `K` is large enough
  set L₂ := max (max L₁ 2) ⌈C' * 1500 ^ 4⌉₊ with hL₂
  have hL₂0 : (0 : ℝ) < L₂ := by exact_mod_cast lt_of_lt_of_le two_pos ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨B * r / 64 + π ^ 2 * L₂, by positivity, fun L _ => ?_⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hq := root4_one_pos L
  have hq4 := root4_pow (C := 1) zero_le_one L
  by_cases h : L₂ ≤ L
  · have l1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans h
    have l2 : 2 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans h
    have l3 : C' * 1500 ^ 4 ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans h)
    have r1 : root4 C' L ≤ 1 / 1500 := by
      refine (pow_le_pow_iff_left₀ (show 0 ≤ root4 C' L from sqrt_nonneg _) (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
      rw [root4_pow (show 0 ≤ C' by linarith), div_le_iff₀ hL]
      norm_num at l3 ⊢; linarith
    obtain ⟨V, ⟨w, w', hV⟩, hVe⟩ := exists_least (L := L) (NeZero.pos L) ⟨lift (both L), 0, 0, lift_crossed _⟩
    have h4 := (hcalm L l1 V ⟨w, w', hV⟩ hVe).2
    have hc := cut_bound hV l2 (S := 64 * π ^ 2) (C := C') (by positivity) (hVe.le.trans (hS L)) hC1 (h4.trans (by gcongr; exact le_max_left _ _)) r1
    rw [hVe] at hc
    refine le_leastClog fun U => ?_
    have h5 := low_lift U
    have h6 : bigK (64 * π ^ 2) C' * root4 C' L ≤ B * (r * root4 1 L) := by
      rw [root4_split (by linarith)]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h7 : 0 ≤ π ^ 2 * L₂ * root4 1 L := by positivity
    have e : (B * r / 64 + π ^ 2 * L₂) * root4 1 L = B * (r * root4 1 L) / 64 + π ^ 2 * L₂ * root4 1 L := by ring
    rw [e]; linarith
  · push Not at h
    have h0 : 0 ≤ leastClog L := (by norm_num : (0 : ℝ) ≤ 2).trans (le_leastClog clog_floor)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    have h1 : 1 ≤ L₂ * root4 1 L := by
      have q1 : root4 1 L ≤ 1 := by
        refine (pow_le_pow_iff_left₀ hq.le zero_le_one (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [hq4, one_pow, div_le_one hL]; exact hL1
      have q2 : root4 1 L ^ 4 ≤ root4 1 L := by
        calc root4 1 L ^ 4 = root4 1 L ^ 3 * root4 1 L := by ring
          _ ≤ 1 * root4 1 L := mul_le_mul_of_nonneg_right (pow_le_one₀ hq.le q1) hq.le
          _ = _ := one_mul _
      rw [hq4] at q2
      have q3 : (L : ℝ) ≤ L₂ := by exact_mod_cast h.le
      calc (1 : ℝ) = L * (1 / L) := by field_simp
        _ ≤ L₂ * root4 1 L := mul_le_mul q3 q2 (by positivity) hL₂0.le
    have h2 : π ^ 2 ≤ π ^ 2 * L₂ * root4 1 L := by nlinarith [sq_nonneg π, pi_pos]
    have h3 : 0 ≤ B * r / 64 * root4 1 L := by positivity
    have e : (B * r / 64 + π ^ 2 * L₂) * root4 1 L = B * r / 64 * root4 1 L + π ^ 2 * L₂ * root4 1 L := by ring
    rw [e]; linarith

/-- **All doublings from `L` on raise the price by at most `K/L^{1/4}` together.** -/
theorem later_error : ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) [NeZero L] (j : ℕ), leastClog L ≤ leastClog (2 ^ j * L) ∧ leastClog (2 ^ j * L) - leastClog L ≤ K * root4 1 L := by
  obtain ⟨K, hK, h⟩ := price_rate
  refine ⟨K, hK, fun L _ j => ⟨?_, ?_⟩⟩
  · induction j with
    | zero => simp
    | succ j ih =>
      have e : 2 ^ (j + 1) * L = 2 * (2 ^ j * L) := by ring
      refine ih.trans ((price_mono (2 ^ j * L)).trans (le_of_eq ?_))
      congr 1; exact e.symm
  · have h1 := (leastClog_le (both (2 ^ j * L))).trans_lt (clog_ceiling (L := 2 ^ j * L))
    linarith [h L]

/-- **One doubling raises the price by at least nothing and at most `K/L^{1/4}`.** -/
theorem step_error : ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) [NeZero L], 0 ≤ leastClog (2 * L) - leastClog L ∧ leastClog (2 * L) - leastClog L ≤ K * root4 1 L := by
  obtain ⟨K, hK, h⟩ := price_rate
  refine ⟨K, hK, fun L _ => ⟨sub_nonneg.2 (price_mono L), ?_⟩⟩
  have h1 := (leastClog_le (both (2 * L))).trans_lt (clog_ceiling (L := 2 * L))
  linarith [h L]

/-- **What one step does to the weight of a swap**, to leading order in the coupling: `rare (2L)/rare L` falls like `e^{−eβ}`, `e` the rise of the price. -/
theorem step_exponent (L : ℕ) [NeZero L] : Tendsto (fun β : ℝ => -log (rare (2 * L) β / rare L β) / β) atTop (𝓝 (leastClog (2 * L) - leastClog L)) := by
  refine ((count_rate (2 * L)).sub (count_rate L)).congr fun β => ?_
  rw [log_div (rare_pos (2 * L) β).ne' (rare_pos L β).ne']; ring

end RH.SwapGrowth

end

#print axioms RH.SwapGrowth.sign_kept
#print axioms RH.SwapGrowth.action_falls
#print axioms RH.SwapGrowth.blk_haar
#print axioms RH.SwapGrowth.blocked_exact
#print axioms RH.SwapGrowth.blocked_le
#print axioms RH.SwapGrowth.rare_blocked
#print axioms RH.SwapGrowth.sector_le
#print axioms RH.SwapGrowth.price_mono
#print axioms RH.SwapGrowth.price_rate
#print axioms RH.SwapGrowth.later_error
#print axioms RH.SwapGrowth.step_error
#print axioms RH.SwapGrowth.step_exponent
