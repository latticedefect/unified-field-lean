import Vendor.Whole.Dec31.MeetIntegers.Scaling
import Vendor.Whole.Dec31.MeetIntegers.Legs
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The map between the two geometries, on the closed orbits

Tom, 2026-12-31: "start on the map between the geometries".

The closed orbits of constantterm/gln's flow are circles, one of length `log p` for each prime from some point on (`OrbitSystem`). `OrbitSystem.Points` is the union of the circles, with time running round each.

* **`OrbitSystem.map`**: the circle of `p` goes to the groups `e^t ℤ[1/p] ⊂ ℝ`. It keeps time (`map_flow`), it is one to one (`map_injective`), and its image is every closed point of the scaling flow with the same length (`mem_range_map`).
* **`map_unique`**: any other one-to-one map that keeps time and lands in the points `x R` is this one, but for where each circle starts. Nothing else was chosen.
* `orbitMap`: on orbits: lengths are kept, and only finitely many orbits of the scaling flow are missed (`finite_missed`).
* **`scaling_product`**, no hypothesis: the product over the closed orbits of the scaling flow is `ζ(s)`.

A lattice `L ⊂ ℝⁿ` has a place on each circle, at every rank: `seat`, the point `covol(L) ℤ[1/p]`, which on their circle is the time `log covol L` (`map_seat`).

* **`common_seat`**: a modification `L ⊃ L ∩ L' ⊂ L'` moves the seat by the time `log [L : L ∩ L']`.
* **`leg_is_one_turn`**: for the tree's shtuka with one leg, at the prime of an orbit, that time is once round the circle: the seat returns, and at no earlier time.
* **`legs_turn`**: with a leg at each of several orbits, the seat on the circle of `v` goes once round for its own leg, and is moved by the lengths of the others.

**Triviality check.** Two circles of the same length have a map that keeps time; what is proved is that the scaling flow has these circles and no others (`closed_iff`), that the map is forced, and that the leg of a lattice is the turn. The circles of their flow are the hypothesis `OrbitSystem`.

**What this is not.** Their curve `A(t)` in a continuous geometry has more in it than its closed orbits, and none of that is carried over: the map starts from the circles. The scaling flow has points that lie on no circle (`x ℤ`, `x ℤ[1/6]`), and it is not said what of theirs they are.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open RH.EveryLeg RH.CdBalance

/-! ## 1. The circles -/

/-- The points of the closed orbits: a circle of length `ℓ(v)` for each. -/
def OrbitSystem.Points (O : OrbitSystem) : Type := Σ v : O.Orbit, AddCircle (O.len v)

namespace OrbitSystem

variable (O : OrbitSystem)

/-- Time `s` moves every point `s` round its circle. -/
def move (s : ℝ) (x : O.Points) : O.Points := ⟨x.1, x.2 + (s : AddCircle (O.len x.1))⟩

/-- `ℤ[1/p]` for the prime of an orbit. -/
def ring (v : O.Orbit) : AddSubgroup ℝ := gen 1 (away (O.pr v) (O.pr v).2)

theorem ring_closed (v : O.Orbit) : Closed (O.ring v) (O.len v) := by
  rw [O.len_eq]; exact closed_away (O.pr v).2 one_ne_zero

theorem ring_periodic (v : O.Orbit) : Function.Periodic (fun t => flow t (O.ring v)) (O.len v) := fun t => by
  have h : O.len v ∈ per (O.ring v) := (O.ring_closed v).2 ▸ AddSubgroup.mem_zmultiples _
  show flow (t + O.len v) _ = _
  rw [flow_add, mem_per_iff.1 h]

/-- **The map**: the point at time `t` on the circle of `p` goes to `e^t ℤ[1/p]`. -/
def map (x : O.Points) : AddSubgroup ℝ := (O.ring_periodic x.1).lift x.2

theorem map_mk (v : O.Orbit) (t : ℝ) : O.map ⟨v, (t : AddCircle (O.len v))⟩ = flow t (O.ring v) := (O.ring_periodic v).lift_coe t

/-- **It keeps time.** -/
theorem map_flow (s : ℝ) (x : O.Points) : O.map (O.move s x) = flow s (O.map x) := by
  obtain ⟨v, θ⟩ := x
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    show O.map ⟨v, ((t : AddCircle (O.len v)) + (s : AddCircle (O.len v)))⟩ = flow s (O.map ⟨v, (t : AddCircle (O.len v))⟩)
    rw [← AddCircle.coe_add, map_mk, map_mk, ← flow_add, add_comm]

theorem flow_eq_iff {H : AddSubgroup ℝ} {s t : ℝ} : flow s H = flow t H ↔ s - t ∈ per H := by
  rw [mem_per_iff]
  constructor
  · intro h
    rw [sub_eq_neg_add, flow_add, h, flow_neg_flow]
  · intro h
    conv_rhs => rw [← h]
    rw [← flow_add, add_sub_cancel]

/-- The image of a point has the period of its circle. -/
theorem map_closed (x : O.Points) : IsPoint (O.map x) ∧ Closed (O.map x) (O.len x.1) := by
  obtain ⟨v, θ⟩ := x
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    have e : O.map ⟨v, (t : AddCircle (O.len v))⟩ = flow t (O.ring v) := O.map_mk v t
    have h : IsPoint (flow t (O.ring v)) ∧ Closed (flow t (O.ring v)) (O.len v) :=
      ⟨⟨Real.exp t * 1, mul_ne_zero (Real.exp_pos t).ne' one_ne_zero, _, flow_gen _ _ _⟩, (O.ring_closed v).1, by rw [per_flow]; exact (O.ring_closed v).2⟩
    rw [← e] at h; exact h

/-- **It is one to one.** -/
theorem map_injective : Function.Injective O.map := fun x y h => by
  have h1 := (O.map_closed x).2
  have h2 := (O.map_closed y).2
  obtain ⟨v, θ⟩ := x
  obtain ⟨w, φ⟩ := y
  rw [h] at h1
  obtain rfl : v = w := O.orbit v w (h1.unique h2)
  induction θ using QuotientAddGroup.induction_on with
  | H s =>
    induction φ using QuotientAddGroup.induction_on with
    | H t =>
      have h3 : flow s (O.ring v) = flow t (O.ring v) := (O.map_mk v s).symm.trans (h.trans (O.map_mk v t))
      rw [flow_eq_iff, (O.ring_closed v).2] at h3
      have h4 : (s : AddCircle (O.len v)) = (t : AddCircle (O.len v)) := (QuotientAddGroup.eq_iff_sub_mem).2 h3
      exact congrArg (fun θ : AddCircle (O.len v) => (⟨v, θ⟩ : O.Points)) h4

/-- A point of the scaling flow whose orbit is closed with the length of `v` is on the orbit of `ℤ[1/p]`. -/
theorem exists_time {H : AddSubgroup ℝ} (hH : IsPoint H) {v : O.Orbit} (h : Closed H (O.len v)) : ∃ t, H = flow t (O.ring v) := by
  obtain ⟨x, hx, R, rfl⟩ := hH
  obtain ⟨p, hp, rfl, h2⟩ := (closed_iff hx R _).1 h
  rw [O.len_eq] at h2
  have h3 : (O.pr v : ℕ) = p := by exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast (O.pr v).2.pos)) (Set.mem_Ioi.2 (by exact_mod_cast hp.pos)) h2
  subst h3
  exact ⟨_, gen_eq_flow hx _⟩

/-- **Its image is every point of the scaling flow whose orbit is closed with the length of one of theirs.** -/
theorem mem_range_map {H : AddSubgroup ℝ} : H ∈ Set.range O.map ↔ IsPoint H ∧ ∃ v, Closed H (O.len v) := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨(O.map_closed x).1, x.1, (O.map_closed x).2⟩
  · rintro ⟨hH, v, h⟩
    obtain ⟨t, rfl⟩ := O.exists_time hH h
    exact ⟨⟨v, (t : AddCircle (O.len v))⟩, O.map_mk v t⟩

/-- **The map is forced**: a one-to-one map that keeps time, into the points `x R`, is `map` with another starting point on each circle. -/
theorem map_unique (F : O.Points → AddSubgroup ℝ) (hp : ∀ x, IsPoint (F x)) (hf : ∀ s x, F (O.move s x) = flow s (F x)) (hi : Function.Injective F) : ∃ c : O.Orbit → ℝ, ∀ x, F x = flow (c x.1) (O.map x) := by
  have key : ∀ v, ∃ c, F ⟨v, 0⟩ = flow c (O.ring v) := fun v => by
    refine O.exists_time (hp _) ⟨(O.ring_closed v).1, ?_⟩
    ext s
    show flow s (F ⟨v, 0⟩) = F ⟨v, 0⟩ ↔ _
    constructor
    · intro h'
      have h : F (O.move s ⟨v, 0⟩) = F ⟨v, 0⟩ := (hf s _).trans h'
      have h1 : (0 : AddCircle (O.len v)) + (s : AddCircle (O.len v)) = 0 := eq_of_heq (Sigma.mk.inj (hi h)).2
      rw [zero_add] at h1
      exact (QuotientAddGroup.eq_zero_iff s).1 h1
    · intro h
      have h1 : (s : AddCircle (O.len v)) = 0 := (QuotientAddGroup.eq_zero_iff s).2 h
      refine (hf s _).symm.trans ?_
      show F ⟨v, (0 : AddCircle (O.len v)) + (s : AddCircle (O.len v))⟩ = _
      rw [h1, add_zero]
  choose c hc using key
  refine ⟨c, fun x => ?_⟩
  obtain ⟨v, θ⟩ := x
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    have h1 := hf t ⟨v, 0⟩
    have e : O.move t ⟨v, 0⟩ = ⟨v, (t : AddCircle (O.len v))⟩ := by
      show (⟨v, (0 : AddCircle (O.len v)) + (t : AddCircle (O.len v))⟩ : O.Points) = _
      rw [zero_add]
    rw [e, hc] at h1
    refine h1.trans ?_
    show _ = flow (c v) (O.map ⟨v, (t : AddCircle (O.len v))⟩)
    rw [map_mk, ← flow_add, ← flow_add, add_comm]

/-- On orbits. -/
def orbitMap (v : O.Orbit) : lattices.Orbit := ⟦base (O.pr v) (O.pr v).2⟧

/-- Lengths are kept. -/
theorem orbitMap_len (v : O.Orbit) : lattices.len (O.orbitMap v) = O.len v := (base_len (O.pr v).2).trans (O.len_eq v).symm

theorem orbitMap_injective : Function.Injective O.orbitMap := fun v w h => O.orbit v w ((O.orbitMap_len v).symm.trans ((congrArg lattices.len h).trans (O.orbitMap_len w)))

/-- **Only finitely many closed orbits of the scaling flow are missed.** -/
theorem finite_missed : (Set.range O.orbitMap)ᶜ.Finite := by
  refine (O.finite_missing.preimage (f := lattices.pr) lattices.pr_injective.injOn).subset fun w hw => ?_
  rintro ⟨v, hv⟩
  refine hw ⟨v, lattices.orbit _ _ ?_⟩
  rw [orbitMap_len, O.len_eq, hv, ← lattices.len_eq]

end OrbitSystem

/-- **The product over the closed orbits of the scaling flow is `ζ`**, with no hypothesis and no factor missing. -/
theorem scaling_product {s : ℂ} (hs : 1 < s.re) : HasProd (fun v : lattices.Orbit => (1 - Complex.exp (-(s * lattices.len v)))⁻¹) (riemannZeta s) := by
  have h := lattices.orbit_product hs
  have e : lattices.finite_missing.toFinset = ∅ := by
    rw [Set.Finite.toFinset_eq_empty, Set.compl_empty_iff, Set.range_eq_univ]
    intro p
    obtain ⟨v, hv⟩ := lattices.exists_orbit p p.2 (Nat.zero_le _)
    refine ⟨v, Subtype.ext ?_⟩
    have h1 := lattices.orbit_exp v
    rw [hv, Real.exp_log (by exact_mod_cast p.2.pos)] at h1
    exact_mod_cast h1.symm
  rwa [e, Finset.prod_empty, mul_one] at h

/-! ## 2. The seat of a lattice on the circle of a prime -/

section
variable {ι : Type*} [Fintype ι]

/-- **The seat of a lattice on the circle of `p`**: `covol(L) ℤ[1/p]`. -/
def seat (p : ℕ) (hp : p.Prime) (L : Submodule ℤ (ι → ℝ)) : AddSubgroup ℝ := gen (ZLattice.covolume L) (away p hp)

theorem seat_eq (p : ℕ) (hp : p.Prime) (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] : seat p hp L = flow (Real.log (ZLattice.covolume L)) (gen 1 (away p hp)) := by
  have h : 0 < ZLattice.covolume L := ZLattice.covolume_pos L _
  rw [seat, gen_eq_flow h.ne', abs_of_pos h]

/-- **On their circle it is the time `log covol L`.** -/
theorem map_seat (O : OrbitSystem) (v : O.Orbit) (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    O.map ⟨v, (Real.log (ZLattice.covolume L) : AddCircle (O.len v))⟩ = seat (O.pr v) (O.pr v).2 L := by
  rw [O.map_mk, seat_eq]; rfl

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : InfModification ι)

/-- What the two lattices of a modification have in common. -/
def common : Submodule ℤ (ι → ℝ) := E.Lz ⊓ E.L'z

theorem down_eq_relIndex : (common E).toAddSubgroup.relIndex E.Lz.toAddSubgroup = E.down := by
  show (E.Lz.toAddSubgroup ⊓ E.L'z.toAddSubgroup).relIndex E.Lz.toAddSubgroup = E.down
  rw [RH.AbsoluteShtuka.LegModification.down, E.L_eq, E.L'_eq]

instance : DiscreteTopology (common E) := DiscreteTopology.of_subset (inferInstance : DiscreteTopology E.Lz) fun _ hx => (Submodule.mem_inf.mp hx).1

instance : IsZLattice ℝ (common E) := ⟨span_inf_eq_top E.Lz E.L'z IsZLattice.span_top (by
  have := down_eq_relIndex E
  rw [show (E.Lz.toAddSubgroup ⊓ E.L'z.toAddSubgroup).relIndex E.Lz.toAddSubgroup = E.down from this]; exact E.down_ne_zero)⟩

theorem covolume_common : ZLattice.covolume (common E) = E.down * ZLattice.covolume E.Lz := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex (common E) E.Lz inf_le_left
  have h0 : ZLattice.covolume E.Lz ≠ 0 := ZLattice.covolume_ne_zero _ _
  rw [down_eq_relIndex, div_eq_iff h0] at h
  exact h

theorem down_pos : (0 : ℝ) < E.down := by exact_mod_cast Nat.pos_of_ne_zero E.down_ne_zero

theorem log_covolume_common : Real.log (ZLattice.covolume (common E)) = Real.log E.down + Real.log (ZLattice.covolume E.Lz) := by
  have h0 : ZLattice.covolume E.Lz ≠ 0 := ZLattice.covolume_ne_zero _ _
  rw [covolume_common, Real.log_mul (down_pos E).ne' h0]

/-- **A modification moves the seat by the time `log [L : L ∩ L']`**, on every circle. -/
theorem common_seat (p : ℕ) (hp : p.Prime) : seat p hp (common E) = flow (Real.log E.down) (seat p hp E.Lz) := by
  rw [seat_eq, seat_eq, log_covolume_common, flow_add]

end

/-! ## 3. A leg is one turn -/

/-- The seat on the circle of an orbit has the period of the orbit. -/
theorem seat_closed (O : OrbitSystem) (v : O.Orbit) {ι : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] : Closed (seat (O.pr v) (O.pr v).2 L) (O.len v) := by
  rw [O.len_eq]; exact closed_away _ (ZLattice.covolume_ne_zero L _)

/-- Nothing on a closed orbit returns before its period. -/
theorem Closed.not_early {H : AddSubgroup ℝ} {ℓ s : ℝ} (h : Closed H ℓ) (h0 : 0 < s) (h1 : s < ℓ) : flow s H ≠ H := fun e => by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (h.2 ▸ mem_per_iff.2 e : s ∈ AddSubgroup.zmultiples ℓ)
  rw [zsmul_eq_mul] at hn
  have a1 : (0 : ℝ) < n := by by_contra hc; push Not at hc; nlinarith [h.1]
  have a2 : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast a1 : (0 : ℤ) < n)
  nlinarith [h.1]

/-- **A leg is one turn round the closed orbit.** The shtuka with one leg, at the prime of the orbit `v`, at every rank `8(k + 1)`: from `L` to `L ∩ L'` the seat is moved by the time `ℓ(v)`; so it is back where it was; and it is there at no earlier time. -/
theorem leg_is_one_turn (O : OrbitSystem) (v : O.Orbit) (k : ℕ) :
    let E := rungAll k (O.legs {v}) (O.legs_prime {v})
    let x := seat (O.pr v) (O.pr v).2 E.Lz
    seat (O.pr v) (O.pr v).2 (common E) = flow (O.len v) x ∧ flow (O.len v) x = x ∧ ∀ s, 0 < s → s < O.len v → flow s x ≠ x := by
  intro E x
  have h1 := common_seat E (O.pr v) (O.pr v).2
  rw [degree_eq_length O {v} k, Finset.sum_singleton] at h1
  have hc := seat_closed O v E.Lz
  exact ⟨h1, mem_per_iff.1 (hc.2 ▸ AddSubgroup.mem_zmultiples _), fun s h0 hs => hc.not_early h0 hs⟩

open Classical in
/-- **Several legs**: on the circle of one of the orbits, its own leg is a full turn, and the seat is moved by the lengths of the others. -/
theorem legs_turn (O : OrbitSystem) (V : Finset O.Orbit) {v : O.Orbit} (hv : v ∈ V) (k : ℕ) :
    let E := rungAll k (O.legs V) (O.legs_prime V)
    seat (O.pr v) (O.pr v).2 (common E) = flow (∑ w ∈ V.erase v, O.len w) (seat (O.pr v) (O.pr v).2 E.Lz) := by
  intro E
  have h1 := common_seat E (O.pr v) (O.pr v).2
  have hr : flow (O.len v) (seat (O.pr v) (O.pr v).2 E.Lz) = seat (O.pr v) (O.pr v).2 E.Lz := mem_per_iff.1 ((seat_closed O v E.Lz).2 ▸ AddSubgroup.mem_zmultiples _)
  rw [degree_eq_length O V k, ← Finset.sum_erase_add V _ hv, flow_add, hr] at h1
  exact h1

/-- **`L` and `L'` have the same seat**, on every circle: what the leg takes going down it gives back going up. -/
theorem balanced_seat (k : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (p : ℕ) (hp : p.Prime) : seat p hp (rungAll k S hS).L'z = seat p hp (rungAll k S hS).Lz := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex (common (rungAll k S hS)) (rungAll k S hS).L'z inf_le_right
  have hu : (common (rungAll k S hS)).toAddSubgroup.relIndex (rungAll k S hS).L'z.toAddSubgroup = (rungAll k S hS).up := by
    show ((rungAll k S hS).Lz.toAddSubgroup ⊓ (rungAll k S hS).L'z.toAddSubgroup).relIndex (rungAll k S hS).L'z.toAddSubgroup = _
    rw [RH.AbsoluteShtuka.LegModification.up, (rungAll k S hS).L_eq, (rungAll k S hS).L'_eq]
  have h0 : ZLattice.covolume (rungAll k S hS).L'z ≠ 0 := ZLattice.covolume_ne_zero _ _
  rw [hu, (rungAll_down_up k hS).2, ← (rungAll_down_up k hS).1, div_eq_iff h0, covolume_common] at h
  rw [seat, seat, mul_left_cancel₀ (down_pos _).ne' h]

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.OrbitSystem.map_injective
#print axioms RH.MeetIntegers.OrbitSystem.mem_range_map
#print axioms RH.MeetIntegers.OrbitSystem.map_unique
#print axioms RH.MeetIntegers.OrbitSystem.finite_missed
#print axioms RH.MeetIntegers.scaling_product
#print axioms RH.MeetIntegers.map_seat
#print axioms RH.MeetIntegers.leg_is_one_turn
#print axioms RH.MeetIntegers.legs_turn
#print axioms RH.MeetIntegers.balanced_seat
