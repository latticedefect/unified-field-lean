import Vendor.Whole.Dec31.EveryLeg.Many
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka

/-!
# The global shtuka with any set of primes as legs of one modification

Tom, 2026-12-31: "modify my shit to match or use" (constantterm/gln's shtuka over the integers, joins record §625).

`RH.GlobalShtuka.GlobalShtuka` (2025-12-15) says of itself that "the legs at different primes are separate one-leg modifications of one bundle, not one modification with every prime as a leg". Here they are one.

* **`rungAll k S`**: on the bundle `E8^{k+1}`, one modification with `∞` whose finite legs are all the primes of a finite set `S`; at `p ∈ S` it is the leg `rungInf k p` of the old definition (`rungAll_loc`), elsewhere it is `E8^{k+1}`. Both indices are `∏_{p ∈ S} p`, so it is balanced with `∞` as a leg
  (`rungAll_balancedInf`), and its degree is `∑_{p ∈ S} log p`, one term for each leg (`rungAll_degree`). It is integral and even (`rung_integral`, `rung_even`).
* `AbsShtukaEvery`: the structure. `EveryLayer`, **`GlobalShtukaEvery`**: the global shtuka with it, at every rank; the old one is `toGlobal`. The class map counts each leg put on any configuration of the others.
* **`e8Every`**: at rank 8 it exists, with no hypothesis.
* **`no_every_prime`**: no lattice of finite index has every prime as a leg at once. So on lattices the legs are a system over the finite sets `S`. constantterm/gln weight the legs by `log p / p` in a window and take a real scale.

**What this is not.** It is not their object: theirs is a flag in a continuous geometry, not a lattice in `ℝⁿ`, and no map between the two is built here. The two now have the same shape at the finite primes and at `∞`.

**Triviality check.** The content is the lattices: `many` has the right index at every leg at once (`down_many`, `up_many`). At rank 8 the count is empty of content, because the moduli has one class; at higher ranks `counted_every` is a field, a hypothesis on the genus.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EveryLeg

open RH.AbsoluteShtuka RH.CdBalance RH.GluedGenus RH.ShtukaFamily RH.GlobalShtuka Finset

attribute [local instance high] instDecidableEqFin

/-! ## The legs of a rung -/

/-- The neighbour of `E8^{k+1}` at the prime `p`. -/
def rungLeg (k p : ℕ) : AddSubgroup (Fin (8 * (k + 1)) → ℚ) := if hp : p.Prime then (rungStep k p hp).L' else e8Rung k

theorem rungLeg_eq (k : ℕ) {p : ℕ} (hp : p.Prime) : rungLeg k p = (rungStep k p hp).L' := dif_pos hp

theorem rung_down (k : ℕ) {p : ℕ} (hp : p.Prime) : (e8Rung k ⊓ rungLeg k p).relIndex (e8Rung k) = p := by
  have h := (rungStep k p hp).down_eq
  rwa [rungStep_L, rungStep_p, ← rungLeg_eq k hp] at h

theorem rung_up (k : ℕ) {p : ℕ} (hp : p.Prime) : (e8Rung k ⊓ rungLeg k p).relIndex (rungLeg k p) = p := by
  have h := (rungStep k p hp).up_eq
  rwa [rungStep_L, rungStep_p, ← rungLeg_eq k hp] at h

variable (k : ℕ) {S T : Finset ℕ}

theorem fam_rung (hS : ∀ p ∈ S, p.Prime) : Fam (e8Rung k) (rungLeg k) S where
  prime := hS
  down p hp := ⟨1, by rw [rung_down k (hS p hp), pow_one]⟩
  up p hp := ⟨1, by rw [rung_up k (hS p hp), pow_one]⟩

/-- `E8^{k+1}` with the legs of `S` put on. -/
abbrev rungMany (S : Finset ℕ) : AddSubgroup (Fin (8 * (k + 1)) → ℚ) := many (e8Rung k) (rungLeg k) S

theorem rung_integral (hS : ∀ p ∈ S, p.Prime) : RH.AbsoluteShtuka.IsIntegral (halfDot (8 * (k + 1))) (rungMany k S) :=
  integral_many (e8Rung_integral k) fun p hp => by rw [rungLeg_eq k (hS p hp)]; exact (rungStep k p (hS p hp)).integral_L'

theorem rung_even (hS : ∀ p ∈ S, p.Prime) : RH.AbsoluteShtuka.IsEven (halfDot (8 * (k + 1))) (rungMany k S) :=
  even_many (e8Rung_even k) fun p hp => by rw [rungLeg_eq k (hS p hp)]; exact (rungStep k p (hS p hp)).even_L'

/-! ## The modification with `∞` -/

theorem many_disc (hS : ∀ p ∈ S, p.Prime) : DiscreteTopology (realLat _ (rungMany k S)) := by
  have hf := fam_rung k hS
  have h0 : (everyLeg hf).up ≠ 0 := (everyLeg hf).up_ne_zero
  refine discreteTopology_of_int _ (everyLeg hf).up (Nat.pos_of_ne_zero h0) _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  have h1 : (everyLeg hf).up • y ∈ e8Rung k := (AddSubgroup.nsmul_relIndex_mem (e8Rung k ⊓ rungMany k S) hy).1
  choose z hz using e8Rung_intCoords k _ h1
  refine ⟨z, fun i => ?_⟩
  have h2 := hz i
  rw [Pi.smul_apply, nsmul_eq_mul] at h2
  rw [castR_apply]; exact_mod_cast h2

theorem many_span (hS : ∀ p ∈ S, p.Prime) : Submodule.span ℝ ((realLat _ (rungMany k S) : Submodule ℤ (Fin (8 * (k + 1)) → ℝ)) : Set (Fin (8 * (k + 1)) → ℝ)) = ⊤ := by
  have hf := fam_rung k hS
  have h := span_inf_eq_top (realLat _ (e8Rung k)) (realLat _ (rungMany k S)) (span_of_twoSpans (e8Rung_twoSpans k)) (by
    rw [realLat, realLat, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup, relIndex_map_inf_left _ _ _ (castR_injective _)]
    exact (everyLeg hf).down_ne_zero)
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono fun _ hx => (Submodule.mem_inf.mp hx).2

/-- **One modification of `E8^{k+1}` with every prime of `S`, and `∞`, as legs.** -/
def rungAll (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : InfModification (Fin (8 * (k + 1))) where
  toLegModification := mapLeg (everyLeg (fam_rung k hS)) (castR _) (castR_injective _)
  Lz := realLat _ (e8Rung k)
  L'z := realLat _ (rungMany k S)
  discL := disc_of_intCoords (e8Rung_intCoords k)
  zlatL := @IsZLattice.mk ℝ _ _ _ _ _ (disc_of_intCoords (e8Rung_intCoords k)) (span_of_twoSpans (e8Rung_twoSpans k))
  discL' := many_disc k hS
  zlatL' := @IsZLattice.mk ℝ _ _ _ _ _ (many_disc k hS) (many_span k hS)
  L_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  L'_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  scale := 1
  scale_pos := one_pos

theorem rungAll_legs (hS : ∀ p ∈ S, p.Prime) : (rungAll k S hS).legs = S := rfl

/-- **Both steps are `∏_{p ∈ S} p`.** -/
theorem rungAll_down_up (hS : ∀ p ∈ S, p.Prime) : (rungAll k S hS).down = ∏ p ∈ S, p ∧ (rungAll k S hS).up = ∏ p ∈ S, p := by
  have hf := fam_rung k hS
  constructor
  · refine (mapLeg_down (everyLeg hf) (castR _) (castR_injective _)).trans ((down_many hf).trans ?_)
    exact prod_congr rfl fun p hp => rung_down k (hS p hp)
  · refine (mapLeg_up (everyLeg hf) (castR _) (castR_injective _)).trans ((up_many hf).trans ?_)
    exact prod_congr rfl fun p hp => rung_up k (hS p hp)

/-- **It is balanced with `∞` as a leg.** -/
theorem rungAll_balancedInf (hS : ∀ p ∈ S, p.Prime) : (rungAll k S hS).BalancedInf := by
  rw [InfModification.balancedInf_iff, degChangeInf, LegModification.degChange, (rungAll_down_up k hS).1, (rungAll_down_up k hS).2, sub_self]
  show (0 : ℝ) - _ * Real.log 1 = 0
  rw [Real.log_one, mul_zero, sub_zero]

/-- **The degree is a sum over the legs, `log p` at each.** -/
theorem rungAll_degree (hS : ∀ p ∈ S, p.Prime) : Real.log (rungAll k S hS).down = ∑ p ∈ S, Real.log p := by
  rw [(rungAll_down_up k hS).1, Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.2 (hS p hp).ne_zero]

theorem localize_map {V W : Type*} [AddCommGroup V] [AddCommGroup W] (f : V →+ W) {G G' : AddSubgroup V} {p : ℕ} (hp : p.Prime) (h : loc G p = loc G' p) :
    localize (G.map f) p = localize (G'.map f) p := by
  have key : ∀ G G' : AddSubgroup V, loc G p = loc G' p → localize (G.map f) p ⊆ localize (G'.map f) p := fun G G' h x ⟨m, hm, hx⟩ => by
    obtain ⟨y, hy, hyx⟩ := AddSubgroup.mem_map.1 hx
    obtain ⟨n, hn, hy'⟩ := (h ▸ le_loc G p hy : y ∈ loc G' p)
    refine ⟨n * m, fun hd => ?_, ?_⟩
    · rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
      · exact (Nat.Prime.coprime_iff_not_dvd hp).1 hn.symm h1
      · exact hm h1
    · rw [mul_smul, ← hyx, ← map_nsmul]; exact AddSubgroup.mem_map_of_mem f hy'
  exact Set.Subset.antisymm (key _ _ h) (key _ _ h.symm)

/-- **At a leg `p` it is the old leg `rungInf k p`; at every other prime it is `E8^{k+1}`.** -/
theorem rungAll_loc (hS : ∀ p ∈ S, p.Prime) {p : ℕ} (hp : p.Prime) :
    (p ∈ S → localize (rungAll k S hS).L' p = localize (rungInf k p hp).L' p) ∧ (p ∉ S → localize (rungAll k S hS).L' p = localize (rungAll k S hS).L p) := by
  have hf := fam_rung k hS
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : (rungInf k p hp).L' = (rungLeg k p).map (castR _) := by
      rw [rungLeg_eq k hp, (rungInf k p hp).L'_eq, rungInf_L'z]; exact AddSubgroup.toIntSubmodule_toAddSubgroup _
    rw [e]; exact localize_map _ hp (loc_many_leg hf h)
  · exact localize_map _ hp (loc_many_off hf hp h)

/-- **No lattice of finite index has every prime as a leg at once.** -/
theorem no_every_prime (G : AddSubgroup (Fin (8 * (k + 1)) → ℚ)) (h : ∀ p : ℕ, p.Prime → loc G p = loc (rungLeg k p) p) : (e8Rung k ⊓ G).relIndex (e8Rung k) = 0 := by
  by_contra h0
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes ((e8Rung k ⊓ G).relIndex (e8Rung k) + 1)
  have hf := fam_rung k (S := {p}) fun q hq => by rw [mem_singleton.1 hq]; exact hp
  have hc : ((e8Rung k ⊓ G).relIndex (e8Rung k)).Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by omega))
  have h1 : e8Rung k ≤ rungLeg k p := fun x hx => by
    refine (hf.mem_iff (mem_singleton_self p) hx).1 ?_
    rw [← h p hp]
    exact ⟨_, hc, (AddSubgroup.nsmul_relIndex_mem (e8Rung k ⊓ G) hx).2⟩
  have h2 := rung_down k hp
  rw [inf_eq_left.2 h1, AddSubgroup.relIndex_self] at h2
  exact hp.one_lt.ne h2

/-! ## The structure -/

/-- **An absolute shtuka with every prime available as a leg.** One bundle; for every finite set `S` of primes one modification of it with exactly the legs `S`, balanced with `∞`; at a leg its lattice depends on that prime alone, and off the legs it is the bundle; a moduli in which each leg, put on any configuration
of the others, is counted; and the Frobenius equation. -/
structure AbsShtukaEvery (ι : Type*) [Fintype ι] [DecidableEq ι] where
  bundle : AddSubgroup (ι → ℝ)
  mod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : InfModification ι
  mod_L (S hS) : (mod S hS).L = bundle
  mod_legs (S hS) : (mod S hS).legs = S
  balancedInf (S hS) : (mod S hS).BalancedInf
  at_leg (S hS) (T hT) (p : ℕ) : p ∈ S → p ∈ T → localize (mod S hS).L' p = localize (mod T hT).L' p
  off_leg (S hS) (p : ℕ) : p.Prime → p ∉ S → localize (mod S hS).L' p = localize bundle p
  moduli : LegModuli
  cls : AddSubgroup (ι → ℝ) → moduli.X
  counted (S hS) (q : ℕ) (hq : q.Prime) (hqS : q ∉ S) (hS' : ∀ p ∈ insert q S, p.Prime) : 0 < moduli.hecke q (cls (mod S hS).L') (cls (mod (insert q S) hS').L')
  frobenius : moduli.FrobeniusEquation

/-- A layer whose class map counts every leg put on every configuration. -/
structure EveryLayer (k : ℕ) extends Layer k where
  counted_every (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (q : ℕ) (hq : q.Prime) (hqS : q ∉ S) (hS' : ∀ p ∈ insert q S, p.Prime) :
    0 < genus.G.nbr q (cls (rungAll k S hS).L') (cls (rungAll k (insert q S) hS').L')

variable {k}

/-- **The member of a layer: one shtuka with every prime available as a leg.** -/
def EveryLayer.member (Λ : EveryLayer k) : AbsShtukaEvery (Fin (8 * (k + 1))) where
  bundle := (e8Rung k).map (castR _)
  mod S hS := rungAll k S hS
  mod_L _ _ := rfl
  mod_legs _ _ := rfl
  balancedInf _ hS := rungAll_balancedInf k hS
  at_leg _ hS _ hT p h1 h2 := ((rungAll_loc k hS (hS p h1)).1 h1).trans ((rungAll_loc k hT (hS p h1)).1 h2).symm
  off_leg _ hS _ hp h1 := (rungAll_loc k hS hp).2 h1
  moduli := ofGenus Λ.genus.G
  cls := Λ.cls
  counted := Λ.counted_every
  frobenius := Λ.holonomy

/-- **Rank 8, with no hypothesis.** -/
def e8EveryLayer : EveryLayer 0 where
  toLayer := e8Layer
  counted_every _ _ q _ _ _ := e8Neighbours_pos q

/-- **`E8` with every prime available as a leg of one modification.** -/
def e8Every : AbsShtukaEvery (Fin 8) := e8EveryLayer.member

/-- **The global shtuka over `Spec ℤ ∪ {∞}`, with every finite set of primes as the legs of one modification**, at every rank `8(k + 1)`. -/
structure GlobalShtukaEvery where
  upper : ∀ k, EveryLayer (k + 1)

/-- The layer at every rung: rank 8 has no hypothesis. -/
def GlobalShtukaEvery.layer (G : GlobalShtukaEvery) : ∀ k, EveryLayer k
  | 0 => e8EveryLayer
  | k + 1 => G.upper k

/-- The old global shtuka, one leg at a time, is part of it. -/
def GlobalShtukaEvery.toGlobal (G : GlobalShtukaEvery) : GlobalShtuka := ⟨fun k => (G.upper k).toLayer⟩

/-- One shtuka at each rank. -/
def GlobalShtukaEvery.member (G : GlobalShtukaEvery) (k : ℕ) : AbsShtukaEvery (Fin (8 * (k + 1))) := (G.layer k).member

theorem GlobalShtukaEvery.member_zero (G : GlobalShtukaEvery) : G.member 0 = e8Every := rfl

end RH.EveryLeg

end

#print axioms RH.EveryLeg.rungAll_balancedInf
#print axioms RH.EveryLeg.rungAll_loc
#print axioms RH.EveryLeg.no_every_prime
#print axioms RH.EveryLeg.e8Every
