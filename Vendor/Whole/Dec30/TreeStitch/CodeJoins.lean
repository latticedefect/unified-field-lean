import Vendor.Whole.Dec30.PerfectCodes.TernaryNull
import Vendor.Whole.Dec29.CircuitPrice.UnitarySwap
import Vendor.Whole.Dec24.InversionPath.FourCorners
import Vendor.Whole.Dec29.CodeSeam.Seam
import Vendor.Whole.Dec27.SeedShell.SpinTwelve
import Vendor.Whole.Dec29.DrumWalls.DrumWalls
import Vendor.Whole.Dec24.NiemeierClasses.Good24
import Vendor.Whole.Dec24.D16Rung.Neighbours
import Vendor.Whole.Dec24.RungCount.RungCount
import Vendor.Whole.Dec29.GapStrip.Lattice
import Vendor.Whole.Dec23.CubeGlue.LatticeCode
import Vendor.Whole.Dec25.WeakCoupling.BondMove
import Vendor.Whole.Dec30.FiveProved.CentreHeat
import Vendor.Whole.Dec29.ColourMorph.Lattice
import Vendor.Whole.Dec25.YmChainJoins.LoopMoment
import Vendor.Whole.Dec27.ColourClimb.FaceGas
import Vendor.Whole.Dec25.MagneticPath.MagneticGap
import Vendor.Whole.Dec27.ColourOrbits.ColourKernel
import Vendor.Whole.Dec27.DefectClimb.Climb
import Vendor.Whole.Dec29.KerrPhase.KerrPhase
import Vendor.Whole.Dec29.DefectJoin.BoundaryWord
import Vendor.Whole.Dec26.GrassmannCluster.Friezes
import Vendor.Whole.Dec27.BW32Clifford.KochVenkov
import Vendor.Whole.Dec29.SymplecticCodes.Symplectic
import Vendor.Whole.Dec25.AbcStacking.ColourCode

/-!
# Code joins: the same codes, lattices, planes, kernels and words, written once

Tom, 2026-12-30: "we have a lot of lean but a lot of stuff not connected", "we have like 2-3 things of math that are the
same thing".

Each section takes two (or more) objects of the tree that were built separately and proves they are one, then carries a
proved theorem across by name.

1. **The qubit Hadamard over `𝔽₃` is the tetracode's vertex.** `hadamard3_eq`: `RH.PerfectCodes.hadamard3` is
   `RH.CircuitPrice.hadamard` at `K = ZMod 3`; `tetracode_iff_hadamard`: the tetracode is the row space of `(1 | H)` with
   the circuit's Hadamard gate; `code_eq_tetracode_layer`: OpenAI's code tensor over `𝔽₃` on `n` qubits is the vertex's
   Hadamard on every qubit.
2. **Turyn's `A` is Lisi's doubled `E₈`.** `latA_iff`: `RH.Turyn.latA` (the Hadamard doubling of the tree's `E₈`) is
   `RH.GluedGenus.InE8Dbl`; `had_eq`: the seam's integer map `RH.CodeSeam.had` is Turyn's matrix `had`; `tri_latA`: Lisi's
   triality keeps Turyn's `A`.
3. **The seed's twist is a pinned standing wave of the drum.** `tw_mem_kind`: `RH.SeedShell.tw` on the 144 pairs of
   contacts lies in the kind `chi 1` of `RH.DrumWalls` (the sign of the mirrors `x ↔ y`); `tw_pinned`: so it vanishes on
   the walls. (`RH.DrumWalls` is marked speculative and exploratory; the statement here is proved mathematics with no
   reading attached.)
4. **Copies made one.** The rank-16 neighbour machinery of `RH.D16Rung` is `RH.NiemeierClasses`' at `n = 16`
   (`nbV_eq`, `subV_eq`, `admV_iff`, `goodLat_iff`, `lineVecs_eq`), with `goodLat_nbV_of_N` and `card_lineVecs_of_N`
   carried across. The six planes `RH.GapStrip.Pl`, `RH.CubeGlue.Pair`, `RH.WeakCoupling.Plane`, `RH.CentreHeat.Pl` are one
   type (`card_pl`, `sum_pairs`, `card_planes_pair` carried). The three Haar measures on the 4D links
   `RH.ColourMorph.links`, `RH.YmChainJoins.confM`, `RH.ColourClimb.cfHaar` are one measure (`split_links_confM`). The
   link kernels `RH.MagneticPath.linkC`, `RH.ColourOrbits.kin`, `RH.PrimeOrbits.kin` are one kernel
   (`act_transfer_linkC`, `act_transfer_two`). `RH.DefectClimb.off` is `RH.KerrPhase.rap` (`mass_rap`, `climb_rap`).
5. **The fan's boundary word.** `fan_word`: Conway–Coxeter's relation `RH.DefectJoin.quiddity_word` on the fan
   triangulation `RH.GrassmannCluster.fan k` (the rectangle seed of `Gr(2, k + 2)`) is
   `(k −1; 1 0)(1 −1; 1 0)(2 −1; 1 0)^{k−1}(1 −1; 1 0) = −1`.
6. **Paulis commute exactly when `ω` vanishes.** `pauli_comm`: on the 32 coordinates of `BW32`, `X_a Z_b` and
   `X_{a'} Z_{b'}` commute up to `(−1)^{ω((a,b),(a',b'))}`, `ω` the symplectic form of `RH.SymplecticCodes`;
   `isotropic_iff_commute`: a subspace is isotropic exactly when all its Pauli operators commute.
7. **The Bell pair is the state of a Lagrangian.** `bell_lagrangian`: the rows `X ⊗ X = (1 1 | 0 0)` and
   `Z ⊗ Z = (0 0 | 1 1)` span a Lagrangian of `𝔽₂² × 𝔽₂²`; `bell_XX`, `bell_ZZ`: those two operators fix the Bell pair
   `RH.CircuitPrice.bell j k` on any `n` qubits.
8. **Twelve crystals, punctured, are perfect.** `colourPunct`: the AbcStacking Golay code `RH.ColourStack.golay` with its
   last coordinate deleted; `weight_eq_wt3`; `colourPunct_perfect`: every ternary word of length 11 is within two changes
   of exactly one of its words. Its distance comes from `RH.ColourStack.golay_distance` (distance 6 of the twelve), not from
   a new enumeration.
-/

set_option autoImplicit false

/- grh-compact's port sets `attribute [instance 101] Classical.decEq` and `attribute [instance low] Classical.propDecidable`
globally (`Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean`:68–69), reached here through the Yang–Mills imports; then
`DecidableEq (Fin n)` resolves to `Classical.decEq` and no longer matches the statements of the code files. Erased locally, as in
`Vendor/Whole/Dec30/WaveSystem/TrackK1/Together.lean`. -/
attribute [-instance] Classical.decEq Classical.propDecidable

namespace RH.TreeStitch.CodeJoins

open Matrix

/-! ## 1. The Hadamard gate over `𝔽₃` is the tetracode's vertex -/

/-- **The circuit's Hadamard gate, read over `𝔽₃`, is the ternary vertex matrix of the tetracode**: the matrix
`[[1, 1], [1, −1]]` of `RH.PerfectCodes` (the null Grassmannian at the prime 3) and the unnormalised Hadamard gate of
`RH.CircuitPrice` (the qubit circuits priced by the RH functionals) are one matrix. -/
theorem hadamard3_eq :
    RH.PerfectCodes.hadamard3 = (RH.CircuitPrice.hadamard : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The circuit's Hadamard gate over `𝔽₃` satisfies `H Hᵀ = −1`: it is a null vertex of the ternary Grassmannian. -/
theorem hadamard_orth3 :
    (RH.CircuitPrice.hadamard : Matrix (Fin 2) (Fin 2) (ZMod 3)) * (RH.CircuitPrice.hadamard)ᵀ = -1 := by
  rw [← hadamard3_eq]
  exact RH.PerfectCodes.hadamard3_orth

/-- `(1 | H)` with the circuit's Hadamard gate is the tetracode's generator `[[1, 0, 1, 1], [0, 1, 1, 2]]`. -/
theorem vertex_hadamard :
    RH.AmplituhedronCodes.gauge (RH.CircuitPrice.hadamard : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      !![1, 0, 1, 1; 0, 1, 1, 2] := by
  rw [← hadamard3_eq]
  exact RH.PerfectCodes.vertex3_eq

/-- **The tetracode is the row space of `(1 | H)`, `H` the qubit Hadamard gate over `𝔽₃`**: the colour glue of
`RH.ColourGlue` and the circuit gate of `RH.CircuitPrice` are one object. -/
theorem tetracode_iff_hadamard (w : Fin 4 → ZMod 3) :
    w ∈ RH.ColourGlue.tetracode ↔ ∃ v : Fin 2 → ZMod 3,
      v ᵥ* RH.AmplituhedronCodes.gauge (RH.CircuitPrice.hadamard : Matrix (Fin 2) (Fin 2) (ZMod 3)) = w := by
  rw [vertex_hadamard]
  exact RH.PerfectCodes.tetracode_iff_vertex w

/-- **OpenAI's code tensor over `𝔽₃` is the tetracode's vertex on every qubit**: the kernel `(−1)^{x · y}` of
`RH.OpenAIERH.Tensor.code` (a component of the RH proof) at `K = ZMod 3` is the layer of `RH.PerfectCodes.hadamard3`. -/
theorem code_eq_tetracode_layer (n : ℕ) :
    RH.OpenAIERH.Tensor.code (ZMod 3) n = RH.CircuitPrice.layer (fun _ : Fin n => RH.PerfectCodes.hadamard3) := by
  rw [hadamard3_eq]
  exact RH.CircuitPrice.code_eq_layer

/-! ## 2. Turyn's `A` is the doubled `E₈` of Lisi's triality -/

/-- **The seam's integer Hadamard map is Turyn's Hadamard matrix**: `RH.CodeSeam.had x = had x` with `had` the
`8 × 8` matrix of `RH.Turyn`. -/
theorem had_eq (x : Fin 8 → ℤ) : RH.CodeSeam.had x = RH.Turyn.had *ᵥ x :=
  (RH.InversionPath.had_mulVec x).symm

/-- **Turyn's lattice `A = had(E₈)` is the doubled `E₈` of `RH.GluedGenus.InE8Dbl`**: coordinates of one parity and sum
divisible by 4. The Leech construction's `A` and the frame Lisi's triality acts on are one lattice. -/
theorem latA_iff (a : Fin 8 → ℤ) : a ∈ RH.Turyn.latA ↔ RH.GluedGenus.InE8Dbl a := by
  rw [RH.Turyn.latA_eq_had, RH.CodeSeam.inE8Dbl_iff_had]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, had_eq z⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, had_eq x⟩

/-- **Lisi's triality keeps Turyn's `A`**: `RH.LisiTriality.tri_inE8` carried to `RH.Turyn.latA`. -/
theorem tri_latA {a : Fin 8 → ℤ} (ha : a ∈ RH.Turyn.latA) : RH.LisiTriality.tri a ∈ RH.Turyn.latA :=
  (latA_iff _).2 (RH.LisiTriality.tri_inE8 ((latA_iff a).1 ha))

/-! ## 3. The seed's twist is a pinned standing wave of the drum -/

/-- **The seed's twist is a standing wave of the drum of sign `x ↔ y`**: the pattern `(c, c') ↦ tw c c'` of
`RH.SeedShell` (which way across each square of the cell) lies in the kind `chi 1` of `RH.DrumWalls`, the patterns sent
to minus themselves by the mirrors `x ↔ y`. `tw_signed` (the twist changes by `sgn 0 1`) is the standing-wave condition
of `standing_iff`. -/
theorem tw_mem_kind (K : Type*) [Field K] [CharZero K] :
    (fun p : RH.DrumWalls.Ct × RH.DrumWalls.Ct => ((RH.SeedShell.tw p.1.1 p.2.1 : ℤ) : K)) ∈
      RH.DrumWalls.kind K (RH.DrumWalls.chi 1) := by
  obtain ⟨hmul, hinv, hsq⟩ := RH.DrumWalls.signs 1 (by decide)
  rw [RH.DrumWalls.standing_iff K _ hmul hinv hsq]
  intro g
  funext p
  simp only [RH.DrumWalls.R_apply, Pi.smul_apply, smul_eq_mul, RH.DrumWalls.act]
  rw [RH.SeedShell.tw_signed g p.1.1 p.1.2 p.2.1 p.2.2, Int.cast_mul]
  congr 1
  exact congrArg (Int.cast : ℤ → K) (RH.DrumWalls.ps_eq 0 1 g).symm

/-- **So the twist is pinned at the walls**: it vanishes on the bounce `(c, c)` and on the straight-through `(c, −c)`,
by `RH.DrumWalls.pinned_kinds` (the kind `1` is one of the five pinned kinds). -/
theorem tw_pinned (c : RH.DrumWalls.Ct) : RH.SeedShell.tw c.1 c.1 = 0 ∧ RH.SeedShell.tw c.1 (-c.1) = 0 := by
  have h := RH.DrumWalls.pinned_kinds ℚ 1 (by decide) _ (tw_mem_kind ℚ) c
  simp only [RH.DrumWalls.opp] at h
  exact_mod_cast h

/-! ## 4. Copies made one -/

section Rank16

/-- **`RH.D16Rung`'s `p`-neighbour is `RH.NiemeierClasses`' at `n = 16`.** -/
theorem nbV_eq (A : AddSubgroup (Fin 16 → ℚ)) (p : ℕ) (v : Fin 16 → ℚ) :
    RH.D16Rung.nbV A p v = RH.NiemeierClasses.nbVN (n := 16) A p v := rfl

/-- The sublattice `A_v` of the two files is one. -/
theorem subV_eq (A : AddSubgroup (Fin 16 → ℚ)) (p : ℕ) (v : Fin 16 → ℚ) :
    RH.D16Rung.subV A p v = RH.NiemeierClasses.subVN (n := 16) A p v := rfl

/-- The admissible vectors of the two files are one. -/
theorem admV_iff (A : AddSubgroup (Fin 16 → ℚ)) (p : ℕ) (v : Fin 16 → ℚ) :
    RH.D16Rung.AdmV A p v ↔ RH.NiemeierClasses.AdmVN (n := 16) A p v := Iff.rfl

/-- **The even unimodular lattices of `RH.D16Rung` are `RH.NiemeierClasses`' at `n = 16`.** -/
theorem goodLat_iff (A : AddSubgroup (Fin 16 → ℚ)) :
    RH.D16Rung.GoodLat A ↔ RH.NiemeierClasses.GoodLatN (n := 16) A :=
  ⟨fun h => ⟨h.integral, h.even, h.dual⟩, fun h => ⟨h.integral, h.even, h.dual⟩⟩

/-- The isotropic vectors of `𝔽_p¹⁶` of `RH.D16Rung` are `RH.RungCount`'s at `n = 16`. -/
theorem lineVecs_eq (p : ℕ) [Fact p.Prime] : RH.D16Rung.lineVecs p = RH.RungCount.lineVecsN 16 p := rfl

/-- **`RH.D16Rung.goodLat_nbV` is `RH.NiemeierClasses.goodLatN_nbVN` at `n = 16`**: the neighbour of an even
unimodular lattice of rank 16 is even unimodular, from the rank-`n` theorem. -/
theorem goodLat_nbV_of_N {A : AddSubgroup (Fin 16 → ℚ)} (hA : RH.D16Rung.GoodLat A) {p : ℕ} (hp : p.Prime)
    {v : Fin 16 → ℚ} (hv : RH.D16Rung.AdmV A p v) : RH.D16Rung.GoodLat (RH.D16Rung.nbV A p v) :=
  (goodLat_iff _).2 (RH.NiemeierClasses.goodLatN_nbVN ((goodLat_iff A).1 hA) hp hv)

/-- **The rank-16 count of isotropic vectors from the rank-`n` count**: `RH.RungCount.card_lineVecsN` at `n = 16` is a
statement about `RH.D16Rung.lineVecs`. -/
theorem card_lineVecs_of_N (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (RH.D16Rung.lineVecs p).card = (p - 1) * RH.ShtukaFamily.photonCount 16 p :=
  RH.RungCount.card_lineVecsN p (n := 16) (by norm_num) (by norm_num) hp2

end Rank16

section Planes

/-- **The six planes of the gap strip are the cube glue's pairs.** -/
theorem pl_eq_pair : RH.GapStrip.Pl = RH.CubeGlue.Pair := rfl

/-- The six planes of the gap strip are the weak-coupling planes. -/
theorem pl_eq_plane : RH.GapStrip.Pl = RH.WeakCoupling.Plane := rfl

/-- The six planes of the gap strip are the centre-heat planes of the twisted box. -/
theorem pl_eq_centre : RH.GapStrip.Pl = RH.CentreHeat.Pl := rfl

/-- `RH.CubeGlue.card_pair` counts the gap strip's planes. -/
theorem card_pl : Fintype.card RH.GapStrip.Pl = 6 := RH.CubeGlue.card_pair

/-- `RH.CubeGlue.card_pair` counts the weak-coupling planes. -/
theorem card_plane : Fintype.card RH.WeakCoupling.Plane = 6 := RH.CubeGlue.card_pair

/-- `RH.GapStrip.sum_planes` written on the cube glue's pairs: a sum over `μ < ν` is a sum over the pairs. -/
theorem sum_pairs (F : Fin 4 → Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), F μ ν = ∑ p : RH.CubeGlue.Pair, F p.1.1 p.1.2 :=
  RH.GapStrip.sum_planes F

/-- `RH.GapStrip.card_planes` written on the cube glue's pairs: three of the pairs contain a given direction. -/
theorem card_planes_pair (ρ : Fin 4) :
    (Finset.univ.filter fun q : RH.CubeGlue.Pair => q.1.1 = ρ ∨ q.1.2 = ρ).card = 3 :=
  RH.GapStrip.card_planes ρ

end Planes

section Haar

open MeasureTheory StatementsV3

/-- **The Haar measure on the links of `RH.ColourMorph` is `RH.YmChainJoins`' configuration measure.** -/
theorem links_eq_confM (N : ℕ) (X : Type) [Fintype X] : RH.ColourMorph.links N X = RH.YmChainJoins.confM N X := rfl

/-- The Haar measure on the links of `RH.ColourMorph` is `RH.ColourClimb`'s. -/
theorem links_eq_cfHaar (N : ℕ) (X : Type) [Fintype X] : RH.ColourMorph.links N X = RH.ColourClimb.cfHaar N X := rfl

/-- **`RH.ColourClimb.split_links` on `RH.YmChainJoins.confM`**: functions of disjoint sets of links are independent
under the chain's configuration measure. -/
theorem split_links_confM {N : ℕ} {X : Type} [Fintype X] [DecidableEq X] (A : Finset (X × Fin 4))
    {F H : (X → Fin 4 → SUN N) → ℝ} (hF : ∀ U U', (∀ l ∈ A, U l.1 l.2 = U' l.1 l.2) → F U = F U')
    (hH : ∀ U U', (∀ l, l ∉ A → U l.1 l.2 = U' l.1 l.2) → H U = H U') :
    ∫ U, F U * H U ∂(RH.YmChainJoins.confM N X) =
      (∫ U, F U ∂(RH.YmChainJoins.confM N X)) * ∫ U, H U ∂(RH.YmChainJoins.confM N X) :=
  RH.ColourClimb.split_links A hF hH

end Haar

section Kernels

/-- **The electric kernel of `RH.MagneticPath` is the link-turning kernel of `RH.ColourOrbits`.** -/
theorem kin_eq_linkC {N L : ℕ} [NeZero N] [NeZero L] (β : ℝ) :
    RH.ColourOrbits.kin (N := N) (L := L) β = RH.MagneticPath.linkC N L β := rfl

/-- The `SU(2)` kernel of `RH.PrimeOrbits` is `RH.ColourOrbits`' at `N = 2`. -/
theorem kin_two {L : ℕ} [NeZero L] (β : ℝ) :
    RH.PrimeOrbits.kin (L := L) β = RH.ColourOrbits.kin (N := 2) (L := L) β := rfl

/-- **`RH.PrimeOrbits.act_transfer` with `RH.MagneticPath.linkC`**: the transfer matrix is the electric kernel
sandwiched between the half magnetic weights. -/
theorem act_transfer_linkC {L : ℕ} [NeZero L] (β : ℝ) (F : C(RH.TransferOperator.SliceConfig 2 L, ℝ))
    (U : RH.TransferOperator.SliceConfig 2 L) :
    RH.TransferOperator.act (RH.TransferOperator.sliceHaar 2 L) (RH.TransferOperator.transferKernel 2 L β) F U =
      RH.PrimeOrbits.dC L β U *
        RH.TransferOperator.act (RH.TransferOperator.sliceHaar 2 L) (RH.MagneticPath.linkC 2 L β)
          (RH.PrimeOrbits.dC L β * F) U :=
  RH.PrimeOrbits.act_transfer β F U

/-- **`RH.PrimeOrbits.act_transfer` is `RH.ColourOrbits.act_transfer` at `N = 2`.** -/
theorem act_transfer_two {L : ℕ} [NeZero L] (β : ℝ) (F : C(RH.TransferOperator.SliceConfig 2 L, ℝ))
    (U : RH.TransferOperator.SliceConfig 2 L) :
    RH.TransferOperator.act (RH.TransferOperator.sliceHaar 2 L) (RH.TransferOperator.transferKernel 2 L β) F U =
      RH.PrimeOrbits.dC L β U *
        RH.TransferOperator.act (RH.TransferOperator.sliceHaar 2 L) (RH.PrimeOrbits.kin β) (RH.PrimeOrbits.dC L β * F) U :=
  RH.ColourOrbits.act_transfer (N := 2) β F U

/-- **The defect climb's offset is the Kerr rapidity**: `RH.DefectClimb.off` and `RH.KerrPhase.rap` are both
`½ log (r₊ / r₋)`. -/
theorem off_eq_rap : RH.DefectClimb.off = RH.KerrPhase.rap := rfl

/-- `RH.DefectClimb.mass_eq` in the Kerr rapidity: `M = a cosh(rap)`, the extremal case `a = M` included. -/
theorem mass_rap {M a : ℝ} (h : a ≤ M) (ha : 0 < a) : M = a * Real.cosh (RH.KerrPhase.rap M a) :=
  RH.DefectClimb.mass_eq h ha

/-- **The doubling climb of a Kerr hole in its rapidity**: below extremality the rapidity is positive
(`RH.KerrPhase.rap_pos`) and `n` gluings send `2M/a` to `2 cosh(2ⁿ rap)` (`RH.DefectClimb.climb`). -/
theorem climb_rap {M a : ℝ} (h : a < M) (ha : 0 < a) (n : ℕ) :
    0 < RH.KerrPhase.rap M a ∧
      RH.DoublingJulia.dbl^[n] ((2 * (M / a) : ℝ) : ℂ) = ((2 * Real.cosh (2 ^ n * RH.KerrPhase.rap M a) : ℝ) : ℂ) :=
  ⟨RH.KerrPhase.rap_pos h ha, RH.DefectClimb.climb h.le ha n⟩

end Kernels

/-! ## 5. The fan's boundary word -/

/-- `range (m + 3) = 0, 1, (2, …, m + 1), m + 2`. -/
theorem range_three (m : ℕ) : List.range (m + 1 + 1 + 1) = 0 :: 1 :: (List.range' 2 m ++ [2 + m]) := by
  rw [List.range_eq_range', ← List.range'_1_concat]
  rfl

/-- A product over `2, …, m + 1` of a constant. -/
theorem prod_range'_const {M : Type*} [Monoid M] (f : ℕ → M) (a : M) :
    ∀ m : ℕ, (∀ i, 2 ≤ i → i < 2 + m → f i = a) → ((List.range' 2 m).map f).prod = a ^ m
  | 0, _ => by simp
  | m + 1, h => by
    rw [List.range'_1_concat, List.map_append, List.prod_append,
      prod_range'_const f a m (fun i h1 h2 => h i h1 (by omega)), List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, h (2 + m) (by omega) (by omega), pow_succ]

section Fan

/- `RH.DefectJoin.quiddity_word` was elaborated with grh-compact's `Classical.decEq` on `Fin 2` (its `−1` is that matrix
`1`); the same instance is put back here so that the two statements meet. The matrices are the same; only the decidability
proof inside `Matrix.one` differs. -/
attribute [local instance 101] Classical.decEq
attribute [local instance low] Classical.propDecidable

/-- **The fan's boundary word**: Conway–Coxeter's relation `RH.DefectJoin.quiddity_word` on the fan triangulation
`RH.GrassmannCluster.fan k`, whose vertices carry `k, 1, 2, …, 2, 1` triangles (`fan_count`). The Popa–Zagier walk round
the polygon and the rectangle seed of `Gr(2, k + 2)` give one word in `SL₂(ℤ)`. -/
theorem fan_word (k : ℕ) (hk : 1 ≤ k) :
    !![(k : ℤ), -1; 1, 0] * !![1, -1; 1, 0] * (!![2, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k - 1) *
      !![1, -1; 1, 0] = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hc := RH.GrassmannCluster.fan_count (m + 1) hk
  have hmid : ∀ i, 2 ≤ i → i < 2 + m →
      (!![((RH.GrassmannCluster.fan (m + 1)).count i : ℤ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = !![2, -1; 1, 0] := by
    intro i h1 h2
    have e0 : ¬ (i = 0) := by omega
    have e1 : ¬ (i = 1) := by omega
    have e2 : i ≤ m + 1 := by omega
    rw [hc, if_neg e0, if_neg e1, if_pos e2] <;> rfl
  have c0 : (RH.GrassmannCluster.fan (m + 1)).count 0 = m + 1 := by rw [hc, if_pos rfl]
  have c1 : (RH.GrassmannCluster.fan (m + 1)).count 1 = 1 := by
    rw [hc, if_neg (show ¬ ((1 : ℕ) = 0) by decide), if_pos rfl]
  have cl : (RH.GrassmannCluster.fan (m + 1)).count (2 + m) = 1 := by
    have h0 : ¬ (2 + m = 0) := by omega
    have h1 : ¬ (2 + m = 1) := by omega
    have h2 : ¬ (2 + m ≤ m + 1) := by omega
    have h3 : 2 + m = m + 1 + 1 := by omega
    rw [hc, if_neg h0, if_neg h1, if_neg h2, if_pos h3]
  have h := RH.DefectJoin.quiddity_word (RH.GrassmannCluster.fan (m + 1))
  rw [RH.GrassmannCluster.fan_sides, range_three, List.map_cons, List.map_cons, List.map_append, List.prod_cons,
    List.prod_cons, List.prod_append, prod_range'_const _ _ m hmid, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, c0, c1, cl] at h
  simp only [Nat.add_sub_cancel, Nat.cast_one, mul_assoc] at h ⊢
  exact h

end Fan

/-! ## 6. The Pauli operators of `BW32` commute exactly when the symplectic form vanishes -/

/-- `X_a Z_b X_{a'} Z_{b'} = (−1)^{b · a'} X_{a+a'} Z_{b+b'}`. -/
theorem pauli_key (a b a' b' : Fin 5 → ZMod 2) (v : Fin 32 → ℤ) :
    RH.BW32Clifford.pX a (RH.BW32Clifford.pZ b (RH.BW32Clifford.pX a' (RH.BW32Clifford.pZ b' v))) =
      RH.BW32Clifford.sgnZ (RH.BW32Clifford.dot5 b a') •
        RH.BW32Clifford.pX (a + a') (RH.BW32Clifford.pZ (b + b') v) := by
  have hZX : ∀ (a b : Fin 5 → ZMod 2) (w : Fin 32 → ℤ), RH.BW32Clifford.pZ b (RH.BW32Clifford.pX a w) =
      RH.BW32Clifford.sgnZ (RH.BW32Clifford.dot5 b a) • RH.BW32Clifford.pX a (RH.BW32Clifford.pZ b w) := by
    intro a b w
    rw [RH.BW32Clifford.pX_pZ, smul_smul, RH.BW32Clifford.sgnZ_mul_self, one_smul]
  have hXs : ∀ (a : Fin 5 → ZMod 2) (c : ℤ) (w : Fin 32 → ℤ),
      RH.BW32Clifford.pX a (c • w) = c • RH.BW32Clifford.pX a w := fun _ _ _ => rfl
  rw [hZX, hXs, RH.BW32Clifford.pX_pX, RH.BW32Clifford.pZ_pZ]

/-- **The Pauli operators of `BW32` commute up to the sign of the symplectic form**: `X_a Z_b` (`RH.BW32Clifford`, the
Clifford symmetries of the Barnes–Wall lattice) and `X_{a'} Z_{b'}` satisfy
`(X_a Z_b)(X_{a'} Z_{b'}) = (−1)^{ω} (X_{a'} Z_{b'})(X_a Z_b)` with `ω = sympForm (a, b) (a', b')` of
`RH.SymplecticCodes`. The lattice's Pauli group and the phase space of the stabilizer codes are one. -/
theorem pauli_comm (u u' : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) (v : Fin 32 → ℤ) :
    RH.BW32Clifford.pX u.1 (RH.BW32Clifford.pZ u.2 (RH.BW32Clifford.pX u'.1 (RH.BW32Clifford.pZ u'.2 v))) =
      RH.BW32Clifford.sgnZ (RH.SymplecticCodes.sympForm u u') •
        RH.BW32Clifford.pX u'.1 (RH.BW32Clifford.pZ u'.2 (RH.BW32Clifford.pX u.1 (RH.BW32Clifford.pZ u.2 v))) := by
  have hω : RH.BW32Clifford.dot5 u.2 u'.1 = RH.SymplecticCodes.sympForm u u' + RH.BW32Clifford.dot5 u'.2 u.1 := by
    rw [RH.SymplecticCodes.sympForm_zmod2]
    have e1 : RH.BW32Clifford.dot5 u.2 u'.1 = u.2 ⬝ᵥ u'.1 := rfl
    have e2 : RH.BW32Clifford.dot5 u'.2 u.1 = u.1 ⬝ᵥ u'.2 := by
      show u'.2 ⬝ᵥ u.1 = u.1 ⬝ᵥ u'.2
      exact dotProduct_comm _ _
    rw [e1, e2]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    calc u.2 ⬝ᵥ u'.1 = (u.1 ⬝ᵥ u'.2 + u.1 ⬝ᵥ u'.2) + u.2 ⬝ᵥ u'.1 := by rw [h2, zero_add]
      _ = u.1 ⬝ᵥ u'.2 + u.2 ⬝ᵥ u'.1 + u.1 ⬝ᵥ u'.2 := by ring
  rw [pauli_key, pauli_key, smul_smul, add_comm u'.1, add_comm u'.2, ← RH.BW32Clifford.sgnZ_add, ← hω]

/-- Every entry of `X_a Z_b X_{a'} Z_{b'} 𝟙` is `±1`. -/
theorem sq_entry (a b a' b' : Fin 5 → ZMod 2) (x : Fin 32) :
    RH.BW32Clifford.pX a (RH.BW32Clifford.pZ b (RH.BW32Clifford.pX a' (RH.BW32Clifford.pZ b' (fun _ => (1 : ℤ))))) x *
      RH.BW32Clifford.pX a (RH.BW32Clifford.pZ b (RH.BW32Clifford.pX a' (RH.BW32Clifford.pZ b' (fun _ => (1 : ℤ))))) x
        = 1 := by
  have key : ∀ s t : ℤ, s * s = 1 → t * t = 1 → s * t * (s * t) = 1 := fun s t hs ht => by
    calc s * t * (s * t) = (s * s) * (t * t) := by ring
      _ = 1 := by rw [hs, ht, one_mul]
  simp only [RH.BW32Clifford.pX, RH.BW32Clifford.pZ, mul_one]
  exact key _ _ (RH.BW32Clifford.sgnZ_mul_self _) (RH.BW32Clifford.sgnZ_mul_self _)

/-- **A subspace of phase space is isotropic exactly when its Pauli operators on `BW32` commute**: the symplectic
isotropy of `RH.SymplecticCodes` is the commutation of `RH.BW32Clifford`'s operators. -/
theorem isotropic_iff_commute (W : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) :
    RH.SymplecticCodes.Isotropic W ↔ ∀ u ∈ W, ∀ u' ∈ W, ∀ v : Fin 32 → ℤ,
      RH.BW32Clifford.pX u.1 (RH.BW32Clifford.pZ u.2 (RH.BW32Clifford.pX u'.1 (RH.BW32Clifford.pZ u'.2 v))) =
        RH.BW32Clifford.pX u'.1 (RH.BW32Clifford.pZ u'.2 (RH.BW32Clifford.pX u.1 (RH.BW32Clifford.pZ u.2 v))) := by
  constructor
  · intro hW u hu u' hu' v
    rw [pauli_comm, hW u hu u' hu', show RH.BW32Clifford.sgnZ 0 = 1 by decide, one_smul]
  · intro h u hu u' hu'
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz (RH.SymplecticCodes.sympForm u u') with h0 | h1
    · exact h0
    · exfalso
      have hc := h u hu u' hu' (fun _ => 1)
      rw [pauli_comm, h1, show RH.BW32Clifford.sgnZ 1 = -1 by decide] at hc
      have hx := congrFun hc 0
      rw [Pi.smul_apply, smul_eq_mul] at hx
      have hsq := sq_entry u'.1 u'.2 u.1 u.2 0
      have h0 : RH.BW32Clifford.pX u'.1 (RH.BW32Clifford.pZ u'.2 (RH.BW32Clifford.pX u.1
          (RH.BW32Clifford.pZ u.2 (fun _ => (1 : ℤ))))) 0 = 0 := by linarith
      rw [h0, mul_zero] at hsq
      norm_num at hsq

/-! ## 7. The Bell pair is the state of a Lagrangian -/

/-- **The Bell pair's stabilizer is a Lagrangian**: the rows `X ⊗ X = (1 1 | 0 0)` and `Z ⊗ Z = (0 0 | 1 1)` span a
Lagrangian of `𝔽₂² × 𝔽₂²` (`RH.SymplecticCodes.Lagrangian`), the stabilizer of `|00⟩ + |11⟩`, the state
`RH.CircuitPrice.bell` that costs exactly one wire (`bell_XX`, `bell_ZZ` below). -/
theorem bell_lagrangian : RH.SymplecticCodes.Lagrangian
    (RH.SymplecticCodes.rowSpace (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) !![0, 0; 1, 1]) := by
  refine ⟨(RH.SymplecticCodes.rowSpace_isotropic_iff _ _).2 (by decide), ?_⟩
  rw [RH.SymplecticCodes.rowSpace, LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card]
  intro v w h
  have h1 : v ᵥ* (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = w ᵥ* !![1, 1; 0, 0] := congrArg Prod.fst h
  have h2 : v ᵥ* (!![0, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = w ᵥ* !![0, 0; 1, 1] := congrArg Prod.snd h
  funext i
  fin_cases i
  · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun h2 0

section BellOps

variable {K : Type} [Field K] {n : ℕ}

/-- Flip the qubits `j` and `k`. -/
def flip2 (j k : Fin n) (y : RH.OpenAIERH.Tensor.Cube n) : RH.OpenAIERH.Tensor.Cube n :=
  fun i => if i = j ∨ i = k then 1 - y i else y i

theorem xx_entry (j k i : Fin n) (y x : RH.OpenAIERH.Tensor.Cube n) :
    (if i = j ∨ i = k then (RH.CircuitPrice.pauliX : Matrix (Fin 2) (Fin 2) K) else 1) (y i) (x i) =
      if x i = flip2 j k y i then 1 else 0 := by
  simp only [flip2]
  by_cases hi : i = j ∨ i = k
  · simp only [if_pos hi]
    rcases RH.CircuitPrice.fin2_cases (y i) with h1 | h1 <;> rcases RH.CircuitPrice.fin2_cases (x i) with h2 | h2 <;>
      simp [h1, h2, RH.CircuitPrice.pauliX]
  · simp only [if_neg hi]
    rw [Matrix.one_apply]
    by_cases h : y i = x i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- `X ⊗ X` on qubits `j`, `k` reads a state at the flipped string. -/
theorem act_xx (j k : Fin n) (T : RH.OpenAIERH.Tensor.Cube n → K) (y : RH.OpenAIERH.Tensor.Cube n) :
    RH.CircuitPrice.act (RH.CircuitPrice.layer fun i =>
      if i = j ∨ i = k then (RH.CircuitPrice.pauliX : Matrix (Fin 2) (Fin 2) K) else 1) T y = T (flip2 j k y) := by
  simp only [RH.CircuitPrice.act, RH.CircuitPrice.layer, xx_entry]
  rw [Fintype.sum_eq_single (flip2 j k y)]
  · simp
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ flip2 j k y i := by
      by_contra hne
      push_neg at hne
      exact hx (funext hne)
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi))

/-- **`X ⊗ X` fixes the Bell pair** of `RH.CircuitPrice`. -/
theorem bell_XX (j k : Fin n) :
    RH.CircuitPrice.act (RH.CircuitPrice.layer fun i =>
      if i = j ∨ i = k then (RH.CircuitPrice.pauliX : Matrix (Fin 2) (Fin 2) K) else 1)
        (RH.CircuitPrice.bell j k : RH.OpenAIERH.Tensor.Cube n → K) = RH.CircuitPrice.bell j k := by
  funext y
  rw [act_xx, RH.CircuitPrice.bell, RH.CircuitPrice.bell]
  refine if_congr ?_ rfl rfl
  have hj : flip2 j k y j = 1 - y j := if_pos (Or.inl rfl)
  have hk : flip2 j k y k = 1 - y k := if_pos (Or.inr rfl)
  have ho : ∀ i, i ≠ j → i ≠ k → flip2 j k y i = y i := fun i h1 h2 => if_neg (fun h => h.elim h1 h2)
  have hs : 1 - y j = 1 - y k ↔ y j = y k := by
    rcases RH.CircuitPrice.fin2_cases (y j) with a | a <;> rcases RH.CircuitPrice.fin2_cases (y k) with b | b <;>
      rw [a, b] <;> decide
  rw [hj, hk, hs]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i a b => (ho i a b).symm.trans (h2 i a b)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i a b => (ho i a b).trans (h2 i a b)⟩

theorem zz_entry (j k i : Fin n) (y x : RH.OpenAIERH.Tensor.Cube n) :
    (if i = j ∨ i = k then (RH.CircuitPrice.pauliZ : Matrix (Fin 2) (Fin 2) K) else 1) (y i) (x i) =
      if x i = y i then
        (if i = j ∨ i = k then (RH.CircuitPrice.pauliZ : Matrix (Fin 2) (Fin 2) K) (y i) (y i) else 1) else 0 := by
  by_cases hi : i = j ∨ i = k
  · simp only [if_pos hi]
    rcases RH.CircuitPrice.fin2_cases (y i) with h1 | h1 <;> rcases RH.CircuitPrice.fin2_cases (x i) with h2 | h2 <;>
      simp [h1, h2, RH.CircuitPrice.pauliZ]
  · simp only [if_neg hi]
    rw [Matrix.one_apply]
    by_cases h : y i = x i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- `Z ⊗ Z` on qubits `j`, `k` multiplies a state by its signs. -/
theorem act_zz (j k : Fin n) (T : RH.OpenAIERH.Tensor.Cube n → K) (y : RH.OpenAIERH.Tensor.Cube n) :
    RH.CircuitPrice.act (RH.CircuitPrice.layer fun i =>
      if i = j ∨ i = k then (RH.CircuitPrice.pauliZ : Matrix (Fin 2) (Fin 2) K) else 1) T y =
      T y * ∏ i, (if i = j ∨ i = k then (RH.CircuitPrice.pauliZ : Matrix (Fin 2) (Fin 2) K) (y i) (y i) else 1) := by
  simp only [RH.CircuitPrice.act, RH.CircuitPrice.layer, zz_entry]
  rw [Fintype.sum_eq_single y]
  · simp
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hne
      push_neg at hne
      exact hx (funext hne)
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi))

theorem prod_zz {j k : Fin n} (hjk : j ≠ k) (y : RH.OpenAIERH.Tensor.Cube n) :
    ∏ i, (if i = j ∨ i = k then (RH.CircuitPrice.pauliZ : Matrix (Fin 2) (Fin 2) K) (y i) (y i) else 1) =
      RH.CircuitPrice.pauliZ (y j) (y j) * RH.CircuitPrice.pauliZ (y k) (y k) := by
  have h := Fintype.prod_eq_mul
    (f := fun i => if i = j ∨ i = k then (RH.CircuitPrice.pauliZ : Matrix (Fin 2) (Fin 2) K) (y i) (y i) else 1)
    j k hjk (fun c hc => if_neg (fun h => h.elim hc.1 hc.2))
  simp only [true_or, or_true, if_true] at h
  exact h

/-- **`Z ⊗ Z` fixes the Bell pair** of `RH.CircuitPrice`. -/
theorem bell_ZZ {j k : Fin n} (hjk : j ≠ k) :
    RH.CircuitPrice.act (RH.CircuitPrice.layer fun i =>
      if i = j ∨ i = k then (RH.CircuitPrice.pauliZ : Matrix (Fin 2) (Fin 2) K) else 1)
        (RH.CircuitPrice.bell j k : RH.OpenAIERH.Tensor.Cube n → K) = RH.CircuitPrice.bell j k := by
  funext y
  rw [act_zz, prod_zz hjk y]
  by_cases hb : y j = y k ∧ ∀ i, i ≠ j → i ≠ k → y i = 0
  · rw [RH.CircuitPrice.bell, if_pos hb, hb.1]
    rcases RH.CircuitPrice.fin2_cases (y k) with h | h <;> simp [h, RH.CircuitPrice.pauliZ]
  · rw [RH.CircuitPrice.bell, if_neg hb, zero_mul]

end BellOps

/-! ## 8. The twelve crystals' Golay code, punctured, is perfect -/

/-- **The coloured crystals are the ternary weight**: `RH.ColourStack.weight` is `RH.PerfectCodes.wt3`. -/
theorem weight_eq_wt3 {n : ℕ} (w : Fin n → ZMod 3) : RH.ColourStack.weight w = RH.PerfectCodes.wt3 w := rfl

/-- The generator of `RH.ColourStack.golay` with its last column deleted. -/
def colourPunct : Matrix (Fin 6) (Fin 11) (ZMod 3) :=
  !![1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 1, 0, 0, 0, 0, 1, 0, 1, 2, 2;
     0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 2;
     0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 1;
     0, 0, 0, 0, 1, 0, 1, 2, 2, 1, 0;
     0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1]

/-- Its words are the twelve-crystal Golay words with the last letter deleted. -/
theorem colourPunct_vecMul (c : Fin 6 → ZMod 3) :
    c ᵥ* colourPunct = fun j => RH.ColourStack.golay c (Fin.castSucc j) := by
  funext j
  fin_cases j <;> simp [colourPunct, RH.ColourStack.golay, Matrix.vecMul, dotProduct, Fin.sum_univ_six] <;> ring

/-- Deleting a letter loses at most one coloured crystal. -/
theorem weight_le_punct (w : Fin 12 → ZMod 3) :
    RH.ColourStack.weight w ≤ RH.PerfectCodes.wt3 (fun j : Fin 11 => w (Fin.castSucc j)) + 1 := by
  unfold RH.ColourStack.weight RH.PerfectCodes.wt3
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  exact Nat.add_le_add_left (by split_ifs <;> omega) _

/-- Its nonzero words have weight at least 5, from `RH.ColourStack.golay_distance` (the twelve have weight at least 6). -/
theorem colourPunct_dist : ∀ c ∈ RH.PerfectCodes.code3 colourPunct, c ≠ 0 → 2 * 2 + 1 ≤ RH.PerfectCodes.wt3 c := by
  rintro c ⟨v, rfl⟩ hc
  have e : Matrix.vecMulLinear colourPunct v = fun j => RH.ColourStack.golay v (Fin.castSucc j) := colourPunct_vecMul v
  rw [e] at hc ⊢
  have hg : RH.ColourStack.golay v ≠ 0 := by
    intro h0
    apply hc
    funext j
    rw [h0]
    rfl
  have h6 := (RH.ColourStack.golay_distance v hg).1
  have hle := weight_le_punct (RH.ColourStack.golay v)
  omega

/-- The first six columns are the identity. -/
theorem colourPunct_R : colourPunct * RH.PerfectCodes.golay11R = 1 := by decide +kernel

theorem colourPunct_card : Nat.card (RH.PerfectCodes.code3 colourPunct) = 729 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3),
    RH.PerfectCodes.finrank_code3 colourPunct RH.PerfectCodes.golay11R colourPunct_R, Nat.card_zmod]
  norm_num

/-- **The twelve crystals' Golay code, punctured, is perfect**: every word of length 11 over `ℤ/3` is within two changes
of exactly one word of `RH.ColourStack.golay` with its last letter deleted. The colour code that glues twelve crystals
(`RH.ColourStack.golay_gap`) and the perfect ternary Golay code of `RH.PerfectCodes` are one code up to that deletion. -/
theorem colourPunct_perfect (w : Fin 11 → ZMod 3) :
    ∃! c, c ∈ RH.PerfectCodes.code3 colourPunct ∧ RH.PerfectCodes.wt3 (w - c) ≤ 2 :=
  RH.PerfectCodes.perfect3_of_card _ colourPunct_dist (by rw [colourPunct_card]; decide) w

end RH.TreeStitch.CodeJoins

#print axioms RH.TreeStitch.CodeJoins.hadamard3_eq
#print axioms RH.TreeStitch.CodeJoins.hadamard_orth3
#print axioms RH.TreeStitch.CodeJoins.vertex_hadamard
#print axioms RH.TreeStitch.CodeJoins.tetracode_iff_hadamard
#print axioms RH.TreeStitch.CodeJoins.code_eq_tetracode_layer
#print axioms RH.TreeStitch.CodeJoins.had_eq
#print axioms RH.TreeStitch.CodeJoins.latA_iff
#print axioms RH.TreeStitch.CodeJoins.tri_latA
#print axioms RH.TreeStitch.CodeJoins.tw_mem_kind
#print axioms RH.TreeStitch.CodeJoins.tw_pinned
#print axioms RH.TreeStitch.CodeJoins.nbV_eq
#print axioms RH.TreeStitch.CodeJoins.subV_eq
#print axioms RH.TreeStitch.CodeJoins.admV_iff
#print axioms RH.TreeStitch.CodeJoins.goodLat_iff
#print axioms RH.TreeStitch.CodeJoins.lineVecs_eq
#print axioms RH.TreeStitch.CodeJoins.goodLat_nbV_of_N
#print axioms RH.TreeStitch.CodeJoins.card_lineVecs_of_N
#print axioms RH.TreeStitch.CodeJoins.pl_eq_pair
#print axioms RH.TreeStitch.CodeJoins.pl_eq_plane
#print axioms RH.TreeStitch.CodeJoins.pl_eq_centre
#print axioms RH.TreeStitch.CodeJoins.card_pl
#print axioms RH.TreeStitch.CodeJoins.card_plane
#print axioms RH.TreeStitch.CodeJoins.sum_pairs
#print axioms RH.TreeStitch.CodeJoins.card_planes_pair
#print axioms RH.TreeStitch.CodeJoins.links_eq_confM
#print axioms RH.TreeStitch.CodeJoins.links_eq_cfHaar
#print axioms RH.TreeStitch.CodeJoins.split_links_confM
#print axioms RH.TreeStitch.CodeJoins.kin_eq_linkC
#print axioms RH.TreeStitch.CodeJoins.kin_two
#print axioms RH.TreeStitch.CodeJoins.act_transfer_linkC
#print axioms RH.TreeStitch.CodeJoins.act_transfer_two
#print axioms RH.TreeStitch.CodeJoins.off_eq_rap
#print axioms RH.TreeStitch.CodeJoins.mass_rap
#print axioms RH.TreeStitch.CodeJoins.climb_rap
#print axioms RH.TreeStitch.CodeJoins.range_three
#print axioms RH.TreeStitch.CodeJoins.prod_range'_const
#print axioms RH.TreeStitch.CodeJoins.fan_word
#print axioms RH.TreeStitch.CodeJoins.pauli_key
#print axioms RH.TreeStitch.CodeJoins.pauli_comm
#print axioms RH.TreeStitch.CodeJoins.sq_entry
#print axioms RH.TreeStitch.CodeJoins.isotropic_iff_commute
#print axioms RH.TreeStitch.CodeJoins.bell_lagrangian
#print axioms RH.TreeStitch.CodeJoins.xx_entry
#print axioms RH.TreeStitch.CodeJoins.act_xx
#print axioms RH.TreeStitch.CodeJoins.bell_XX
#print axioms RH.TreeStitch.CodeJoins.zz_entry
#print axioms RH.TreeStitch.CodeJoins.act_zz
#print axioms RH.TreeStitch.CodeJoins.prod_zz
#print axioms RH.TreeStitch.CodeJoins.bell_ZZ
#print axioms RH.TreeStitch.CodeJoins.weight_eq_wt3
#print axioms RH.TreeStitch.CodeJoins.colourPunct_vecMul
#print axioms RH.TreeStitch.CodeJoins.weight_le_punct
#print axioms RH.TreeStitch.CodeJoins.colourPunct_dist
#print axioms RH.TreeStitch.CodeJoins.colourPunct_R
#print axioms RH.TreeStitch.CodeJoins.colourPunct_card
#print axioms RH.TreeStitch.CodeJoins.colourPunct_perfect
