import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.IsotropicBound
import Vendor.Whole.Dec29.StrongBSD.TopologicalOrder

/-!
# Cassels–Tate: an alternating perfect pairing makes |Ш| a square, the toric code's `|e| · |m|`

Tom, 2026-12-29: "Cassels–Tate pairing. Prove |Ш| is a square from an alternating perfect pairing, the toric code's |e|·|m|".

In the toric code with gauge group `ℤ/n` the anyons are the charges `e` and the fluxes `m`. The braiding is a perfect alternating
pairing on `e × m` (`e` with `e` trivially, `e` with `m` by a root of unity), and the ground-state degeneracy on a torus is
`n² = |e| · |m|`. The Cassels–Tate pairing on Ш is an alternating perfect pairing into `ℚ/ℤ`
(Cassels 1962, for elliptic curves through the principal polarization). Park and Park read it as the arithmetic BF functional
(arXiv:2602.19621). So Ш has the same structure, and its order is a square.

**On the tree's pairing machinery.** The Leech-lattice port (`Vendor/Whole/Dec14/LeechLattice/.../IsotropicBound.lean`,
`SPPort...FinitePairing`) proves, for a pairing `G →+ G →+ ℝ/ℤ` nondegenerate on the left, that each `a` gives a circle character
`circleChar pair a` (injective), that the characters trivial on `H` number `|G/H|` (`card_chars_trivial_on`), and that an isotropic `H`
has `|H|² ≤ |G|`. Here:
* **`orth`**, `mem_orth`, **`skew`** (`⟨a, b⟩ = −⟨b, a⟩` from `⟨a, a⟩ = 0`), **`le_orth_comm`**.
* **`card_orth`**: `|H^⊥| = |G/H|`. The circle characters are all of `AddChar G Circle`, by counting (`AddCharCircle.card_eq`).
* **`exists_lagrangian`**: a maximal isotropic subgroup `L` has `L^⊥ = L`. If `z ∈ L^⊥ \ L` then `L + ℤz` is isotropic and larger.
* **`card_eq_sq`**: `L = L^⊥`, `|G/L| = |L|`, and `|G| = |L| · |G/L| = |L|²`. The electric sector is `L`, the magnetic sector
  `G/L ≅ L^∨`.
* **`CasselsTatePairing`**: Ш with a group structure and an alternating perfect pairing into `ℝ/ℤ`. **`sha_isSquare`**,
  **`sha_card_eq_sq`**: `|Ш| = |L|²`.
* **`analytic_sha_square_of`**: under strong BSD, `L*(E, 1) · |T|² / (Ω R ∏ c_p) = |L|²`, the analytic order of Ш is a square.
* **`bf_partition_square`**: the BF partition function of `TopologicalOrder.lean` is `(|E(ℚ)/n| · |L|)²`.

**OpenAI's Lean has the stronger statement.** `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Double.alternating` gives
`G ≃+ M × M` for an alternating perfect pairing into `ℚ/ℤ`: two copies, `e` and `m`. `AV.square_sha_of_dim_one` gives
`IsSquare (Nat.card A.Sha)` for every elliptic curve, the Cassels–Tate form being alternating through the principal polarization of the
origin line bundle (`BSD/Common/{Parity, AV/CasselsElliptic}.lean`, December 25). Those files are in its strong-BSD cone, which is not
compiled on our pin. `CasselsTatePairing` is the hypothesis their theorem supplies.

**What is not trivial and what is.** `card_orth` and `exists_lagrangian` are the content: character counting on the tree's machinery,
and the maximality argument. `sha_isSquare` and `analytic_sha_square` apply them to Ш, with `sha_eq` for the analytic form.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD.CasselsTate

open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.FinitePairing

local notation "𝕋" => AddCircle (1 : ℝ)

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **The left orthogonal of a subgroup**, `H^⊥ = {a : ⟨a, b⟩ = 0 for all b ∈ H}`. -/
def orth (pair : G →+ G →+ 𝕋) (H : AddSubgroup G) : AddSubgroup G where
  carrier := {a | ∀ b ∈ H, pair a b = 0}
  add_mem' := by
    intro a a' ha ha'
    have h1 : ∀ b ∈ H, pair a b = 0 := ha
    have h2 : ∀ b ∈ H, pair a' b = 0 := ha'
    show ∀ b ∈ H, pair (a + a') b = 0
    intro b hb
    rw [map_add, AddMonoidHom.add_apply, h1 b hb, h2 b hb, add_zero]
  zero_mem' := by
    show ∀ b ∈ H, pair 0 b = 0
    intro b _
    rw [map_zero, AddMonoidHom.zero_apply]
  neg_mem' := by
    intro a ha
    have h1 : ∀ b ∈ H, pair a b = 0 := ha
    show ∀ b ∈ H, pair (-a) b = 0
    intro b hb
    rw [map_neg, AddMonoidHom.neg_apply, h1 b hb, neg_zero]

variable {pair : G →+ G →+ 𝕋}

omit [Fintype G] in
theorem mem_orth {H : AddSubgroup G} {a : G} : a ∈ orth pair H ↔ ∀ b ∈ H, pair a b = 0 := Iff.rfl

/-- **An alternating pairing is skew**: `⟨a, b⟩ = −⟨b, a⟩`. -/
theorem skew (halt : ∀ a, pair a a = 0) (a b : G) : pair a b = -pair b a := by
  have h := halt (a + b)
  simp only [map_add, AddMonoidHom.add_apply, halt a, halt b, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem le_orth_comm (halt : ∀ a, pair a a = 0) {M N : AddSubgroup G} : M ≤ orth pair N ↔ N ≤ orth pair M := by
  constructor
  · intro h x hx
    rw [mem_orth]
    intro y hy
    rw [skew halt, mem_orth.1 (h hy) x hx, neg_zero]
  · intro h x hx
    rw [mem_orth]
    intro y hy
    rw [skew halt, mem_orth.1 (h hy) x hx, neg_zero]

/-- **`|H^⊥| = |G/H|`** for a pairing nondegenerate on the left. -/
theorem card_orth (hnd : ∀ a, (∀ b, pair a b = 0) → a = 0) (H : AddSubgroup G) :
    Nat.card (orth pair H) = Nat.card (G ⧸ H) := by
  have hinj := circleChar_injective_of_nondegenerate_left (pair := pair) hnd
  have hbij : Function.Bijective (circleChar pair) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, (AddCharCircle.card_eq (G := G)).symm⟩
  let Φ : orth pair H → { χ : AddChar G Circle // ∀ h : H, χ h = 1 } := fun a =>
    ⟨circleChar pair a.1, fun h => by
      rw [circleChar_apply, mem_orth.1 a.2 h.1 h.2, AddCircle.toCircle_zero]⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro a b hab
      exact Subtype.ext (hinj (congrArg Subtype.val hab))
    · rintro ⟨χ, hχ⟩
      obtain ⟨a, ha⟩ := hbij.2 χ
      refine ⟨⟨a, mem_orth.2 fun b hb => ?_⟩, Subtype.ext ha⟩
      have h1 : circleChar pair a b = 1 := by rw [ha]; exact hχ ⟨b, hb⟩
      rw [circleChar_apply] at h1
      exact (toCircle_eq_one_iff _).1 h1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_of_bijective hΦ, card_chars_trivial_on]

/-- **A Lagrangian subgroup exists**: a maximal isotropic subgroup is its own orthogonal. -/
theorem exists_lagrangian (halt : ∀ a, pair a a = 0) : ∃ L : AddSubgroup G, orth pair L = L := by
  classical
  let S : Set (AddSubgroup G) := {L | L ≤ orth pair L}
  have : Finite (AddSubgroup G) := Finite.of_injective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  have hS : S.Finite := Set.toFinite S
  have hne : S.Nonempty := ⟨⊥, show (⊥ : AddSubgroup G) ≤ orth pair ⊥ from bot_le⟩
  obtain ⟨L, hL, hmax⟩ := Set.exists_max_image S (fun L : AddSubgroup G => Nat.card L) hS hne
  have hiso : L ≤ orth pair L := hL
  refine ⟨L, le_antisymm ?_ hiso⟩
  intro z hz
  by_contra hzL
  let Z := AddSubgroup.zmultiples z
  have hZL : Z ≤ orth pair L := AddSubgroup.zmultiples_le.2 hz
  have hZZ : Z ≤ orth pair Z := by
    refine AddSubgroup.zmultiples_le.2 (mem_orth.2 fun w hw => ?_)
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw
    rw [map_zsmul, halt z, zsmul_zero]
  have hiso' : L ⊔ Z ≤ orth pair (L ⊔ Z) := by
    refine sup_le ((le_orth_comm halt).2 (sup_le hiso hZL)) ((le_orth_comm halt).2 (sup_le ?_ hZZ))
    exact (le_orth_comm halt).2 hZL
  have hcard : Nat.card (L ⊔ Z : AddSubgroup G) ≤ Nat.card L := hmax _ hiso'
  have heq : L = L ⊔ Z := AddSubgroup.eq_of_le_of_card_ge le_sup_left hcard
  exact hzL (by rw [heq]; exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples z))

/-- **An alternating perfect pairing makes the order a square, as `|e| · |m|`**: there is a Lagrangian `L = L^⊥`, with
`|G/L| = |L|` and `|G| = |L| · |G/L| = |L|²`. -/
theorem card_eq_sq (halt : ∀ a, pair a a = 0) (hnd : ∀ a, (∀ b, pair a b = 0) → a = 0) :
    ∃ L : AddSubgroup G, orth pair L = L ∧ Nat.card (G ⧸ L) = Nat.card L ∧ Nat.card G = Nat.card L ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lagrangian halt
  have h1 := card_orth hnd L
  rw [hL] at h1
  have hmul : Nat.card L * Nat.card (G ⧸ L) = Nat.card G := L.card_mul_index
  refine ⟨L, hL, h1.symm, ?_⟩
  rw [← hmul, ← h1, sq]

theorem isSquare_card (halt : ∀ a, pair a a = 0) (hnd : ∀ a, (∀ b, pair a b = 0) → a = 0) : IsSquare (Nat.card G) := by
  obtain ⟨L, -, -, h⟩ := card_eq_sq halt hnd
  exact ⟨Nat.card L, by rw [h, sq]⟩

end RH.StrongBSD.CasselsTate

namespace RH.StrongBSD

open CasselsTate

/-- **A Cassels–Tate pairing on Ш**: Ш as a finite abelian group with an alternating perfect pairing into `ℝ/ℤ`. For elliptic curves
this is the content of OpenAI's `AV.square_sha_of_dim_one` (through `Double.alternating`), not compiled on our pin. -/
structure CasselsTatePairing (E : WeierstrassCurve ℚ) [E.IsElliptic] where
  G : Type
  [add : AddCommGroup G]
  [fin : Fintype G]
  equiv : LocallyTrivialClasses E ≃ G
  pair : G →+ G →+ AddCircle (1 : ℝ)
  alternating : ∀ a, pair a a = 0
  nondegenerate : ∀ a, (∀ b, pair a b = 0) → a = 0

attribute [instance] CasselsTatePairing.add CasselsTatePairing.fin

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **`|Ш| = |L|²`** for a Lagrangian `L` of the Cassels–Tate pairing, with `|Ш/L| = |L|`: the electric and magnetic sectors. -/
theorem sha_card_eq_sq (P : CasselsTatePairing E) :
    ∃ L : AddSubgroup P.G, Nat.card (P.G ⧸ L) = Nat.card L ∧ Nat.card (LocallyTrivialClasses E) = Nat.card L ^ 2 := by
  obtain ⟨L, -, h1, h2⟩ := card_eq_sq P.alternating P.nondegenerate
  exact ⟨L, h1, (Nat.card_congr P.equiv).trans h2⟩

/-- **The order of Ш is a square.** -/
theorem sha_isSquare (P : CasselsTatePairing E) : IsSquare (Nat.card (LocallyTrivialClasses E)) := by
  obtain ⟨L, -, h⟩ := sha_card_eq_sq P
  exact ⟨Nat.card L, by rw [h, sq]⟩

/-- **The analytic order of Ш is a square**: under strong BSD, `L*(E, 1) · |T|² / (Ω R ∏ c_p) = |L|²`. -/
theorem analytic_sha_square_of (hS : StrongBSD E) (P : CasselsTatePairing E) {L : ℂ → ℂ} (hL : Continues E L)
    {C : WeierstrassCurve.VariableChange ℚ}
    (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ∃ m : ℕ, iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) = (m : ℂ) ^ 2 := by
  obtain ⟨L, -, h⟩ := sha_card_eq_sq P
  refine ⟨Nat.card L, ?_⟩
  rw [← sha_eq_of_continues hS hL hC ht hb e, h]
  norm_cast

/-- **The BF partition function is a square**, `(|E(ℚ)/n| · |L|)²`: the toric code's degeneracy. -/
theorem bf_partition_square {n : ℕ} (T : BFTheory E n) (P : CasselsTatePairing E) :
    ∃ L : AddSubgroup P.G, T.partition = ((Nat.card (mwModN E n) * Nat.card L : ℕ) : ℂ) ^ 2 := by
  obtain ⟨L, -, h⟩ := sha_card_eq_sq P
  refine ⟨L, ?_⟩
  rw [T.partition_eq, h]
  push_cast
  ring

end RH.StrongBSD
