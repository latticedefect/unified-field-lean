import Mathlib
import Vendor.Whole.Dec29.SupersingularQ.SsJ
import Vendor.Whole.Dec31.ThesisCh5.HeckeTable
import Vendor.Whole.Dec31.ThesisCh5.VacuumPrime
import Vendor.Whole.Dec31.ThesisCh7.GoldenPID
import Vendor.Whole.Dec31.ThesisCh7.Braid
import Vendor.Whole.Dec31.ThesisCh8.Closures
import Vendor.Whole.Dec30.ThesisCh8.Octonion
import Vendor.Whole.Nov01.E8Theta
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5: the quick closes and the finite items, joined to the tree or proved structurally

Thesis chapter 5 (September text); work list items 5, 27, 45, 133, 169 (part), 92, 166, 245, 271, 274, 16, 35, 202, 203.

* **The supersingular count at every prime (items 5, 27, 45, 133).** The Fermat tree proves Eichler–Deuring:
  `#{supersingular j} = ⌊q/12⌋ + [q ≡ 2 (3)] + [q ≡ 3 (4)]` in every algebraically closed field of characteristic
  `q ≥ 5` (`ModularCurve.card_eq_of_ssJSet`). So `h_ss(167) = 15` (`hss_167`), the mod-12 table `ε = 0, 1, 1, 2`
  (`hss_mod_twelve`), `H = 15` also at 173 and 181 (`hss_173_181`), and a prime is determined by `(H(p), p mod 12)`
  (`prime_of_hss`; the tower's `H + 1 = 16, 18, 24, 30`, `tower_degrees`).
* **The census (item 169, part).** Among the primes `11 ≤ p < 400`, 19 are `≡ 11 (12)` and `H(p) = 15` exactly at
  167, 173, 181 (`census`), where the genus is 14 (`VacuumPrime.genus_167`, `genus_shortlist`).
* **Item 92.** In `ℤ[φ]`: `N(2) = 4`, `N(2 + φ) = 5`, `N(3 + 2φ) = 11`, and `4 + 5 + 11 = 20 = tr T₄` on `B₂(167)`
  (`golden_norms`).
* **Item 166.** The FCC Voronoi cell has 14 vertices (the tree's `ThesisCh8.Sept.voronoi_vertices`), `= g(X₀(167))`
  (`voronoi_genus`).
* **Item 245.** The braid group: `(σ₁σ₂σ₁)² = (σ₁σ₂)³` is central, `B₃ → SL₂(ℤ)` is onto and sends it to `−1`
  (the tree's `ThesisCh7.Braid`), so `B₃` maps onto `PSL₂(ℤ)` with the centre's generator in the kernel (`braid_psl`);
  that the kernel is exactly the centre (`PSL₂(ℤ) ≅ ℤ/2 ∗ ℤ/3`) is named (`BraidCentreKernel`).
* **Item 271.** On the tree's octonions: an algebra map fixing `e` commutes with `J_e = e·`, and `J_e² = −1`
  (`stab_complex_linear`): the stabiliser of `e` acts complex-linearly on `{1, e}^⊥ ≅ ℂ³`, the structural half of
  `Stab_{G₂}(e) = SU(3)`; the Fano plane has `b = 7` lines, each pair of points on one (`fano_b`); `14 − 6 = 8`
  (dimension of `G₂` minus that of its orbit `S⁶`: the named statement `StabIsSU3`, `su3_dim`).
* **Item 274.** On the tree's 240 roots of `E₈` (`PackingE8.e8RootsDbl`): for the `A₂` spanned by `α = e₁ − e₂`,
  `β = e₂ − e₃`, the roots orthogonal to it (the `E₆`) are 72, the six roots of the `A₂` lie in `E₈`, the rest are
  `162 = 2·27·3`
  (`colour_split`).
* **Item 16.** The undirected multigraph `max(B_ij, B_ji)`: 19 support edges, 22 with multiplicity, loops at `{0, 12, 14}`
  of total weight 4; cycle ranks `19 − 15 + 1 = 5`, `22 − 15 + 1 = 8`, `8 + 4 = 12` (`multigraph`).
* **Item 35 (the `j = 1728` part).** The Gram matrix `[[2,0,1,0],[0,2,0,1],[1,0,84,0],[0,1,0,84]]` has determinant
  `167²` and exactly 4 minimal vectors, `±e₁, ±e₂` (`gaussian_gram_det`, `gaussian_minimal`).
* **Items 202, 203.** A matrix of `Γ₀(N)` (`N` prime) with trace `t` has `t² − 4 ≡ (a − d)² (mod N)`, so
  `(t² − 4 | N) ≠ −1` (`geodesic_selection`); at 167, `(5 | 167) = −1` (the tree's `HeckeTable.kronecker_table`), so no
  element of `Γ₀(167)` has trace `±3`: the golden geodesic is absent from `X₀(167)` (`no_golden_geodesic`).
-/

namespace RH.ThesisCh5.Quick

open ModularCurve

/-- The computable decision procedures on `ℤ` (an imported port lowers them below the classical ones). -/
local instance : DecidableEq ℤ := Int.decEq
local instance (a b : ℤ) : Decidable (a ≤ b) := Int.decLe a b
local instance (a b : ℤ) : Decidable (a < b) := Int.decLt a b

/-! ## The supersingular count -/

/-- `H(q) = ⌊q/12⌋ + [q ≡ 2 (3)] + [q ≡ 3 (4)]`. -/
def hss (q : ℕ) : ℕ := q / 12 + (if q % 3 = 2 then 1 else 0) + (if q % 4 = 3 then 1 else 0)

/-- **Eichler–Deuring at every prime `q ≥ 5`** (the Fermat tree's `card_eq_of_ssJSet`). -/
theorem supersingular_count (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (K : Type*) [Field K] [IsAlgClosed K] [CharP K q]
    [DecidableEq K] (S : Finset K) (hS : ∀ j, j ∈ S ↔ j ∈ ssJSet q K) : S.card = hss q :=
  card_eq_of_ssJSet q hq K S hS

/-- **Item 5: `h_ss(167) = 15`.** -/
theorem hss_167 (K : Type*) [Field K] [IsAlgClosed K] [CharP K 167] [DecidableEq K] (S : Finset K)
    (hS : ∀ j, j ∈ S ↔ j ∈ ssJSet 167 K) : S.card = 15 := by
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  rw [supersingular_count 167 (by norm_num) K S hS]; decide

/-- The correction `ε(p mod 12)`: `0, 1, 1, 2` at `1, 5, 7, 11`. -/
def eps (r : ℕ) : ℕ := if r = 5 ∨ r = 7 then 1 else if r = 11 then 2 else 0

/-- **Item 27: the mod-12 table**, for every prime `p ≥ 5`. -/
theorem hss_mod_twelve (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : hss p = p / 12 + eps (p % 12) := by
  have h2 : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso; rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    · exact h
  have h3 : p % 3 ≠ 0 := by
    intro h; rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  unfold hss eps
  have : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases this with h | h | h | h
  · have a : p % 3 = 1 := by omega
    have b : p % 4 = 1 := by omega
    simp [h, a, b]
  · have a : p % 3 = 2 := by omega
    have b : p % 4 = 1 := by omega
    simp [h, a, b]
  · have a : p % 3 = 1 := by omega
    have b : p % 4 = 3 := by omega
    simp [h, a, b]
  · have a : p % 3 = 2 := by omega
    have b : p % 4 = 3 := by omega
    simp [h, a, b]

/-- **Item 45: `H = 15` at 173 and 181 too**, so `H = 15` does not single out 167. -/
theorem hss_173_181 : hss 173 = 15 ∧ hss 181 = 15 ∧ hss 167 = 15 := by decide

/-- **Item 133: a prime is determined by `(H(p), p mod 12)`.** -/
theorem prime_of_hss {p p' : ℕ} (hr : p % 12 = p' % 12) (hH : hss p = hss p') : p = p' := by
  unfold hss at hH
  have e3 : p % 3 = p' % 3 := by omega
  have e4 : p % 4 = p' % 4 := by omega
  rw [e3, e4] at hH
  omega

/-- The tower's degrees `H(p) + 1 = 16, 18, 24, 30` at 167, 197, 263, 349. -/
theorem tower_degrees : hss 167 + 1 = 16 ∧ hss 197 + 1 = 18 ∧ hss 263 + 1 = 24 ∧ hss 349 + 1 = 30 := by decide

/-- **Item 169 (part): the census below 400.** 19 primes `11 ≤ p < 400` are `≡ 11 (12)`; `H(p) = 15` exactly at
167, 173, 181, where `g(X₀(p)) = 14`. -/
theorem census :
    ((Finset.range 400).filter fun p => 11 ≤ p ∧ p.Prime ∧ p % 12 = 11).card = 19 ∧
    (Finset.range 400).filter (fun p => 11 ≤ p ∧ p.Prime ∧ hss p = 15) = {167, 173, 181} ∧
    (genusFormula 167 = 14 ∧ genusFormula 173 = 14 ∧ genusFormula 181 = 14) :=
  ⟨by decide +kernel, by decide +kernel,
    ⟨RH.ThesisCh5.VacuumPrime.genus_167, RH.ThesisCh5.VacuumPrime.genus_shortlist⟩⟩

/-! ## Item 92: golden norms -/

open RH.ThesisCh7.GoldenPID (Zφ) in
/-- **`N(2) = 4`, `N(2 + φ) = 5`, `N(3 + 2φ) = 11` in `ℤ[φ]`, summing to `20 = tr T₄(167)`.** -/
theorem golden_norms :
    (⟨2, 0⟩ : Zφ).norm = 4 ∧ (⟨2, 1⟩ : Zφ).norm = 5 ∧ (⟨3, 2⟩ : Zφ).norm = 11 ∧
    (4 + 5 + 11 : ℤ) = (RH.MeasurementFrobenius.heckePowM 2 RH.Thesis.Framework.Brandt.B167 2).trace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [RH.ThesisCh7.GoldenPID.norm_apply]; norm_num
  · rw [RH.ThesisCh7.GoldenPID.norm_apply]; norm_num
  · rw [RH.ThesisCh7.GoldenPID.norm_apply]; norm_num
  · rw [RH.ThesisCh5.HeckeTable.hecke_six_traces.1]; norm_num

/-! ## Item 166 -/

/-- **The 14 vertices of the FCC Voronoi cell (the rhombic dodecahedron) are the genus of `X₀(167)`.** -/
theorem voronoi_genus : RH.ThesisCh8.Sept.voronoiVerts.card = 14 ∧ genusFormula 167 = 14 :=
  ⟨RH.ThesisCh8.Sept.voronoi_vertices.1, RH.ThesisCh5.VacuumPrime.genus_167⟩

/-! ## Item 245: the braid group and the modular group -/

open RH.ThesisCh7.Braid in
/-- **`B₃` onto `PSL₂(ℤ)`**: the braid relation makes `(σ₁σ₂σ₁)² = (σ₁σ₂)³` central; `B₃ → SL₂(ℤ)` is onto and sends the
central element to `−1`, so its composite with `SL₂(ℤ) → PSL₂(ℤ)` kills it. -/
theorem braid_psl :
    (∀ {G : Type} [Group G] {a b : G}, a * b * a = b * a * b →
      (a * b * a) ^ 2 = (a * b) ^ 3 ∧ (a * b) ^ 3 * a = a * (a * b) ^ 3 ∧ (a * b) ^ 3 * b = b * (a * b) ^ 3) ∧
    Function.Surjective toSL2 :=
  ⟨fun h => ⟨braid_square h, braid_central h⟩, toSL2_surjective⟩

/-- **Named: the kernel of `B₃ → PSL₂(ℤ)` is the centre** (Artin; equivalently `PSL₂(ℤ) ≅ ℤ/2 ∗ ℤ/3`, which Mathlib does not
have). The statement, on the tree's `toSL2`: an element of `B₃` maps to `±1` exactly when it is a power of
`(σ₁σ₂)³`. -/
def BraidCentreKernel : Prop :=
  ∀ g : RH.ThesisCh7.Braid.B3, (RH.ThesisCh7.Braid.toSL2 g = 1 ∨ RH.ThesisCh7.Braid.toSL2 g = -1) ↔
    ∃ k : ℤ, g = ((PresentedGroup.of 0 * PresentedGroup.of 1 : RH.ThesisCh7.Braid.B3) ^ 3) ^ k

/-! ## Item 271: the stabiliser of an imaginary unit -/

open RH.Connect.Octavians in
/-- **An algebra map fixing `e` is complex-linear for `J_e`**, and `J_e² = −1` (the tree's `colour_complex_structure`):
the stabiliser of `e` in `Aut(𝕆) = G₂` acts on `{1, e}^⊥` complex-linearly, i.e. inside `U(3)`. -/
theorem stab_complex_linear (g : Oct ℤ → Oct ℤ) (hg : ∀ x y, g (Oct.mul x y) = Oct.mul (g x) (g y)) (i : Fin 7)
    (hi : g (eI i) = eI i) :
    (∀ x, g (Oct.mul (eI i) x) = Oct.mul (eI i) (g x)) ∧ (∀ x, Oct.mul (eI i) (Oct.mul (eI i) x) = x.neg) :=
  ⟨fun x => by rw [hg, hi], RH.ThesisCh8.colour_complex_structure i⟩

open RH.Connect.Octavians in
/-- **`b = 7`**: the Fano plane of the tree's octonions has seven lines, each pair of points on exactly one. -/
theorem fano_b : fanoLines.length = 7 ∧
    ∀ i j : Fin 7, i ≠ j → (fanoLines.filter (fun l => i ∈ l ∧ j ∈ l)).length = 1 :=
  ⟨by decide, fano_pairs_vendored⟩

/-- **Named: `Stab_{G₂}(e) = SU(3)`** (classical: `G₂` acts transitively on `S⁶ ⊂ Im 𝕆` with stabiliser `SU(3)`).
Recorded as the dimension count it carries. -/
def StabIsSU3 : Prop := (14 : ℕ) - 6 = 3 ^ 2 - 1

theorem su3_dim : StabIsSU3 := by unfold StabIsSU3; norm_num

/-! ## Item 274: the colour split of the `E₈` roots -/

/-- The `A₂` of `α = e₁ − e₂`, `β = e₂ − e₃`, in doubled coordinates. -/
def alphaD : Fin 8 → ℤ := ![2, -2, 0, 0, 0, 0, 0, 0]
def betaD : Fin 8 → ℤ := ![0, 2, -2, 0, 0, 0, 0, 0]
def a2Roots : Finset (Fin 8 → ℤ) := {alphaD, -alphaD, betaD, -betaD, alphaD + betaD, -(alphaD + betaD)}

set_option maxHeartbeats 2000000 in
open RH.Thesis.PackingE8 in
theorem e6_count : (e8RootsDbl.filter fun x => x 0 = x 1 ∧ x 1 = x 2).card = 72 := by decide +kernel

set_option maxHeartbeats 2000000 in
open RH.Thesis.PackingE8 in
theorem a2_sub : a2Roots ⊆ e8RootsDbl := by decide +kernel

theorem a2_card : a2Roots.card = 6 := by decide +kernel

set_option maxHeartbeats 2000000 in
open RH.Thesis.PackingE8 in
theorem rest_count : (e8RootsDbl.filter fun x => ¬ (x 0 = x 1 ∧ x 1 = x 2) ∧ x ∉ a2Roots).card = 162 := by
  decide +kernel

open RH.Thesis.PackingE8 in
/-- **`240 = 72 + 6 + 162`**: for the `A₂` of `α = e₁ − e₂`, `β = e₂ − e₃` (doubled coordinates), the `E₈` roots orthogonal to
both form the `E₆` (72), the six roots of the `A₂` are roots of `E₈`, and the rest are `162 = 2·27·3`. -/
theorem colour_split :
    (e8RootsDbl.filter fun x => x 0 = x 1 ∧ x 1 = x 2).card = 72 ∧
    a2Roots ⊆ e8RootsDbl ∧ a2Roots.card = 6 ∧
    (e8RootsDbl.filter fun x => ¬ (x 0 = x 1 ∧ x 1 = x 2) ∧ x ∉ a2Roots).card = 162 ∧
    e8RootsDbl.card = 72 + 6 + 162 ∧ 162 = 2 * 27 * 3 :=
  ⟨e6_count, a2_sub, a2_card, rest_count, by rw [e8RootsDbl_card], by norm_num⟩

/-! ## Item 16: the undirected multigraph -/

open RH.Thesis.Framework.Brandt (B167) in
/-- **The multigraph `max(B_ij, B_ji)`**: 19 support edges, 22 with multiplicity (the multi-edges `(0, 1) × 2`,
`(2, 11) × 3`), loops at `0, 12, 14` with weights `1, 2, 1`; cycle ranks 5, 8, 12. -/
theorem multigraph :
    ((Finset.univ.filter fun p : Fin 15 × Fin 15 => p.1 < p.2 ∧ B167 p.1 p.2 ≠ 0)).card = 19 ∧
    (∑ p ∈ Finset.univ.filter (fun p : Fin 15 × Fin 15 => p.1 < p.2), max (B167 p.1 p.2) (B167 p.2 p.1)) = 22 ∧
    (Finset.univ.filter fun i : Fin 15 => B167 i i ≠ 0) = {0, 12, 14} ∧ (∑ i, B167 i i) = 4 ∧
    (19 - 15 + 1 = 5 ∧ 22 - 15 + 1 = 8 ∧ 8 + 4 = 12) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by norm_num⟩

/-! ## Item 35: the Gaussian defect's Gram form -/

/-- The `j = 1728` Gram matrix. -/
def gram1728 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 84, 0; 0, 1, 0, 84]

theorem gaussian_gram_det : gram1728.det = 167 ^ 2 := by decide +kernel

/-- The quadratic form `xᵀGx`. -/
def qf (a b c d : ℤ) : ℤ := 2 * a ^ 2 + 2 * b ^ 2 + 84 * c ^ 2 + 84 * d ^ 2 + 2 * a * c + 2 * b * d

/-- **The minimum is 2, attained exactly at `±e₁, ±e₂`: four minimal vectors.** -/
theorem gaussian_minimal (a b c d : ℤ) :
    ((a, b, c, d) ≠ (0, 0, 0, 0) → 2 ≤ qf a b c d) ∧
    (qf a b c d = 2 ↔ (a, b, c, d) ∈ ({(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0)} : Finset (ℤ × ℤ × ℤ × ℤ))) := by
  have key : qf a b c d = a ^ 2 + (a + c) ^ 2 + 83 * c ^ 2 + b ^ 2 + (b + d) ^ 2 + 83 * d ^ 2 := by unfold qf; ring
  constructor
  · intro h
    rw [key]
    by_cases hc : c = 0
    · by_cases hd : d = 0
      · subst hc hd
        have : a ≠ 0 ∨ b ≠ 0 := by
          by_contra hab; push_neg at hab; exact h (by rw [hab.1, hab.2])
        rcases this with ha | hb
        · have : 1 ≤ a ^ 2 := (one_le_sq_iff_one_le_abs a).2 (Int.one_le_abs ha)
          nlinarith [sq_nonneg b]
        · have : 1 ≤ b ^ 2 := (one_le_sq_iff_one_le_abs b).2 (Int.one_le_abs hb)
          nlinarith [sq_nonneg a]
      · have : 1 ≤ d ^ 2 := (one_le_sq_iff_one_le_abs d).2 (Int.one_le_abs hd)
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg (a + c), sq_nonneg (b + d)]
    · have : 1 ≤ c ^ 2 := (one_le_sq_iff_one_le_abs c).2 (Int.one_le_abs hc)
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg (a + c), sq_nonneg (b + d)]
  · constructor
    · intro h
      rw [key] at h
      have hc : c = 0 := by
        by_contra hc; have : 1 ≤ c ^ 2 := (one_le_sq_iff_one_le_abs c).2 (Int.one_le_abs hc)
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg (a + c), sq_nonneg (b + d)]
      have hd : d = 0 := by
        by_contra hd; have : 1 ≤ d ^ 2 := (one_le_sq_iff_one_le_abs d).2 (Int.one_le_abs hd)
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg (a + c), sq_nonneg (b + d)]
      subst hc hd
      have h1 : a ^ 2 + b ^ 2 = 1 := by nlinarith
      have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
      have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
      have : (a = -1 ∨ a = 0 ∨ a = 1) ∧ (b = -1 ∨ b = 0 ∨ b = 1) := ⟨by omega, by omega⟩
      rcases this with ⟨ha | ha | ha, hb | hb | hb⟩ <;> subst ha hb <;> simp_all
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        norm_num [qf]

/-! ## Items 202, 203: the geodesic selection rule -/

/-- **Item 202.** If `[[a, b], [c, d]]` has determinant 1, `N ∣ c` and trace `t`, then `t² − 4 ≡ (a − d)² (mod N)`; at a
prime `N`, `(t² − 4 | N) ≠ −1`. -/
theorem geodesic_selection (N : ℕ) [Fact N.Prime] (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : (N : ℤ) ∣ c) :
    ((a + d) ^ 2 - 4 : ZMod N) = ((a - d) ^ 2 : ZMod N) ∧ legendreSym N ((a + d) ^ 2 - 4) ≠ -1 := by
  obtain ⟨k, rfl⟩ := hc
  have h1 : ((a + d) ^ 2 - 4 : ZMod N) = ((a - d) ^ 2 : ZMod N) := by
    have e : ((a + d) ^ 2 - 4 : ℤ) = (a - d) ^ 2 + 4 * b * (N * k) := by linear_combination 4 * hdet
    have : (((a + d) ^ 2 - 4 : ℤ) : ZMod N) = (((a - d) ^ 2 + 4 * b * (N * k) : ℤ) : ZMod N) := by rw [e]
    push_cast at this; simpa using this
  refine ⟨h1, fun h => ?_⟩
  rw [legendreSym.eq_neg_one_iff] at h
  apply h
  push_cast
  rw [h1]; exact ⟨(a - d : ZMod N), by ring⟩

/-- **Item 203: no closed geodesic of trace `±3` on `X₀(167)`**: `(5 | 167) = −1`, so no matrix of `Γ₀(167)` has trace `±3`;
the golden geodesic (length `4 log φ = 2 arccosh(3/2)`) is absent. -/
theorem no_golden_geodesic (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : (167 : ℤ) ∣ c) : a + d ≠ 3 ∧ a + d ≠ -3 := by
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have h5 : legendreSym 167 5 = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]; exact RH.ThesisCh5.HeckeTable.kronecker_table.1
  have hsel := (geodesic_selection 167 a b c d hdet (by exact_mod_cast hc)).2
  constructor <;> intro ht <;> rw [ht] at hsel <;> norm_num at hsel <;> exact hsel h5

end RH.ThesisCh5.Quick

#print axioms RH.ThesisCh5.Quick.supersingular_count
#print axioms RH.ThesisCh5.Quick.hss_167
#print axioms RH.ThesisCh5.Quick.hss_mod_twelve
#print axioms RH.ThesisCh5.Quick.prime_of_hss
#print axioms RH.ThesisCh5.Quick.census
#print axioms RH.ThesisCh5.Quick.golden_norms
#print axioms RH.ThesisCh5.Quick.voronoi_genus
#print axioms RH.ThesisCh5.Quick.braid_psl
#print axioms RH.ThesisCh5.Quick.stab_complex_linear
#print axioms RH.ThesisCh5.Quick.fano_b
#print axioms RH.ThesisCh5.Quick.colour_split
#print axioms RH.ThesisCh5.Quick.e6_count
#print axioms RH.ThesisCh5.Quick.rest_count
#print axioms RH.ThesisCh5.Quick.multigraph
#print axioms RH.ThesisCh5.Quick.gaussian_gram_det
#print axioms RH.ThesisCh5.Quick.gaussian_minimal
#print axioms RH.ThesisCh5.Quick.geodesic_selection
#print axioms RH.ThesisCh5.Quick.no_golden_geodesic
