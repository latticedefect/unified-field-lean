import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec31.ThesisCh5.HeckeTable
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.2, §7.3.1c, §7.5.5: every particle's eight digits, through the one constraint matrix of chapter 6

Thesis chapter 7 (September text, `new-physics@df9e46f0c`, `thesis_final/07_mass_spectrum/chapter.md`); work list
`dag/plans/2026-12-31_thesis_ch7_lean_todo.md`, items 2, 27, 44–46, 51, 53–54, 61–62, 64, 76, 79–80, 84, 86–88, 90–91,
122, 173.

**Speculative.** The chapter reads `m/m_anchor = backbone + Σ c_k/240^k` as particle masses; that reading, and every PDG
match, is speculative. What is here is exact: the digit arrays the chapter prints and what the one matrix does to them.

## What is joined

The constraint system is the tree's `RH.AlphaDigits.cornerA` (chapter 6's `A`, `det A = −768`, `det_cornerA`): its rows
are the eight functionals of the generating function `g(x) = Σ_{k=1}^8 c_k x^k`, namely `g(1)`, `g(−1)`, `g′(1)`, `g′(−1)`,
`Re g(i)`, `Im g(i)` and the two mod-3 sums (`RH.AlphaDigits.corner`). Chapter 7 prints the digit arrays of the pion,
proton, Z, Higgs, muon and tau and (for the pion, proton, Z, Higgs) the constraint values; here each printed vector is the
image of its printed digits under `cornerA`, decided in the kernel. The neutron's digits are the proton's plus the printed
difference `Δ` (item 64); the α digits and their right-hand side are the tree's `digits`, `rhs`.

## Why things are

* **One matrix, every particle.** Because `det A ≠ 0` the digits are the unique solution of `A c = rhs`
  (`RH.AlphaDigits.digits_unique_rat` for α; the same argument for every vector here). The chapter's "the engine derives the
  digits" is this: the particle is its right-hand side, and the digits follow.
* **Frustration conservation is a statement about `g(1)`.** Writing `g(x) = a·x(1+x)^k + f(x)`, the backbone part has
  `g(1) = a·2^k`, so `f(1) = 0` is exactly `g(1) = a·2^k`. The coefficients of `x(1+x)^k` are `C(k, j)`; `bb a k` below is
  that vector, and each printed `f`-array is `c − bb a k` with sum `0`.
* **The triple link is three evaluations at `−1`.** `c_{α,8} = g_π(−1) = g_τ(−1) = −26 = −2N₊` (item 51).
* **The chapter's one misprint here** (item 91): §7.2.6 says `Re g_α(i) = −(52 − 7) = −45`; the α row of the matrix gives
  `Re g_α(i) = −145 = −(12² + 1)` (`alpha_constraints`, the tree's `rhs_eq`), as the chapter's own §7.2.14 table has it;
  `−45` is α's odd-index digit sum (`odd_sums`).
-/

namespace RH.ThesisCh7.Particles

open Matrix
open RH.AlphaDigits (cornerA corner digits rhs)

/-! ## The digit arrays the chapter prints -/

/-- The pion's digits (§7.2.9). -/
def pion : Fin 8 → ℤ := ![32, -51, -116, 20, 13, -69, 82, 85]
/-- The proton's digits (§7.2.9). -/
def proton : Fin 8 → ℤ := ![37, -86, -37, 37, 119, 55, -120, 35]
/-- The proton → neutron digit difference (§7.2.3, §7.2.9). -/
def Δnp : Fin 8 → ℤ := ![-113, 105, -18, 27, -134, 13, 235, 21]
/-- The neutron's digits: the proton's plus `Δnp`. -/
def neutron : Fin 8 → ℤ := proton + Δnp
/-- The Z boson's digits (§7.2.12). -/
def zBoson : Fin 8 → ℤ := ![45, -44, -27, 55, 111, 101, -51, -47]
/-- The Higgs digits (§7.2.12), in base 12 in the chapter; the functionals do not see the base. -/
def higgs : Fin 8 → ℤ := ![6, -1, -5, -2, -1, 4, -3, 3]
/-- The muon's digits in the lepton equation (§7.3.1c). -/
def muon : Fin 8 → ℤ := ![0, -1, -22, 35, 9, -85, -53, 116]
/-- The tau's digits in the lepton equation (§7.3.1c). -/
def tau : Fin 8 → ℤ := ![0, -21, -34, -49, 89, -103, -116, 86]

/-! ## The constraint values: `A c` -/

/-- **α** (item 90): `A c_α = (32, 122, 243, −625, −145, −147, 28, −125)`; `243 = 3⁵`, `−625 = −5⁴`, `−145 = −(12² + 1)`,
`−147 = −3·7²`, `28 = 4·7`, `−125 = −5³`. This is the tree's `digits_solve`. -/
theorem alpha_constraints : cornerA *ᵥ digits = ![32, 122, 243, -625, -145, -147, 28, -125] := by
  rw [RH.AlphaDigits.digits_solve, RH.AlphaDigits.rhs_eq]

/-- **The correction of §7.2.6** (item 91): `Re g_α(i) = −145`, not `−45`. -/
theorem alpha_re_gi : corner digits 4 = -145 ∧ corner digits 4 ≠ -45 := by
  rw [← RH.AlphaDigits.cornerA_mulVec, alpha_constraints]; decide

/-- **The pion** (item 53): `A c_π = (−4, −26, 567, 79, 225, 79, 134, 47)`. -/
theorem pion_constraints : cornerA *ᵥ pion = ![-4, -26, 567, 79, 225, 79, 134, 47] := by decide +kernel

/-- **The proton** (item 61): `A c_p = (40, 42, 267, −905, 103, 313, −46, 68)`. -/
theorem proton_constraints : cornerA *ᵥ proton = ![40, 42, 267, -905, 103, 313, -46, 68] := by decide +kernel

/-- **The neutron** (item 64): `A c_n = (176, 238, 1639, −661, 33, −151, 103, 60)`; the chapter prints `g_n(1) = 176`,
`g_n(−1) = 238`, `Im g_n(i) = −151 = −(144 + 7)`. -/
theorem neutron_constraints : cornerA *ᵥ neutron = ![176, 238, 1639, -661, 33, -151, 103, 60] := by decide +kernel

/-- **The Z** (item 79): `A c_Z = (143, −13, 524, −200, −49, 234, 49, 20)`. -/
theorem z_constraints : cornerA *ᵥ zBoson = ![143, -13, 524, -200, -49, 234, 49, 20] := by decide +kernel

/-- **The Higgs** (item 84): `A c_H = (1, 7, 3, −73, −2, 13, 1, 1)`, the triple `g(1) = mod-3₁ = mod-3₂ = 1`. -/
theorem higgs_constraints : cornerA *ᵥ higgs = ![1, 7, 3, -73, -2, 13, 1, 1] := by decide +kernel

/-- The muon's and tau's vectors (not printed by the chapter; their `g(1)`, `g(−1)` are). -/
theorem lepton_constraints :
    cornerA *ᵥ muon = ![-1, 131, 164, -948, 237, 84, -18, 124] ∧
      cornerA *ᵥ tau = ![-148, -26, -637, -301, 161, 239, -165, 154] := by
  constructor <;> decide +kernel

/-- **Uniqueness, for every particle**: since `det A = −768 ≠ 0`, a rational vector with the same constraint values is the
printed digit array. -/
theorem digits_forced (c : Fin 8 → ℤ) (x : Fin 8 → ℚ)
    (hx : cornerA.map (Int.cast : ℤ → ℚ) *ᵥ x = fun i => ((cornerA *ᵥ c) i : ℚ)) : x = fun i => (c i : ℚ) := by
  have hdet : (cornerA.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [RH.AlphaDigits.cornerA_map_det, RH.AlphaDigits.det_cornerA.1]; norm_num
  have hU : IsUnit (cornerA.map (Int.cast : ℤ → ℚ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  refine Matrix.mulVec_injective_iff_isUnit.2 hU ?_
  rw [hx]
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply]
  push_cast; rfl

/-! ## Frustration conservation (§7.2.7) -/

/-- The backbone mode `a·x(1 + x)^k`: its coefficient at `x^{j+1}` is `a·C(k, j)`. -/
def bb (a : ℤ) (k : ℕ) : Fin 8 → ℤ := fun j => a * (Nat.choose k j.val : ℤ)

def fAlpha : Fin 8 → ℤ := ![0, -7, 6, -18, -102, 112, 35, -26]
def fPion : Fin 8 → ℤ := ![34, -49, -116, 20, 13, -69, 82, 85]
def fProton : Fin 8 → ℤ := ![32, -101, -52, 32, 119, 55, -120, 35]
def fMuon : Fin 8 → ℤ := ![1, -1, -22, 35, 9, -85, -53, 116]
def fTau : Fin 8 → ℤ := ![37, 53, 3, -49, 89, -103, -116, 86]

/-- **The five printed `f`-arrays** (item 45) are the digits minus the backbone mode, with the chapter's `(a, k)`:
α `(1, 5)`, π `(−2, 1)`, p `(5, 3)`, μ `(−1, 0)`, τ `(−37, 2)`; each sums to zero. -/
theorem f_arrays :
    digits = bb 1 5 + fAlpha ∧ pion = bb (-2) 1 + fPion ∧ proton = bb 5 3 + fProton ∧
      muon = bb (-1) 0 + fMuon ∧ tau = bb (-37) 2 + fTau ∧
      ∑ j, fAlpha j = 0 ∧ ∑ j, fPion j = 0 ∧ ∑ j, fProton j = 0 ∧ ∑ j, fMuon j = 0 ∧ ∑ j, fTau j = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`f(1) = 0` as `g(1) = a·2^k`** (item 44), for the eight particles with digits here, and for the neutron with
`(a, k) = (22, 3)` and the Z, Higgs with `k = 0`: `32 = 2⁵`, `−4 = −2·2`, `40 = 5·2³`, `176 = 22·2³`, `143`, `1`,
`−1`, `−148 = −37·2²`. -/
theorem total_sums :
    ∑ j, digits j = 1 * 2 ^ 5 ∧ ∑ j, pion j = -2 * 2 ^ 1 ∧ ∑ j, proton j = 5 * 2 ^ 3 ∧
      ∑ j, neutron j = 22 * 2 ^ 3 ∧ ∑ j, zBoson j = 143 ∧ ∑ j, higgs j = 1 ∧ ∑ j, muon j = -1 ∧
      ∑ j, tau j = -37 * 2 ^ 2 ∧ ∑ j, (neutron - bb 22 3) j = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `σ₂(197) = Tr B₂(197)² = 53`, from the tree's tower table (`RH.ThesisCh5.HeckeTable.tower_walks`). -/
theorem sigma2_197 : (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 ^ 2).trace = 53 := by
  have h := RH.ThesisCh5.HeckeTable.tower_walks.1
  simp only [Prod.mk.injEq] at h
  exact h.2.1

/-- **The cross references in the arrays** (item 46): `σ₂(197) = Tr B₂(197)² = 53` (the tree's certificate) sits at
`f_{μ,7} = −53` and `f_{τ,2} = +53`; `Sb = 35` at `f_{α,7}`, `f_{μ,4}`, `f_{p,8}`; `2^S = 32 = g_α(1) = f_{p,1}`;
`c_{α,8} = −26 = g_π(−1)`; `6² + 1 = 37 = f_{τ,1}`. -/
theorem cross_references :
    (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 ^ 2).trace = 53 ∧ fMuon 6 = -53 ∧ fTau 1 = 53 ∧
      fAlpha 6 = 5 * 7 ∧ fMuon 3 = 5 * 7 ∧ fProton 7 = 5 * 7 ∧
      fProton 0 = 2 ^ 5 ∧ ∑ j, digits j = 2 ^ 5 ∧ digits 7 = corner pion 1 ∧ fTau 0 = 6 ^ 2 + 1 := by
  refine ⟨sigma2_197, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-! ## The triple link (§7.2.8) -/

/-- **`c_{α,8} = g_π(−1) = g_τ(−1) = −26 = −2N₊`** (item 51). -/
theorem triple_link : digits 7 = -26 ∧ corner pion 1 = -26 ∧ corner tau 1 = -26 ∧ (-26 : ℤ) = -2 * 13 := by
  refine ⟨by decide, ?_, ?_, by norm_num⟩
  · rw [← RH.AlphaDigits.cornerA_mulVec, pion_constraints]; decide
  · rw [← RH.AlphaDigits.cornerA_mulVec, lepton_constraints.2]; decide

/-! ## The light hadrons in full (§7.2.9) -/

/-- **The pion degeneracy** (item 54): `g′_π(−1) = Im g_π(i) = 79`; and the chapter's readings of its values as arithmetic:
`567 = 7·3⁴`, `79 = 72 + 7`, `225 = 15²`, `134 = 278 − 144`; digits `−51 = −3·17`, `−69 = −3·23`, `82 = 120 − 38`,
`85 = 5·17`, `−116 = −(120 − 4)`, `20 = 4·5`, `13 = 12 + 1`. -/
theorem pion_readings :
    corner pion 3 = corner pion 5 ∧ corner pion 3 = 79 ∧
      (567 : ℤ) = 7 * 3 ^ 4 ∧ (79 : ℤ) = 72 + 7 ∧ (225 : ℤ) = 15 ^ 2 ∧ (134 : ℤ) = 278 - 144 ∧
      pion 1 = -3 * 17 ∧ pion 5 = -3 * 23 ∧ pion 6 = 120 - 38 ∧ pion 7 = 5 * 17 ∧ pion 2 = -(120 - 4) ∧
      pion 3 = 4 * 5 ∧ pion 4 = 12 + 1 := by
  rw [← RH.AlphaDigits.cornerA_mulVec, pion_constraints]; decide

/-- **The proton** (items 61, 62): the `ℤ₃` pattern `c₁ = c₄ = −c₃ = 37 = 34 + 3`; `c_{p,8} = 35 = c_{α,7}`;
`−86 = −(120 − 34)`, `119 = 17·7`, `55 = F₁₀`, `−120 = −Σ mᵢ`; the values `42 = 7·6`, `267 = 3·89`, `−905 = −(30² + 5)`,
`103 = 120 − 17`, `313 = 2·12·13 + 1`, `−46 = −(50 − 4)`, `68 = 2·34`. -/
theorem proton_readings :
    proton 0 = proton 3 ∧ proton 3 = -proton 2 ∧ proton 0 = 34 + 3 ∧ proton 7 = digits 6 ∧ proton 1 = -(120 - 34) ∧
      proton 4 = 17 * 7 ∧ proton 5 = Nat.fib 10 ∧ proton 6 = -120 ∧
      (42 : ℤ) = 7 * 6 ∧ (267 : ℤ) = 3 * 89 ∧ (-905 : ℤ) = -(30 ^ 2 + 5) ∧ (103 : ℤ) = 120 - 17 ∧
      (313 : ℤ) = 2 * 12 * 13 + 1 ∧ (-46 : ℤ) = -(50 - 4) ∧ (68 : ℤ) = 2 * 34 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **The neutron** (items 27, 64): `Δ` sums to `136 = 8·17`; `−113 = −c_{α,6}`; `Im g_n(i) = −(12² + 7)`, the mirror of
`12² − 7 = 137`; `g_n(1) = 176 = 248 − 12·6` and `40 + 176 = 216 = 6³`. -/
theorem neutron_readings :
    ∑ j, Δnp j = 8 * 17 ∧ Δnp 0 = -digits 5 ∧ corner neutron 5 = -(12 ^ 2 + 7) ∧ corner neutron 0 = 248 - 12 * 6 ∧
      corner proton 0 + corner neutron 0 = 6 ^ 3 := by
  simp only [← RH.AlphaDigits.cornerA_mulVec, neutron_constraints, proton_constraints]; decide

/-! ## The master table and the bosons (§7.2.11, §7.2.12) -/

/-- **The master table's α, Z and Higgs entries** (item 76): `g_α(−1) = 122 = 137 − 15`, `Im g_α(i) = −3·7²`;
`g_Z(−1) = −13`, `Im g_Z(i) = 234 = 18·13`; `g_H(−1) = 7`, `Im g_H(i) = 13`. -/
theorem master_entries :
    corner digits 1 = 137 - 15 ∧ corner digits 5 = -3 * 7 ^ 2 ∧ corner zBoson 1 = -13 ∧ corner zBoson 5 = 18 * 13 ∧
      corner higgs 1 = 7 ∧ corner higgs 5 = 13 := by
  simp only [← RH.AlphaDigits.cornerA_mulVec, alpha_constraints, z_constraints, higgs_constraints]; decide

/-- **The Z** (items 79, 80): odd-index digit sum `78 = dim E₆`, even-index `65 = 5·13`; `524 = 2·262`, `−200 = −8·5²`,
`45 = 52 − 7`, `−44 = −4·11`, `−27 = −3³`, `111 = 3·37`, `101 = 120 − 19`, `−47 = −L₈`; `143 = 12² − 1`. -/
theorem z_readings :
    zBoson 0 + zBoson 2 + zBoson 4 + zBoson 6 = 78 ∧ zBoson 1 + zBoson 3 + zBoson 5 + zBoson 7 = 5 * 13 ∧
      corner zBoson 2 = 2 * 262 ∧ corner zBoson 3 = -8 * 5 ^ 2 ∧ corner zBoson 0 = 12 ^ 2 - 1 ∧
      zBoson 0 = 52 - 7 ∧ zBoson 1 = -4 * 11 ∧ zBoson 2 = -3 ^ 3 ∧ zBoson 4 = 3 * 37 ∧ zBoson 5 = 120 - 19 ∧
      zBoson 7 = -(lucas 8 : ℤ) := by
  simp only [← RH.AlphaDigits.cornerA_mulVec, z_constraints]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  rw [show (lucas 8 : ℤ) = 47 by decide]; decide

/-- **The Higgs digits** use only `[−6, 6]`: `(6, −1, −5, −2, −1, 4, −3, 3)`. -/
theorem higgs_digits_small : ∀ j, -6 ≤ higgs j ∧ higgs j ≤ 6 := by decide

/-! ## The vacuum-digit fine structure (§7.2.13) -/

/-- **Sign rules** (item 86): `c₁ > 0`, `c₂ < 0` for α, π, p, n, Z, H; at positions 3–5 α's signs are opposite to the
pion's, the proton's and the Z's wherever both are nonzero. -/
theorem sign_rules :
    (0 < digits 0 ∧ 0 < pion 0 ∧ 0 < proton 0 ∧ 0 < zBoson 0 ∧ 0 < higgs 0) ∧
      (digits 1 < 0 ∧ pion 1 < 0 ∧ proton 1 < 0 ∧ neutron 1 > 0 ∧ zBoson 1 < 0 ∧ higgs 1 < 0) ∧
      (∀ j : Fin 8, 2 ≤ j.val → j.val ≤ 4 → digits j * pion j < 0 ∧ digits j * proton j < 0 ∧ digits j * zBoson j < 0) := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Shared digits at framework offsets** (item 87): `35 = c_{α,7} = c_{p,8}` (offset 1); `−51 = c_{π,2} = c_{Z,7}`
(offset 5); `55 = c_{p,6} = c_{Z,4}` (offset −2). -/
theorem shared_digits : digits 6 = proton 7 ∧ pion 1 = zBoson 6 ∧ proton 5 = zBoson 3 := by decide

/-- **Odd-index and group sums** (item 88): odd-index `α −45`, `π 11`, `p −1`, `Z 78`; group I (`c₁…c₄`) `α 7`,
`p −49`, `Z 29`; proton group II `89 = F₁₁`. -/
theorem odd_sums :
    digits 0 + digits 2 + digits 4 + digits 6 = -45 ∧ pion 0 + pion 2 + pion 4 + pion 6 = 11 ∧
      proton 0 + proton 2 + proton 4 + proton 6 = -1 ∧ zBoson 0 + zBoson 2 + zBoson 4 + zBoson 6 = 78 ∧
      digits 0 + digits 1 + digits 2 + digits 3 = 7 ∧ proton 0 + proton 1 + proton 2 + proton 3 = -7 ^ 2 ∧
      zBoson 0 + zBoson 1 + zBoson 2 + zBoson 3 = 29 ∧ proton 4 + proton 5 + proton 6 + proton 7 = Nat.fib 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## The lepton digits (§7.3.1c) and the g-2 digits (§7.5.5) -/

/-- **The lepton equation's digits are the `f`-arrays plus the backbone mode** (item 122), with sums `−1` and `−148`. -/
theorem lepton_digits :
    muon = bb (-1) 0 + fMuon ∧ tau = bb (-37) 2 + fTau ∧ ∑ j, muon j = -1 ∧ ∑ j, tau j = -148 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The electron's g-2 digits (§7.5.5). -/
def eG2 : Fin 8 → ℤ := ![-53, 97, 60, 87, 52, 14, -45, 94]
/-- The muon's g-2 digits (§7.5.5). -/
def muG2 : Fin 8 → ℤ := ![134, -85, 19, 6, 59, 90, -70, 9]

/-- **The g-2 digits' leading entries** (item 173): `−53 = −σ₂(197)`, `134 = σ₄(167) − 144`, the pion's first mod-3
value; `52 = dim F₄`, `14 = dim G₂` in the electron's array; and `−134 = Δnp 4`, the neutron shift's fifth entry. -/
theorem g2_leading :
    eG2 0 = -(RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 ^ 2).trace ∧ muG2 0 = RH.AlphaDigits.sigma 4 - 144 ∧
      muG2 0 = corner pion 6 ∧ eG2 4 = 52 ∧ eG2 5 = 14 ∧ Δnp 4 = -muG2 0 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · rw [sigma2_197]; decide
  · rw [RH.AlphaDigits.sigma_values.2.2.2.2.1]; decide
  · rw [← RH.AlphaDigits.cornerA_mulVec, pion_constraints]; decide

end RH.ThesisCh7.Particles
