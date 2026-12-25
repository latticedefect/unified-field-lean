import Vendor.Whole.Dec24.WittSixteen.ThetaEight
import Vendor.Whole.Dec24.WittSixteen.RealRoots
import Vendor.Nov03.FoldOrbits

/-!
# D2: the Epstein zeta of every even unimodular lattice of rank 8 or 16 is the rung function

`dag/plans/2026-12-25_big_picture.md` §5 D2: `Z_L(s) = c_n 2^(−s) rungM n s` at ranks 8 and 16.

**Used by name.**
* `RH.WittSixteen.rLR_eight` (`Vendor/Whole/Dec24/WittSixteen/ThetaEight.lean`): for an even unimodular `L ⊂ ℝ⁸` (form
  `½ x · y`: `x · x ∈ 4ℤ`, self-dual for `½ x · y`) and `m ≥ 1`, `#{x ∈ L : x · x = 4m} = 240 σ₃(m)`.
* `RH.WittSixteen.rLR_sixteen` (`Vendor/Whole/Dec24/WittSixteen/RealRoots.lean`): the same at rank 16 with `480 σ₇(m)`.
  Both are Hecke's theorem on the lattice's theta series (the Sphere-Packing corpus's modularity, `E₄`, `E₄² = E₈`).
* `RH.FoldOrbits.rungM D w = ζ(w) ζ(w − D/2 + 1)` (`Definitions/Def_RH_Triangle_FoldOrbits.lean`) and
  `RH.FoldOrbits.rungM_eq_LSeries_sigma_vendored` (`Vendor/Nov03/FoldOrbits.lean`): `rungM (2k) w = Σ σ_{k−1}(n) n^{−w}` for
  `Re w > k`.

**New here.**
* `epstein L s = Σ_{m ≥ 1} #{x ∈ L : x · x = 4m} · (2m)^{−s}`: the Epstein zeta `Σ_{x ≠ 0} Q(x)^{−s}` of `L` for the form
  `Q(x) = ½ x · x` (so `Q = 2m` on the shell `m`), written with its terms grouped by shells.
* **`epstein_eight`**: for every even unimodular `L` of rank 8 and `Re s > 4`, `Z_L(s) = 240 · 2^{−s} · rungM 8 s`.
* **`epstein_sixteen`**: for every even unimodular `L` of rank 16 and `Re s > 8`, `Z_L(s) = 480 · 2^{−s} · rungM 16 s`.
  So `c₈ = 240`, `c₁₆ = 480`, the kissing numbers of `E₈` and of `E₈ ⊕ E₈`, `D₁₆⁺`.

**How the statements differ from the map's line, and the triviality check.**
* The definition groups the vectors of `L` by shells: `epstein` is the shell series, not the sum over vectors. That the two
  agree (a rearrangement of a series of positive terms) is not proved here. The shell series is the standard Dirichlet
  series of the theta function's coefficients, and it is the object the rung function is compared with.
* The identity holds where the series converges (`Re s > n/2`). The map adds "so `RungDefinite 8` and `16` are statements about
  every such lattice"; `RungDefinite D` speaks of the line `Re w = D/4`, inside the strip, where `epstein` as a `tsum` is not the
  analytic continuation. That consequence needs the continuation of `Z_L`, which is not written; it is not claimed.
* Not by construction: `epstein` is defined from the lattice's vectors, `rungM` from `ζ`, and the bridge is Hecke's theorem on
  the theta series (`rLR_eight`, `rLR_sixteen`), proved in the tree from the lattice; nothing is fitted. The Leech lock of
  the same item (`Z_i = Z_Λ + 24 h_i L(Δ)` at each Niemeier class) is not here: summing `RH.PlaneJoins.lattice_count` shell by
  shell needs the summability of `Σ τ(m)(2m)^{−s}`, not in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.Rest

open Complex

/-- The Epstein zeta of `L ⊂ ℝⁿ` for the form `½ x · x`, with its terms grouped by shells:
`Σ_{m ≥ 1} #{x ∈ L : x · x = 4m} (2m)^{−s}`. -/
def epstein {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) (s : ℂ) : ℂ :=
  ∑' m : ℕ, if m = 0 then 0 else
    (Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} : ℂ) / ((2 * m : ℕ) : ℂ) ^ s

/-- The shell series of a lattice whose shells are `c σ_{k}(m)`, as `c 2^{−s}` times the `L`-series of `σ_k`. -/
theorem epstein_of_shells {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) (c k : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} = c * ArithmeticFunction.sigma k m) (s : ℂ) :
    epstein L s = c * (2 : ℂ) ^ (-s) * LSeries (fun m : ℕ => ((ArithmeticFunction.sigma k m : ℕ) : ℂ)) s := by
  unfold epstein LSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [LSeries.term]
  split_ifs with hm
  · simp
  · rw [h m (Nat.one_le_iff_ne_zero.mpr hm), Nat.cast_mul, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
    push_cast
    have h2 : (2 : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => two_ne_zero h.1
    have hm' : ((m : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hm (by exact_mod_cast h.1)
    field_simp

/-- **D2 at rank 8.** For every even unimodular lattice `L` of `ℝ⁸` (form `½ x · y`) and `Re s > 4`:
`Z_L(s) = 240 · 2^{−s} · rungM 8 s`, with `rungM 8 s = ζ(s) ζ(s − 3)`. -/
theorem epstein_eight {L : AddSubgroup (Fin 8 → ℝ)} (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) {s : ℂ} (hs : 4 < s.re) :
    epstein L s = 240 * (2 : ℂ) ^ (-s) * RH.FoldOrbits.rungM 8 s := by
  rw [epstein_of_shells L 240 3 (fun m hm => RH.WittSixteen.rLR_eight heven hdual m hm) s]
  have h := RH.FoldOrbits.rungM_eq_LSeries_sigma_vendored 4 (by norm_num) (w := s) (by exact_mod_cast hs)
  norm_num at h
  rw [h]
  push_cast
  ring

/-- **D2 at rank 16.** For every even unimodular lattice `L` of `ℝ¹⁶` and `Re s > 8`:
`Z_L(s) = 480 · 2^{−s} · rungM 16 s`, with `rungM 16 s = ζ(s) ζ(s − 7)`. The same for `E₈ ⊕ E₈` and `D₁₆⁺`. -/
theorem epstein_sixteen {L : AddSubgroup (Fin 16 → ℝ)} (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) {s : ℂ} (hs : 8 < s.re) :
    epstein L s = 480 * (2 : ℂ) ^ (-s) * RH.FoldOrbits.rungM 16 s := by
  rw [epstein_of_shells L 480 7 (fun m hm => RH.WittSixteen.rLR_sixteen heven hdual m hm) s]
  have h := RH.FoldOrbits.rungM_eq_LSeries_sigma_vendored 8 (by norm_num) (w := s) (by exact_mod_cast hs)
  norm_num at h
  rw [h]
  push_cast
  ring

end RH.InputJoins.Rest

#print axioms RH.InputJoins.Rest.epstein_of_shells
#print axioms RH.InputJoins.Rest.epstein_eight
#print axioms RH.InputJoins.Rest.epstein_sixteen
#print axioms RH.WittSixteen.rLR_eight
#print axioms RH.WittSixteen.rLR_sixteen
#print axioms RH.FoldOrbits.rungM_eq_LSeries_sigma_vendored
