import Vendor.Whole.Dec23.CubeGlue.ColourCube

/-!
# 2D SU(N) lattice Yang–Mills on every closed surface, for weights in the span of a colour family

`F : ι → RH.ColourGlue.Flux N` is a family of pairwise inequivalent colour fluxes (`RH.ColourGlue.Family`) and `c : ι → ℂ`
its coefficients; the plaquette weight is `w(U) = ∑ₐ cₐ χₐ(U)` (`colourWeight`). On product Haar measure `sunHaar N`:

* `colourDisc F c n`: `n + 1` plaquettes, each glued to the last along one link, as a function of the boundary holonomy.
* `colourSurface F c g n`: `g` handles glued on, each with two new links and holonomy `a b a⁻¹ b⁻¹`;
  `colourGenusZ F c g n`: the closed surface, the loop closed on `1`.

Proved:

* `glue_sum`: two character sums of the family glued along a loop multiply their coefficients and divide by the dimension
  (Schur's orthogonality `RH.ColourGlue.glue_link`).
* `junction`: `∫ χ(g A g⁻¹ B) dg = χ(A) χ(B)/dim` for every flux (from `RH.ColourGlue.entry_same`); **`handle`**:
  `∫∫ χ(a b a⁻¹ b⁻¹ W) = χ(W)/dim²`.
* **`colourDisc_eq`**: `colourDisc F c n W = ∑ₐ cₐ^{n+1}/dₐⁿ χₐ(W)`; **`colourSurface_eq`**: with `g` handles the
  denominator is `dₐ^{n+2g}`.
* **`colour_surface_glue`**: surfaces of genus `g` and `h` glued along their loops are the surface of genus `g + h`.
* **`colourGenusZ_eq`**: `Z = ∑ₐ dₐ^{2−2g} (cₐ/dₐ)^{n+1}`, Migdal's sum in genus `g` for `SU(N)`.
* `colourSurface_centre`: closed on a power `zᵗ` of the centre, the flux of `N`-ality `nₐ` picks up `e^{2πi nₐ t/N}`
  ('t Hooft flux of `SU(N)`).
* `colours_genusZ`: for `SU(3)` and the family `1, 3, 3̄` of `RH.ColourGlue.colours`,
  `Z = c₀^{n+1} + 3^{2−2g}((c₁/3)^{n+1} + (c₂/3)^{n+1})`.

Why it is here: `RH.YangMillsTheta.GenusGlue` glues surfaces for SU(2) only, and `RH.ColourGlue` (Dec23) glues colour flux
through the cubes of the 4D lattice only. This is the colour gluing on the 2D surfaces, for every `N`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeCoupling

open MeasureTheory StatementsV3 RH.ColourGlue
open RH.ColourGlue.Flux

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Schur's junction and the handle for a colour flux -/

theorem char_conj_entries (r : Flux N) (g A B : SUN N) :
    r.char (g * A * (g⁻¹ * B)) =
      ∑ i, ∑ j, ∑ m, ∑ n, r.rep A m j * r.rep B n i * (r.rep g i m * r.rep g⁻¹ j n) := by
  rw [char_mul_entries]
  simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

theorem integral_conj (r : Flux N) (A B : SUN N) :
    ∫ g, r.char (g * A * g⁻¹ * B) ∂sunHaar N =
      ∑ i, ∑ j, ∑ m, ∑ n, r.rep A m j * r.rep B n i * ∫ g, r.rep g i m * r.rep g⁻¹ j n ∂sunHaar N := by
  have hc : ∀ i j m n, Continuous fun g : SUN N => r.rep A m j * r.rep B n i * (r.rep g i m * r.rep g⁻¹ j n) :=
    fun i j m n => continuous_const.mul (continuous_pair r r i m j n)
  have e : ∀ g : SUN N, g * A * g⁻¹ * B = g * A * (g⁻¹ * B) := fun g => by simp only [mul_assoc]
  simp only [e, char_conj_entries]
  rw [integral_finsetSum _ fun i _ => integrable_haar (continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => hc i j m n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_haar (continuous_finsetSum _ fun m _ =>
    continuous_finsetSum _ fun n _ => hc i j m n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun m _ => integrable_haar (continuous_finsetSum _ fun n _ => hc i j m n)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun n _ => integrable_haar (hc i j m n)]
  exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _

/-- **Schur's junction for a colour flux**: `∫ χ(g A g⁻¹ B) dg = χ(A) χ(B)/dim`. -/
theorem junction (r : Flux N) (A B : SUN N) :
    ∫ g, r.char (g * A * g⁻¹ * B) ∂sunHaar N = r.char A * r.char B / r.dim := by
  rw [integral_conj]
  simp only [entry_same, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Flux.char, Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **A handle divides a colour flux by the square of its dimension**: `∫∫ χ(a b a⁻¹ b⁻¹ W) = χ(W)/dim²`. -/
theorem handle (r : Flux N) (W : SUN N) :
    ∫ p : SUN N × SUN N, r.char (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) ∂(sunHaar N).prod (sunHaar N) =
      r.char W / (r.dim : ℂ) ^ 2 := by
  have hc : Continuous fun p : SUN N × SUN N => r.char (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) :=
    r.continuous_char.comp ((((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul
      continuous_snd.inv).mul continuous_const)
  rw [integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h : ∀ b : SUN N, ∫ a, r.char (a * b * a⁻¹ * b⁻¹ * W) ∂sunHaar N =
      1 / (r.dim : ℂ) * (r.char b * r.char (b⁻¹ * W)) := fun b => by
    simp only [mul_assoc _ b⁻¹ W]
    rw [junction]
    ring
  simp only [h]
  rw [integral_const_mul]
  have hg := glue_same r 1 W
  simp only [mul_one] at hg
  rw [hg]
  have := r.dim_ne
  field_simp

/-! ## Gluing character sums of a family -/

/-- **Two character sums of a family glue along a loop**: `∫ (∑ₐ dₐ χₐ(U)) (∑_b e_b χ_b(U⁻¹ W)) dU = ∑ₐ dₐ eₐ/dimₐ χₐ(W)`. -/
theorem glue_sum {F : ι → Flux N} (hF : Family F) (d e : ι → ℂ) (W : SUN N) :
    ∫ U, (∑ a, d a * (F a).char U) * (∑ b, e b * (F b).char (U⁻¹ * W)) ∂sunHaar N =
      ∑ a, d a * e a / (F a).dim * (F a).char W := by
  have hc : ∀ a b, Continuous fun U : SUN N => d a * (F a).char U * (e b * (F b).char (U⁻¹ * W)) := fun a b =>
    (continuous_const.mul (F a).continuous_char).mul
      (continuous_const.mul ((F b).continuous_char.comp (continuous_inv.mul continuous_const)))
  have h : ∀ a b, ∫ U, d a * (F a).char U * (e b * (F b).char (U⁻¹ * W)) ∂sunHaar N =
      if a = b then d b * e b / (F b).dim * (F b).char W else 0 := fun a b => by
    have hl := glue_link hF a b 1 W
    simp only [mul_one] at hl
    have e1 : ∫ U, d a * (F a).char U * (e b * (F b).char (U⁻¹ * W)) ∂sunHaar N =
        d a * e b * ∫ U, (F a).char U * (F b).char (U⁻¹ * W) ∂sunHaar N := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun U => by ring)
    rw [e1, hl]
    split_ifs with hab
    · subst hab; ring
    · ring
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun b _ => integrable_haar (continuous_finsetSum _ fun a _ => hc a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => integrable_haar (hc a b)]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ## Surfaces -/

/-- The plaquette weight `∑ₐ cₐ χₐ(U)`. -/
def colourWeight (F : ι → Flux N) (c : ι → ℂ) (U : SUN N) : ℂ := ∑ a, c a * (F a).char U

/-- A disc of `n + 1` plaquettes with weight `colourWeight F c`, each glued to the last along one link. -/
def colourDisc (F : ι → Flux N) (c : ι → ℂ) : ℕ → SUN N → ℂ
  | 0 => colourWeight F c
  | n + 1 => fun W => ∫ U, colourDisc F c n U * colourWeight F c (U⁻¹ * W) ∂sunHaar N

/-- A surface of genus `g` with `n + 1` plaquettes and one boundary loop. -/
def colourSurface (F : ι → Flux N) (c : ι → ℂ) : ℕ → ℕ → SUN N → ℂ
  | 0, n => colourDisc F c n
  | g + 1, n => fun W =>
      ∫ p : SUN N × SUN N, colourSurface F c g n (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) ∂(sunHaar N).prod (sunHaar N)

/-- The partition function of the closed surface of genus `g` with `n + 1` plaquettes. -/
def colourGenusZ (F : ι → Flux N) (c : ι → ℂ) (g n : ℕ) : ℂ := colourSurface F c g n 1

variable {F : ι → Flux N}

/-- **The disc**: `colourDisc F c n W = ∑ₐ cₐ^{n+1}/dₐⁿ χₐ(W)`. -/
theorem colourDisc_eq (hF : Family F) (c : ι → ℂ) :
    ∀ (n : ℕ) (W : SUN N), colourDisc F c n W = ∑ a, c a ^ (n + 1) / ((F a).dim : ℂ) ^ n * (F a).char W
  | 0, W => by simp [colourDisc, colourWeight]
  | n + 1, W => by
    have ih := colourDisc_eq hF c n
    show ∫ U, colourDisc F c n U * colourWeight F c (U⁻¹ * W) ∂sunHaar N = _
    simp only [ih, colourWeight]
    rw [glue_sum hF]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := (F a).dim_ne
    field_simp
    ring

/-- **The surface of genus `g`**: `colourSurface F c g n W = ∑ₐ cₐ^{n+1}/dₐ^{n+2g} χₐ(W)`. -/
theorem colourSurface_eq (hF : Family F) (c : ι → ℂ) (n : ℕ) :
    ∀ (g : ℕ) (W : SUN N), colourSurface F c g n W = ∑ a, c a ^ (n + 1) / ((F a).dim : ℂ) ^ (n + 2 * g) * (F a).char W
  | 0, W => by
    show colourDisc F c n W = _
    simpa using colourDisc_eq hF c n W
  | g + 1, W => by
    have ih := colourSurface_eq hF c n g
    show ∫ p : SUN N × SUN N, colourSurface F c g n (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) ∂(sunHaar N).prod (sunHaar N) = _
    have hc : ∀ a, Continuous fun p : SUN N × SUN N =>
        c a ^ (n + 1) / ((F a).dim : ℂ) ^ (n + 2 * g) * (F a).char (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) := fun a =>
      continuous_const.mul ((F a).continuous_char.comp ((((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul
        continuous_snd.inv).mul continuous_const))
    simp only [ih]
    rw [integral_finsetSum _ fun a _ => (hc a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, handle]
    have := (F a).dim_ne
    field_simp
    ring

/-- **Surfaces glue**: genus `g` and genus `h` along their loops give genus `g + h`, and the plaquettes add. -/
theorem colour_surface_glue (hF : Family F) (c : ι → ℂ) (g h n m : ℕ) (W : SUN N) :
    ∫ U, colourSurface F c g n U * colourSurface F c h m (U⁻¹ * W) ∂sunHaar N = colourSurface F c (g + h) (n + m + 1) W := by
  simp only [colourSurface_eq hF c]
  rw [glue_sum hF]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := (F a).dim_ne
  field_simp
  ring

/-- **Migdal's sum in genus `g` for `SU(N)`**: `Z = ∑ₐ dₐ^{2−2g} (cₐ/dₐ)^{n+1}`. -/
theorem colourGenusZ_eq (hF : Family F) (c : ι → ℂ) (g n : ℕ) :
    colourGenusZ F c g n = ∑ a, ((F a).dim : ℂ) ^ (2 - 2 * (g : ℤ)) * (c a / (F a).dim) ^ (n + 1) := by
  rw [colourGenusZ, colourSurface_eq hF c]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := (F a).dim_ne
  rw [char_one, zpow_sub₀ this, zpow_ofNat, zpow_mul, zpow_ofNat, zpow_natCast, div_pow, pow_add, ← pow_mul]
  field_simp
  ring

/-! ## 't Hooft flux of `SU(N)` -/

theorem char_centre_pow [NeZero N] {r : Flux N} {k : ℕ} (h : Nality r k) :
    ∀ t : ℕ, r.char (centre N ^ t) = root N ^ (k * t) * r.dim
  | 0 => by rw [pow_zero, char_one, mul_zero, pow_zero, one_mul]
  | t + 1 => by
    rw [pow_succ', char_centre h, char_centre_pow h t, mul_add, mul_one, pow_add]
    ring

/-- **The closed surface with `t` units of centre flux**: closed on `zᵗ`, `z = e^{2πi/N}·1`, the flux of `N`-ality `kₐ`
carries the phase `e^{2πi kₐ t/N}`. -/
theorem colourSurface_centre [NeZero N] (hF : Family F) (c : ι → ℂ) (k : ι → ℕ) (hk : ∀ a, Nality (F a) (k a))
    (g n t : ℕ) :
    colourSurface F c g n (centre N ^ t) =
      ∑ a, root N ^ (k a * t) * (((F a).dim : ℂ) ^ (2 - 2 * (g : ℤ)) * (c a / (F a).dim) ^ (n + 1)) := by
  rw [colourSurface_eq hF c]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := (F a).dim_ne
  rw [char_centre_pow (hk a), zpow_sub₀ this, zpow_ofNat, zpow_mul, zpow_ofNat, zpow_natCast, div_pow, pow_add, ← pow_mul]
  field_simp
  ring

/-! ## SU(3) with colour, anticolour and the vacuum -/

theorem colours_family : Family colours := fun a b h => colours_apart a b h

/-- **2D SU(3) on the closed surface of genus `g`** with the weight `c₀ + c₁ χ₃ + c₂ χ_{3̄}`:
`Z = c₀^{n+1} + 3^{2−2g}((c₁/3)^{n+1} + (c₂/3)^{n+1})`. -/
theorem colours_genusZ (c : Fin 3 → ℂ) (g n : ℕ) :
    colourGenusZ colours c g n =
      c 0 ^ (n + 1) + (3 : ℂ) ^ (2 - 2 * (g : ℤ)) * ((c 1 / 3) ^ (n + 1) + (c 2 / 3) ^ (n + 1)) := by
  rw [colourGenusZ_eq colours_family, Fin.sum_univ_three]
  have h0 : (colours 0).dim = 1 := rfl
  have h1 : (colours 1).dim = 3 := rfl
  have h2 : (colours 2).dim = 3 := rfl
  rw [h0, h1, h2]
  push_cast
  rw [one_zpow, one_mul, div_one]
  ring

end RH.HeckeCoupling
