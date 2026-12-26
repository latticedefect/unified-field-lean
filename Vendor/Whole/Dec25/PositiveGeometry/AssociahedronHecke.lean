import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Vendor.Whole.Dec25.VortexJoins.FrobeniusMass
import Vendor.Whole.Nov17.YmGapNewer.LadderGap
import Vendor.Whole.Nov17.ThesisFinalLean.Framework.Substrate.SpinlessBootstrap
import Mathlib.Combinatorics.Enumerative.Schroder
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The faces of the associahedron count the Hecke gap

Tom, 2026-12-25: "can we pull nima's work the amplituedron and cosmohedron and look at the math and see how it goes on lean".

The associahedron is the polytope of tree scattering for `Tr φ³` (Arkani-Hamed, Bai, He, Yan, arXiv:1711.09102). Its faces are
the dissections of a polygon by non-crossing diagonals, that is the plane trees (Ardila-Mantilla, Arkani-Hamed, Figueiredo, Vazão,
"Combinatorics of the cosmohedron", arXiv:2603.03425, §2.2), and the dissections other than the trivial one are the facets of the
cosmohedron (same paper, §5).

**What is here.**
* `Dis`: a dissected polygon with a marked base side: a single side, or a cell on the base with at least two further sides, each of
  them carrying a dissected polygon. `Dis.sides` counts the sides other than the base, `Dis.cells` the cells, `Dis.dim` the sum over
  the cells of (number of sides − 3), the dimension of the face. `dim_add_cells`: `dim + cells + 1 = sides`.
  `faces n` is the finite set of those with `n + 1` sides besides the base (`mem_faces`): the faces of the associahedron of the
  `(n + 2)`-gon.
* **`faces_weight_eq_moment`**: for every real `q ≥ 0` and every `n`,
  `Σ_F (q − 1)^{dim F} = ∫₀^π (q + 1 − 2√q cos θ)^n (2/π) sin²θ dθ`, the sum over the faces of the associahedron of the `(n + 3)`-gon.
  The integrand is the tree's `LadderGap.rotEnergy q θ`: the vacuum eigenvalue `q + 1` of a Hecke step minus the eigenvalue
  `2√q cos θ` of matter. The measure is the tree's `RH.HeckeAngleLaw.haar`, Haar's class density of `SU(2)`, Sato–Tate.
* `tori_eq_moment`: over a finite field `K` the left side counts the points of the disjoint union, over the faces `F`, of the tori
  `(Kˣ)^{dim F}`. (That union is the orbit decomposition of the toric variety of the associahedron; the variety is not built here.)
* `faces_weight_bounds`: the sum lies between `(√q − 1)^{2n}` and `(√q + 1)^{2n}`.
* `point_count_eq_rotEnergy`: for an elliptic curve over a finite field inside Hasse's bound the number of its points is
  `rotEnergy q θ` at its Frobenius angle; `point_count_congruent` is `y² = x³ − x`, with no hypothesis.
* `card_rests_eq_largeSchroder`, `faces_card_eq_moment`: at `q = 2` every face has weight one, so the number of dissections, a
  Schröder number of Mathlib, is the moment of `3 − 2√2 cos θ`.
* `radius_eq_gap_iff`: the question left open by the thesis script `137b_cosmohedron_audit.sage` (2026-06-13), whether the equality
  "convergence radius of the dissections `(√2 + 1)^{−2}` = gap `(√2 − 1)²`" holds at a general `q`. With the weight `q − 1` the two
  edges are `(√q ± 1)²` at every `q` (`discriminant_edges`), and `(√q + 1)^{−2} = (√q − 1)²` exactly at `q = 2`
  (the tree's `ramanujan_interval_inversion`).

**How the proof goes.** Each side of a cell after the first is kept as it is or merged, which gives `R_{j+1} = q D_{j+1}`
(`genR_succ`) and the quadratic equation `W = 1 + (q + 1) x W + q x² W²` (`W_eq`). On the other side multiplication by `rotEnergy`
is tridiagonal on the characters `χ_k`, and `W (−√q x W)^k` solves the same recursion (`coeff_B`).

**What is classical.** That the `h`-vector of the associahedron is the Narayana numbers, and that the Narayana polynomials are
the moments of a shifted semicircle, are both known. The join with the Hecke step is what is written here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PositiveGeometry

open Finset Real RH.BoostRotation RH.HeckeAngleLaw
open LadderGap (rotEnergy)

/-! ## 1. Dissected polygons -/

mutual
/-- A dissected polygon with a marked base side: a single side, or a cell on the base with at least two further sides. -/
inductive Dis : Type
  | side : Dis
  | cell : Dis → Rest → Dis
/-- The sides of a cell after the base and the first one, each carrying a dissected polygon: at least one. -/
inductive Rest : Type
  | last : Dis → Rest
  | more : Dis → Rest → Rest
end

deriving instance DecidableEq for Dis, Rest

mutual
/-- The number of sides of the polygon other than the base. -/
def Dis.sides : Dis → ℕ
  | .side => 1
  | .cell a r => a.sides + r.sides
/-- The number of sides of the polygon carried by the remaining sides of a cell. -/
def Rest.sides : Rest → ℕ
  | .last a => a.sides
  | .more a r => a.sides + r.sides
end

mutual
/-- The dimension of the face: the sum over the cells of (number of sides − 3). -/
def Dis.dim : Dis → ℕ
  | .side => 0
  | .cell a r => a.dim + r.dim
/-- Every side of a cell beyond the third adds one. -/
def Rest.dim : Rest → ℕ
  | .last a => a.dim
  | .more a r => a.dim + r.dim + 1
end

mutual
/-- The number of cells. -/
def Dis.cells : Dis → ℕ
  | .side => 0
  | .cell a r => a.cells + r.cells + 1
/-- The number of cells carried by the remaining sides. -/
def Rest.cells : Rest → ℕ
  | .last a => a.cells
  | .more a r => a.cells + r.cells
end

mutual
/-- `dim + cells + 1 = sides`: a dissection of the `(n + 2)`-gon with `d` diagonals is a face of dimension `n − 1 − d`. -/
theorem Dis.dim_add_cells : ∀ F : Dis, F.dim + F.cells + 1 = F.sides
  | .side => rfl
  | .cell a r => by
    have h1 := a.dim_add_cells
    have h2 := r.dim_add_cells
    simp only [Dis.dim, Dis.cells, Dis.sides]
    omega
theorem Rest.dim_add_cells : ∀ R : Rest, R.dim + R.cells + 1 = R.sides
  | .last a => by
    have h1 := a.dim_add_cells
    simp only [Rest.dim, Rest.cells, Rest.sides]
    omega
  | .more a r => by
    have h1 := a.dim_add_cells
    have h2 := r.dim_add_cells
    simp only [Rest.dim, Rest.cells, Rest.sides]
    omega
end

theorem Dis.sides_pos (F : Dis) : 1 ≤ F.sides := by have := F.dim_add_cells; omega

theorem Rest.sides_pos (R : Rest) : 1 ≤ R.sides := by have := R.dim_add_cells; omega

/-! ## 2. The finite sets of faces -/

/-- The dissections and the remainders with `n + 1` sides. -/
def both : ℕ → Finset Dis × Finset Rest
  | 0 => ({.side}, {.last .side})
  | n + 1 =>
    ((antidiagonal n).attach.biUnion fun ij =>
        ((both ij.1.1).1 ×ˢ (both ij.1.2).2).image fun p => Dis.cell p.1 p.2,
      (((antidiagonal n).attach.biUnion fun ij =>
        ((both ij.1.1).1 ×ˢ (both ij.1.2).2).image fun p => Dis.cell p.1 p.2).image Rest.last) ∪
      (antidiagonal n).attach.biUnion fun ij =>
        ((both ij.1.1).1 ×ˢ (both ij.1.2).2).image fun p => Rest.more p.1 p.2)
  decreasing_by all_goals (have h := mem_antidiagonal.1 ij.2; simp_wf; omega)

/-- **The faces of the associahedron of the `(n + 2)`-gon.** -/
def faces (n : ℕ) : Finset Dis := (both n).1

/-- The remainders with `n + 1` sides. -/
def rests (n : ℕ) : Finset Rest := (both n).2

theorem faces_zero : faces 0 = {.side} := by unfold faces; rw [both]

theorem rests_zero : rests 0 = {.last .side} := by unfold rests; rw [both]

theorem faces_succ (n : ℕ) : faces (n + 1) =
    (antidiagonal n).biUnion fun ij => (faces ij.1 ×ˢ rests ij.2).image fun p => Dis.cell p.1 p.2 := by
  unfold faces rests
  rw [both]
  ext F
  simp

theorem rests_succ (n : ℕ) : rests (n + 1) = (faces (n + 1)).image Rest.last ∪
    (antidiagonal n).biUnion fun ij => (faces ij.1 ×ˢ rests ij.2).image fun p => Rest.more p.1 p.2 := by
  rw [faces_succ]
  unfold faces rests
  rw [both]
  ext F
  simp

theorem mem_both (n : ℕ) : (∀ F : Dis, F ∈ faces n ↔ F.sides = n + 1) ∧ ∀ R : Rest, R ∈ rests n ↔ R.sides = n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hpair : ∀ m, n = m + 1 → ∀ (a : Dis) (r : Rest),
        (∃ ij ∈ antidiagonal m, a ∈ faces ij.1 ∧ r ∈ rests ij.2) ↔ a.sides + r.sides = n + 1 := by
      intro m hm a r
      constructor
      · rintro ⟨ij, hij, ha, hr⟩
        have hij' := mem_antidiagonal.1 hij
        have h1 := ((ih ij.1 (by omega)).1 a).1 ha
        have h2 := ((ih ij.2 (by omega)).2 r).1 hr
        omega
      · intro h
        have h1 := a.sides_pos
        have h2 := r.sides_pos
        refine ⟨(a.sides - 1, r.sides - 1), mem_antidiagonal.2 (by simp only; omega), ?_, ?_⟩
        · exact ((ih (a.sides - 1) (by omega)).1 a).2 (by omega)
        · exact ((ih (r.sides - 1) (by omega)).2 r).2 (by omega)
    have hF : ∀ F : Dis, F ∈ faces n ↔ F.sides = n + 1 := by
      intro F
      rcases n with _ | m
      · rw [faces_zero, mem_singleton]
        cases F with
        | side => simp [Dis.sides]
        | cell a r =>
          have h1 := a.sides_pos
          have h2 := r.sides_pos
          simp only [Dis.sides, reduceCtorEq, false_iff]
          omega
      · rw [faces_succ]
        cases F with
        | side => simp [Dis.sides]
        | cell a r =>
          have h := hpair m rfl a r
          simp only [Dis.sides]
          rw [← h]
          simp only [mem_biUnion, mem_image, mem_product, Prod.exists, Dis.cell.injEq]
          constructor
          · rintro ⟨i, j, hij, a', r', ⟨ha, hr⟩, rfl, rfl⟩
            exact ⟨i, j, hij, ha, hr⟩
          · rintro ⟨i, j, hij, ha, hr⟩
            exact ⟨i, j, hij, a, r, ⟨ha, hr⟩, rfl, rfl⟩
    refine ⟨hF, ?_⟩
    intro R
    rcases n with _ | m
    · rw [rests_zero, mem_singleton]
      cases R with
      | last a =>
        have h := hF a
        rw [faces_zero, mem_singleton] at h
        simp only [Rest.sides, Rest.last.injEq]
        exact h
      | more a r =>
        have h1 := a.sides_pos
        have h2 := r.sides_pos
        simp only [Rest.sides, reduceCtorEq, false_iff]
        omega
    · rw [rests_succ]
      cases R with
      | last a =>
        simp only [Rest.sides, mem_union, mem_image, Rest.last.injEq, exists_eq_right, mem_biUnion, reduceCtorEq,
          and_false, exists_false, or_false]
        exact hF a
      | more a r =>
        have h := hpair m rfl a r
        simp only [Rest.sides]
        rw [← h]
        simp only [mem_union, mem_biUnion, mem_image, mem_product, Prod.exists, Rest.more.injEq, reduceCtorEq, and_false,
          exists_false, false_or]
        constructor
        · rintro ⟨i, j, hij, a', r', ⟨ha, hr⟩, rfl, rfl⟩
          exact ⟨i, j, hij, ha, hr⟩
        · rintro ⟨i, j, hij, ha, hr⟩
          exact ⟨i, j, hij, a, r, ⟨ha, hr⟩, rfl, rfl⟩

/-- `faces n` is the set of all dissected polygons with `n + 1` sides besides the base. -/
theorem mem_faces {n : ℕ} {F : Dis} : F ∈ faces n ↔ F.sides = n + 1 := (mem_both n).1 F

theorem mem_rests {n : ℕ} {R : Rest} : R ∈ rests n ↔ R.sides = n + 1 := (mem_both n).2 R

/-! ## 3. The weighted counts -/

/-- The faces of the associahedron of the `(n + 2)`-gon, each weighted by `t^dim`. -/
def gen (t : ℝ) (n : ℕ) : ℝ := ∑ F ∈ faces n, t ^ F.dim

/-- The same for the remainders. -/
def genR (t : ℝ) (n : ℕ) : ℝ := ∑ R ∈ rests n, t ^ R.dim

theorem gen_zero (t : ℝ) : gen t 0 = 1 := by simp [gen, faces_zero, Dis.dim]

theorem genR_zero (t : ℝ) : genR t 0 = 1 := by simp [genR, rests_zero, Rest.dim, Dis.dim]

/-- A dissection is a first side and the remaining ones. -/
theorem gen_succ (t : ℝ) (n : ℕ) : gen t (n + 1) = ∑ ij ∈ antidiagonal n, gen t ij.1 * genR t ij.2 := by
  unfold gen genR
  rw [faces_succ, sum_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [sum_image (by rintro ⟨a, r⟩ _ ⟨a', r'⟩ _ h; simpa using h), sum_product, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => ?_
    simp only [Dis.dim]
    rw [pow_add]
  · intro ij _ kl _ hne
    rw [Function.onFun, disjoint_left]
    intro F h1 h2
    simp only [mem_image, mem_product, Prod.exists] at h1 h2
    obtain ⟨a, r, ⟨ha, hr⟩, rfl⟩ := h1
    obtain ⟨a', r', ⟨ha', hr'⟩, h⟩ := h2
    simp only [Dis.cell.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [mem_faces] at ha ha'
    rw [mem_rests] at hr hr'
    exact hne (Prod.ext (by omega) (by omega))

/-- **Each further side is closed off or merged**: the remainders weigh `1 + t` times the dissections. -/
theorem genR_succ (t : ℝ) (n : ℕ) : genR t (n + 1) = (1 + t) * gen t (n + 1) := by
  have h2 : ∑ R ∈ (antidiagonal n).biUnion fun ij => (faces ij.1 ×ˢ rests ij.2).image fun p => Rest.more p.1 p.2,
      t ^ R.dim = t * gen t (n + 1) := by
    rw [gen_succ, mul_sum, sum_biUnion]
    · refine sum_congr rfl fun ij _ => ?_
      rw [sum_image (by rintro ⟨a, r⟩ _ ⟨a', r'⟩ _ h; simpa using h), sum_product, gen, genR, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [Rest.dim]
      ring
    · intro ij _ kl _ hne
      rw [Function.onFun, disjoint_left]
      intro F h1 h2
      simp only [mem_image, mem_product, Prod.exists] at h1 h2
      obtain ⟨a, r, ⟨ha, hr⟩, rfl⟩ := h1
      obtain ⟨a', r', ⟨ha', hr'⟩, h⟩ := h2
      simp only [Rest.more.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [mem_faces] at ha ha'
      rw [mem_rests] at hr hr'
      exact hne (Prod.ext (by omega) (by omega))
  have hd : Disjoint ((faces (n + 1)).image Rest.last)
      ((antidiagonal n).biUnion fun ij => (faces ij.1 ×ˢ rests ij.2).image fun p => Rest.more p.1 p.2) := by
    rw [disjoint_left]
    intro R h1 h2
    simp only [mem_image, mem_biUnion, Prod.exists] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨_, _, _, _, _, _, h⟩ := h2
    exact absurd h (by simp)
  unfold genR
  rw [rests_succ, sum_union hd, h2, sum_image (by intro a _ b _ h; simpa using h)]
  simp only [Rest.dim]
  unfold gen
  ring

/-! ## 4. The quadratic equation -/

/-- The generating series of the weighted counts at `t = q − 1`, from the triangle on. -/
def W (q : ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => gen (q - 1) (n + 1)

theorem W_eq (q : ℝ) : W q = 1 + PowerSeries.C (q + 1) * PowerSeries.X * W q
    + PowerSeries.C q * PowerSeries.X ^ 2 * W q ^ 2 := by
  have hD : PowerSeries.mk (gen (q - 1)) = 1 + PowerSeries.X * W q := by
    ext n
    rcases n with _ | n
    · simp [gen_zero]
    · simp [W, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
  have hR : PowerSeries.mk (genR (q - 1)) = 1 + PowerSeries.C q * (PowerSeries.X * W q) := by
    ext n
    rcases n with _ | n
    · simp [genR_zero]
    · simp [W, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, genR_succ]
  have hW : W q = PowerSeries.mk (gen (q - 1)) * PowerSeries.mk (genR (q - 1)) := by
    ext n
    simp [W, PowerSeries.coeff_mul, gen_succ]
  have hC : (PowerSeries.C (q + 1) : PowerSeries ℝ) = PowerSeries.C q + 1 := by simp
  rw [hD, hR] at hW
  rw [hC]
  linear_combination hW

/-- The solution at the character `χ_k`. -/
def B (q : ℝ) (k : ℕ) : PowerSeries ℝ := W q * (-(PowerSeries.C √q) * PowerSeries.X * W q) ^ k

theorem C_sqrt {q : ℝ} (hq : 0 ≤ q) : (PowerSeries.C √q : PowerSeries ℝ) * PowerSeries.C √q = PowerSeries.C q := by
  rw [← map_mul, Real.mul_self_sqrt hq]

theorem B_zero {q : ℝ} (hq : 0 ≤ q) : B q 0 = 1 + PowerSeries.X *
    (PowerSeries.C (q + 1) * B q 0 - PowerSeries.C √q * B q 1) := by
  unfold B
  linear_combination W_eq q - PowerSeries.X ^ 2 * W q ^ 2 * C_sqrt hq

theorem B_succ {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : B q (k + 1) = PowerSeries.X *
    (PowerSeries.C (q + 1) * B q (k + 1) - PowerSeries.C √q * (B q (k + 2) + B q k)) := by
  unfold B
  linear_combination (W q * (-(PowerSeries.C √q) * PowerSeries.X * W q) ^ k * (-(PowerSeries.C √q) * PowerSeries.X)) *
      (W_eq q - PowerSeries.X ^ 2 * W q ^ 2 * C_sqrt hq)

/-! ## 5. The moments of the Hecke gap -/

/-- The moment of `rotEnergy^n` against the character `χ_k`, for Haar's class density. -/
def mom (q : ℝ) (n k : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π, rotEnergy q θ ^ n * su2Char k θ * haar θ

theorem continuous_char (k : ℕ) : Continuous (su2Char k) := by unfold su2Char; fun_prop

theorem continuous_rotEnergy (q : ℝ) : Continuous (rotEnergy q) := by unfold rotEnergy; fun_prop

theorem integrable_mom (q : ℝ) (n k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ => rotEnergy q θ ^ n * su2Char k θ * haar θ) MeasureTheory.volume a b :=
  ((((continuous_rotEnergy q).pow n).mul (continuous_char k)).mul continuous_haar).intervalIntegrable a b

theorem mom_zero (q : ℝ) (k : ℕ) : mom q 0 k = if k = 0 then 1 else 0 := by
  simp only [mom, pow_zero, one_mul]
  exact integral_su2Char_haar k

theorem mom_succ_zero (q : ℝ) (n : ℕ) : mom q (n + 1) 0 = (q + 1) * mom q n 0 - √q * mom q n 1 := by
  unfold mom
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((integrable_mom q n 0 0 π).const_mul _) ((integrable_mom q n 1 0 π).const_mul _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [su2Char_zero, su2Char_one, pow_succ]
  unfold rotEnergy
  ring

theorem mom_succ_succ (q : ℝ) (n k : ℕ) :
    mom q (n + 1) (k + 1) = (q + 1) * mom q n (k + 1) - √q * (mom q n (k + 2) + mom q n k) := by
  unfold mom
  rw [← intervalIntegral.integral_add (integrable_mom q n (k + 2) 0 π) (integrable_mom q n k 0 π),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((integrable_mom q n (k + 1) 0 π).const_mul _)
    (((integrable_mom q n (k + 2) 0 π).add (integrable_mom q n k 0 π)).const_mul _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [su2Char_succ_succ, pow_succ]
  unfold rotEnergy
  ring

/-- The coefficients of `B q k` are the moments. -/
theorem coeff_B {q : ℝ} (hq : 0 ≤ q) (n k : ℕ) : PowerSeries.coeff n (B q k) = mom q n k := by
  induction n generalizing k with
  | zero =>
    rw [mom_zero]
    have h1 : gen (q - 1) 1 = 1 := by rw [gen_succ]; simp [gen_zero, genR_zero]
    rcases k with _ | k
    · simp [B, W, h1]
    · simp [B]
  | succ n ih =>
    rcases k with _ | k
    · rw [B_zero hq, mom_succ_zero, ← ih, ← ih, map_add, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, if_neg n.succ_ne_zero, zero_add]
    · rw [B_succ hq, mom_succ_succ, ← ih, ← ih, ← ih, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, map_add]

/-- **The faces of the associahedron count the Hecke gap.** Over the dissections of the `(n + 3)`-gon,
`Σ_F (q − 1)^{dim F} = ∫₀^π (q + 1 − 2√q cos θ)^n (2/π) sin²θ dθ`. -/
theorem faces_weight_eq_moment {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    ∑ F ∈ faces (n + 1), (q - 1) ^ F.dim = ∫ θ in (0 : ℝ)..π, rotEnergy q θ ^ n * haar θ := by
  have h := coeff_B hq n 0
  simp only [B, pow_zero, mul_one, W, PowerSeries.coeff_mk, mom, su2Char_zero] at h
  exact h

/-! ## 6. The edges -/

theorem haar_nonneg (θ : ℝ) : 0 ≤ haar θ := by unfold haar; positivity

theorem integral_haar : ∫ θ in (0 : ℝ)..π, haar θ = 1 := by
  have h := integral_su2Char_haar 0
  simpa [su2Char_zero] using h

theorem rotEnergy_le {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) : rotEnergy q θ ≤ (√q + 1) ^ 2 := by
  unfold rotEnergy
  nlinarith [Real.sq_sqrt hq, mul_nonneg (Real.sqrt_nonneg q) (by linarith [neg_one_le_cos θ] : 0 ≤ 1 + cos θ)]

/-- **The weighted count lies between the powers of the two edges** `(√q − 1)²` and `(√q + 1)²`. -/
theorem faces_weight_bounds {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    ((√q - 1) ^ 2) ^ n ≤ ∑ F ∈ faces (n + 1), (q - 1) ^ F.dim ∧
      ∑ F ∈ faces (n + 1), (q - 1) ^ F.dim ≤ ((√q + 1) ^ 2) ^ n := by
  rw [faces_weight_eq_moment hq]
  have hc : ∀ c : ℝ, ∫ θ in (0 : ℝ)..π, c * haar θ = c := fun c => by
    rw [intervalIntegral.integral_const_mul, integral_haar, mul_one]
  have hi : IntervalIntegrable (fun θ => rotEnergy q θ ^ n * haar θ) MeasureTheory.volume 0 π :=
    (((continuous_rotEnergy q).pow n).mul continuous_haar).intervalIntegrable 0 π
  have hk : ∀ c : ℝ, IntervalIntegrable (fun θ => c * haar θ) MeasureTheory.volume 0 π := fun c =>
    (continuous_haar.const_mul c).intervalIntegrable 0 π
  constructor
  · rw [← hc (((√q - 1) ^ 2) ^ n)]
    exact intervalIntegral.integral_mono_on pi_pos.le (hk _) hi fun θ _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (LadderGap.gap_le_rotEnergy hq θ) n) (haar_nonneg θ)
  · rw [← hc (((√q + 1) ^ 2) ^ n)]
    exact intervalIntegral.integral_mono_on pi_pos.le hi (hk _) fun θ _ =>
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ((sq_nonneg _).trans (LadderGap.gap_le_rotEnergy hq θ)) (rotEnergy_le hq θ) n) (haar_nonneg θ)

/-- The discriminant of the quadratic equation `W_eq` vanishes at the inverses of the two edges, at every `q`. -/
theorem discriminant_edges {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    (1 - (q + 1) * x) ^ 2 - 4 * q * x ^ 2 = (1 - (√q - 1) ^ 2 * x) * (1 - (√q + 1) ^ 2 * x) := by
  have h : √q ^ 2 = q := Real.sq_sqrt hq
  linear_combination (2 * x - 2 * x ^ 2 + 4 * x ^ 2 - x ^ 2 * (√q ^ 2 + q)) * h

/-- **The inverse of the upper edge is the gap exactly at `q = 2`.** -/
theorem radius_eq_gap_iff {q : ℝ} (hq : 0 < q) : 1 / (√q + 1) ^ 2 = (√q - 1) ^ 2 ↔ q = 2 := by
  have hp : (√q + 1) ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hp, eq_comm]
  exact Framework.Substrate.SpinlessBootstrap.ramanujan_interval_inversion q hq

/-! ## 7. Finite fields: tori, and elliptic curves -/

/-- **Over a finite field**: the points of the tori `(Kˣ)^{dim F}`, one torus for each face, number the `n`-th moment of the
Hecke gap at `q = #K`. -/
theorem tori_eq_moment (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    ((∑ F ∈ faces (n + 1), Fintype.card (Fin F.dim → Kˣ) : ℕ) : ℝ) =
      ∫ θ in (0 : ℝ)..π, rotEnergy (Fintype.card K) θ ^ n * haar θ := by
  rw [← faces_weight_eq_moment (Nat.cast_nonneg _)]
  push_cast
  refine sum_congr rfl fun F _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_units, Nat.cast_pow, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

section Curves

open RH.CongruentNumber RH.VortexJoins

variable {F : Type*} [Field F] [Fintype F]

/-- **The points of a curve are the Hecke gap at its Frobenius angle**, inside Hasse's bound. -/
theorem point_count_eq_rotEnergy (E : WeierstrassCurve F) (h : ((trace E : ℤ) : ℝ) ^ 2 ≤ 4 * (Fintype.card F : ℝ)) :
    (Nat.card E.toAffine.Point : ℝ) =
      rotEnergy (Fintype.card F) (Real.arccos ((trace E : ℝ) / (2 * √(Fintype.card F : ℝ)))) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hb := turn_bound hq h
  have hs : 2 * √(Fintype.card F : ℝ) ≠ 0 := by positivity
  rw [card_eq_real]
  unfold rotEnergy
  rw [Real.cos_arccos hb.1 hb.2, mul_div_cancel₀ _ hs]

/-- For `y² = x³ − x` with no hypothesis (the tree's `trace_sq_le_real`). -/
theorem point_count_congruent [DecidableEq F] [Fact (ringChar F ≠ 2)] :
    (Nat.card (shortCurve (-1 : F) 0).toAffine.Point : ℝ) =
      rotEnergy (Fintype.card F) (Real.arccos ((trace (shortCurve (-1 : F) 0) : ℝ) / (2 * √(Fintype.card F : ℝ)))) :=
  point_count_eq_rotEnergy _ trace_sq_le_real

end Curves

/-! ## 8. `q = 2`: Schröder's numbers -/

theorem gen_one (n : ℕ) : gen 1 n = (faces n).card := by simp [gen]

theorem genR_one (n : ℕ) : genR 1 n = (rests n).card := by simp [genR]

/-- **At `q = 2` every face weighs one**: the number of dissections of the `(n + 3)`-gon is the moment of `3 − 2√2 cos θ`. -/
theorem faces_card_eq_moment (n : ℕ) :
    ((faces (n + 1)).card : ℝ) = ∫ θ in (0 : ℝ)..π, rotEnergy 2 θ ^ n * haar θ := by
  rw [← faces_weight_eq_moment (by norm_num : (0 : ℝ) ≤ 2), ← gen_one, gen]
  norm_num

/-- The remainders are counted by Mathlib's large Schröder numbers. -/
theorem card_rests_eq_largeSchroder (n : ℕ) : (rests n).card = Nat.largeSchroder n := by
  have key : ∀ n : ℕ, genR 1 n = (Nat.largeSchroder n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simp [genR_zero]
      · have h2 : ∀ i : ℕ, 2 * gen 1 i = genR 1 i + if i = 0 then 1 else 0 := by
          intro i
          rcases i with _ | i
          · rw [gen_zero, genR_zero]; norm_num
          · rw [genR_succ]; norm_num
        have h3 : genR 1 (n + 1) = genR 1 n + ∑ ij ∈ antidiagonal n, genR 1 ij.1 * genR 1 ij.2 := by
          rw [genR_succ, gen_succ, show (1 : ℝ) + 1 = 2 by norm_num, mul_sum]
          have : ∀ ij ∈ antidiagonal n, 2 * (gen 1 ij.1 * genR 1 ij.2)
              = genR 1 ij.1 * genR 1 ij.2 + (if ij.1 = 0 then 1 else 0) * genR 1 ij.2 := by
            intro ij _
            rw [← mul_assoc, h2]
            ring
          rw [sum_congr rfl this, sum_add_distrib, add_comm]
          congr 1
          rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (if i = 0 then (1 : ℝ) else 0) * genR 1 j),
            sum_eq_single 0 (by intro b _ hb; simp [hb]) (by simp)]
          simp
        have hI : (Iic n : Finset ℕ) = range (n + 1) := by ext; simp
        rw [h3, ih n (by omega), Nat.largeSchroder_succ, hI,
          Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => genR 1 i * genR 1 j)]
        push_cast
        congr 1
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        rw [ih i (by omega), ih (n - i) (by omega)]
  have h := key n
  rw [genR_one] at h
  exact_mod_cast h

/-- Twice the number of dissections of the `(n + 3)`-gon is a large Schröder number. -/
theorem two_mul_card_faces (n : ℕ) : 2 * (faces (n + 1)).card = Nat.largeSchroder (n + 1) := by
  rw [← card_rests_eq_largeSchroder]
  have h := genR_succ 1 n
  rw [genR_one, gen_one] at h
  have h' : ((rests (n + 1)).card : ℝ) = ((2 * (faces (n + 1)).card : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h'.symm

end RH.PositiveGeometry

#print axioms RH.PositiveGeometry.faces_weight_eq_moment
#print axioms RH.PositiveGeometry.tori_eq_moment
#print axioms RH.PositiveGeometry.faces_weight_bounds
#print axioms RH.PositiveGeometry.radius_eq_gap_iff
#print axioms RH.PositiveGeometry.point_count_congruent
#print axioms RH.PositiveGeometry.card_rests_eq_largeSchroder
