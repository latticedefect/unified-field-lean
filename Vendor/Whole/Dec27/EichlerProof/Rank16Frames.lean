import Vendor.Whole.Dec27.EichlerProof.FrameSum
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec24.D16Rung.D16Neighbour
import Vendor.Whole.Dec24.D16Rung.Gap
import Vendor.Whole.Dec24.WittSixteen.Witt
import Vendor.Whole.Dec25.Rank16Joins.ThreeJoins

/-!
# Eichler's relation in degree `g` on the rank-16 genus, and `CountCL`

`RH.GluedGenus.CountCL` says how many `p`-neighbours of `E8 ⊕ E8` are `D16⁺`. For the lattices' own counts
(`RH.D16Rung.genusNbr`) it is equivalent to the gap `691 t(p)` being `(1 + p + p² + p³)(1 + p¹¹ − τ(p))`
(`RH.D16Rung.countCL_iff_gap`, with `RH.WittSixteen.wardBalanced16`). This file turns it into a statement about frames.

* **Construction A mod `p`** (`latModPA`, `exists_stepA`). A doubly-even code containing the all-ones word gives a
  `LatModP` with the form `½ x · y`, which is `2⁻¹ x̄ · ȳ` mod `p`. Every nonzero isotropic vector mod an odd `p` carries a
  Kneser step, by the tree's `RH.EichlerRelation.exists_kneser_on_line`. The all-ones word comes from self-duality
  (`ones_mem_of_dual`).
* **Frames are an isometry invariant** (`ncard_frames_isIsom`). By Witt's classification (`RH.WittSixteen.wittRank16`) the
  neighbour along a line has the frames of `E8 ⊕ E8` when the line is in class `0`, and those of `D16⁺` otherwise
  (`nbr_isIsom_e8e8`, `nbr_isIsom_d16`).
* **The genus identity** (`genus_frames`). With `frame_sum`, for each class `L` and each `g × g` Gram `T` with even diagonal:

    `vecCount(L, 0)·r_{E8⊕E8}(T) + vecCount(L, 1)·r_{D16⁺}(T) = Σ_{x ∈ R(L, T)} λ(x̄) + (p − 1)·#{rank-one frames of Gram p²T}`.

* **The eigen-relation** (`frames_eigen`). Subtracting the two classes and using reciprocity (`gap_eq_691`):

    `E_{E8⊕E8}(T) − E_{D16⁺}(T) = (p − 1)(N(p) − 691 t(p))(r_{E8⊕E8}(T) − r_{D16⁺}(T))`.

  Here `N(p) − 691 t(p)` is the Kneser eigenvalue on `(405, −286)`. This is Eichler's commutation relation in degree `g`
  read on the genus.
* **`CountCL` is a frame identity** (`countCL_iff_frames`). Take any `T` at which the two degree-`g` theta series differ,
  `r_{E8⊕E8}(T) ≠ r_{D16⁺}(T)`. Then `CountCL` holds exactly when `E_{E8⊕E8}(T) − E_{D16⁺}(T) = (p − 1)·μ₁₆(p)·(r_{E8⊕E8}(T) − r_{D16⁺}(T))`
  at every odd `p`, with `μ₁₆(p) = τ(p)(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`. In degree `≤ 3` the two theta series agree,
  so `T` must have degree `≥ 4`. The record's quick test gives `D₄` (`7257600` against `2096640`, Sage, not proved here).
  At `T = D₄` the identity is the Hecke eigenvalue of the Schottky form, the Ikeda lift of `Δ` (`SchottkyEigen`). With the
  `D₄` difference (`ThetaFourDiffers`) it gives `CountCL` (`countCL_of_schottky`), and `CountCL` gives it
  (`schottky_of_countCL`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerProof

open Matrix Finset RH.AbsoluteShtuka RH.D16Rung RH.GluedGenus RH.Rank16Holonomy RH.CodeLadder RH.OpenAIERH.Tensor

attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq Fintype.decidablePiFintype

/-! ## 1. Construction A mod an odd prime -/

section ConstrA

variable {n k p : ℕ} [Fact p.Prime] (gen : Matrix (Fin k) (Fin n) (ZMod 2))

/-- `½ x · y` mod `p`: the matrix `2⁻¹ · 1`. -/
def halfGb (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) := (2 : ZMod p)⁻¹ • (1 : Matrix (Fin n) (Fin n) (ZMod p))

theorem halfGb_dot (x y : Fin n → ZMod p) : x ⬝ᵥ (halfGb n p *ᵥ y) = (2 : ZMod p)⁻¹ * (x ⬝ᵥ y) := by
  rw [halfGb, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

omit [Fact p.Prime] in
/-- The shells of Construction A are finite. -/
theorem halfDot_shell_finite (c : ℚ) :
    {x : Fin n → ℤ | x ∈ constrA gen ∧ halfDot n (toQ n x) (toQ n x) = c}.Finite := by
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-⌈2 * c⌉) ⌈2 * c⌉)
    fun _ => Set.finite_Icc _ _) ?_
  rintro x ⟨-, hx⟩ i -
  rw [halfDot_toQ] at hx
  have h3 : ((x ⬝ᵥ x : ℤ) : ℚ) ≤ ((⌈2 * c⌉ : ℤ) : ℚ) := by
    have : ((x ⬝ᵥ x : ℤ) : ℚ) = 2 * c := by linarith
    rw [this]
    exact Int.le_ceil _
  have h1 : x ⬝ᵥ x ≤ ⌈2 * c⌉ := by exact_mod_cast h3
  have hsq : x i ^ 2 ≤ ⌈2 * c⌉ := by
    refine le_trans ?_ h1
    have := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    simpa [dotProduct, sq] using this
  constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]

/-- **Construction A of a code, mod an odd prime**: the form `½ x · y`, `2⁻¹ x̄ · ȳ` mod `p`, kernel `pΛ`
(`RH.D16Rung.redModP_eq_zero_iff`). -/
def latModPA (hp2 : p ≠ 2) (hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') : LatModP n p where
  Λ := constrA gen
  B := halfDot n
  Gb := halfGb n p
  form x hx y hy := by
    obtain ⟨c, hc⟩ := hdot x hx y hy
    refine ⟨c, by rw [halfDot_toQ, hc]; push_cast; ring, ?_⟩
    rw [halfGb_dot, ← redModP_dot, hc]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (RH.HurwitzShtuka.two_ne_zero_zmod hp2), one_mul]
  ker y hy h := (redModP_eq_zero_iff hp2 gen hy).mp h
  fin := halfDot_shell_finite gen

omit [Fact p.Prime] in
/-- **A doubly-even self-dual code contains the all-ones word**: `1 · y = Σ yᵢ ≡ y · y ≡ 0` mod 2. -/
theorem ones_mem_of_dual (hdbl : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y)
    (hdual : ∀ v : Fin n → ℚ, (∀ y ∈ constrA gen, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
      ∃ y ∈ constrA gen, v = fun i => (y i : ℚ)) : (fun _ => (1 : ℤ)) ∈ constrA gen := by
  obtain ⟨y, hy, hyv⟩ := (hdual (fun _ => 1)).mp fun y hy => by
    have h2 : (2 : ℤ) ∣ ∑ i, y i := by
      have hsq : ((y ⬝ᵥ y : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
          (by exact_mod_cast dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (hdbl y hy))
      have hxx : ∀ x : ZMod 2, x * x = x := by decide
      have h0 : ((∑ i, y i : ℤ) : ZMod 2) = 0 := by simpa [dotProduct, hxx] using hsq
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    obtain ⟨t, ht⟩ := h2
    refine ⟨t, ?_⟩
    simp only [dotProduct, one_mul]
    exact_mod_cast ht
  have : y = fun _ => (1 : ℤ) := funext fun i => by
    have h : (1 : ℚ) = (y i : ℚ) := congrFun hyv i
    show y i = 1
    exact_mod_cast h.symm
  rw [← this]
  exact hy

/-- **A Kneser step along every nonzero isotropic vector mod `p`**, in Construction A of a doubly-even code containing the
all-ones word (the tree's `RH.EichlerRelation.exists_kneser_on_line`). -/
theorem exists_stepA (hp2 : p ≠ 2) (hn : 2 ≤ n) (hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y')
    (hdbl : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) (hones : (fun _ => (1 : ℤ)) ∈ constrA gen)
    {u : Fin n → ZMod p} (hu : u ∈ (latModPA gen hp2 hdot).iso) :
    ∃ K : KneserData (halfDot n), (latModPA gen hp2 hdot).IsStep u K := by
  obtain ⟨hu0, huq⟩ := (Finset.mem_filter.mp hu).2
  have huu : u ⬝ᵥ u = 0 := by
    have : (2 : ZMod p)⁻¹ * (u ⬝ᵥ u) = 0 := by
      rw [← halfGb_dot]
      exact huq
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (RH.HurwitzShtuka.two_ne_zero_zmod hp2))
  obtain ⟨y, hy, hyr⟩ := redModP_surjective hp2 gen u
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (funext h)
  have hpa : ¬ (p : ℤ) ∣ y i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, show ((y i : ℤ) : ZMod p) = u i by rw [← hyr]; rfl]
    exact hi
  obtain ⟨m, hm⟩ : ∃ m : ℤ, y ⬝ᵥ y = 4 * p * m := by
    obtain ⟨a, ha⟩ := hdbl y hy
    have hp4 : (p : ℤ) ∣ y ⬝ᵥ y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, redModP_dot, hyr, huu]
    rw [ha, show (4 : ℤ) * a = 2 * (2 * a) by ring] at hp4
    obtain ⟨m, hm⟩ := p_dvd_of_dvd_two_mul hp2 (p_dvd_of_dvd_two_mul hp2 hp4)
    exact ⟨m, by rw [ha, hm]; ring⟩
  have hiso : halfDot n (toQ n y) (toQ n y) = 2 * p * m := by
    rw [halfDot_toQ, hm]
    push_cast
    ring
  have hint : RH.AbsoluteShtuka.IsIntegral (halfDot n) (latA gen) := by
    intro x hx x' hx'
    obtain ⟨a, ha, rfl⟩ := mem_latA.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_latA.mp hx'
    obtain ⟨c, hc⟩ := hdot a ha b hb
    exact ⟨c, by rw [halfDot_toQ, hc]; push_cast; ring⟩
  have hev : RH.AbsoluteShtuka.IsEven (halfDot n) (latA gen) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_latA.mp hx
    obtain ⟨c, hc⟩ := hdbl a ha
    exact ⟨c, by rw [halfDot_toQ, hc]; push_cast; ring⟩
  have hic : RH.HurwitzShtuka.IntCoords (latA gen) := by
    intro x hx j
    obtain ⟨a, -, rfl⟩ := mem_latA.mp hx
    exact ⟨a j, rfl⟩
  have hts : RH.HurwitzShtuka.TwoSpans (latA gen) := by
    intro j
    refine mem_latA.mpr ⟨(2 : ℤ) • (Pi.single j 1 : Fin n → ℤ), two_smul_mem gen _, ?_⟩
    funext l
    simp [toQ_apply, Pi.single_apply]
  have hodd : ∀ j, ∃ w ∈ latA gen, ∃ z : ℤ, w j = 2 * z + 1 :=
    fun j => ⟨toQ n (fun _ => 1), mem_latA.mpr ⟨_, hones, rfl⟩, 0, by simp [toQ_apply]⟩
  obtain ⟨K, hKL, hKp, z, hz, hKv⟩ := RH.EichlerRelation.exists_kneser_on_line (latA gen) hic hts hodd hint hev
    (Fact.out : p.Prime) hp2 hn (mem_latA.mpr ⟨y, hy, rfl⟩) (i := i) (a := y i) rfl hpa hiso
  obtain ⟨z₀, hz₀, rfl⟩ := mem_latA.mp hz
  refine ⟨K, hKL, hKp, y + (p : ℤ) • z₀, add_mem hy (AddSubgroup.zsmul_mem _ hz₀ _), ?_, 1, one_ne_zero, ?_⟩
  · rw [hKv, map_add, map_zsmul]
  · rw [map_add, map_zsmul, p_zsmul_zmod, add_zero, hyr, one_smul]

end ConstrA

/-! ## 2. Frames are an isometry invariant -/

/-- **Isometric lattices have the same frames.** -/
theorem ncard_frames_isIsom {n : ℕ} {A A' : AddSubgroup (Fin n → ℚ)} (h : IsIsom A A') {g : ℕ}
    (T : Matrix (Fin g) (Fin g) ℤ) : (frames (halfDot n) A T).ncard = (frames (halfDot n) A' T).ncard := by
  obtain ⟨f, hf, rfl⟩ := h
  have hinj : Function.Injective f := fun a b hab => by
    have h0 : (a - b) ⬝ᵥ (a - b) = 0 := by rw [← hf, map_sub, hab, sub_self, zero_dotProduct]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)
  have heq : frames (halfDot n) (A.map f.toAddMonoidHom) T = (fun x i => f (x i)) '' frames (halfDot n) A T := by
    ext y
    simp only [frames, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hy, hG⟩
      choose x hx hxy using fun i => AddSubgroup.mem_map.mp (hy i)
      refine ⟨x, ⟨hx, fun i j => ?_⟩, funext hxy⟩
      rw [← hG i j, ← hxy i, ← hxy j]
      simp [halfDot_apply, hf]
    · rintro ⟨x, ⟨hx, hG⟩, rfl⟩
      exact ⟨fun i => AddSubgroup.mem_map_of_mem _ (hx i), fun i j => by rw [← hG i j]; simp [halfDot_apply, hf]⟩
  rw [heq, Set.ncard_image_of_injective _ (fun a b hab => funext fun i => hinj (congrFun hab i))]

/-! ## 3. The neighbour of a line, by its class -/

section Rank16

variable {p : ℕ} [Fact p.Prime]

/-- The lift `v` of a Kneser step is an admissible lift of its line, and the neighbour is the record's `nbrOf`. -/
theorem step_nbrOf (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (horth : gen * genᵀ = 0)
    {hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y'} {u : Fin 16 → ZMod p}
    {K : KneserData (halfDot 16)} (hK : (latModPA gen hp2 hdot).IsStep u K) :
    ∃ v, IsLift gen p u v ∧ v ∈ constrA gen ∧ K.L' = nbrOf gen p v := by
  obtain ⟨hKL, hKp, v, hv, hKv, μ, hμ, hvu⟩ := hK
  refine ⟨v, ⟨hv, ⟨μ, hμ, hvu⟩, ?_⟩, hv, ?_⟩
  · obtain ⟨z, hz⟩ := K.hvv
    rw [hKv, hKp, halfDot_toQ] at hz
    refine ⟨4 * z, ?_⟩
    have : ((v ⬝ᵥ v : ℤ) : ℚ) = (((p : ℤ) ^ 2 * (4 * z) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  · rw [nbrOf_eq_kneserL' horth hp2 hv]
    show kneserL' (halfDot 16) K.L K.p K.v = _
    rw [hKL, hKp, hKv]
    rfl

/-- **A line in class `0` has a neighbour isometric to `E8 ⊕ E8`.** -/
theorem nbr_isIsom_e8e8 (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (horth : gen * genᵀ = 0)
    {hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y'} {u : Fin 16 → ZMod p}
    {K : KneserData (halfDot 16)} (hK : (latModPA gen hp2 hdot).IsStep u K) (hc : ClassE8E8 p gen u) :
    IsIsom K.L' (latA H2) := by
  obtain ⟨v, hlift, -, hL'⟩ := step_nbrOf hp2 horth hK
  obtain ⟨v', hv', hiso⟩ := hc
  rw [hL', nbrOf_eq_of_lift hp2 hlift hv']
  exact hiso

/-- **A line not in class `0` has a neighbour isometric to `D16⁺`**, by Witt's classification
(`RH.WittSixteen.wittRank16`). -/
theorem nbr_isIsom_d16 (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen)
    (horth : gen * genᵀ = 0) (hgood : GoodLat (latA gen))
    {hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y'} {u : Fin 16 → ZMod p} (hu : u ≠ 0)
    {K : KneserData (halfDot 16)} (hK : (latModPA gen hp2 hdot).IsStep u K) (hc : ¬ ClassE8E8 p gen u) :
    IsIsom K.L' (latA d16Gen) := by
  obtain ⟨v, hlift, hv, hL'⟩ := step_nbrOf hp2 horth hK
  have hgoodN : GoodLat (nbrOf gen p v) := by
    rw [nbrOf_eq_nbV hp2 C hv]
    exact goodLat_nbV hgood (Fact.out) (admV_of_lift hp2 C hu hlift)
  rw [hL']
  rcases RH.WittSixteen.wittRank16 _ hgoodN with h | h
  · exact absurd ⟨v, hlift, h⟩ hc
  · exact h

/-! ## 4. The genus identity -/

/-- `r_X(T)`: the number of frames of `X ⊂ ℚ¹⁶` with Gram `T` (form `½ x · y`). -/
def rFrames {g : ℕ} (X : AddSubgroup (Fin 16 → ℚ)) (T : Matrix (Fin g) (Fin g) ℤ) : ℕ := (frames (halfDot 16) X T).ncard

/-- The Eichler side of a class: `Σ_{x ∈ R(L, T)} λ(x̄) + (p − 1)·#{rank-one frames of Gram p²T}`. -/
def eichlerSide (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}
    (hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) : ℕ :=
  ∑ x ∈ (latModPA gen hp2 hdot).framesZ T, (latModPA gen hp2 hdot).perpCount x +
    ((latModPA gen hp2 hdot).rankOne ((p : ℤ) ^ 2 • T)).card * (p - 1)

theorem iso_eq_lineVecs (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}
    (hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') :
    (latModPA gen hp2 hdot).iso = lineVecs p := by
  ext u
  simp only [LatModP.iso, lineVecs, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : u ⬝ᵥ ((latModPA gen hp2 hdot).Gb *ᵥ u) = (2 : ZMod p)⁻¹ * (u ⬝ᵥ u) := halfGb_dot u u
  rw [h, mul_eq_zero, or_iff_right (inv_ne_zero (RH.HurwitzShtuka.two_ne_zero_zmod hp2))]

/-- **Eichler's relation in degree `g` for one class of the rank-16 genus.** -/
theorem genus_frames (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (horth : gen * genᵀ = 0)
    (hgood : GoodLat (latA gen)) (hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y')
    (hdbl : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) (hones : (fun _ => (1 : ℤ)) ∈ constrA gen) {g : ℕ}
    (T : Matrix (Fin g) (Fin g) ℤ) (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c) :
    vecCount p gen 0 * rFrames (latA H2) T + vecCount p gen 1 * rFrames (latA d16Gen) T =
      eichlerSide p hp2 hdot T := by
  classical
  set S := latModPA gen hp2 hdot with hS
  have hstep : ∀ u ∈ S.iso, ∃ K : KneserData (halfDot 16), S.IsStep u K :=
    fun u hu => exists_stepA gen hp2 (by norm_num) hdot hdbl hones hu
  let K : ∀ u ∈ S.iso, KneserData S.B := fun u hu => (hstep u hu).choose
  have hK : ∀ u (hu : u ∈ S.iso), S.IsStep u (K u hu) := fun u hu => (hstep u hu).choose_spec
  have hsum := S.frame_sum K hK T hTe
  have hterm : ∀ u ∈ S.iso.attach, (frames S.B (K u.1 u.2).L' T).ncard =
      if ClassE8E8 p gen u.1 then rFrames (latA H2) T else rFrames (latA d16Gen) T := by
    intro u _
    have hu0 : u.1 ≠ 0 := (Finset.mem_filter.mp u.2).2.1
    split_ifs with hc
    · exact ncard_frames_isIsom (nbr_isIsom_e8e8 hp2 horth (hK u.1 u.2) hc) T
    · exact ncard_frames_isIsom (nbr_isIsom_d16 hp2 C horth hgood hu0 (hK u.1 u.2) hc) T
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_attach S.iso (fun u => if ClassE8E8 p gen u then rFrames (latA H2) T else rFrames (latA d16Gen) T),
    iso_eq_lineVecs hp2 hdot, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
  have hv0 : vecCount p gen 0 = ((lineVecs p).filter fun u => ClassE8E8 p gen u).card := by
    unfold vecCount
    congr 1
  have hv1 : vecCount p gen 1 = ((lineVecs p).filter fun u => ¬ ClassE8E8 p gen u).card := by
    unfold vecCount
    congr 1
    ext u
    simp [InClass, show (1 : Fin 2) ≠ 0 by decide]
  rw [hv0, hv1, hsum]
  rfl

/-! ## 5. The eigen-relation and `CountCL` -/

theorem dot_H2 : ∀ y ∈ constrA H2, ∀ y' ∈ constrA H2, (2 : ℤ) ∣ y ⬝ᵥ y' := (hamPow_even_unimodular 2).1

theorem dot_D16 : ∀ y ∈ constrA d16Gen, ∀ y' ∈ constrA d16Gen, (2 : ℤ) ∣ y ⬝ᵥ y' := d16_even_unimodular.1

theorem ones_H2 : (fun _ => (1 : ℤ)) ∈ constrA H2 :=
  ones_mem_of_dual H2 (hamPow_even_unimodular 2).2.1 (hamPow_even_unimodular 2).2.2.1

theorem ones_D16 : (fun _ => (1 : ℤ)) ∈ constrA d16Gen :=
  ones_mem_of_dual d16Gen d16_even_unimodular.2.1 d16_even_unimodular.2.2.1

/-- `E_{E8⊕E8}(T)`. -/
def eichlerE (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) : ℕ :=
  eichlerSide p hp2 dot_H2 T

/-- `E_{D16⁺}(T)`. -/
def eichlerD (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) : ℕ :=
  eichlerSide p hp2 dot_D16 T

/-- **Eichler's commutation relation in degree `g`, read on the rank-16 genus**: with `N(p)` neighbours per class and
gap `691 t(p)`, `E_{E8⊕E8}(T) − E_{D16⁺}(T) = (p − 1)(N(p) − 691 t(p))(r_{E8⊕E8}(T) − r_{D16⁺}(T))`. -/
theorem frames_eigen (hp2 : p ≠ 2) {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c) :
    ((eichlerE p hp2 T : ℚ) - eichlerD p hp2 T) =
      ((p : ℚ) - 1) * ((d16Neighbours p : ℚ) - 691 * cuspT genusNbr p) *
        ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) := by
  have hE := genus_frames hp2 certH (hamPow_orth 2) goodLat_E dot_H2 (hamPow_even_unimodular 2).2.1 ones_H2 T hTe
  have hD := genus_frames hp2 certD d16_orth goodLat_D dot_D16 d16_even_unimodular.2.1 ones_D16 T hTe
  have hvc : ∀ (i j : Fin 2), (vecCount p (classGen i) j : ℚ) = ((p : ℚ) - 1) * genusNbr p i j := by
    intro i j
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have h := Nat.mul_div_cancel' (dvd_vecCount p (classGen i) j)
    rw [genusNbr_eq]
    conv_lhs => rw [← h]
    push_cast [Nat.cast_sub hp1]
    ring
  have h00 := hvc 0 0
  have h01 := hvc 0 1
  have h10 := hvc 1 0
  have h11 := hvc 1 1
  rw [classGen_zero] at h00 h01
  rw [classGen_one] at h10 h11
  have hr0 : (genusNbr p 0 0 : ℚ) + genusNbr p 0 1 = d16Neighbours p := by exact_mod_cast genusNbr_row p hp2 0
  have hr1 : (genusNbr p 1 0 : ℚ) + genusNbr p 1 1 = d16Neighbours p := by exact_mod_cast genusNbr_row p hp2 1
  have hgap : (genusNbr p 0 1 : ℚ) + genusNbr p 1 0 = 691 * (cuspT genusNbr p : ℚ) := by
    have h := (gap_eq_691 genusNbr p (RH.WittSixteen.balancedAt_lattices (Fact.out : p.Prime))).2.1
    simpa [rank16, hp2] using h
  have hE' : (eichlerE p hp2 T : ℚ) = (vecCount p H2 0 : ℚ) * rFrames (latA H2) T +
      (vecCount p H2 1 : ℚ) * rFrames (latA d16Gen) T := by
    rw [eichlerE, ← hE]
    push_cast
    ring
  have hD' : (eichlerD p hp2 T : ℚ) = (vecCount p d16Gen 0 : ℚ) * rFrames (latA H2) T +
      (vecCount p d16Gen 1 : ℚ) * rFrames (latA d16Gen) T := by
    rw [eichlerD, ← hD]
    push_cast
    ring
  rw [hE', hD', h00, h01, h10, h11]
  linear_combination ((p : ℚ) - 1) * (rFrames (latA H2) T : ℚ) * hr0 -
    ((p : ℚ) - 1) * (rFrames (latA d16Gen) T : ℚ) * hr1 -
    ((p : ℚ) - 1) * ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) * hgap

/-- **`CountCL` is a frame identity.** At any `T` where the two degree-`g` theta series differ, `CountCL` for the
lattices' own counts holds exactly when, at every odd prime,
`E_{E8⊕E8}(T) − E_{D16⁺}(T) = (p − 1)·μ₁₆(p)·(r_{E8⊕E8}(T) − r_{D16⁺}(T))`. -/
theorem countCL_iff_frames {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c)
    (hS : rFrames (latA H2) T ≠ rFrames (latA d16Gen) T) :
    CountCL genusNbr ↔ ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2),
      ((eichlerE p hp2 T : ℚ) - eichlerD p hp2 T) =
        ((p : ℚ) - 1) * mu16 p * ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) := by
  rw [countCL_iff_gap genusNbr RH.WittSixteen.wardBalanced16]
  have hS' : ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hS)
  constructor
  · intro h p _ hp2
    rw [frames_eigen hp2 T hTe]
    have hg := h p Fact.out hp2
    rw [gap16, N16_eq] at hg
    rw [show (d16Neighbours p : ℚ) - 691 * cuspT genusNbr p = mu16 p by linarith]
  · intro h p hp hp2
    have : Fact p.Prime := ⟨hp⟩
    have h1 := h p hp2
    rw [frames_eigen hp2 T hTe] at h1
    have hp1 : (p : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      linarith
    have h2 : ((d16Neighbours p : ℚ) - 691 * cuspT genusNbr p) *
        ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) =
        mu16 p * ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) :=
      mul_left_cancel₀ hp1 (by linear_combination h1)
    have h3 := mul_right_cancel₀ hS' h2
    rw [gap16, N16_eq]
    linarith

/-! ## 6. At `D₄`: the Schottky form -/

/-- The Cartan matrix of `D₄` (centre `0`). -/
def cartanD4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, -1, -1, -1; -1, 2, 0, 0; -1, 0, 2, 0; -1, 0, 0, 2]

theorem cartanD4_even : ∀ i, ∃ c : ℤ, cartanD4 i i = 2 * c := fun i => ⟨1, by fin_cases i <;> decide⟩

/-- **(S)**: the degree-4 theta series of `E8 ⊕ E8` and `D16⁺` differ at `D₄`. The record's quick test
(`intake/raw/plans_2026-12-21/eichler_relation/scratch/degree_four_first.sage`) gives `7257600` against `2096640`;
not proved here. -/
def ThetaFourDiffers : Prop := rFrames (latA H2) cartanD4 ≠ rFrames (latA d16Gen) cartanD4

/-- **(I)**: Eichler's degree-4 side at `D₄` is `μ₁₆(p)` times the theta difference. This is the Hecke eigenvalue of the
Schottky form, the Ikeda lift of `Δ` to degree 4 (Chenevier–Lannes; cited, not proved). -/
def SchottkyEigen : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2), ((eichlerE p hp2 cartanD4 : ℚ) - eichlerD p hp2 cartanD4) =
    ((p : ℚ) - 1) * mu16 p * ((rFrames (latA H2) cartanD4 : ℚ) - rFrames (latA d16Gen) cartanD4)

/-- **`CountCL` from the Schottky form**: the `D₄` difference and the Ikeda eigenvalue give `CountCL` for the lattices'
own counts. -/
theorem countCL_of_schottky (hS : ThetaFourDiffers) (hI : SchottkyEigen) : CountCL genusNbr :=
  (countCL_iff_frames cartanD4 cartanD4_even hS).mpr hI

/-- **`CountCL` gives the frame identity at every `T`**, the Schottky one included, with no hypothesis on `T`. -/
theorem frames_of_countCL (hC : CountCL genusNbr) {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ)
    (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((eichlerE p hp2 T : ℚ) - eichlerD p hp2 T) =
      ((p : ℚ) - 1) * mu16 p * ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) := by
  rw [frames_eigen hp2 T hTe]
  have hg := ((countCL_iff_gap genusNbr RH.WittSixteen.wardBalanced16).mp hC) p Fact.out hp2
  rw [gap16, N16_eq] at hg
  rw [show (d16Neighbours p : ℚ) - 691 * cuspT genusNbr p = mu16 p by linarith]

theorem schottky_of_countCL (hC : CountCL genusNbr) : SchottkyEigen :=
  fun p _ hp2 => frames_of_countCL hC cartanD4 cartanD4_even p hp2

/-- **The frame identity at one prime where `CountCL` holds**, at every `T`. -/
theorem frames_of_countCLAt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hC : RH.Rank16Joins.CountCLAt genusNbr p) {g : ℕ}
    (T : Matrix (Fin g) (Fin g) ℤ) (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c) :
    ((eichlerE p hp2 T : ℚ) - eichlerD p hp2 T) =
      ((p : ℚ) - 1) * mu16 p * ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) := by
  rw [frames_eigen hp2 T hTe]
  have hg := RH.Rank16Joins.gap_of_countCLAt (Fact.out : p.Prime) hC
  rw [gap16, N16_eq] at hg
  rw [show (d16Neighbours p : ℚ) - 691 * cuspT genusNbr p = mu16 p by linarith]

theorem mu16_three : mu16 3 = 100800 := by
  simp only [mu16, Finset.sum_range_succ, Finset.sum_range_zero, RH.Rank16Joins.tau_three_of_lattice.2]
  norm_num

/-- **At `p = 3`, Eichler's relation in every degree `g` on the rank-16 genus, from the lattices**: the tree's count
`RH.Rank16Joins.countCLAt_three` (`4147200` neighbours of `E8 ⊕ E8` are `D16⁺`) gives, at every `T`,
`E_{E8⊕E8}(T) − E_{D16⁺}(T) = 2 · 100800 · (r_{E8⊕E8}(T) − r_{D16⁺}(T))`. At `T = D₄` this is the Hecke relation of the
Schottky form at 3. -/
theorem frames_three {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c) :
    ((eichlerE 3 (by norm_num) T : ℚ) - eichlerD 3 (by norm_num) T) =
      2 * 100800 * ((rFrames (latA H2) T : ℚ) - rFrames (latA d16Gen) T) := by
  rw [frames_of_countCLAt 3 (by norm_num) RH.Rank16Joins.countCLAt_three T hTe, mu16_three]
  norm_num

/-- **The Schottky relation at `p = 3`**, a theorem: `SchottkyEigen`'s identity at the first odd prime. -/
theorem schottky_three :
    ((eichlerE 3 (by norm_num) cartanD4 : ℚ) - eichlerD 3 (by norm_num) cartanD4) =
      2 * 100800 * ((rFrames (latA H2) cartanD4 : ℚ) - rFrames (latA d16Gen) cartanD4) :=
  frames_three cartanD4 cartanD4_even

end Rank16

end RH.EichlerProof

#print axioms RH.EichlerProof.exists_stepA
#print axioms RH.EichlerProof.ones_mem_of_dual
#print axioms RH.EichlerProof.ncard_frames_isIsom
#print axioms RH.EichlerProof.nbr_isIsom_d16
#print axioms RH.EichlerProof.genus_frames
#print axioms RH.EichlerProof.frames_eigen
#print axioms RH.EichlerProof.countCL_iff_frames
#print axioms RH.EichlerProof.countCL_of_schottky
#print axioms RH.EichlerProof.schottky_of_countCL
#print axioms RH.EichlerProof.frames_three
#print axioms RH.EichlerProof.schottky_three
