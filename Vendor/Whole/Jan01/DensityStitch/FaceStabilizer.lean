import Vendor.Whole.Dec29.SymplecticCodes.CSS
import Vendor.Whole.Dec25.ToricCode.FaceDistance

/-!
# The flux code of the 4D lattice is a stabilizer code

Tom, 2027-01-01: "what ever happeend to my density functional theorm clock and codes".

`Vendor/Whole/Dec29/SymplecticCodes/Toric.lean` joined the toric code of the plane to the stabilizer codes, and listed under "What is not here" the four-dimensional `RH.CubeGlue.faceCode`, "its checks would be the cubes and the links; not joined here". Here it is.

* `linkChecks`: the span of the rules at the links. **`orth_linkChecks`**: its dual is `faceCode`.
* `faceStab = css linkChecks cubes`. **`faceStab_isotropic`**: the checks commute, because a cube obeys the rule at every link (`cubes_le`). **`orthogonal_faceStab`**: its symplectic complement.
* **`face_distance`**: an operator that commutes with every check and whose `Z`-part is not made of cubes acts on at least `L²` faces (`RH.ToricCode.sq_le_weight`). **`face_distance_attained`**: a wrapping plane acts on exactly `L²`.

The words of `faceCode` over `ℤ/2` contain the flux patterns of the 4D Wilson action of `SU(2)` (`RH.CubeGlue.flux_codeword`), and over `ℤ/N` those of `SU(N)` (`colour_codeword`).

**The other side.** `plane_sub_mem`: two parallel planes differ by cubes. **`coface_distance`**: over a field, a word orthogonal to every cube and not made of link rules has at least `L²` nonzero faces: it meets one of the six planes, so every one of the `L²` planes parallel to it, and these are disjoint. Over `ℤ/2` the twisted fluxes are `RH.CentreStitch.twisted_area`.
**`face_code_distance`**: so over every field the code has distance `L²`, on both sides.

**Not here.** The other side over a ring that is not a field (`ℤ/N`, `N` composite).

**Triviality check.** On the flux side the content is in `cubes_le` and `sq_le_weight`. `coface_distance` is new here; its inputs are `faceCode_eq` and `mem_cubes_iff`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityStitch

open StatementsV3 RH.CubeGlue RH.ColourGlue RH.SymplecticCodes Matrix

variable {R : Type} [CommRing R] {L : ℕ} [NeZero L]

/-- The rule at a link, as a word. -/
def linkWord (R : Type) [CommRing R] (l : Link L) : Face L → R := fun p => (turn p l : R)

/-- The span of the rules at the links. -/
def linkChecks (R : Type) [CommRing R] (L : ℕ) [NeZero L] : Submodule R (Face L → R) := Submodule.span R (Set.range (linkWord R))

/-- **The dual of the link rules is the flux code.** -/
theorem orth_linkChecks : orth (linkChecks R L) = faceCode R L := by
  ext c
  rw [mem_orth, mem_faceCode]
  constructor
  · exact fun h l => h _ (Submodule.subset_span ⟨l, rfl⟩)
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h l
    | zero => exact zero_dotProduct c
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- **The stabilizer of the flux code**: the link rules as `X`-checks, the cubes as `Z`-checks. -/
def faceStab (R : Type) [CommRing R] (L : ℕ) [NeZero L] : Submodule R ((Face L → R) × (Face L → R)) := css (linkChecks R L) (cubes R L)

/-- **The checks commute.** -/
theorem faceStab_isotropic : Isotropic (faceStab R L) := by
  rw [faceStab, css_isotropic_iff, orth_linkChecks]
  exact cubes_le

/-- What commutes with every check. -/
theorem orthogonal_faceStab : sympForm.orthogonal (faceStab R L) = css (orth (cubes R L)) (faceCode R L) := by
  rw [faceStab, orthogonal_css, orth_linkChecks]

/-- **Distance `L²` on the flux side.** -/
theorem face_distance [DecidableEq R] : ∀ u ∈ sympForm.orthogonal (faceStab R L), u.2 ∉ cubes R L → L ^ 2 ≤ swt u := by
  rw [orthogonal_faceStab]
  exact fun u hu h => (RH.ToricCode.sq_le_weight hu.2 h).trans (card_snd_le_swt u)

/-- **It is attained**, by a plane of faces that wraps round the lattice. -/
theorem face_distance_attained [Nontrivial R] [DecidableEq R] (q : Pair) :
    ∃ u ∈ sympForm.orthogonal (faceStab R L), u.2 ∉ cubes R L ∧ swt u = L ^ 2 := by
  refine ⟨(0, planeWord R q 0), ?_, RH.ToricCode.planeWord_not_mem_cubes q 0, ?_⟩
  · rw [orthogonal_faceStab]
    exact ⟨Submodule.zero_mem _, planeWord_mem q 0⟩
  · rw [swt]
    simp only [Pi.zero_apply, ne_eq, not_true_eq_false, false_or]
    exact RH.ToricCode.planeWord_weight q 0

/-! ## The other side, over a field -/

/-- **Two parallel planes differ by cubes.** -/
theorem plane_sub_mem (q : Pair) (y z : LatticeSite L) : planeWord R q y - planeWord R q z ∈ cubes R L :=
  (mem_cubes_iff (Submodule.sub_mem _ (planeWord_mem q y) (planeWord_mem q z))).2 fun r => by rw [map_sub, wrap_plane, wrap_plane, sub_self]

theorem off_pair : ∀ q : Pair, ∃ i j : Fin 4, i ≠ j ∧ (i ≠ q.1.1 ∧ i ≠ q.1.2) ∧ (j ≠ q.1.1 ∧ j ≠ q.1.2) := by decide

variable {K : Type} [Field K]

/-- Over a field a word that is orthogonal to the whole dual of `C` lies in `C`. -/
theorem exists_orth_ne {ι : Type} [Fintype ι] [DecidableEq ι] {C : Submodule K (ι → K)} {x : ι → K} (hx : x ∉ C) : ∃ c ∈ orth C, x ⬝ᵥ c ≠ 0 := by
  obtain ⟨f, hf, hC⟩ := Submodule.exists_le_ker_of_notMem hx
  have e : ∀ w : ι → K, w ⬝ᵥ (fun i => f (Pi.single i 1)) = f w := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  exact ⟨_, mem_orth.2 fun w hw => by rw [e]; exact hC hw, by rw [e]; exact hf⟩

/-- **Distance `L²` on the other side**: over a field, a word orthogonal to every cube and not made of link rules has at least `L²` nonzero faces. -/
theorem coface_distance [DecidableEq K] {x : Face L → K} (hx : x ∈ orth (cubes K L)) (h : x ∉ linkChecks K L) :
    L ^ 2 ≤ (Finset.univ.filter fun p => x p ≠ 0).card := by
  have hcube : ∀ c ∈ cubes K L, x ⬝ᵥ c = 0 := fun c hc => by rw [dotProduct_comm]; exact hx c hc
  obtain ⟨c, hc, hne⟩ := exists_orth_ne h
  rw [orth_linkChecks] at hc
  -- it meets one of the six planes
  obtain ⟨q, hq⟩ : ∃ q : Pair, x ⬝ᵥ planeWord K q (0 : LatticeSite L) ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := hcube _ (codeword_decomp hc)
    rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_zero fun q _ => by rw [dotProduct_smul, hn q, smul_zero], sub_zero] at h1
    exact hne h1
  -- so every plane parallel to it
  have hall : ∀ y : LatticeSite L, x ⬝ᵥ planeWord K q y ≠ 0 := fun y h0 => by
    have h1 := hcube _ (plane_sub_mem q y 0)
    rw [dotProduct_sub, h0, zero_sub, neg_eq_zero] at h1
    exact hq h1
  have hface : ∀ y : LatticeSite L, ∃ p : Face L, x p ≠ 0 ∧ ∀ i, i ≠ q.1.1 → i ≠ q.1.2 → p.1 i = y i := fun y => by
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hall y)
    refine ⟨p, left_ne_zero_of_mul hp, ?_⟩
    have h2 := right_ne_zero_of_mul hp
    unfold planeWord at h2
    by_contra h3
    exact h2 (if_neg fun h4 => h3 h4.2)
  obtain ⟨i, j, hij, hi, hj⟩ := off_pair q
  choose f hf1 hf2 using hface
  let y : ZMod L × ZMod L → LatticeSite L := fun ab => Function.update (Function.update 0 i ab.1) j ab.2
  rw [← RH.ToricCode.card_places, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun ab => f (y ab)) (fun ab _ => by simpa using hf1 (y ab)) ?_
  intro a _ b _ hab
  have hab' : f (y a) = f (y b) := hab
  have h1 : y a i = y b i := by rw [← hf2 (y a) i hi.1 hi.2, ← hf2 (y b) i hi.1 hi.2, hab']
  have h2 : y a j = y b j := by rw [← hf2 (y a) j hj.1 hj.2, ← hf2 (y b) j hj.1 hj.2, hab']
  simp only [y, Function.update_of_ne hij, Function.update_self] at h1 h2
  exact Prod.ext h1 h2

/-- **The flux code of the 4D lattice has distance `L²`**: over a field, whatever commutes with every check and is not a check acts on at least `L²` faces. -/
theorem face_code_distance [DecidableEq K] : ∀ u ∈ sympForm.orthogonal (faceStab K L), u ∉ faceStab K L → L ^ 2 ≤ swt u := by
  rw [orthogonal_faceStab]
  exact css_swt_ge (fun _ hx h => coface_distance hx h) (fun _ hz h => RH.ToricCode.sq_le_weight hz h)

end RH.DensityStitch
