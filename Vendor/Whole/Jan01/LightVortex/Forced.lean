import Vendor.Whole.Jan01.LightVortex.TimeCount
import Vendor.Whole.Dec24.WittEight.Mordell
import Vendor.Whole.Dec24.WittSixteen.RankEight.Count

/-!
# What forces the shadow: a perfect lattice with one time and with light is `E₈ ⊕ U`, or larger

Tom, 2027-01-01: "prove that nature is this shadow and all this". A theorem cannot say what nature is; it can say what follows from what, so that only the "what" is left to ask nature. Here are the assumptions, each in one line, and everything after them is proved.

`Perfect G`, for a lattice of charges `ℤᵈ` with the form `G`:
1. **whole and even**: the products are whole numbers and every norm is even;
2. **self-dual**: every whole-number reading of the charges is the product with a charge (`G` is invertible over the whole numbers);
3. **one time**: off one real direction the form is positive;
4. **light**: some charge but zero has norm zero.

* **`perfect_split`**: then the lattice is a plane of light `U` and a positive, even, self-dual lattice, for every `d`.
* **`perfect_dimension`**: so `d ≡ 2 (mod 8)`; and **`ten_or_more`**: with more than two dimensions, at least ten.
* **`perfect_ten`**: in ten dimensions it is `E₈ ⊕ U`, the lattice of `Leaf.lean`, in other coordinates. By the tree's theorem of Mordell (`RH.WittEight.mordellR8`).
* **`forced_shadow`**: so for every such lattice of ten dimensions there is space-time of four, `3 + 1`, with its own metric, moved by a symmetry of the lattice as by a boost and a turn, where different charges have different shadows, charges that are light have mass, and `n ≥ 2` is prime exactly if the shadows of the light of energy `n` are `240 (n³ + 1)`.
* **Gravity has this lattice.** `walls_are_charges`: the walls of the universe of eleven dimensions near its singularity (`RH.WallLattice`), with the form of DeWitt, are the charges of `E₈ ⊕ U`; **`volume_is_time`**: and the one time is the volume of the universe.
* With `leaf_dimension`: a leaf with the scale and some of the turns has waves and one empty space only if it has four dimensions.

**What is left to ask nature**: whether its charges are such a lattice, whether it has the least dimension that is allowed past two, and whether space-time is the leaf of its symmetry. These are not proved here or anywhere.

**Triviality check.** The splitting is the classical first step of Milnor's classification of indefinite self-dual lattices; that light exists is assumed, where the full theorem derives it from five dimensions on. Mordell's theorem does the work in ten.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix RH.PlaneJoins RH.LehmerMahler RH.WittEight RH.WittSixteen

/-! ## 1. Positive lattices of rank eight are one -/

/-- A real vector of whole numbers. -/
def rl {n : ℕ} (v : Fin n → ℤ) : Fin n → ℝ := fun i => (v i : ℝ)

theorem rl_dot {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) : rl v ⬝ᵥ (G.map (Int.cast : ℤ → ℝ) *ᵥ rl w) = ((v ⬝ᵥ (G *ᵥ w) : ℤ) : ℝ) := by
  simp only [rl, dotProduct, mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

theorem even_form {n : ℕ} (E : EvenGram n) (v : Fin n → ℤ) : ∃ k : ℤ, v ⬝ᵥ (E.G *ᵥ v) = 2 * k := by
  have h : ∀ s : Finset (Fin n), ∃ k : ℤ, ∑ i ∈ s, ∑ j ∈ s, v i * E.G i j * v j = 2 * k := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨m, hm⟩ := E.even a
      refine ⟨k + m * v a * v a + ∑ j ∈ s, v a * E.G a j * v j, ?_⟩
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
      have hs : ∑ i ∈ s, v i * E.G i a * v a = ∑ j ∈ s, v a * E.G a j * v j := Finset.sum_congr rfl fun j _ => by
        have := congrFun (congrFun E.symm a) j
        rw [Matrix.transpose_apply] at this
        rw [this]; ring
      rw [hs, hk, hm]; ring
  obtain ⟨k, hk⟩ := h Finset.univ
  refine ⟨k, hk ▸ ?_⟩
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- An even self-dual positive lattice of rank eight, drawn in space: the image of `E₈`. -/
theorem drawn (E : EvenGram 8) (hdet : E.G.det = 1) (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) :
    ∃ A : Matrix (Fin 8) (Fin 8) ℝ, Aᵀ * A = (2 : ℝ) • E.G.map (Int.cast : ℤ → ℝ) ∧ ∀ x : Fin 8 → ℝ, x ∈ e8R ↔ ∃ v : Fin 8 → ℤ, A *ᵥ rl v = x := by
  obtain ⟨B, hB⟩ := RankN.gram_factor _ hpos
  obtain ⟨C, hC⟩ : ∃ C, C = (√2 : ℝ) • B := ⟨_, rfl⟩
  have hCC : Cᵀ * C = (2 : ℝ) • E.G.map (Int.cast : ℤ → ℝ) := by
    rw [hC, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (by norm_num), hB]
  have hdot : ∀ v w : Fin 8 → ℝ, (C *ᵥ v) ⬝ᵥ (C *ᵥ w) = 2 * (v ⬝ᵥ (E.G.map (Int.cast : ℤ → ℝ) *ᵥ w)) := fun v w => by
    rw [← vecMul_transpose C v, ← dotProduct_mulVec, mulVec_mulVec, hCC, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdR : (E.G.map (Int.cast : ℤ → ℝ)).det = 1 := by
    have := (Int.castRingHom ℝ).map_det E.G
    rw [hdet, map_one] at this
    exact this.symm
  have hCd : C.det ≠ 0 := fun h => by
    have h1 := congrArg Matrix.det hCC
    rw [det_mul, h, mul_zero, det_smul, hdR] at h1
    norm_num at h1
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hCd
  let L : AddSubgroup (Fin 8 → ℝ) := AddMonoidHom.range
    { toFun := fun v : Fin 8 → ℤ => C *ᵥ rl v
      map_zero' := by have : rl (0 : Fin 8 → ℤ) = 0 := by funext i; simp [rl]
                      rw [this, mulVec_zero]
      map_add' := fun v w => by have : rl (v + w) = rl v + rl w := by funext i; simp [rl]
                                rw [this, mulVec_add] }
  have hL : ∀ x, x ∈ L ↔ ∃ v, C *ᵥ rl v = x := fun x => Iff.rfl
  obtain ⟨g, hg, hgL⟩ := mordellR8 (L := L) (by
    rintro x ⟨v, rfl⟩
    obtain ⟨k, hk⟩ := even_form E v
    refine ⟨k, ?_⟩
    show (C *ᵥ rl v) ⬝ᵥ (C *ᵥ rl v) = _
    rw [hdot, rl_dot, hk]; push_cast; ring) (fun x => by
    constructor
    · intro h
      obtain ⟨c, rfl⟩ : ∃ c, C *ᵥ c = x := ⟨C⁻¹ *ᵥ x, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hCu, one_mulVec]⟩
      have h1 : ∀ i, ∃ z : ℤ, (E.G.map (Int.cast : ℤ → ℝ) *ᵥ c) i = z := fun i => by
        obtain ⟨z, hz⟩ := h (C *ᵥ rl (Pi.single i 1)) ⟨_, rfl⟩
        refine ⟨z, ?_⟩
        rw [dotProduct_comm, hdot] at hz
        have h2 : rl (Pi.single i 1 : Fin 8 → ℤ) = Pi.single i 1 := by funext j; by_cases hj : j = i <;> simp [rl, hj]
        rw [h2, single_dotProduct, one_mul] at hz
        linarith
      choose z hz using h1
      refine ⟨E.G⁻¹ *ᵥ z, ?_⟩
      show C *ᵥ rl (E.G⁻¹ *ᵥ z) = C *ᵥ c
      congr 1
      have h3 : E.G.map (Int.cast : ℤ → ℝ) *ᵥ c = rl z := funext hz
      have hGu : IsUnit (E.G.map (Int.cast : ℤ → ℝ)).det := by rw [hdR]; exact isUnit_one
      have h4 : E.G.map (Int.cast : ℤ → ℝ) *ᵥ rl (E.G⁻¹ *ᵥ z) = rl z := by
        have h5 : ∀ v : Fin 8 → ℤ, E.G.map (Int.cast : ℤ → ℝ) *ᵥ rl v = rl (E.G *ᵥ v) := fun v => by funext i; simp [rl, mulVec, dotProduct]
        rw [h5, mulVec_mulVec, Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one), one_mulVec]
      have h6 := h4.trans h3.symm
      have h7 := congrArg ((E.G.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ ·) h6
      simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu] using h7
    · rintro ⟨v, rfl⟩ y ⟨w, rfl⟩
      exact ⟨v ⬝ᵥ (E.G *ᵥ w), by show (C *ᵥ rl v) ⬝ᵥ (C *ᵥ rl w) = _; rw [hdot, rl_dot]⟩)
  -- go back to `E₈` itself
  refine ⟨LinearMap.toMatrix' g.symm.toLinearMap * C, ?_, fun x => ?_⟩
  · have hgs : ∀ x y, g.symm x ⬝ᵥ g.symm y = x ⬝ᵥ y := fun x y => by rw [← hg, g.apply_symm_apply, g.apply_symm_apply]
    have ho : (LinearMap.toMatrix' g.symm.toLinearMap)ᵀ * LinearMap.toMatrix' g.symm.toLinearMap = 1 := by
      ext i j
      have h1 := hgs (Pi.single i 1) (Pi.single j 1)
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, LinearMap.toMatrix'_apply]
      have h2 : ∀ k : Fin 8, (fun l => if l = k then (1 : ℝ) else 0) = Pi.single k 1 := fun k => by funext l; simp [Pi.single_apply]
      simp only [dotProduct, LinearEquiv.coe_coe] at h1 ⊢
      refine Eq.trans ?_ (h1.trans ?_)
      · exact Finset.sum_congr rfl fun k _ => by congr 1
      · simp [Pi.single_apply, eq_comm]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ C, ho, Matrix.one_mul, hCC]
  · have h1 : ∀ v, (LinearMap.toMatrix' g.symm.toLinearMap * C) *ᵥ v = g.symm (C *ᵥ v) := fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; rfl
    simp only [h1]
    constructor
    · intro hx
      have h2 : g x ∈ L := by rw [hgL]; exact ⟨x, hx, rfl⟩
      obtain ⟨v, hv⟩ := h2
      exact ⟨v, by rw [show C *ᵥ rl v = g x from hv, g.symm_apply_apply]⟩
    · rintro ⟨v, rfl⟩
      have h2 : C *ᵥ rl v ∈ L := ⟨v, rfl⟩
      rw [hgL] at h2
      obtain ⟨y, hy, hy'⟩ := h2
      rw [← show g y = C *ᵥ rl v from hy', g.symm_apply_apply]; exact hy

/-- **Mordell's theorem for two forms**: two even self-dual positive lattices of rank eight are one lattice. -/
theorem mordell_two (E F : EvenGram 8) (hE : E.G.det = 1) (hF : F.G.det = 1) (pE : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) (pF : (F.G.map (Int.cast : ℤ → ℝ)).PosDef) :
    ∃ f : (Fin 8 → ℤ) ≃ₗ[ℤ] (Fin 8 → ℤ), ∀ v w, f v ⬝ᵥ (F.G *ᵥ f w) = v ⬝ᵥ (E.G *ᵥ w) := by
  obtain ⟨A, hA, mA⟩ := drawn E hE pE
  obtain ⟨B, hB, mB⟩ := drawn F hF pF
  have dot : ∀ (G : Matrix (Fin 8) (Fin 8) ℤ) (C : Matrix (Fin 8) (Fin 8) ℝ), Cᵀ * C = (2 : ℝ) • G.map (Int.cast : ℤ → ℝ) → ∀ v w : Fin 8 → ℤ, (C *ᵥ rl v) ⬝ᵥ (C *ᵥ rl w) = 2 * ((v ⬝ᵥ (G *ᵥ w) : ℤ) : ℝ) := fun G C h v w => by
    rw [← vecMul_transpose C, ← dotProduct_mulVec, mulVec_mulVec, h, smul_mulVec, dotProduct_smul, smul_eq_mul, rl_dot]
  have inj : ∀ (G : Matrix (Fin 8) (Fin 8) ℤ) (C : Matrix (Fin 8) (Fin 8) ℝ), Cᵀ * C = (2 : ℝ) • G.map (Int.cast : ℤ → ℝ) → (G.map (Int.cast : ℤ → ℝ)).PosDef → ∀ v w : Fin 8 → ℤ, C *ᵥ rl v = C *ᵥ rl w → v = w := fun G C h hp v w e => by
    have h1 : C *ᵥ rl (v - w) = 0 := by
      have : rl (v - w) = rl v - rl w := by funext i; simp [rl]
      rw [this, mulVec_sub, e, sub_self]
    have h2 := dot G C h (v - w) (v - w)
    rw [h1, dotProduct_zero, ← rl_dot] at h2
    by_contra hne
    have h3 := hp.dotProduct_mulVec_pos (x := rl (v - w)) (fun h0 => hne (sub_eq_zero.1 (funext fun i => by have := congrFun h0 i; simpa [rl] using this)))
    have h4 : star (rl (v - w)) = rl (v - w) := star_trivial _
    rw [h4] at h3
    linarith
  have ex : ∀ v : Fin 8 → ℤ, ∃ w : Fin 8 → ℤ, B *ᵥ rl w = A *ᵥ rl v := fun v => (mB _).1 ((mA _).2 ⟨v, rfl⟩)
  have ey : ∀ v : Fin 8 → ℤ, ∃ w : Fin 8 → ℤ, A *ᵥ rl w = B *ᵥ rl v := fun v => (mA _).1 ((mB _).2 ⟨v, rfl⟩)
  choose f hf using ex
  choose g hg using ey
  have add : ∀ v w : Fin 8 → ℤ, rl (v + w) = rl v + rl w := fun v w => by funext i; simp [rl]
  let φ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ) := AddMonoidHom.mk' f fun v w => inj F.G B hB pF _ _ (by rw [hf, add, add, mulVec_add, mulVec_add, hf, hf])
  refine ⟨LinearEquiv.ofBijective φ.toIntLinearMap ⟨fun v w h => inj E.G A hA pE _ _ (by rw [← hf v, ← hf w]; exact congrArg (fun z => B *ᵥ rl z) h), fun w => ⟨g w, inj F.G B hB pF _ _ ((hf _).trans (hg w))⟩⟩, fun v w => ?_⟩
  have h1 := dot F.G B hB (f v) (f w)
  rw [hf, hf, dot E.G A hA] at h1
  have h2 : ((f v ⬝ᵥ (F.G *ᵥ f w) : ℤ) : ℝ) = ((v ⬝ᵥ (E.G *ᵥ w) : ℤ) : ℝ) := by linarith
  exact_mod_cast h2

/-! ## 2. The lattice with one time and light -/

/-- **A perfect lattice of charges with one time and with light.** -/
structure Perfect {d : ℕ} (G : Matrix (Fin d) (Fin d) ℤ) : Prop where
  symm : Gᵀ = G
  even : ∀ i, Even (G i i)
  selfdual : IsUnit G.det
  one_time : ∃ γ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ v, γ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (G.map (Int.cast : ℤ → ℝ) *ᵥ v)
  light : ∃ e : Fin d → ℤ, e ≠ 0 ∧ e ⬝ᵥ (G *ᵥ e) = 0

set_option maxHeartbeats 3200000 in
/-- **It is a plane of light and a positive even self-dual lattice.** -/
theorem perfect_split {n : ℕ} {G : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ} (h : Perfect G) : ∃ (E : EvenGram n) (f : ((Fin n → ℤ) × ℤ × ℤ) ≃ₗ[ℤ] (Fin (n + 2) → ℤ)),
    E.G.det = 1 ∧ (E.G.map (Int.cast : ℤ → ℝ)).PosDef ∧ ∀ x y, f x ⬝ᵥ (G *ᵥ f y) = x.1 ⬝ᵥ (E.G *ᵥ y.1) + x.2.1 * y.2.2 + x.2.2 * y.2.1 := by
  obtain ⟨γ, hγ⟩ := h.one_time
  obtain ⟨e₀, he0, hn0⟩ := h.light
  let B : LinearMap.BilinForm ℤ (Fin (n + 2) → ℤ) := Matrix.toBilin' G
  have hB : ∀ x y, B x y = x ⬝ᵥ (G *ᵥ y) := fun x y => Matrix.toBilin'_apply' G x y
  have hs : ∀ x y, B x y = B y x := fun x y => by rw [hB, hB, dotProduct_mulVec, ← mulVec_transpose, h.symm, dotProduct_comm]
  have hev : ∀ x, ∃ k : ℤ, B x x = 2 * k := fun x => by rw [hB]; exact even_form ⟨G, h.symm, h.even⟩ x
  -- every reading is a product
  have hrep : ∀ φ : (Fin (n + 2) → ℤ) →ₗ[ℤ] ℤ, ∃ x, ∀ y, B x y = φ y := fun φ => by
    refine ⟨G⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun y => ?_⟩
    rw [hs, hB, mulVec_mulVec, Matrix.mul_nonsing_inv _ h.selfdual, one_mulVec]
    conv_rhs => rw [pi_eq_sum_univ' y, map_sum]
    rw [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  -- a primitive ray of light and a reading that is one on it
  obtain ⟨e, hee, φ, hφ⟩ : ∃ e, B e e = 0 ∧ ∃ φ : (Fin (n + 2) → ℤ) →ₗ[ℤ] ℤ, φ e = 1 := by
    let S : Submodule ℤ ℤ := LinearMap.range (LinearMap.applyₗ e₀ : ((Fin (n + 2) → ℤ) →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ)
    obtain ⟨m, hm⟩ := (IsPrincipalIdealRing.principal S).principal
    have hmem : ∀ i, ∃ c : ℤ, c * m = e₀ i := fun i => by
      have h1 : e₀ i ∈ S := ⟨LinearMap.proj i, rfl⟩
      rw [hm, Submodule.mem_span_singleton] at h1
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by simpa using hc⟩
    choose c hc using hmem
    have h2 : m ∈ S := by rw [hm]; exact Submodule.mem_span_singleton_self m
    obtain ⟨φ, hφ⟩ := h2
    have hec : e₀ = m • c := by funext i; rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact (hc i).symm
    have hm0 : m ≠ 0 := by rintro rfl; exact he0 (by rw [hec, zero_smul])
    refine ⟨c, ?_, φ, ?_⟩
    · rw [← hB, hec] at hn0
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hn0
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hn0).resolve_left hm0)).resolve_left hm0
    · have h3 : φ e₀ = m := hφ
      rw [hec, map_smul, smul_eq_mul] at h3
      exact mul_left_cancel₀ hm0 (by rw [h3, mul_one])
  obtain ⟨f₀, hf0⟩ := hrep φ
  obtain ⟨k, hk⟩ := hev f₀
  obtain ⟨f, hff, hef⟩ : ∃ f, B f f = 0 ∧ B e f = 1 := by
    have h1 : B f₀ e = 1 := by rw [hf0, hφ]
    have h2 : B e f₀ = 1 := by rw [hs, h1]
    refine ⟨f₀ - k • e, ?_, ?_⟩
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hk, h1, h2, hee]; ring
    · simp only [map_sub, map_smul, smul_eq_mul, h2, hee]; ring
  have hfe : B f e = 1 := by rw [hs, hef]
  -- what is left over from the plane
  let M : Submodule ℤ (Fin (n + 2) → ℤ) := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
  have hM : ∀ x, x ∈ M ↔ B e x = 0 ∧ B f x = 0 := fun x => Iff.rfl
  have hπ : ∀ x, x - B f x • e - B e x • f ∈ M := fun x => by
    rw [hM]
    constructor <;> simp only [map_sub, map_smul, smul_eq_mul, hee, hef, hfe, hff] <;> ring
  let ψ : (M × ℤ × ℤ) ≃ₗ[ℤ] (Fin (n + 2) → ℤ) :=
    { toFun := fun x => (x.1 : Fin (n + 2) → ℤ) + x.2.1 • e + x.2.2 • f
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
      invFun := fun x => (⟨_, hπ x⟩, B f x, B e x)
      left_inv := fun x => by
        have h1 := (hM _).1 x.1.2
        have a : B f ((x.1 : Fin (n + 2) → ℤ) + x.2.1 • e + x.2.2 • f) = x.2.1 := by simp only [map_add, map_smul, smul_eq_mul, h1.2, hfe, hff]; ring
        have b : B e ((x.1 : Fin (n + 2) → ℤ) + x.2.1 • e + x.2.2 • f) = x.2.2 := by simp only [map_add, map_smul, smul_eq_mul, h1.1, hee, hef]; ring
        refine Prod.ext (Subtype.ext ?_) (Prod.ext a b)
        simp only [a, b]; abel
      right_inv := fun x => by simp only; abel }
  have hrank : Module.finrank ℤ M = n := by
    have h1 := ψ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h1
    omega
  let b : Module.Basis (Fin n) ℤ M := Module.finBasisOfFinrankEq ℤ M hrank
  let E : Matrix (Fin n) (Fin n) ℤ := fun i j => B (b i) (b j)
  have hEf : ∀ v w : Fin n → ℤ, B (b.equivFun.symm v : M) (b.equivFun.symm w : M) = v ⬝ᵥ (E *ᵥ w) := fun v w => by
    simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, dotProduct, mulVec, E, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hEs : Eᵀ = E := by ext i j; exact hs _ _
  have hEe : ∀ i, Even (E i i) := fun i => by obtain ⟨k, hk⟩ := hev (b i); exact ⟨k, by show B (b i) (b i) = _; rw [hk]; ring⟩
  -- it is self-dual
  have hEu : IsUnit E.det := by
    have h1 : ∀ j : Fin n, ∃ c : Fin n → ℤ, ∀ i, (E *ᵥ c) i = if i = j then 1 else 0 := fun j => by
      obtain ⟨x, hx⟩ := hrep ((LinearMap.proj j ∘ₗ b.equivFun.toLinearMap) ∘ₗ (LinearMap.fst ℤ M (ℤ × ℤ)) ∘ₗ ψ.symm.toLinearMap)
      refine ⟨b.equivFun ⟨_, hπ x⟩, fun i => ?_⟩
      have h2 : (E *ᵥ b.equivFun ⟨_, hπ x⟩) i = B (b i) (x - B f x • e - B e x • f) := by
        have h3 := hEf (Pi.single i 1) (b.equivFun ⟨_, hπ x⟩)
        rw [LinearEquiv.symm_apply_apply, single_dotProduct, one_mul] at h3
        rw [← h3]
        congr 2
        simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]
      have h4 := (hM _).1 (b i).2
      have h5 : ψ.symm (b i : Fin (n + 2) → ℤ) = (b i, 0, 0) := by
        rw [LinearEquiv.symm_apply_eq]; show _ = (b i : Fin (n + 2) → ℤ) + (0 : ℤ) • e + (0 : ℤ) • f; simp
      have h6 := hx (b i)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h5, LinearMap.fst_apply, LinearMap.proj_apply, Module.Basis.equivFun_self] at h6
      rw [h2]
      simp only [map_sub, map_smul, smul_eq_mul, hs (b i) e, hs (b i) f, h4.1, h4.2, mul_zero, sub_zero]
      rw [hs, h6]
    choose c hc using h1
    have h2 : E * (Matrix.of fun i j => c j i) = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hc j i
    have h3 := congrArg Matrix.det h2
    rw [det_mul, det_one] at h3
    exact IsUnit.of_mul_eq_one _ h3
  -- it is positive
  let BR : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) → ℝ := fun v w => v ⬝ᵥ (G.map (Int.cast : ℤ → ℝ) *ᵥ w)
  have bA : ∀ u v w, BR (u + v) w = BR u w + BR v w := fun u v w => add_dotProduct _ _ _
  have bS : ∀ (c : ℝ) v w, BR (c • v) w = c * BR v w := fun c v w => smul_dotProduct _ _ _
  have bC : ∀ v w, BR v w = BR w v := fun v w => by
    have : (G.map (Int.cast : ℤ → ℝ))ᵀ = G.map (Int.cast : ℤ → ℝ) := by rw [← Matrix.transpose_map, h.symm]
    show v ⬝ᵥ _ = w ⬝ᵥ _
    rw [dotProduct_mulVec, ← mulVec_transpose, this, dotProduct_comm]
  have bI : ∀ x y : Fin (n + 2) → ℤ, BR (rl x) (rl y) = ((B x y : ℤ) : ℝ) := fun x y => by rw [hB]; exact rl_dot G x y
  have bsum : ∀ (v : Fin n → ℝ) (w : Fin (n + 2) → ℝ), BR (∑ i, v i • rl (b i : Fin (n + 2) → ℤ)) w = ∑ i, v i * BR (rl (b i : Fin (n + 2) → ℤ)) w := fun v w => by
    show (∑ i, v i • rl (b i : Fin (n + 2) → ℤ)) ⬝ᵥ _ = _
    rw [sum_dotProduct]; exact Finset.sum_congr rfl fun i _ => smul_dotProduct _ _ _
  have hEp : (E.map (Int.cast : ℤ → ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map, hEs], fun v hv => ?_⟩
    have hst : star v = v := star_trivial _
    rw [hst]
    obtain ⟨V, hV⟩ : ∃ V, V = ∑ i, v i • rl (b i : Fin (n + 2) → ℤ) := ⟨_, rfl⟩
    have e1 : ∀ j, BR (rl (b j : Fin (n + 2) → ℤ)) V = (E.map (Int.cast : ℤ → ℝ) *ᵥ v) j := fun j => by
      rw [bC, hV, bsum]
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [bI, hs, mul_comm]
    have e2 : v ⬝ᵥ (E.map (Int.cast : ℤ → ℝ) *ᵥ v) = BR V V := by
      conv_rhs => rw [hV, bsum, ← hV]
      rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [e1]
    have hV0 : V ≠ 0 := fun h0 => hv (by
      have h1 : E.map (Int.cast : ℤ → ℝ) *ᵥ v = 0 := funext fun j => by
        rw [← e1, h0]; show rl _ ⬝ᵥ (_ *ᵥ (0 : Fin (n + 2) → ℝ)) = 0; rw [mulVec_zero, dotProduct_zero]
      have h2 : IsUnit (E.map (Int.cast : ℤ → ℝ)).det := by
        have := hEu.map (Int.castRingHom ℝ)
        rwa [(Int.castRingHom ℝ).map_det] at this
      have h3 := congrArg ((E.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ ·) h1
      simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ h2] using h3)
    -- a direction of time across it
    obtain ⟨T, hT⟩ : ∃ T, T = rl e + (-1 : ℝ) • rl f := ⟨_, rfl⟩
    have hTT : BR T T = -2 := by
      rw [hT, bA, bS, bC (rl e), bC (rl f), bA, bA, bS, bS, bI, bI, bI, bI, hee, hff, hef, hfe]; norm_num
    have hVT : BR T V = 0 := by
      rw [bC, hV, bsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h4 := (hM _).1 (b i).2
      rw [hT, bC, bA, bS, bI, bI, h4.1, h4.2]; norm_num
    have hγT : γ T ≠ 0 := fun h0 => by
      have hT0 : T ≠ 0 := fun h1 => by rw [h1] at hTT; simp [BR] at hTT
      have := hγ T h0 hT0
      have h5 : BR T T = T ⬝ᵥ (G.map (Int.cast : ℤ → ℝ) *ᵥ T) := rfl
      linarith
    obtain ⟨c, hc⟩ : ∃ c, c = -(γ V / γ T) := ⟨_, rfl⟩
    have h6 : γ (V + c • T) = 0 := by rw [map_add, map_smul, smul_eq_mul, hc]; field_simp; ring
    have h7 : BR (V + c • T) (V + c • T) = BR V V - 2 * c ^ 2 := by
      rw [bA, bS, bC V, bC T, bA, bA, bS, bS, hVT, bC V T, hVT, hTT]; ring
    rw [e2]
    by_cases h8 : V + c • T = 0
    · have h9 : c ≠ 0 := fun h0 => hV0 (by rw [h0, zero_smul, add_zero] at h8; exact h8)
      rw [h8] at h7
      have h10 : BR 0 0 = 0 := by simp [BR]
      rw [h10] at h7
      have := sq_pos_of_ne_zero h9
      linarith
    · have h9 := hγ _ h6 h8
      have h10 : BR (V + c • T) (V + c • T) = (V + c • T) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ) *ᵥ (V + c • T)) := rfl
      nlinarith [sq_nonneg c]
  have hdet : E.det = 1 := by
    have h1 := hEp.det_pos
    have h2 : (E.map (Int.cast : ℤ → ℝ)).det = ((E.det : ℤ) : ℝ) := ((Int.castRingHom ℝ).map_det E).symm
    rw [h2] at h1
    have h3 : 0 < E.det := by exact_mod_cast h1
    rcases Int.isUnit_iff.1 hEu with h4 | h4
    · exact h4
    · omega
  refine ⟨⟨E, hEs, hEe⟩, (LinearEquiv.prodCongr b.equivFun.symm (LinearEquiv.refl ℤ (ℤ × ℤ))).trans ψ, hdet, hEp, fun x y => ?_⟩
  have h1 := (hM _).1 (b.equivFun.symm x.1).2
  have h2 := (hM _).1 (b.equivFun.symm y.1).2
  rw [← hB]
  show B ((b.equivFun.symm x.1 : M) + x.2.1 • e + x.2.2 • f) ((b.equivFun.symm y.1 : M) + y.2.1 • e + y.2.2 • f) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hEf, h2.1, h2.2, hee, hff, hef, hfe]
  rw [hs _ e, hs _ f, h1.1, h1.2]; ring

/-- **Its dimension is two more than a multiple of eight.** -/
theorem perfect_dimension {n : ℕ} {G : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ} (h : Perfect G) : 8 ∣ n := by
  obtain ⟨E, -, h1, h2, -⟩ := perfect_split h
  exact rank_dvd_eight_gram E h1 h2

/-- **With more than two dimensions it has at least ten.** -/
theorem ten_or_more {n : ℕ} {G : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ} (h : Perfect G) (hn : 0 < n) : 10 ≤ n + 2 := by
  have := Nat.le_of_dvd hn (perfect_dimension h); omega

/-- `E₈ ⊕ U` is such a lattice. -/
theorem star_perfect : Perfect starG where
  symm := starG_transpose
  even := by decide
  selfdual := IsUnit.of_mul_eq_one starGInv.det (by rw [← det_mul, starG_unimodular.1, det_one])
  one_time := ⟨LinearMap.proj 9, fun v h hv => by
    have h1 : pr v v = v ⬝ᵥ (starG.map (Int.cast : ℤ → ℝ) *ᵥ v) := rfl
    rw [← h1]
    exact lt_of_le_of_ne (flat_nonneg h) fun h0 => hv (flat_zero h h0.symm)⟩
  light := ⟨dawn, by decide, dawn_dusk.1⟩

/-- **The walls of gravity are these charges**: an isometry of `E₈ ⊕ U` onto the lattice of walls of the eleven-dimensional universe near its singularity, with the form of DeWitt. -/
theorem walls_are_charges : (∀ m n : Fin 10 → ℤ, RH.WallLattice.pair (starToWall fun i => (m i : ℚ)) (starToWall fun i => (n i : ℚ)) = prZ m n) ∧ starLat.map starToWall.toAddMonoidHom = wallLat :=
  ⟨fun m n => by
    rw [pair_starToWall]
    simp only [starQB, prZ, dotProduct, mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul], map_starToWall⟩

/-- **The one time is the volume**: for the form of DeWitt the direction in which all ten lengths change alike is negative, and across it, where the volume stands still, the form is positive. -/
theorem volume_is_time : RH.WallLattice.pair (fun _ => 1) (fun _ => 1) < 0 ∧ ∀ v : Fin 10 → ℚ, RH.WallLattice.pair v (fun _ => 1) = 0 → v ≠ 0 → 0 < RH.WallLattice.pair v v := by
  refine ⟨by norm_num [RH.WallLattice.pair], fun v h hv => ?_⟩
  have h0 : ∑ i, v i = 0 := by
    simp only [RH.WallLattice.pair, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h; linarith
  rw [RH.WallLattice.pair, h0, mul_zero, zero_div, sub_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩

/-- **In ten dimensions there is one: `E₈ ⊕ U`.** -/
theorem perfect_ten {G : Matrix (Fin 10) (Fin 10) ℤ} (h : Perfect G) : ∃ f : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ), ∀ v w, prZ (f v) (f w) = v ⬝ᵥ (G *ᵥ w) := by
  obtain ⟨E, a, e1, e2, ha⟩ := perfect_split (n := 8) h
  obtain ⟨F, b, f1, f2, hb⟩ := perfect_split (n := 8) star_perfect
  obtain ⟨g, hg⟩ := mordell_two E F e1 f1 e2 f2
  refine ⟨(a.symm.trans (LinearEquiv.prodCongr g (LinearEquiv.refl ℤ (ℤ × ℤ)))).trans b, fun v w => ?_⟩
  have h1 := hb (g (a.symm v).1, (a.symm v).2) (g (a.symm w).1, (a.symm w).2)
  have h2 := ha (a.symm v) (a.symm w)
  rw [a.apply_symm_apply, a.apply_symm_apply] at h2
  rw [hg, ← h2] at h1
  exact h1

/-- **The shadow is forced.** Let the charges be a perfect lattice of ten dimensions with one time and with light. Then, for each of the four turns of Lehmer's polynomial, there are a symmetry `σ` of the lattice and a shadow `S` of its charges on space-time of four dimensions such that: `σ` moves the shadows by a boost and a turn; different charges have different shadows; a charge that is light, but zero, has its shadow inside the light cone; and for some charge `o` and `o'` that are light, `n ≥ 2` is prime exactly if the light with the products `−1` and `−n` with them has `240 (n³ + 1)` shadows. -/
theorem forced_shadow {G : Matrix (Fin 10) (Fin 10) ℤ} (h : Perfect G) {y : ℝ} (hT : T y = 0) (hy : y ^ 2 < 4) :
    ∃ (x : ℝ) (σ : (Fin 10 → ℤ) →ₗ[ℤ] (Fin 10 → ℤ)) (S : (Fin 10 → ℤ) → Fin 4 → ℝ) (o o' : Fin 10 → ℤ), 2 * Real.cos x = y ∧
      (∀ v w, σ v ⬝ᵥ (G *ᵥ σ w) = v ⬝ᵥ (G *ᵥ w)) ∧ (∀ v, S (σ v) = lor (Real.log lehmerNumber) x (S v)) ∧ Function.Injective S ∧
      (∀ v, v ≠ 0 → v ⬝ᵥ (G *ᵥ v) = 0 → 0 < interval (S v)) ∧
      ∀ n : ℕ, 2 ≤ n → (n.Prime ↔ (S '' {v | v ⬝ᵥ (G *ᵥ v) = 0 ∧ v ⬝ᵥ (G *ᵥ o) = -1 ∧ v ⬝ᵥ (G *ᵥ o') = -n}).ncard = 240 * (n ^ 3 + 1)) := by
  obtain ⟨f, hf⟩ := perfect_ten h
  obtain ⟨x, u, w, p, q, hx, hi, hs, hz, hr⟩ := leaf hT hy
  have step : ∀ m : Fin 10 → ℤ, whole (coxStar *ᵥ m) = stepM ℝ *ᵥ whole m := fun m => by
    funext i; simp [whole, stepM, mulVec, dotProduct]
  have iso : ∀ a b : Fin 10 → ℤ, prZ (coxStar *ᵥ a) (coxStar *ᵥ b) = prZ a b := fun a b => by
    have := pr_step (whole a) (whole b)
    rw [← step, ← step, pr_whole, pr_whole] at this
    exact_mod_cast this
  have inj : Function.Injective fun v => shade u w p q (whole (f v)) := fun a b hab => f.injective (shade_injective hr hab)
  refine ⟨x, f.symm.toLinearMap ∘ₗ Matrix.toLin' coxStar ∘ₗ f.toLinearMap, fun v => shade u w p q (whole (f v)), f.symm dawn, f.symm dusk, hx, fun v w => ?_, fun v => ?_, inj, fun v hv h0 => ?_, fun n hn => ?_⟩
  · rw [← hf, ← hf]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, iso]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, step]
    exact shade_step hs _
  · refine light_casts_mass hi hz hr (fun e => hv (f.injective (by rw [e, map_zero]))) ?_
    rw [pr_whole, hf, h0, Int.cast_zero]
  · rw [Set.ncard_image_of_injective _ inj, prime_iff_light hn]
    have e : {v | v ⬝ᵥ (G *ᵥ v) = 0 ∧ v ⬝ᵥ (G *ᵥ f.symm dawn) = -1 ∧ v ⬝ᵥ (G *ᵥ f.symm dusk) = -n} = f ⁻¹' Light n := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Light, ← hf, LinearEquiv.apply_symm_apply]
    rw [e, Set.ncard_preimage_of_injective_subset_range f.injective (by rw [f.surjective.range_eq]; exact Set.subset_univ _)]

end RH.LightVortex

end

#print axioms RH.LightVortex.mordell_two
#print axioms RH.LightVortex.perfect_split
#print axioms RH.LightVortex.perfect_dimension
#print axioms RH.LightVortex.ten_or_more
#print axioms RH.LightVortex.star_perfect
#print axioms RH.LightVortex.walls_are_charges
#print axioms RH.LightVortex.volume_is_time
#print axioms RH.LightVortex.perfect_ten
#print axioms RH.LightVortex.forced_shadow
