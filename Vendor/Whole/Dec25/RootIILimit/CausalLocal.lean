import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Lattice
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeFourier
import Mathlib.Logic.Function.DependsOn

/-!
# Operators of a set of points on the state space of the lattice, and the ring of points

* `mulOp w`: multiplication by a bounded continuous function `w` of the configuration. `phaseOp_eq_mulOp`: `e^{is}` is one.
* `inner_mulOp_prodVec`: if `w` depends only on the points of `S`, a matrix element of `w` between products is one number for `S` times the inner products of the other factors.
* **`mulOp_tensorU`**: so `w` commutes with a tensor product of unitary operators that is `1` at the points of `S`; the two-point function `d(z_j, z_{j+1})` is not a
  product, which is why this needs the integral and not only the products.
* `gens S`: the multiplications by functions of the points of `S` and the tensor products that act only there. `gens_commute`: those of disjoint sets commute.
* `conj_commute`: a function of the points of `S` moved by the evolution of independent points, `F⁻¹ w F`, commutes with whatever commutes with `gens S`: independent
  points do not spread it.
* `ball i k`: the points within `k` steps of `i` on the ring. `boundary_card`: at most two bonds cross its boundary. `ball_far`: at the spacing `L/(n+1)` its points are within `k L/(n+1)`
  of `i` along the circle.

Used by name: `HN`, `prodVec`, `tensorU`, `tensorU_prodVec`, `tensorU_mul`, `ext_prod`, `prodBasis` (`ManyPoints/Product.lean`), `phaseOp` (`ManyPoints/Lattice.lean`),
`circDist` (`ManyPoints/Clauses.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction ENNReal

variable {N : ℕ}

/-! ## 1. Multiplications -/

theorem memLp_mul (w : (Fin N → ℍ) →ᵇ ℂ) (F : HN N) : MemLp (fun z => w z * F z) 2 (muN N) := by
  refine MemLp.of_le_mul (c := ‖w‖) (Lp.memLp F) (w.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)) (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm z) (norm_nonneg _)

/-- **Multiplication by a bounded continuous function of the configuration.** -/
def mulOp (w : (Fin N → ℍ) →ᵇ ℂ) : HN N →L[ℂ] HN N :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_mul w F).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add F G] with z h
        rw [h]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c F => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c F] with z h
        rw [h]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring } ‖w‖ fun F => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_mul w F).coeFn_toLp] with z h
    show ‖((memLp_mul w F).toLp _ : HN N) z‖ ≤ _
    rw [h, norm_mul]
    exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm z) (norm_nonneg _)

theorem mulOp_ae (w : (Fin N → ℍ) →ᵇ ℂ) (F : HN N) : (mulOp w F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => w z * F z :=
  (memLp_mul w F).coeFn_toLp

theorem norm_mulOp_le (w : (Fin N → ℍ) →ᵇ ℂ) : ‖mulOp w‖ ≤ ‖w‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem mulOp_mul (v w : (Fin N → ℍ) →ᵇ ℂ) : mulOp (v * w) = mulOp v * mulOp w := by
  refine ContinuousLinearMap.ext fun F => Lp.ext ?_
  filter_upwards [mulOp_ae (v * w) F, mulOp_ae v (mulOp w F), mulOp_ae w F] with z a b c
  rw [a]
  show _ = (mulOp v (mulOp w F) : (Fin N → ℍ) → ℂ) z
  rw [b, c, BoundedContinuousFunction.mul_apply, mul_assoc]

theorem mulOp_comm (v w : (Fin N → ℍ) →ᵇ ℂ) : Commute (mulOp v) (mulOp w) := by
  show mulOp v * mulOp w = mulOp w * mulOp v
  rw [← mulOp_mul, mul_comm, mulOp_mul]

theorem mulOp_symm {w : (Fin N → ℍ) →ᵇ ℂ} (hw : ∀ z, conj (w z) = w z) (F G : HN N) : ⟪mulOp w F, G⟫_ℂ = ⟪F, mulOp w G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae w F, mulOp_ae w G] with z a b
  rw [a, b, RCLike.inner_apply, RCLike.inner_apply, map_mul, hw]
  ring

/-- `e^{is}` as a bounded function. -/
def phaseFn (s : C(Fin N → ℍ, ℝ)) : (Fin N → ℍ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => Complex.exp ((s z : ℂ) * Complex.I)) (by fun_prop) 1 fun z => (norm_phase _).le

theorem phaseOp_eq_mulOp (s : C(Fin N → ℍ, ℝ)) : phaseOp s = mulOp (phaseFn s) := by
  refine ContinuousLinearMap.ext fun F => Lp.ext ?_
  filter_upwards [phaseOp_ae s F, mulOp_ae (phaseFn s) F] with z a b
  rw [a, b]
  rfl

theorem dependsOn_phaseFn {s : C(Fin N → ℍ, ℝ)} {S : Set (Fin N)} (h : DependsOn s S) : DependsOn (phaseFn s) S := fun x y hxy => by
  show Complex.exp ((s x : ℂ) * Complex.I) = Complex.exp ((s y : ℂ) * Complex.I)
  rw [h hxy]

/-! ## 2. A function of some of the points between products -/

/-- A configuration of the points of `S`, filled up. -/
def fill (S : Set (Fin N)) (x : {i // i ∈ S} → ℍ) (i : Fin N) : ℍ := by
  classical exact if h : i ∈ S then x ⟨i, h⟩ else UpperHalfPlane.I

/-- The factor of the points of `S`. -/
def partS (S : Set (Fin N)) (w : (Fin N → ℍ) →ᵇ ℂ) (g f : Fin N → H) : ℂ := by
  classical exact ∫ x : {i // i ∈ S} → ℍ, w (fill S x) * ∏ i : {i // i ∈ S}, ⟪(g i : ℍ → ℂ) (x i), (f i : ℍ → ℂ) (x i)⟫_ℂ ∂(Measure.pi fun _ => muT)

theorem inner_mulOp_prodVec {S : Set (Fin N)} [DecidablePred (· ∈ S)] {w : (Fin N → ℍ) →ᵇ ℂ} (hw : DependsOn w S) (g f : Fin N → H) :
    ⟪prodVec g, mulOp w (prodVec f)⟫_ℂ = partS S w g f * ∏ i : {i // i ∉ S}, ⟪g i, f i⟫_ℂ := by
  have h1 : ⟪prodVec g, mulOp w (prodVec f)⟫_ℂ = ∫ z, w z * ∏ i, ⟪(g i : ℍ → ℂ) (z i), (f i : ℍ → ℂ) (z i)⟫_ℂ ∂muN N := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [prodVec_ae g, mulOp_ae w (prodVec f), prodVec_ae f] with z a b c
    rw [a, b, c]
    simp only [RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
    ring
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => ℍ) (· ∈ S)
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => muT) (· ∈ S)
  let G : ({i // i ∈ S} → ℍ) × ({i // i ∉ S} → ℍ) → ℂ := fun p =>
    (w (fill S p.1) * ∏ i : {i // i ∈ S}, ⟪(g i : ℍ → ℂ) (p.1 i), (f i : ℍ → ℂ) (p.1 i)⟫_ℂ) * ∏ i : {i // i ∉ S}, ⟪(g i : ℍ → ℂ) (p.2 i), (f i : ℍ → ℂ) (p.2 i)⟫_ℂ
  have h2 : ∀ z : Fin N → ℍ, w z * ∏ i, ⟪(g i : ℍ → ℂ) (z i), (f i : ℍ → ℂ) (z i)⟫_ℂ = G (e z) := fun z => by
    have k1 : w z = w (fill S (e z).1) := hw fun i hi => by
      show z i = fill S (fun i => z i) i
      simp [fill, hi]
    show _ = (w (fill S (e z).1) * ∏ i : {i // i ∈ S}, ⟪(g i : ℍ → ℂ) (z i), (f i : ℍ → ℂ) (z i)⟫_ℂ) *
      ∏ i : {i // i ∉ S}, ⟪(g i : ℍ → ℂ) (z i), (f i : ℍ → ℂ) (z i)⟫_ℂ
    rw [k1, mul_assoc, Fintype.prod_subtype_mul_prod_subtype (· ∈ S) fun i => ⟪(g i : ℍ → ℂ) (z i), (f i : ℍ → ℂ) (z i)⟫_ℂ]
  rw [h1]
  simp only [h2]
  rw [he.integral_comp' (f := e) G]
  show ∫ p, G p ∂((Measure.pi fun _ => muT).prod (Measure.pi fun _ => muT)) = _
  rw [integral_prod_mul (μ := Measure.pi fun _ : {i // i ∈ S} => muT) (ν := Measure.pi fun _ : {i // i ∉ S} => muT)
    (fun x => w (fill S x) * ∏ i : {i // i ∈ S}, ⟪(g i : ℍ → ℂ) (x i), (f i : ℍ → ℂ) (x i)⟫_ℂ) fun y => ∏ i : {i // i ∉ S}, ⟪(g i : ℍ → ℂ) (y i), (f i : ℍ → ℂ) (y i)⟫_ℂ,
    integral_fintype_prod_eq_prod (μ := fun _ : {i // i ∉ S} => muT) (𝕜 := ℂ) (f := fun (i : {i // i ∉ S}) (x : ℍ) => ⟪(g i : ℍ → ℂ) x, (f i : ℍ → ℂ) x⟫_ℂ)]
  simp only [L2.inner_def]
  congr 1
  unfold partS
  congr!

/-- Two bounded operators with the same matrix elements between products are equal. -/
theorem ext_products {A B : HN N →L[ℂ] HN N} (h : ∀ g f : Fin N → H, ⟪prodVec g, A (prodVec f)⟫_ℂ = ⟪prodVec g, B (prodVec f)⟫_ℂ) : A = B := by
  let b := prodBasis fun _ : Fin N => exists_basis.choose_spec.choose
  have hd : Dense (Submodule.span ℂ (range b) : Set (HN N)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact b.dense_span
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨J, rfl⟩
  rw [prodBasis_apply]
  exact ext_prod (fun _ : Fin N => exists_basis.choose_spec.choose) fun K => h _ _

/-- A tensor product of unitary operators as a bounded operator. -/
def tU (U : Fin N → H ≃ₗᵢ[ℂ] H) : HN N →L[ℂ] HN N := (tensorU U).toContinuousLinearEquiv.toContinuousLinearMap

theorem tU_apply (U : Fin N → H ≃ₗᵢ[ℂ] H) (F : HN N) : tU U F = tensorU U F := rfl

theorem tU_mul (U V : Fin N → H ≃ₗᵢ[ℂ] H) : tU U * tU V = tU fun i => U i * V i := by
  refine ContinuousLinearMap.ext fun F => ?_
  rw [tU_apply, tensorU_mul]
  rfl

theorem tU_one : tU (fun _ : Fin N => (1 : H ≃ₗᵢ[ℂ] H)) = 1 := ext_products fun g f => by rw [tU_apply, tensorU_prodVec]; rfl

/-- **A function of the points of `S` commutes with what acts only at the other points.** -/
theorem mulOp_tensorU {S : Set (Fin N)} {w : (Fin N → ℍ) →ᵇ ℂ} (hw : DependsOn w S) {U : Fin N → H ≃ₗᵢ[ℂ] H} (hU : ∀ i ∈ S, U i = 1) :
    Commute (mulOp w) (tU U) := by
  classical
  refine ext_products fun g f => ?_
  show ⟪prodVec g, mulOp w (tensorU U (prodVec f))⟫_ℂ = ⟪prodVec g, tensorU U (mulOp w (prodVec f))⟫_ℂ
  have e : prodVec g = tensorU U (prodVec fun i => (U i).symm (g i)) := by
    rw [tensorU_prodVec]; congr 1; funext i; exact ((U i).apply_symm_apply _).symm
  rw [tensorU_prodVec, inner_mulOp_prodVec hw, e, LinearIsometryEquiv.inner_map_map, inner_mulOp_prodVec hw]
  congr 1
  · unfold partS
    have h1 : ∀ i : {i // i ∈ S}, U i (f i) = f i := fun i => by rw [hU i i.2]; rfl
    have h2 : ∀ i : {i // i ∈ S}, (U i).symm (g i) = g i := fun i => by rw [hU i i.2]; rfl
    simp only [h1, h2]
  · refine Finset.prod_congr rfl fun i _ => ?_
    conv_lhs => rw [← (U i).apply_symm_apply (g i)]
    exact (U i).inner_map_map _ _

/-! ## 3. The operators of a set of points -/

/-- The multiplications by functions of the points of `S` and the tensor products that act only there. -/
def gens (S : Set (Fin N)) : Set (HN N →L[ℂ] HN N) :=
  {G | ∃ w : (Fin N → ℍ) →ᵇ ℂ, DependsOn w S ∧ mulOp w = G} ∪ {G | ∃ U : Fin N → H ≃ₗᵢ[ℂ] H, (∀ i, i ∉ S → U i = 1) ∧ tU U = G}

theorem gens_mono {S S' : Set (Fin N)} (h : S ⊆ S') : gens S ⊆ gens S' := by
  rintro G (⟨w, h1, h2⟩ | ⟨U, h1, h2⟩)
  · exact Or.inl ⟨w, fun x y hxy => h1 fun i hi => hxy i (h hi), h2⟩
  · exact Or.inr ⟨U, fun i hi => h1 i fun h3 => hi (h h3), h2⟩

/-- **The operators of disjoint sets of points commute.** -/
theorem gens_commute {S S' : Set (Fin N)} (h : Disjoint S S') {G G' : HN N →L[ℂ] HN N} (hG : G ∈ gens S) (hG' : G' ∈ gens S') : Commute G G' := by
  have h1 : ∀ i ∈ S, i ∉ S' := fun i hi => Set.disjoint_left.1 h hi
  have h2 : ∀ i ∈ S', i ∉ S := fun i hi => Set.disjoint_right.1 h hi
  rcases hG with ⟨w, a, rfl⟩ | ⟨U, a, rfl⟩ <;> rcases hG' with ⟨w', b, rfl⟩ | ⟨U', b, rfl⟩
  · exact mulOp_comm w w'
  · exact mulOp_tensorU a fun i hi => b i (h1 i hi)
  · exact (mulOp_tensorU b fun i hi => a i (h2 i hi)).symm
  · show tU U * tU U' = tU U' * tU U
    rw [tU_mul, tU_mul]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · rw [b i (h1 i hi), mul_one, one_mul]
    · rw [a i hi, mul_one, one_mul]

/-- **Independent points do not spread a function of the points of `S`.** -/
theorem conj_commute {S : Set (Fin N)} {w : (Fin N → ℍ) →ᵇ ℂ} (hw : DependsOn w S) (u : H ≃ₗᵢ[ℂ] H) {A : HN N →L[ℂ] HN N}
    (hA : ∀ G ∈ gens S, Commute G A) : Commute ((tU fun _ => u⁻¹) * mulOp w * tU fun _ => u) A := by
  classical
  let a : Fin N → H ≃ₗᵢ[ℂ] H := fun i => if i ∈ S then u else 1
  let b : Fin N → H ≃ₗᵢ[ℂ] H := fun i => if i ∈ S then 1 else u
  let a' : Fin N → H ≃ₗᵢ[ℂ] H := fun i => if i ∈ S then u⁻¹ else 1
  let b' : Fin N → H ≃ₗᵢ[ℂ] H := fun i => if i ∈ S then 1 else u⁻¹
  have e1 : (tU fun _ : Fin N => u) = tU b * tU a := by
    rw [tU_mul]; congr 1; funext i; by_cases hi : i ∈ S <;> simp [a, b, hi]
  have e2 : (tU fun _ : Fin N => u⁻¹) = tU a' * tU b' := by
    rw [tU_mul]; congr 1; funext i; by_cases hi : i ∈ S <;> simp [a', b', hi]
  have e3 : tU b' * tU b = 1 := by
    rw [tU_mul, ← tU_one]; congr 1; funext i; by_cases hi : i ∈ S <;> simp [b, b', hi]
  have e4 : Commute (mulOp w) (tU b) := mulOp_tensorU hw fun i hi => by simp [b, hi]
  have e5 : (tU fun _ => u⁻¹) * mulOp w * (tU fun _ => u) = tU a' * mulOp w * tU a := by
    rw [e1, e2]
    calc tU a' * tU b' * mulOp w * (tU b * tU a) = tU a' * tU b' * (mulOp w * tU b) * tU a := by simp only [mul_assoc]
      _ = tU a' * tU b' * (tU b * mulOp w) * tU a := by rw [e4.eq]
      _ = tU a' * (tU b' * tU b) * mulOp w * tU a := by simp only [mul_assoc]
      _ = _ := by rw [e3, mul_one]
  rw [e5]
  exact ((hA _ (Or.inr ⟨a', fun i hi => by simp [a', hi], rfl⟩)).mul_left (hA _ (Or.inl ⟨w, hw, rfl⟩))).mul_left
    (hA _ (Or.inr ⟨a, fun i hi => by simp [a, hi], rfl⟩))

/-! ## 4. The ring of points -/

/-- The points within `k` steps of `i` on the ring. -/
def ball (i : Fin N) (k : ℕ) : Set (Fin N) := {x | ∃ a : ℤ, |a| ≤ k ∧ x = (finRotate N ^ a) i}

theorem ball_mono (i : Fin N) (k : ℕ) : ball i k ⊆ ball i (k + 1) := by
  rintro _ ⟨a, h, rfl⟩
  exact ⟨a, h.trans (by push_cast; linarith), rfl⟩

theorem mem_ball_zero (i : Fin N) : i ∈ ball i 0 := ⟨0, by simp, by simp⟩

theorem rot_zpow (i : Fin N) (a : ℤ) : finRotate N ((finRotate N ^ a) i) = (finRotate N ^ (a + 1)) i := by
  rw [add_comm, zpow_add, zpow_one]; rfl

theorem rot_eq {i j : Fin N} {a : ℤ} (h : finRotate N j = (finRotate N ^ a) i) : j = (finRotate N ^ (a - 1)) i := by
  refine (finRotate N).injective ?_
  rw [h, rot_zpow, sub_add_cancel]

/-- A bond that touches the ball is in the next one. -/
theorem ball_next {i j : Fin N} {k : ℕ} (h : j ∈ ball i k ∨ finRotate N j ∈ ball i k) : j ∈ ball i (k + 1) ∧ finRotate N j ∈ ball i (k + 1) := by
  rcases h with ⟨a, h1, rfl⟩ | ⟨a, h1, h2⟩
  · refine ⟨ball_mono i k ⟨a, h1, rfl⟩, a + 1, ?_, rot_zpow i a⟩
    push_cast
    exact (abs_add_le _ _).trans (by simpa using h1)
  · refine ⟨⟨a - 1, ?_, rot_eq h2⟩, ball_mono i k ⟨a, h1, h2⟩⟩
    push_cast
    exact (abs_sub _ _).trans (by simpa using h1)

open Classical in
/-- The bonds inside the ball. -/
def inside (i : Fin N) (k : ℕ) : Finset (Fin N) := Finset.univ.filter fun j => j ∈ ball i k ∧ finRotate N j ∈ ball i k

open Classical in
/-- The bonds that cross its boundary. -/
def crossing (i : Fin N) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j => (j ∈ ball i k ∨ finRotate N j ∈ ball i k) ∧ ¬(j ∈ ball i k ∧ finRotate N j ∈ ball i k)

theorem mem_inside {i j : Fin N} {k : ℕ} : j ∈ inside i k ↔ j ∈ ball i k ∧ finRotate N j ∈ ball i k := by simp [inside]

theorem mem_crossing {i j : Fin N} {k : ℕ} :
    j ∈ crossing i k ↔ (j ∈ ball i k ∨ finRotate N j ∈ ball i k) ∧ ¬(j ∈ ball i k ∧ finRotate N j ∈ ball i k) := by simp [crossing]

/-- **At most two bonds cross the boundary of a ball of the ring.** -/
theorem boundary_card (i : Fin N) (k : ℕ) : (crossing i k).card ≤ 2 := by
  classical
  refine (Finset.card_le_card (t := {(finRotate N ^ (k : ℤ)) i, (finRotate N ^ (-(k : ℤ) - 1)) i}) fun j hj => ?_).trans Finset.card_le_two
  obtain ⟨h1, h2⟩ := mem_crossing.1 hj
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases h3 : j ∈ ball i k
  · left
    obtain ⟨a, ha, rfl⟩ := h3
    have h4 : ¬ |a + 1| ≤ k := fun h => h2 ⟨⟨a, ha, rfl⟩, a + 1, h, rot_zpow i a⟩
    have : a = k := by rw [abs_le] at ha h4; omega
    rw [this]
  · right
    obtain ⟨a, ha, h5⟩ := h1.resolve_left h3
    have h6 := rot_eq h5
    have h4 : ¬ |a - 1| ≤ k := fun h => h3 ⟨a - 1, h, h6⟩
    have : a = -k := by rw [abs_le] at ha h4; omega
    rw [h6, this]

/-- One step along the ring is one spacing along the circle. -/
theorem step_circle {L : ℝ} (n : ℕ) (j : Fin (n + 1)) :
    (((finRotate (n + 1) j : ℕ) * (L / (n + 1)) : ℝ) : AddCircle L) = ((j * (L / (n + 1)) : ℝ) : AddCircle L) + ((L / (n + 1) : ℝ) : AddCircle L) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases eq_or_ne j (Fin.last n) with h | h
  · subst h
    rw [finRotate_last, ← AddCircle.coe_add]
    have : ((Fin.last n : ℕ) : ℝ) * (L / (n + 1)) + L / (n + 1) = L := by rw [Fin.val_last]; field_simp
    rw [this, AddCircle.coe_period]
    simp
  · rw [coe_finRotate_of_ne_last h, ← AddCircle.coe_add]
    congr 1
    push_cast
    ring

theorem steps_circle {L : ℝ} (n : ℕ) (i : Fin (n + 1)) (a : ℤ) :
    ((((finRotate (n + 1) ^ a) i : ℕ) * (L / (n + 1)) : ℝ) : AddCircle L) = ((i * (L / (n + 1)) : ℝ) : AddCircle L) + ((a * (L / (n + 1)) : ℝ) : AddCircle L) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [← rot_zpow, step_circle, ih, add_assoc, ← AddCircle.coe_add]
    congr 2
    push_cast
    ring
  | pred m ih =>
    have h1 := step_circle (L := L) n ((finRotate (n + 1) ^ (-(m : ℤ) - 1)) i)
    rw [rot_zpow, sub_add_cancel, ih] at h1
    rw [← sub_eq_iff_eq_add] at h1
    rw [← h1, add_sub_assoc, ← AddCircle.coe_sub]
    congr 2
    push_cast
    ring

/-- **The ball of `k` steps is within `k` spacings along the circle.** -/
theorem ball_far {L : ℝ} (hL : 0 < L) (n : ℕ) {i x : Fin (n + 1)} {k : ℕ} (h : x ∈ ball i k) :
    circDist L (i * (L / (n + 1))) (x * (L / (n + 1))) ≤ k * (L / (n + 1)) := by
  obtain ⟨a, ha, rfl⟩ := h
  have h0 : 0 < L / ((n : ℝ) + 1) := by positivity
  have h1 : circDist L (i * (L / (n + 1))) (((finRotate (n + 1) ^ a) i : ℕ) * (L / (n + 1))) = circDist L 0 (a * (L / (n + 1))) := by
    rw [circDist, circDist, AddCircle.coe_sub, steps_circle, AddCircle.coe_sub]
    congr 1
    simp
  rw [h1]
  refine (circDist_le_abs _ _).trans ?_
  rw [zero_sub, abs_neg, abs_mul, abs_of_pos h0]
  refine mul_le_mul_of_nonneg_right ?_ h0.le
  exact_mod_cast ha

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.mulOp_tensorU
#print axioms RH.GravityLaw.RootIILimit.gens_commute
#print axioms RH.GravityLaw.RootIILimit.conj_commute
#print axioms RH.GravityLaw.RootIILimit.boundary_card
#print axioms RH.GravityLaw.RootIILimit.ball_far
