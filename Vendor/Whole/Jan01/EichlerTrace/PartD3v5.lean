import Vendor.Whole.Jan01.EichlerTrace.PartD3v4

/-!
# Part D3v5: the idelic classes `K^× \ Ẑ / (Ẑ ∩ x Λ̂^× x⁻¹)` through families of local generators

* `glue`: a family `g` (`IsFam`) is an idele `Z ∈ Ẑ` with `Z_w = Ψ_w(g_w)` (`Rep`);
* `mk_eq_iff`: `[Z] = [Z']` iff `g_w⁻¹ μ g'_w` is a unit at every `w`, for one `μ ∈ K^×`;
* `exists_rep`: every class of `picQuot` has such a representative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3v

open RH.EichlerTrace.D4 RH.EichlerTrace.D3

variable {a b : ℚ} {t n : ℤ} {Λ : Submodule ℤ ℍ[ℚ, a, b]} {α₀ : ℍ[ℚ, a, b]}
  {x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} {θ : ℍ[ℚ, a, b]} [hF : Fact (0 < 4 * n - t ^ 2)]

/-- `Z_w = Ψ_w(g_w)` at every place. -/
def Rep (D : Dat t n Λ α₀ x θ) (Z : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (g : Pl → Ord t n) : Prop :=
  ∀ w, ((unitAt w Z : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
    PW D w (j (g w))

theorem theta_eventually (D : Dat t n Λ α₀ x θ) :
    ∀ᶠ w in Filter.cofinite, θ ⊗ₜ[ℚ] (1 : HeightOneSpectrum.adicCompletion ℚ w) ∈ Submodule.localBox Λ w := by
  filter_upwards [Submodule.eventually_finiteAdeleEvalAt_mem_localBox Λ D.hΛ.fg D.hΛ.spanTop
    (θ ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ))] with w hw
  rwa [finiteAdeleEvalAt_tmul_one] at hw

theorem PW_mem_of_intAt (D : Dat t n Λ α₀ x θ) {w : HeightOneSpectrum (𝓞 ℚ)}
    (hθ : θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) ∈ Submodule.localBox Λ w) {κ : KQ t n} (h : IntAt w κ) :
    PW D w κ ∈ Submodule.localBox Λ w := by
  rw [PW_apply, psiW_eq]
  exact mem_E_of_mem Λ D.hΛ hθ ((algebraMap_mem_iff _).2 h.1) ((algebraMap_mem_iff _).2 h.2)

/-- **A family of local generators is an idele of `Ẑ`.** -/
theorem glue (D : Dat t n Λ α₀ x θ) {g : Pl → Ord t n} (hg : IsFam g) :
    ∃ Z : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, Z ∈ Zc α₀ ∧ Rep D Z g := by
  obtain ⟨Z, hZ⟩ := exists_unit_of_local Λ D.hΛ (fun w => uPW D w (j (g w)) (j_ne_zero (hg.1 w))) (by
    filter_upwards [hg.2, theta_eventually D] with w hu hθ
    exact ⟨PW_mem_of_intAt D hθ hu.2.1, PW_mem_of_intAt D hθ hu.2.2⟩)
  refine ⟨Z, ?_, fun w => by rw [hZ w]; rfl⟩
  rw [mem_cUnits]
  refine Submodule.eq_of_forall_finiteAdeleEvalAt_eq _ _ fun w => ?_
  rw [map_mul, map_mul, finiteAdeleEvalAt_tmul_one, ← coe_unitAt, hZ w]
  exact PW_comm_alpha D w _

theorem mem_stabZ_iff' (u : ↥(Zc α₀)) :
    u ∈ stabZ Λ α₀ x ↔ x⁻¹ * (u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) * x ∈
      Submodule.finiteIdeleStabilizer Λ := by
  rw [stabZ, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨v, hv, hvu⟩
    rw [← hvu]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    convert hv using 1
    group
  · intro h
    refine ⟨_, h, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

/-- **The `x`-stabiliser criterion** for an idele whose components lie in `Ψ_w(K)`. -/
theorem conj_mem_stab_iff (D : Dat t n Λ α₀ x θ) (u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (μ : Pl → KQ t n) (hμ : ∀ w, μ w ≠ 0)
    (hu : ∀ w, ((unitAt w u : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
      PW D w (μ w)) :
    x⁻¹ * u * x ∈ Submodule.finiteIdeleStabilizer Λ ↔ ∀ w, UnitAt w (μ w) := by
  rw [QuaternionAlgebra.IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits Λ D.hΛ]
  refine forall_congr' fun w => ?_
  have e : unitAt w (x⁻¹ * u * x) = (unitAt w x)⁻¹ * uPW D w (μ w) (hμ w) * unitAt w x := by
    rw [unitAt_mul, unitAt_mul, unitAt_inv]
    congr 2
    exact Units.ext (hu w)
  show unitAt w (x⁻¹ * u * x) ∈ _ ↔ _
  rw [e, conj_uPW_mem_iff]

/-- The unit `ψ(κ)` of `B`. -/
noncomputable def unitOfK (D : Dat t n Λ α₀ x θ) (κ : KQ t n) (hκ : κ ≠ 0) : (ℍ[ℚ, a, b])ˣ where
  val := psi θ D.sq κ
  inv := psi θ D.sq κ⁻¹
  val_inv := by rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
  inv_val := by rw [← map_mul, inv_mul_cancel₀ hκ, map_one]

theorem unitOfK_mem (D : Dat t n Λ α₀ x θ) (κ : KQ t n) (hκ : κ ≠ 0) : unitOfK D κ hκ ∈ centralUnits α₀ :=
  (D.cg _).2 (psi_comm D.sq κ)

theorem unitAt_diag (D : Dat t n Λ α₀ x θ) (κ : KQ t n) (hκ : κ ≠ 0) (w : Pl) :
    ((unitAt w (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (unitOfK D κ hκ)) :
      (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = PW D w κ := by
  rw [coe_unitAt, Submodule.val_finiteIdeleDiagonal_apply, finiteAdeleEvalAt_tmul_one]
  rfl

theorem val_quot (D : Dat t n Λ α₀ x θ) {w : Pl} {Z h Z' : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    {κ1 κ2 κ3 : KQ t n} (h1 : κ1 ≠ 0) (h2 : κ2 ≠ 0)
    (e1 : ((unitAt w Z : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = PW D w κ1)
    (e2 : ((unitAt w h : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = PW D w κ2)
    (e3 : ((unitAt w Z' : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
      PW D w κ3) :
    ((unitAt w (Z⁻¹ * h⁻¹ * Z') : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
      PW D w (κ1⁻¹ * (κ2⁻¹ * κ3)) := by
  rw [unitAt_mul, unitAt_mul, unitAt_inv, unitAt_inv, Units.val_mul, Units.val_mul, val_inv_of D _ h1 e1,
    val_inv_of D _ h2 e2, e3, ← map_mul, ← map_mul, mul_assoc]

/-- **Two representatives in one class.** -/
theorem mk_eq_iff (D : Dat t n Λ α₀ x θ) {g g' : Pl → Ord t n} (hg : IsFam g) (hg' : IsFam g')
    {Z Z' : ↥(Zc α₀)} (hZ : Rep D Z g) (hZ' : Rep D Z' g') :
    DoubleCoset.mk ((Kdiag α₀).subgroupOf (Zc α₀)) (stabZ Λ α₀ x) Z =
        DoubleCoset.mk ((Kdiag α₀).subgroupOf (Zc α₀)) (stabZ Λ α₀ x) Z' ↔
      ∃ μ : KQ t n, μ ≠ 0 ∧ ∀ w, UnitAt w ((j (g w))⁻¹ * (μ * j (g' w))) := by
  constructor
  · intro h
    obtain ⟨k, hk, u, hu, he⟩ := (DoubleCoset.eq _ _ _ _).1 h
    obtain ⟨κ₀, hκ₀, hk0⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hk)
    obtain ⟨κ, hκ⟩ := cent_global D.ha D.hb D.sq D.nq (κ₀ : ℍ[ℚ, a, b]) ((D.cg _).1 hκ₀)
    have hκ0 : κ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hκ
      exact κ₀.ne_zero hκ.symm
    have hkw : ∀ w, ((unitAt w (k : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
        (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = PW D w κ := by
      intro w
      rw [← hk0, coe_unitAt, Submodule.val_finiteIdeleDiagonal_apply,
        finiteAdeleEvalAt_tmul_one, ← hκ]
      rfl
    have hue : (u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) =
        (Z : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)⁻¹ * (k : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)⁻¹ *
          (Z' : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) := by
      have := congrArg Subtype.val he
      simp only [Subgroup.coe_mul] at this
      rw [this]; group
    have hst := (mem_stabZ_iff' u).1 hu
    rw [hue, conj_mem_stab_iff D _ (fun w => (j (g w))⁻¹ * (κ⁻¹ * j (g' w)))
      (fun w => mul_ne_zero (inv_ne_zero (j_ne_zero (hg.1 w))) (mul_ne_zero (inv_ne_zero hκ0) (j_ne_zero (hg'.1 w))))
      (fun w => val_quot D (j_ne_zero (hg.1 w)) hκ0 (hZ w) (hkw w) (hZ' w))] at hst
    exact ⟨κ⁻¹, inv_ne_zero hκ0, hst⟩
  · rintro ⟨μ, hμ, hU⟩
    have hκ : μ⁻¹ ≠ 0 := inv_ne_zero hμ
    set k := Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (unitOfK D μ⁻¹ hκ)
    have hkK : k ∈ Kdiag α₀ := ⟨_, unitOfK_mem D μ⁻¹ hκ, rfl⟩
    have hkZ := Kdiag_le_Zc α₀ hkK
    set u := (Z : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)⁻¹ * k⁻¹ *
      (Z' : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    have huZ : u ∈ Zc α₀ := mul_mem (mul_mem (inv_mem Z.2) (inv_mem hkZ)) Z'.2
    have huS : (⟨u, huZ⟩ : ↥(Zc α₀)) ∈ stabZ Λ α₀ x := by
      rw [mem_stabZ_iff']
      refine (conj_mem_stab_iff D u (fun w => (j (g w))⁻¹ * ((μ⁻¹)⁻¹ * j (g' w)))
        (fun w => mul_ne_zero (inv_ne_zero (j_ne_zero (hg.1 w))) (mul_ne_zero (inv_ne_zero hκ) (j_ne_zero (hg'.1 w))))
        (fun w => val_quot D (j_ne_zero (hg.1 w)) hκ (hZ w) (unitAt_diag D μ⁻¹ hκ w) (hZ' w))).2 fun w => ?_
      rw [inv_inv]; exact hU w
    refine (DoubleCoset.eq _ _ _ _).2 ⟨⟨k, hkZ⟩, Subgroup.mem_subgroupOf.2 hkK, ⟨u, huZ⟩, huS, ?_⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, u]
    group

/-- **Every class has a representative from a family.** -/
theorem exists_rep (D : Dat t n Λ α₀ x θ) (z : ↥(Zc α₀)) :
    ∃ g : Pl → Ord t n, IsFam g ∧ ∃ Z : ↥(Zc α₀), Rep D Z g ∧
      DoubleCoset.mk ((Kdiag α₀).subgroupOf (Zc α₀)) (stabZ Λ α₀ x) z =
        DoubleCoset.mk ((Kdiag α₀).subgroupOf (Zc α₀)) (stabZ Λ α₀ x) Z := by
  classical
  set zz : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ := z.1
  have hloc : ∀ w : Pl, ∃ κ : KQ t n, ∃ hκ : κ ≠ 0,
      (unitAt w (x⁻¹ * zz * x) ∈ Submodule.localBoxUnits Λ w → κ = 1) ∧
      (unitAt w x)⁻¹ * (unitAt w zz)⁻¹ * uPW D w κ hκ * unitAt w x ∈ Submodule.localBoxUnits Λ w := by
    intro w
    by_cases hgw : unitAt w (x⁻¹ * zz * x) ∈ Submodule.localBoxUnits Λ w
    · refine ⟨1, one_ne_zero, fun _ => rfl, ?_⟩
      have h1 : uPW D w 1 one_ne_zero = 1 := Units.ext (map_one _)
      have e : (unitAt w x)⁻¹ * (unitAt w zz)⁻¹ * uPW D w 1 one_ne_zero * unitAt w x =
          (unitAt w (x⁻¹ * zz * x))⁻¹ := by
        rw [h1, mul_one, unitAt_mul, unitAt_mul, unitAt_inv]; group
      rw [e]; exact (Kv Λ D.hΛ w).inv_mem hgw
    · have hzc := (D.cw w _).1 (unitAt_mem_Hv α₀ w z.2)
      obtain ⟨κ, hκ, P, Q, P', Q', hP, hQ, hP', hQ', hA, hB⟩ := approx D w (unitAt w zz) hzc
      refine ⟨κ, hκ, fun h => absurd h hgw, ?_, ?_⟩
      · rw [SetLike.mem_coe, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc
          (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)]
        rw [show ((uPW D w κ hκ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
          PW D w κ from rfl, hA]
        exact (mem_conj_E_iff Λ D.hΛ x D.mem D.nq D.hK P Q).2 ⟨hP, hQ⟩
      · rw [SetLike.mem_coe, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, Units.val_mul, Units.val_mul,
          Units.val_mul]
        rw [show (((uPW D w κ hκ)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
          PW D w κ⁻¹ from rfl]
        rw [← mul_assoc (PW D w κ⁻¹), hB, ← mul_assoc]
        exact (mem_conj_E_iff Λ D.hΛ x D.mem D.nq D.hK P' Q').2 ⟨hP', hQ'⟩
  choose κ hκ hgood hmem using hloc
  have hfin : {w : Pl | ¬ unitAt w (x⁻¹ * zz * x) ∈ Submodule.localBoxUnits Λ w}.Finite :=
    Filter.eventually_cofinite.1 (eventually_unitAt_mem Λ D.hΛ (x⁻¹ * zz * x))
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ∏ w ∈ hfin.toFinset, dd (κ w) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by rw [hNdef]; exact Finset.prod_ne_zero_iff.2 fun w _ => dd_ne_zero _
  have hNK : (N : KQ t n) ≠ 0 := fun h => by
    have := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, Nat.cast_eq_zero] at this
    exact hN0 this
  have hint : ∀ w w' : Pl, IntAt w' ((N : KQ t n) * κ w) := by
    intro w w'
    by_cases hw : unitAt w (x⁻¹ * zz * x) ∈ Submodule.localBoxUnits Λ w
    · rw [hgood w hw, mul_one]; exact IntAt_natCast N
    · obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun w'' => dd (κ w'')) (hfin.mem_toFinset.2 hw)
      rw [← hNdef] at hM
      rw [hM]; push_cast
      rw [mul_comm (dd _ : KQ t n), mul_assoc]
      exact (IntAt_natCast M).mul (IntAt_dd_mul _)
  choose g hg using fun w => exists_j_of_forall (hint w)
  have hfam : IsFam g := by
    refine ⟨fun w h0 => mul_ne_zero hNK (hκ w) (by rw [← hg w, h0, map_zero]), ?_⟩
    have hN' : ∀ᶠ w in Filter.cofinite, ¬ (ell w : ℤ) ∣ (N : ℤ) := by
      rw [Filter.eventually_cofinite]
      exact (finite_dvd (by exact_mod_cast hN0 : (N : ℤ) ≠ 0)).subset fun w hw => by simpa using hw
    filter_upwards [eventually_unitAt_mem Λ D.hΛ (x⁻¹ * zz * x), hN'] with w hw hNw
    rw [hg w, hgood w hw, mul_one]
    exact UnitAt_natCast (by exact_mod_cast hNw)
  obtain ⟨Z, hZc, hZ⟩ := glue D hfam
  refine ⟨g, hfam, ⟨Z, hZc⟩, hZ, ?_⟩
  set h := Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (unitOfK D (N : KQ t n) hNK)
  have hhK : h ∈ Kdiag α₀ := ⟨_, unitOfK_mem D _ hNK, rfl⟩
  have hhZ := Kdiag_le_Zc α₀ hhK
  set u := zz⁻¹ * h⁻¹ * Z
  have huZ : u ∈ Zc α₀ := mul_mem (mul_mem (inv_mem z.2) (inv_mem hhZ)) hZc
  have huS : (⟨u, huZ⟩ : ↥(Zc α₀)) ∈ stabZ Λ α₀ x := by
    rw [mem_stabZ_iff']
    rw [QuaternionAlgebra.IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits
      Λ D.hΛ]
    intro w
    show unitAt w (x⁻¹ * u * x) ∈ _
    have e : unitAt w (x⁻¹ * u * x) = (unitAt w x)⁻¹ * (unitAt w zz)⁻¹ * uPW D w (κ w) (hκ w) * unitAt w x := by
      apply Units.ext
      simp only [u, unitAt_mul, unitAt_inv, Units.val_mul]
      rw [val_inv_of D _ hNK (unitAt_diag D _ hNK w), hZ w, hg w]
      rw [show ((uPW D w (κ w) (hκ w) : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) :
        ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = PW D w (κ w) from rfl]
      rw [mul_assoc _ (PW D w (N : KQ t n)⁻¹), ← map_mul, inv_mul_cancel_left₀ hNK]
      simp only [mul_assoc]
    rw [e]; exact hmem w
  refine (DoubleCoset.eq _ _ _ _).2 ⟨⟨h, hhZ⟩, Subgroup.mem_subgroupOf.2 hhK, ⟨u, huZ⟩, huS, ?_⟩
  apply Subtype.ext
  show Z = h * zz * (zz⁻¹ * h⁻¹ * Z)
  group

end RH.EichlerTrace.D3v
