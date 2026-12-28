import Vendor.Whole.Dec27.CMTorus.HodgeFFT

/-!
# From `Eⁿ` to `Eⁿ⁺¹`: the new pair `αₙ, βₙ`

The inclusion `ιn : Λ n → Λ (n+1)` (`αᵢ ↦ αᵢ, βᵢ ↦ βᵢ`) is an injective algebra map commuting with `E, F, H`
(`ιn_Fo`, `ιn_Ho`, `ιn_Eo`) and sending `D`s to `D`s and highest-weight vectors to highest-weight vectors (`ιn_Cov`).
With `a = αₙ`, `b = βₙ`, every element of `Λ (n+1)` is uniquely `ιn y₀ + a ιn y₁ + b ιn y₂ + ab ιn y₃`
(`dec_exists`, `dec_eq_zero`), and on this form
`F = (F y₀, F y₁ + y₂, F y₂, F y₃)` and `H = (H y₀, H y₁ + y₁, H y₂ − y₂, H y₃)` (`Fo_dec`, `Ho_dec`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra

variable (n : ℕ)

/-- `αᵢ ↦ αᵢ`, `βᵢ ↦ βᵢ`. -/
def inc : M n →ₗ[ℂ] M (n + 1) :=
  (bas n).constr ℂ (Fin.append (fun i => α (n + 1) i.castSucc) (fun i => β (n + 1) i.castSucc))

/-- Its left inverse, killing `αₙ, βₙ`. -/
def pr : M (n + 1) →ₗ[ℂ] M n :=
  (bas (n + 1)).constr ℂ (Fin.append (Fin.lastCases 0 (fun i => α n i)) (Fin.lastCases 0 (fun i => β n i)))

/-- The inclusion `Λ n → Λ (n+1)`. -/
def ιn : Λ n →ₐ[ℂ] Λ (n + 1) := ExteriorAlgebra.map (inc n)

/-- `αₙ`. -/
def aN : Λ (n + 1) := ι ℂ (α (n + 1) (Fin.last n))

/-- `βₙ`. -/
def bN : Λ (n + 1) := ι ℂ (β (n + 1) (Fin.last n))

variable {n}

@[simp] theorem inc_α (i : Fin n) : inc n (α n i) = α (n + 1) i.castSucc := by
  simp only [inc, α, Module.Basis.constr_basis, Fin.append_left]
@[simp] theorem inc_β (i : Fin n) : inc n (β n i) = β (n + 1) i.castSucc := by
  simp only [inc, β, Module.Basis.constr_basis, Fin.append_right]
@[simp] theorem pr_α_cs (i : Fin n) : pr n (α (n + 1) i.castSucc) = α n i := by
  simp only [pr, α, Module.Basis.constr_basis, Fin.append_left, Fin.lastCases_castSucc]
@[simp] theorem pr_β_cs (i : Fin n) : pr n (β (n + 1) i.castSucc) = β n i := by
  simp only [pr, β, Module.Basis.constr_basis, Fin.append_right, Fin.lastCases_castSucc]
@[simp] theorem pr_α_last : pr n (α (n + 1) (Fin.last n)) = 0 := by
  simp only [pr, α, Module.Basis.constr_basis, Fin.append_left, Fin.lastCases_last]
@[simp] theorem pr_β_last : pr n (β (n + 1) (Fin.last n)) = 0 := by
  simp only [pr, β, Module.Basis.constr_basis, Fin.append_right, Fin.lastCases_last]

theorem lin_ext {N : Type*} [AddCommGroup N] [Module ℂ N] {f g : M n →ₗ[ℂ] N} (ha : ∀ i, f (α n i) = g (α n i))
    (hb : ∀ i, f (β n i) = g (β n i)) : f = g := by
  refine (bas n).ext fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact ha i
  · exact hb i

theorem pr_inc : pr n ∘ₗ inc n = LinearMap.id := lin_ext (fun i => by simp) (fun i => by simp)

theorem ιn_injective : Function.Injective (ιn n) := by
  have h : (ExteriorAlgebra.map (pr n)).comp (ιn n) = AlgHom.id ℂ (Λ n) := by
    rw [ιn, ExteriorAlgebra.map_comp_map, pr_inc, ExteriorAlgebra.map_id]
  intro x y hxy
  have := congrArg (ExteriorAlgebra.map (pr n)) hxy
  rwa [← AlgHom.comp_apply, h, ← AlgHom.comp_apply, h, AlgHom.id_apply, AlgHom.id_apply] at this

theorem ιn_ι (m : M n) : ιn n (ι ℂ m) = ι ℂ (inc n m) := ExteriorAlgebra.map_apply_ι _ _

/-- **`ιn` commutes with derivations of compatible endomorphisms.** -/
theorem ιn_der {A : M n →ₗ[ℂ] M n} {A' : M (n + 1) →ₗ[ℂ] M (n + 1)} (h : inc n ∘ₗ A = A' ∘ₗ inc n) (x : Λ n) :
    ιn n (der A x) = der A' (ιn n x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [der_algebraMap, map_zero, AlgHom.commutes, der_algebraMap]
  | ι m =>
    rw [der_ι, ιn_ι, ιn_ι, der_ι]
    exact congrArg (ι ℂ) (LinearMap.congr_fun h m)
  | mul a b ha hb => rw [der_mul, map_add, map_mul, map_mul, ha, hb, map_mul, der_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem ιn_Fo (x : Λ n) : ιn n (Fo n x) = Fo (n + 1) (ιn n x) :=
  ιn_der (lin_ext (fun i => by simp) (fun i => by simp)) x
theorem ιn_Ho (x : Λ n) : ιn n (Ho n x) = Ho (n + 1) (ιn n x) :=
  ιn_der (lin_ext (fun i => by simp) (fun i => by simp)) x
theorem ιn_Eo (x : Λ n) : ιn n (Eo n x) = Eo (n + 1) (ιn n x) :=
  ιn_der (lin_ext (fun i => by simp) (fun i => by simp)) x

theorem ιn_Dc (i j : Fin n) : ιn n (Dc n i j) = Dc (n + 1) i.castSucc j.castSucc := by
  simp only [Dc, map_sub, map_mul, ιn_ι, inc_α, inc_β]

theorem ιn_αI (k : ℕ) (I : Fin k → Fin n) : ιn n (αI n k I) = αI (n + 1) k (Fin.castSucc ∘ I) := by
  rw [αI, αI, ιn, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext r
  simp

theorem ιn_Dalg {Q : Λ n} (hQ : Q ∈ Dalg n) : ιn n Q ∈ Dalg (n + 1) := by
  have hS : Submodule.map (ιn n).toLinearMap (Submodule.span ℂ (Dset n)) ≤ Submodule.span ℂ (Dset (n + 1)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨ij, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(ij.1.castSucc, ij.2.castSucc), (ιn_Dc ij.1 ij.2).symm⟩
  have hle : Dalg n ≤ (Dalg (n + 1)).comap (ιn n).toLinearMap := by
    refine iSup_le fun q => ?_
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_pow]
    exact le_trans (pow_le_pow_left' hS q) (pow_le_Dalg q)
  exact hle hQ

theorem ιn_Cov {k : ℕ} {x : Λ n} (hx : x ∈ Cov n k) : ιn n x ∈ Cov (n + 1) k := by
  refine Cov_induction (P := fun x => ιn n x ∈ Cov (n + 1) k)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) (fun s hs Q hQ => ?_) hx
  rw [map_mul]
  refine Submodule.mul_mem_mul ?_ (ιn_Dalg hQ)
  refine span_αI_induction (P := fun s => ιn n s ∈ Submodule.span ℂ (Set.range (αI (n + 1) k)))
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx)
    (fun I => by rw [ιn_αI]; exact Submodule.subset_span ⟨_, rfl⟩) hs

/-! ## The new pair -/

theorem aN_sq (X : Λ (n + 1)) : aN n * (aN n * X) = 0 := by
  rw [← mul_assoc, aN, ι_sq_zero, zero_mul]
theorem bN_sq (X : Λ (n + 1)) : bN n * (bN n * X) = 0 := by
  rw [← mul_assoc, bN, ι_sq_zero, zero_mul]
theorem bN_aN (X : Λ (n + 1)) : bN n * (aN n * X) = -(aN n * (bN n * X)) := by
  rw [← mul_assoc, ← mul_assoc, aN, bN, ι_swap, neg_mul]
theorem ι_inc_aN (u : M n) (X : Λ (n + 1)) : ι ℂ (inc n u) * (aN n * X) = -(aN n * (ι ℂ (inc n u) * X)) := by
  rw [← mul_assoc, ← mul_assoc, aN, ι_swap, neg_mul]
theorem ι_inc_bN (u : M n) (X : Λ (n + 1)) : ι ℂ (inc n u) * (bN n * X) = -(bN n * (ι ℂ (inc n u) * X)) := by
  rw [← mul_assoc, ← mul_assoc, bN, ι_swap, neg_mul]

theorem fin_cs_ne (i : Fin n) : Fin.castAdd (n + 1) i.castSucc ≠ Fin.castAdd (n + 1) (Fin.last n) := by
  intro h; rw [Fin.ext_iff] at h; simp at h; omega
theorem fin_ns_ne (i : Fin n) : Fin.natAdd (n + 1) i.castSucc ≠ Fin.natAdd (n + 1) (Fin.last n) := by
  intro h; rw [Fin.ext_iff] at h; simp at h; omega
theorem fin_cn_ne (x y : Fin (n + 1)) : Fin.castAdd (n + 1) x ≠ Fin.natAdd (n + 1) y := by
  intro h; rw [Fin.ext_iff] at h; simp at h; omega

theorem bas_apply (a b : Fin (n + n)) : (bas n a) b = if b = a then 1 else 0 := by
  simp [Pi.single_apply]

theorem α_last_cA : α (n + 1) (Fin.last n) (Fin.castAdd (n + 1) (Fin.last n)) = 1 := by
  rw [α, bas_apply, if_pos rfl]
theorem α_last_cB : α (n + 1) (Fin.last n) (Fin.natAdd (n + 1) (Fin.last n)) = 0 := by
  rw [α, bas_apply, if_neg (fin_cn_ne _ _).symm]
theorem β_last_cA : β (n + 1) (Fin.last n) (Fin.castAdd (n + 1) (Fin.last n)) = 0 := by
  rw [β, bas_apply, if_neg (fin_cn_ne _ _)]
theorem β_last_cB : β (n + 1) (Fin.last n) (Fin.natAdd (n + 1) (Fin.last n)) = 1 := by
  rw [β, bas_apply, if_pos rfl]
theorem α_cs_cA (j : Fin n) : α (n + 1) j.castSucc (Fin.castAdd (n + 1) (Fin.last n)) = 0 := by
  rw [α, bas_apply, if_neg (fin_cs_ne j).symm]
theorem α_cs_cB (j : Fin n) : α (n + 1) j.castSucc (Fin.natAdd (n + 1) (Fin.last n)) = 0 := by
  rw [α, bas_apply, if_neg (fin_cn_ne _ _).symm]
theorem β_cs_cA (j : Fin n) : β (n + 1) j.castSucc (Fin.castAdd (n + 1) (Fin.last n)) = 0 := by
  rw [β, bas_apply, if_neg (fin_cn_ne _ _)]
theorem β_cs_cB (j : Fin n) : β (n + 1) j.castSucc (Fin.natAdd (n + 1) (Fin.last n)) = 0 := by
  rw [β, bas_apply, if_neg (fin_ns_ne j).symm]

/-- The coordinates of `αₙ` and `βₙ`. -/
def ca (m : M (n + 1)) : ℂ := m (Fin.castAdd (n + 1) (Fin.last n))
def cb (m : M (n + 1)) : ℂ := m (Fin.natAdd (n + 1) (Fin.last n))

theorem vec_dec (m : M (n + 1)) :
    m = inc n (pr n m) + ca m • α (n + 1) (Fin.last n) + cb m • β (n + 1) (Fin.last n) := by
  have h : (LinearMap.id : M (n + 1) →ₗ[ℂ] M (n + 1)) = inc n ∘ₗ pr n +
      (LinearMap.proj (Fin.castAdd (n + 1) (Fin.last n))).smulRight (α (n + 1) (Fin.last n)) +
      (LinearMap.proj (Fin.natAdd (n + 1) (Fin.last n))).smulRight (β (n + 1) (Fin.last n)) := by
    refine lin_ext (fun i => ?_) (fun i => ?_)
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
          LinearMap.proj_apply, pr_α_last, map_zero, α_last_cA, α_last_cB, one_smul, zero_smul, zero_add, add_zero]
      · simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
          LinearMap.proj_apply, pr_α_cs, inc_α, α_cs_cA, α_cs_cB, zero_smul, add_zero]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
          LinearMap.proj_apply, pr_β_last, map_zero, β_last_cA, β_last_cB, one_smul, zero_smul, zero_add]
      · simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
          LinearMap.proj_apply, pr_β_cs, inc_β, β_cs_cA, β_cs_cB, zero_smul, add_zero]
  have := LinearMap.congr_fun h m
  simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply] at this
  exact this

/-- `ιn y₀ + a ιn y₁ + b ιn y₂ + a b ιn y₃`. -/
def dec (y₀ y₁ y₂ y₃ : Λ n) : Λ (n + 1) :=
  ιn n y₀ + aN n * ιn n y₁ + bN n * ιn n y₂ + aN n * (bN n * ιn n y₃)

/-- **Every element of `Λ (n+1)` decomposes over the new pair.** -/
theorem dec_exists (y : Λ (n + 1)) : ∃ y₀ y₁ y₂ y₃ : Λ n, y = dec y₀ y₁ y₂ y₃ := by
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r => exact ⟨algebraMap ℂ (Λ n) r, 0, 0, 0, by simp [dec]⟩
  | add x y hx hy =>
    obtain ⟨x₀, x₁, x₂, x₃, rfl⟩ := hx
    obtain ⟨y₀, y₁, y₂, y₃, rfl⟩ := hy
    refine ⟨x₀ + y₀, x₁ + y₁, x₂ + y₂, x₃ + y₃, ?_⟩
    simp only [dec, map_add, mul_add]
    abel
  | ι_mul x m hx =>
    obtain ⟨y₀, y₁, y₂, y₃, rfl⟩ := hx
    refine ⟨ι ℂ (pr n m) * y₀, -(ι ℂ (pr n m) * y₁) + ca m • y₀, -(ι ℂ (pr n m) * y₂) + cb m • y₀,
      ι ℂ (pr n m) * y₃ + ca m • y₂ - cb m • y₁, ?_⟩
    have hm : CliffordAlgebra.ι 0 m = ι ℂ (inc n (pr n m)) + ca m • aN n + cb m • bN n := by
      show ι ℂ m = _
      conv_lhs => rw [vec_dec m]
      rw [map_add, map_add, map_smul, map_smul]
      rfl
    rw [hm]
    simp only [dec, map_add, map_neg, map_smul, map_sub, map_mul, ιn_ι, add_mul, mul_add, mul_sub, mul_neg,
      smul_mul_assoc, mul_smul_comm, ι_inc_aN, ι_inc_bN, aN_sq, bN_sq, bN_aN, smul_zero, smul_neg, mul_zero,
      add_zero, neg_neg]
    abel

/-! ## Uniqueness, by contracting with the new pair -/

theorem contract_ιn {d : Module.Dual ℂ (M (n + 1))} (hd : d ∘ₗ inc n = 0) (z : Λ n) :
    CliffordAlgebra.contractLeft d (ιn n z) = 0 := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | ι_mul x m hx =>
    have e : ιn n (CliffordAlgebra.ι 0 m * x) = CliffordAlgebra.ι 0 (inc n m) * ιn n x := by
      rw [map_mul]; congr 1; exact ιn_ι m
    have hm := LinearMap.congr_fun hd m
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hm
    rw [e, CliffordAlgebra.contractLeft_ι_mul, hx, mul_zero, sub_zero, hm, zero_smul]

/-- The dual coordinate of `αₙ`. -/
def dA : Module.Dual ℂ (M (n + 1)) := (bas (n + 1)).coord (Fin.castAdd (n + 1) (Fin.last n))
/-- The dual coordinate of `βₙ`. -/
def dB : Module.Dual ℂ (M (n + 1)) := (bas (n + 1)).coord (Fin.natAdd (n + 1) (Fin.last n))

theorem dA_apply (v : M (n + 1)) : dA v = v (Fin.castAdd (n + 1) (Fin.last n)) := by
  simp [dA]
theorem dB_apply (v : M (n + 1)) : dB v = v (Fin.natAdd (n + 1) (Fin.last n)) := by
  rw [dB, Module.Basis.coord_apply, Pi.basisFun_repr]

theorem dA_inc : dA ∘ₗ inc n = 0 :=
  lin_ext (fun i => by rw [LinearMap.comp_apply, inc_α, dA_apply, α_cs_cA, LinearMap.zero_apply])
    (fun i => by rw [LinearMap.comp_apply, inc_β, dA_apply, β_cs_cA, LinearMap.zero_apply])
theorem dB_inc : dB ∘ₗ inc n = 0 :=
  lin_ext (fun i => by rw [LinearMap.comp_apply, inc_α, dB_apply, α_cs_cB, LinearMap.zero_apply])
    (fun i => by rw [LinearMap.comp_apply, inc_β, dB_apply, β_cs_cB, LinearMap.zero_apply])

theorem cA_a (X : Λ (n + 1)) : CliffordAlgebra.contractLeft dA (aN n * X) = X - aN n * CliffordAlgebra.contractLeft dA X := by
  rw [aN, show ι ℂ (α (n + 1) (Fin.last n)) = CliffordAlgebra.ι 0 (α (n + 1) (Fin.last n)) from rfl,
    CliffordAlgebra.contractLeft_ι_mul, dA_apply, α_last_cA, one_smul]
theorem cA_b (X : Λ (n + 1)) : CliffordAlgebra.contractLeft dA (bN n * X) = -(bN n * CliffordAlgebra.contractLeft dA X) := by
  rw [bN, show ι ℂ (β (n + 1) (Fin.last n)) = CliffordAlgebra.ι 0 (β (n + 1) (Fin.last n)) from rfl,
    CliffordAlgebra.contractLeft_ι_mul, dA_apply, β_last_cA, zero_smul, zero_sub]
theorem cB_a (X : Λ (n + 1)) : CliffordAlgebra.contractLeft dB (aN n * X) = -(aN n * CliffordAlgebra.contractLeft dB X) := by
  rw [aN, show ι ℂ (α (n + 1) (Fin.last n)) = CliffordAlgebra.ι 0 (α (n + 1) (Fin.last n)) from rfl,
    CliffordAlgebra.contractLeft_ι_mul, dB_apply, α_last_cB, zero_smul, zero_sub]
theorem cB_b (X : Λ (n + 1)) : CliffordAlgebra.contractLeft dB (bN n * X) = X - bN n * CliffordAlgebra.contractLeft dB X := by
  rw [bN, show ι ℂ (β (n + 1) (Fin.last n)) = CliffordAlgebra.ι 0 (β (n + 1) (Fin.last n)) from rfl,
    CliffordAlgebra.contractLeft_ι_mul, dB_apply, β_last_cB, one_smul]

/-- **The decomposition is unique.** -/
theorem dec_eq_zero {y₀ y₁ y₂ y₃ : Λ n} (h : dec y₀ y₁ y₂ y₃ = 0) : y₀ = 0 ∧ y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0 := by
  have hA := congrArg (CliffordAlgebra.contractLeft dA) h
  have hB := congrArg (CliffordAlgebra.contractLeft dB) h
  simp only [dec, map_add, map_zero, cA_a, cA_b, cB_a, cB_b, contract_ιn dA_inc, contract_ιn dB_inc, mul_zero,
    sub_zero, neg_zero, add_zero, zero_add] at hA hB
  have hAB := congrArg (CliffordAlgebra.contractLeft dB) hA
  simp only [map_add, map_zero, cB_b, contract_ιn dB_inc, mul_zero, sub_zero, zero_add] at hAB
  have h3 : y₃ = 0 := ιn_injective (by rw [hAB, map_zero])
  subst h3
  simp only [map_zero, mul_zero, add_zero, neg_zero] at hA hB h
  have h1 : y₁ = 0 := ιn_injective (by rw [hA, map_zero])
  have h2 : y₂ = 0 := ιn_injective (by rw [hB, map_zero])
  subst h1 h2
  simp only [dec, map_zero, mul_zero, add_zero] at h
  exact ⟨ιn_injective (by rw [h, map_zero]), rfl, rfl, rfl⟩

theorem dec_sub (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : Λ n) :
    dec x₀ x₁ x₂ x₃ - dec y₀ y₁ y₂ y₃ = dec (x₀ - y₀) (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) := by
  simp only [dec, map_sub, mul_sub]
  abel

theorem dec_inj {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : Λ n} (h : dec x₀ x₁ x₂ x₃ = dec y₀ y₁ y₂ y₃) :
    x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ := by
  have := dec_eq_zero (y₀ := x₀ - y₀) (y₁ := x₁ - y₁) (y₂ := x₂ - y₂) (y₃ := x₃ - y₃)
    (by rw [← dec_sub, h, sub_self])
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2.1, sub_eq_zero.1 this.2.2.1, sub_eq_zero.1 this.2.2.2⟩

theorem smul_dec (c : ℂ) (y₀ y₁ y₂ y₃ : Λ n) : c • dec y₀ y₁ y₂ y₃ = dec (c • y₀) (c • y₁) (c • y₂) (c • y₃) := by
  simp only [dec, map_smul, smul_add, mul_smul_comm]

/-! ## `F` and `H` on the decomposition -/

theorem Fo_aN : Fo (n + 1) (aN n) = 0 := by rw [Fo, aN, der_ι, hF_α, map_zero]
theorem Fo_bN : Fo (n + 1) (bN n) = aN n := by rw [Fo, bN, der_ι, hF_β]; rfl
theorem Ho_aN : Ho (n + 1) (aN n) = aN n := by rw [Ho, aN, der_ι, hH_α]
theorem Ho_bN : Ho (n + 1) (bN n) = -bN n := by rw [Ho, bN, der_ι, hH_β, map_neg]

theorem Fo_dec (y₀ y₁ y₂ y₃ : Λ n) :
    Fo (n + 1) (dec y₀ y₁ y₂ y₃) = dec (Fo n y₀) (Fo n y₁ + y₂) (Fo n y₂) (Fo n y₃) := by
  simp only [dec, map_add, Fo_mul, Fo_aN, Fo_bN, ← ιn_Fo, zero_mul, zero_add, mul_add, aN_sq]
  abel

theorem Ho_dec (y₀ y₁ y₂ y₃ : Λ n) :
    Ho (n + 1) (dec y₀ y₁ y₂ y₃) = dec (Ho n y₀) (Ho n y₁ + y₁) (Ho n y₂ - y₂) (Ho n y₃) := by
  simp only [dec, map_add, map_sub, Ho_mul, Ho_aN, Ho_bN, ← ιn_Ho, mul_add, mul_sub, neg_mul, mul_neg]
  abel

theorem aN_bN_mem_Dalg : aN n * bN n ∈ Dalg (n + 1) := by
  have h : Dc (n + 1) (Fin.last n) (Fin.last n) = (2 : ℂ) • (aN n * bN n) := by
    rw [Dc, ← aN, ← bN, show bN n * aN n = -(aN n * bN n) by rw [bN, aN, ι_swap]]
    rw [two_smul, sub_neg_eq_add]
  have : aN n * bN n = (2 : ℂ)⁻¹ • Dc (n + 1) (Fin.last n) (Fin.last n) := by
    rw [h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Dc_mem_Dalg _ _)

end RH.CMTorus.HodgeRing
