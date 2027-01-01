import Vendor.Whole.Jan01.EichlerTrace.PartFc

/-!
# Part F, global: the pairs of Hecke cosets returning to a class, counted by elements of norm `ℓ²`

With the `ℓ + 1` representatives `s t` (`G_t` at the place `v` over `ℓ`, `1` elsewhere):

* `mem_S_rep`, `exists_rep_coset`, `rep_injective`: the `s t` are in the prime Hecke set, in distinct cosets of `Λ̂^×`,
  and every element of the Hecke set is in one of them;
* `card_incidence`: Part A's bijection for any base point `y` and target class `[x]`:
  `#{δ ∈ B^× : y⁻¹ δ x ∈ S} = #HeckeIncidence(y → [x]) · |O_x^×|`;
* `nrd_eq_of_mem` (`N1`): `s_t⁻¹ x⁻¹ δ x ∈ S` forces `δ ∈ O_x`, `nrd δ = ℓ²`;
* `card_filter_eq` (`N2`): for `δ ∈ O_x` of norm `ℓ²`, the number of `t` with `s_t⁻¹ x⁻¹ δ x ∈ S` is `ℓ + 1` if
  `δ ∈ ℓ O_x` and `1` otherwise (the local count `intQ_all`, `exists_intQ`, `intQ_unique`);
* `sum_card_eq`: `Σ_t #{δ : s_t⁻¹ x⁻¹ δ x ∈ S} = #{γ ∈ O_x : nrd γ = ℓ²} + ℓ |O_x^×|`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.EichlerTrace.PartF

open P2MW.S_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime

variable {a b : ℚ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-- The data at the place over `ℓ`: the place, a frame, the `ℓ + 1` representatives. -/
structure Setup (Λ : Submodule ℤ ℍ[ℚ, a, b]) (ℓ : ℕ) where
  v : HeightOneSpectrum (𝓞 ℚ)
  hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal
  φ : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ ≃+* Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)
  hφ : ∀ r : v.adicCompletion ℚ,
    φ ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] r) = r • (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))
  h₁ : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ,
    z ∈ Submodule.localBox Λ v ↔ ∀ i j, φ z i j ∈ v.adicCompletionIntegers ℚ
  s : Fin (ℓ + 1) → (𝔸H)ˣ
  hsv : ∀ t, φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (s t : 𝔸H)) = Gm ℓ ((ℓ : ℕ) : v.adicCompletion ℚ) t ∧
    φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (((s t)⁻¹ : (𝔸H)ˣ) : 𝔸H)) = Gi ℓ ((ℓ : ℕ) : v.adicCompletion ℚ) t
  hsw : ∀ t, ∀ w, w ≠ v → Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (s t : 𝔸H) = 1 ∧
    Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (((s t)⁻¹ : (𝔸H)ˣ) : 𝔸H) = 1

variable {Λ : Submodule ℤ ℍ[ℚ, a, b]} {ℓ : ℕ}

namespace Setup

variable (D : Setup Λ ℓ)

/-- The local component at `v` in the frame. -/
noncomputable def M (h : (𝔸H)ˣ) : Matrix (Fin 2) (Fin 2) (D.v.adicCompletion ℚ) :=
  D.φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] D.v (h : 𝔸H))

/-- The local component at `v` of the inverse. -/
noncomputable def Mi (h : (𝔸H)ˣ) : Matrix (Fin 2) (Fin 2) (D.v.adicCompletion ℚ) :=
  D.φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] D.v (((h⁻¹ : (𝔸H)ˣ)) : 𝔸H))

theorem M_mul_Mi (h : (𝔸H)ˣ) : D.M h * D.Mi h = 1 := by
  unfold M Mi; rw [← map_mul, ev_mul_inv, map_one]

theorem comp_v (t : Fin (ℓ + 1)) (h : (𝔸H)ˣ) :
    D.M ((D.s t)⁻¹ * h) = Gi ℓ ((ℓ : ℕ) : D.v.adicCompletion ℚ) t * D.M h ∧
      D.Mi ((D.s t)⁻¹ * h) = D.Mi h * Gm ℓ ((ℓ : ℕ) : D.v.adicCompletion ℚ) t := by
  unfold M Mi
  constructor
  · rw [Units.val_mul, map_mul, map_mul, (D.hsv t).2]
  · rw [mul_inv_rev, inv_inv, Units.val_mul, map_mul, map_mul, (D.hsv t).1]

theorem comp_w (t : Fin (ℓ + 1)) (h : (𝔸H)ˣ) (w : HeightOneSpectrum (𝓞 ℚ)) (hw : w ≠ D.v) :
    Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (((D.s t)⁻¹ * h : (𝔸H)ˣ) : 𝔸H) =
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (h : 𝔸H) ∧
      Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w ((((D.s t)⁻¹ * h)⁻¹ : (𝔸H)ˣ) : 𝔸H) =
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (((h⁻¹ : (𝔸H)ˣ)) : 𝔸H) := by
  constructor
  · rw [Units.val_mul, map_mul, (D.hsw t w hw).2, one_mul]
  · rw [mul_inv_rev, inv_inv, Units.val_mul, map_mul, (D.hsw t w hw).1, mul_one]

variable (hΛ : IsOrder Λ) (hℓ : ℓ.Prime)

include hΛ hℓ in
theorem mem_S_iff (h : (𝔸H)ˣ) :
    h ∈ primeHeckeSet Λ ℓ ↔
      (∀ w, w ≠ D.v → UnitAt Λ w h) ∧
        IsS (O := D.v.adicCompletionIntegers ℚ) ((ℓ : ℕ) : D.v.adicCompletion ℚ) (D.M h) (D.Mi h) :=
  mem_primeHeckeSet_iff_local Λ hΛ hℓ D.v D.hv D.φ D.hφ D.h₁ h

include hΛ hℓ in
theorem mem_S_rep (t : Fin (ℓ + 1)) : D.s t ∈ primeHeckeSet Λ ℓ := by
  rw [D.mem_S_iff hΛ hℓ]
  refine ⟨fun w hw => ?_, ?_⟩
  · unfold UnitAt
    rw [(D.hsw t w hw).1, (D.hsw t w hw).2]
    exact ⟨HeckeLocal.one_mem_localBox hΛ w, HeckeLocal.one_mem_localBox hΛ w⟩
  · unfold M Mi
    rw [(D.hsv t).1, (D.hsv t).2]
    exact isS_Gm (unif_at hℓ D.v D.hv) t

include hΛ hℓ in
/-- **Every coset of the Hecke set is one of the `ℓ + 1`.** -/
theorem exists_rep_coset {h : (𝔸H)ˣ} (hh : h ∈ primeHeckeSet Λ ℓ) :
    ∃ t, (D.s t)⁻¹ * h ∈ Submodule.finiteIdeleStabilizer Λ := by
  obtain ⟨hu, hS⟩ := (D.mem_S_iff hΛ hℓ h).mp hh
  obtain ⟨t, hA, hB⟩ := exists_Gi_mul_unit (unif_at hℓ D.v D.hv) (D.M_mul_Mi h) hS
  refine ⟨t, mem_stabilizer_of_local Λ hΛ D.v D.φ D.h₁ _ (fun w hw => ?_) ?_ ?_⟩
  · unfold UnitAt
    rw [(D.comp_w t h w hw).1, (D.comp_w t h w hw).2]
    exact hu w hw
  · have := (D.comp_v t h).1
    unfold M at this
    rw [this]; exact hA
  · have := (D.comp_v t h).2
    unfold Mi at this
    rw [this]; exact hB

include hΛ hℓ in
/-- **The `ℓ + 1` cosets are distinct.** -/
theorem rep_injective :
    Function.Injective fun t => ((D.s t : (𝔸H)ˣ) : (𝔸H)ˣ ⧸ Submodule.finiteIdeleStabilizer Λ) := by
  intro t t' htt
  simp only at htt
  rw [QuotientGroup.eq] at htt
  have h1 := isIntM_of_mem_stabilizer Λ hΛ D.v D.φ D.h₁ _ htt
  have h2 := (D.comp_v t (D.s t')).1
  unfold M at h2
  rw [h2] at h1
  rw [(D.hsv t').1] at h1
  have : CharZero (D.v.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (D.v.adicCompletion ℚ)).injective
  exact eq_of_isIntM_Gi_mul_Gm (unif_at hℓ D.v D.hv) h1

end Setup

/-! ## Part A's bijection off the diagonal -/

section Incidence

local notation "Dg" => Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]

variable (Λ)

theorem cj_mem_U_iff (x : (𝔸H)ˣ) (d : (ℍ[ℚ, a, b])ˣ) (hΛ : IsOrder Λ) :
    PartA.cj x d ∈ Submodule.finiteIdeleStabilizer Λ ↔
      IsUnitOf (Submodule.conjByFiniteIdele Λ x) (d : ℍ[ℚ, a, b]) := by
  have h := PartA.cj_coset_eq_iff Λ hΛ x 1 d
  rw [QuotientGroup.eq] at h
  have h1 : PartA.cj x (1 : (ℍ[ℚ, a, b])ˣ) = 1 := by
    simp only [PartA.cj, map_one, mul_one, inv_mul_cancel]
  rw [h1, inv_one, one_mul, inv_one, one_mul] at h
  exact h

/-- The unit of `B` carried by a unit of an order. -/
noncomputable def unitOf {O : Submodule ℤ ℍ[ℚ, a, b]} (w : {u : ℍ[ℚ, a, b] // IsUnitOf O u}) : (ℍ[ℚ, a, b])ˣ :=
  ⟨w.1, w.2.2.choose, w.2.2.choose_spec.2.1, w.2.2.choose_spec.2.2⟩

/-- **Part A off the diagonal**: `#{δ ∈ B^× : y⁻¹ δ x ∈ S} = #HeckeIncidence(y → [x]) · |O_x^×|`. -/
theorem card_incidence (hΛ : IsOrder Λ) (x y : (𝔸H)ˣ) :
    Nat.card {d : (ℍ[ℚ, a, b])ˣ //
        y⁻¹ * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] d * x ∈ primeHeckeSet Λ ℓ} =
      Nat.card (HeckeIncidence (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ) y
        (ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x)) *
      Nat.card {u : ℍ[ℚ, a, b] // IsUnitOf (Submodule.conjByFiniteIdele Λ x) u} := by
  classical
  let U := Submodule.finiteIdeleStabilizer Λ
  let X := {d : (ℍ[ℚ, a, b])ˣ // y⁻¹ * Dg d * x ∈ primeHeckeSet Λ ℓ}
  let H := HeckeIncidence U (primeHeckeSet Λ ℓ) y (ClassSet.mk U x)
  let W := {u : ℍ[ℚ, a, b] // IsUnitOf (Submodule.conjByFiniteIdele Λ x) u}
  have hcj : ∀ d d' : (ℍ[ℚ, a, b])ˣ, (y⁻¹ * Dg d * x)⁻¹ * (y⁻¹ * Dg d' * x) = PartA.cj x (d⁻¹ * d') := by
    intro d d'
    simp only [PartA.cj, map_mul, map_inv]
    group
  let Φ : X → H := fun d => ⟨((y⁻¹ * Dg d.1 * x : (𝔸H)ˣ) : (𝔸H)ˣ ⧸ U), y⁻¹ * Dg d.1 * x, d.2, rfl, by
      have e : y * (y⁻¹ * Dg d.1 * x) = Dg d.1 * x := by group
      rw [e, ClassSet.mk_diagonal_mul]⟩
  have hΦ : ∀ d d' : X, Φ d = Φ d' ↔ IsUnitOf (Submodule.conjByFiniteIdele Λ x)
      (((d.1)⁻¹ * d'.1 : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
    intro d d'
    rw [← cj_mem_U_iff Λ x _ hΛ, ← hcj, ← QuotientGroup.eq]
    exact Subtype.ext_iff
  have hsurj : Function.Surjective Φ := by
    rintro ⟨c, h, hhS, hc, hy⟩
    obtain ⟨g, hg, u, hu, hxe⟩ := (DoubleCoset.eq _ _ _ _).mp hy
    obtain ⟨δ₀, rfl⟩ := MonoidHom.mem_range.mp hg
    have key : y⁻¹ * Dg δ₀⁻¹ * x = h * u := by
      rw [hxe, map_inv]; group
    have hS' : y⁻¹ * Dg δ₀⁻¹ * x ∈ primeHeckeSet Λ ℓ := key ▸ PartA.primeHeckeSet_mul_right hΛ ℓ hhS hu
    refine ⟨⟨δ₀⁻¹, hS'⟩, Subtype.ext ?_⟩
    show ((y⁻¹ * Dg δ₀⁻¹ * x : (𝔸H)ˣ) : (𝔸H)ˣ ⧸ U) = c
    rw [← hc, key, QuotientGroup.eq]
    simpa [mul_assoc] using hu
  let sec : H → X := Function.surjInv hsurj
  have hsec : ∀ c, Φ (sec c) = c := Function.surjInv_eq hsurj
  have hmemW : ∀ (d : X) (w : W), y⁻¹ * Dg ((d.1) * unitOf w) * x ∈ primeHeckeSet Λ ℓ := by
    intro d w
    have e : y⁻¹ * Dg ((d.1) * unitOf w) * x = (y⁻¹ * Dg d.1 * x) * PartA.cj x (unitOf w) := by
      simp only [PartA.cj, map_mul]; group
    rw [e]
    exact PartA.primeHeckeSet_mul_right hΛ ℓ d.2 ((cj_mem_U_iff Λ x _ hΛ).mpr w.2)
  let ψ : H × W → X := fun p => ⟨(sec p.1).1 * unitOf p.2, hmemW _ _⟩
  have hψ : ∀ p : H × W, (((sec p.1).1)⁻¹ * (ψ p).1 : (ℍ[ℚ, a, b])ˣ) = unitOf p.2 := by
    intro p
    show ((sec p.1).1)⁻¹ * ((sec p.1).1 * unitOf p.2) = unitOf p.2
    rw [inv_mul_cancel_left]
  have hΦψ : ∀ p : H × W, Φ (ψ p) = p.1 := by
    intro p
    have h1 := (hΦ (sec p.1) (ψ p)).mpr (by rw [hψ]; exact p.2.2)
    rw [← h1, hsec]
  let e : X ≃ H × W :=
    { toFun := fun d => (Φ d, ⟨(((sec (Φ d)).1)⁻¹ * d.1 : (ℍ[ℚ, a, b])ˣ), (hΦ (sec (Φ d)) d).mp (hsec (Φ d))⟩)
      invFun := ψ
      left_inv := fun d => by
        apply Subtype.ext
        apply Units.ext
        show ((sec (Φ d)).1 : ℍ[ℚ, a, b]) * ((((sec (Φ d)).1)⁻¹ * d.1 : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = d.1
        rw [← Units.val_mul, mul_inv_cancel_left]
      right_inv := fun p => by
        refine Prod.ext (hΦψ p) (Subtype.ext ?_)
        show ((((sec (Φ (ψ p))).1)⁻¹ * (ψ p).1 : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = p.2.1
        rw [hΦψ p, hψ]
        rfl }
  rw [Nat.card_congr e, Nat.card_prod]

end Incidence

/-! ## The norm of the elements counted -/

namespace Setup

variable (D : Setup Λ ℓ) (hΛ : IsOrder Λ) (hℓ : ℓ.Prime) (ha : a < 0) (hb : b < 0)

theorem mem_conj_iff' (x : (𝔸H)ˣ) (q : ℚ) (d : (ℍ[ℚ, a, b])ˣ) :
    q • (d : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x ↔
      q • ((PartA.cj x d : (𝔸H)ˣ) : 𝔸H) ∈ Submodule.finiteAdeleBox Λ := by
  rw [PartA.mem_conj_iff, PartA.val_cj, PartA.smul_conj]

theorem mem_conj_inv_iff' (x : (𝔸H)ˣ) (q : ℚ) (d : (ℍ[ℚ, a, b])ˣ) :
    q • ((d⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x ↔
      q • (((PartA.cj x d)⁻¹ : (𝔸H)ˣ) : 𝔸H) ∈ Submodule.finiteAdeleBox Λ := by
  rw [PartA.cj_inv, mem_conj_iff']

include hΛ hℓ ha hb in
/-- **(N1)** `s_t⁻¹ x⁻¹ δ x ∈ S` forces `δ ∈ O_x` and `nrd δ = ℓ²`. -/
theorem nrd_eq_of_mem (x : (𝔸H)ˣ) (t : Fin (ℓ + 1)) (d : (ℍ[ℚ, a, b])ˣ)
    (hP : (D.s t)⁻¹ * PartA.cj x d ∈ primeHeckeSet Λ ℓ) :
    (d : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x ∧ nrd (d : ℍ[ℚ, a, b]) = ((ℓ ^ 2 : ℕ) : ℚ) := by
  set g := PartA.cj x d with hgdef
  have hg : g = D.s t * ((D.s t)⁻¹ * g) := by rw [mul_inv_cancel_left]
  have hsS := D.mem_S_rep hΛ hℓ t
  have hgb : (g : 𝔸H) ∈ Submodule.finiteAdeleBox Λ := by
    rw [hg, Units.val_mul]; exact HeckeLocal.box_mul_mem hΛ hsS.1 hP.1
  have hgi : ((ℓ : ℚ) * ℓ) • ((g⁻¹ : (𝔸H)ˣ) : 𝔸H) ∈ Submodule.finiteAdeleBox Λ := by
    rw [hg, mul_inv_rev, Units.val_mul, ← smul_mul_smul_comm]
    exact HeckeLocal.box_mul_mem hΛ hP.2.1 hsS.2.1
  have hdO : (d : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x := by
    have := (mem_conj_iff' x 1 d).mpr (by rw [one_smul]; exact hgb)
    rwa [one_smul] at this
  have hdiO := (mem_conj_inv_iff' x ((ℓ : ℚ) * ℓ) d).mpr hgi
  refine ⟨hdO, ?_⟩
  have hO := IsOrder.conjByFiniteIdele Λ hΛ x
  obtain ⟨hn0, hinv⟩ := PartA.val_inv_eq d
  rw [hinv] at hdiO
  obtain ⟨⟨k, hk⟩, -⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hdO
  obtain ⟨⟨j, hj⟩, -⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hdiO
  have hd0 : (d : ℍ[ℚ, a, b]) ≠ 0 := fun h0 => hn0 (by rw [h0, nrd_zero])
  have hnpos : 0 < nrd (d : ℍ[ℚ, a, b]) := RH.CdBalance.nrd_pos_of_ne_zero ha hb hd0
  have hj' : (j : ℚ) = ((ℓ : ℚ) * ℓ) ^ 2 / nrd (d : ℍ[ℚ, a, b]) := by
    rw [hj, RH.CdBalance.nrd_smul_rat, RH.CdBalance.nrd_smul_rat, nrd_star]
    field_simp
  have hkpos : 0 < k := by
    have : (0 : ℚ) < k := by rw [hk]; exact hnpos
    exact_mod_cast this
  have hkj : (k : ℚ) * j = (ℓ : ℚ) ^ 4 := by
    rw [hk, hj']; field_simp
  have hkj' : k * j = (ℓ : ℤ) ^ 4 := by exact_mod_cast hkj
  have hdvd : k.toNat ∣ ℓ ^ 4 := by
    have : (k.toNat : ℤ) ∣ ((ℓ ^ 4 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hkpos.le]
      push_cast
      exact ⟨j, hkj'.symm⟩
    exact_mod_cast this
  obtain ⟨i, -, hki⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
  have hk' : k = ((ℓ ^ i : ℕ) : ℤ) := by rw [← hki, Int.toNat_of_nonneg hkpos.le]
  have hnk : nrd (d : ℍ[ℚ, a, b]) = (ℓ : ℚ) ^ i := by rw [← hk, hk']; push_cast; ring
  -- the local count: the determinant at `v` is `ℓ² · unit`
  have hloc := ((D.mem_S_iff hΛ hℓ _).mp hP).2
  rw [(D.comp_v t g).1, (D.comp_v t g).2] at hloc
  have hU := unif_at hℓ D.v D.hv
  have hv2 := valTwo_of_isS_Gi_mul hU (D.M_mul_Mi g) t hloc
  have hdet : (D.M g).det = ((ℓ : ℕ) : D.v.adicCompletion ℚ) ^ i := by
    unfold M
    rw [hgdef, det_ev_cj D.v D.φ D.hφ x d, hnk, map_pow, map_natCast]
  rw [hdet] at hv2
  have hi2 := eq_two_of_valTwo_pow hU i hv2
  rw [hnk, hi2]
  push_cast; ring

open Classical in
include hΛ hℓ ha hb in
/-- **(N2)** For `γ ∈ O_x` of norm `ℓ²`, the number of `t` with `s_t⁻¹ x⁻¹ γ x ∈ S`. -/
theorem card_filter_eq (x : (𝔸H)ˣ) (d : (ℍ[ℚ, a, b])ˣ)
    (hdO : (d : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x) (hn : nrd (d : ℍ[ℚ, a, b]) = ((ℓ ^ 2 : ℕ) : ℚ)) :
    (Finset.univ.filter fun t : Fin (ℓ + 1) => (D.s t)⁻¹ * PartA.cj x d ∈ primeHeckeSet Λ ℓ).card =
      if (ℓ : ℚ)⁻¹ • (d : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x then ℓ + 1 else 1 := by
  classical
  set g := PartA.cj x d with hgdef
  have hU := unif_at hℓ D.v D.hv
  have hO := IsOrder.conjByFiniteIdele Λ hΛ x
  have hb' := mem_box_iff' Λ hΛ
  have hgb : (g : 𝔸H) ∈ Submodule.finiteAdeleBox Λ := by
    have := (mem_conj_iff' x 1 d).mp (by rw [one_smul]; exact hdO)
    rwa [one_smul] at this
  have hgi : ((ℓ : ℚ) * ℓ) • ((g⁻¹ : (𝔸H)ˣ) : 𝔸H) ∈ Submodule.finiteAdeleBox Λ := by
    apply (mem_conj_inv_iff' x ((ℓ : ℚ) * ℓ) d).mp
    obtain ⟨hn0, hinv⟩ := PartA.val_inv_eq d
    rw [hinv, smul_smul, hn]
    have e : (ℓ : ℚ) * ℓ * ((ℓ ^ 2 : ℕ) : ℚ)⁻¹ = 1 := by
      have : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      push_cast; field_simp
    rw [e, one_smul]
    exact PartA.star_mem_of_isOrder hO hdO
  have hu : ∀ w, w ≠ D.v → UnitAt Λ w g := by
    intro w hw
    have hwℓ := not_mem_of_ne hℓ D.hv hw
    refine ⟨(hb' _).mp hgb w, ?_⟩
    have h1 := (hb' _).mp hgi w
    rw [ev_smul] at h1
    have e : Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w ((g⁻¹ : (𝔸H)ˣ) : 𝔸H) =
        (ℓ : ℚ)⁻¹ • ((ℓ : ℚ)⁻¹ • (((ℓ : ℚ) * ℓ) • Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w ((g⁻¹ : (𝔸H)ˣ) : 𝔸H))) := by
      have : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      rw [smul_smul, smul_smul]
      field_simp
      rw [one_smul]
    rw [e]
    exact smul_mem_localBox Λ w (alg_inv_mem w hwℓ) (smul_mem_localBox Λ w (alg_inv_mem w hwℓ) h1)
  have hMM := D.M_mul_Mi g
  have hdet : (D.M g).det = ((ℓ : ℕ) : D.v.adicCompletion ℚ) ^ 2 := by
    unfold M
    rw [hgdef, det_ev_cj D.v D.φ D.hφ x d, hn, map_natCast]
    push_cast; ring
  have hL0 := hU.ne
  have hv2 : ValTwo (O := D.v.adicCompletionIntegers ℚ) ((ℓ : ℕ) : D.v.adicCompletion ℚ) (D.M g).det := by
    rw [hdet]
    refine ⟨?_, ?_⟩
    · have e : ((ℓ : ℕ) : D.v.adicCompletion ℚ) ^ 2 * ((ℓ : ℕ) : D.v.adicCompletion ℚ)⁻¹ *
          ((ℓ : ℕ) : D.v.adicCompletion ℚ)⁻¹ = 1 := by field_simp
      rw [e]; exact one_mem _
    · have e : ((ℓ : ℕ) : D.v.adicCompletion ℚ) * ((ℓ : ℕ) : D.v.adicCompletion ℚ) *
          (((ℓ : ℕ) : D.v.adicCompletion ℚ) ^ 2)⁻¹ = 1 := by field_simp
      rw [e]; exact one_mem _
  have hMint : IsIntM (D.v.adicCompletionIntegers ℚ) (D.M g) := (D.h₁ _).mp ((hb' _).mp hgb D.v)
  -- membership for each `t`
  have hiff : ∀ t, (D.s t)⁻¹ * g ∈ primeHeckeSet Λ ℓ ↔
      IntQ (O := D.v.adicCompletionIntegers ℚ) ℓ ((ℓ : ℕ) : D.v.adicCompletion ℚ) t (D.M g) := by
    intro t
    rw [D.mem_S_iff hΛ hℓ, (D.comp_v t g).1, (D.comp_v t g).2, isS_Gi_mul_iff hU hMM hv2 t]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun w hw => ?_, h⟩
      unfold UnitAt
      rw [(D.comp_w t g w hw).1, (D.comp_w t g w hw).2]
      exact hu w hw
  -- `ℓ⁻¹ γ ∈ O_x` is `ℓ⁻¹ M` integral
  have hQ : (ℓ : ℚ)⁻¹ • (d : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x ↔
      IsIntM (D.v.adicCompletionIntegers ℚ) (((ℓ : ℕ) : D.v.adicCompletion ℚ)⁻¹ • D.M g) := by
    rw [mem_conj_iff', hb']
    have hcasti : algebraMap ℚ (D.v.adicCompletion ℚ) ((ℓ : ℚ)⁻¹) = ((ℓ : ℕ) : D.v.adicCompletion ℚ)⁻¹ := by
      rw [map_inv₀, map_natCast]
    constructor
    · intro h
      have := (D.h₁ _).mp (h D.v)
      rwa [ev_smul, phi_smul D.v D.φ D.hφ, hcasti] at this
    · intro h w
      by_cases hw : w = D.v
      · subst hw
        rw [D.h₁, ev_smul, phi_smul _ D.φ D.hφ, hcasti]
        exact h
      · rw [ev_smul]
        exact smul_mem_localBox Λ w (alg_inv_mem w (not_mem_of_ne hℓ D.hv hw)) (hu w hw).1
  simp_rw [hiff]
  split_ifs with hq
  · rw [Finset.filter_true_of_mem fun t _ => intQ_all hU (hQ.mp hq) t, Finset.card_univ, Fintype.card_fin]
  · have hnQ := fun h => hq (hQ.mpr h)
    have hdetL : (D.M g).det * ((ℓ : ℕ) : D.v.adicCompletion ℚ)⁻¹ ∈ D.v.adicCompletionIntegers ℚ := by
      rw [hdet]
      have e : ((ℓ : ℕ) : D.v.adicCompletion ℚ) ^ 2 * ((ℓ : ℕ) : D.v.adicCompletion ℚ)⁻¹ =
          ((ℓ : ℕ) : D.v.adicCompletion ℚ) := by field_simp
      rw [e]; exact hU.mem
    obtain ⟨t, ht⟩ := exists_intQ hU hMint hdetL
    have : CharZero (D.v.adicCompletion ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (D.v.adicCompletion ℚ)).injective
    rw [Finset.card_eq_one]
    refine ⟨t, ?_⟩
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => intQ_unique hU hnQ h ht, fun h => h ▸ ht⟩

end Setup

end RH.EichlerTrace.PartF
