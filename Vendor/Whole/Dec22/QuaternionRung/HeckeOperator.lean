import Vendor.Whole.Dec22.QuaternionRung.HalfSpace

/-!
# The quaternionic modular group and its Hecke operators

For a subring `O` of Hamilton's quaternions:

* `Gam O`: the invertible `2 × 2` matrices `g` with `g` and `g⁻¹` over `O` and `δ(g g†) = 1`. When `O` is closed under
  conjugation this is Feingold–Kleinschmidt–Nicolai's `SL₂(O)`, the matrices over `O` with `det(g g†) = 1` (`mem_gam_iff`;
  arXiv:0805.3018, §5.3). It acts on `ℍ⁵` by isometries (`RH.QuaternionRung.coshDist_act`).
* `Hk O n`: the matrices over `O` with `δ(S S†) = n`. `Γ` multiplies it on both sides (`gam_mul_mem_hk`,
  `mul_gam_mem_hk`).
* `IsReps O n R`: a finite set `R ⊆ Hk O n` meeting every left coset `Γ S` exactly once.
* `heckeOp R F P = ∑_{r ∈ R} F(r · P)`: **the Hecke operator `T_n`**. On functions invariant under `Γ` it does not depend
  on `R` (`heckeOp_indep`), and its values are again invariant under `Γ` (`heckeOp_automorphic`); it is linear
  (`heckeOp_add`, `heckeOp_smul`).
* `adjH`, `mul_adjH`, `adjH_mul`: a Hermitian matrix times its adjugate is `δ · 1`; `delta_sq`, `delta_conj_swap`:
  `δ(S† S) = δ(S S†)` when `δ(S S†) ≠ 0`.

On the proof path: the operator De Clerck–Hartnoll–Yang name as the next step for the quaternionic billiard on `ℍ⁵`, defined
for every order; its eigenfunctions are the waves whose Hecke eigenvalues would give that billiard's `L`-functions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QuaternionRung

open Matrix Quaternion
open scoped Quaternion Matrix Classical

variable (O : Subring ℍ[ℝ])

/-! ## 1. Matrices over `O` -/

/-- The matrices with every entry in `O`. -/
def InO (S : M2) : Prop := ∀ i j, S i j ∈ O

variable {O}

theorem InO.mul {S T : M2} (hS : InO O S) (hT : InO O T) : InO O (S * T) := fun i j => by
  rw [mul_apply]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hS i k) (hT k j)

theorem inO_one : InO O 1 := fun i j => by
  rw [one_apply]
  split_ifs
  exacts [O.one_mem, O.zero_mem]

theorem InO.conjTranspose (hO : ∀ x ∈ O, star x ∈ O) {S : M2} (hS : InO O S) : InO O Sᴴ := fun i j => by
  rw [conjTranspose_apply]
  exact hO _ (hS j i)

/-! ## 2. The modular group -/

variable (O)

/-- **The modular group of `O`**: invertible `g` with `g`, `g⁻¹` over `O` and `δ(g g†) = 1`. -/
def Gam : Subgroup M2ˣ where
  carrier := {g | InO O (g : M2) ∧ InO O ((g⁻¹ : M2ˣ) : M2) ∧ delta ((g : M2) * (g : M2)ᴴ) = 1}
  mul_mem' := by
    rintro a b ⟨ha, ha', ha1⟩ ⟨hb, hb', hb1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Units.val_mul]
      exact ha.mul hb
    · rw [_root_.mul_inv_rev, Units.val_mul]
      exact hb'.mul ha'
    · rw [Units.val_mul, delta_mul_conj, ha1, hb1, mul_one]
  one_mem' := ⟨by simpa using inO_one, by simpa using inO_one, by simp [delta_one]⟩
  inv_mem' := by
    rintro a ⟨ha, ha', ha1⟩
    refine ⟨ha', by simpa using ha, ?_⟩
    have h := delta_mul_conj (a : M2) ((a⁻¹ : M2ˣ) : M2)
    rw [Units.mul_inv, conjTranspose_one, Matrix.mul_one, delta_one, ha1, one_mul] at h
    exact h.symm

variable {O}

theorem delta_gam {g : M2ˣ} (hg : g ∈ Gam O) : delta ((g : M2) * (g : M2)ᴴ) = 1 := hg.2.2

theorem delta_gam_pos {g : M2ˣ} (hg : g ∈ Gam O) : 0 < delta ((g : M2) * (g : M2)ᴴ) := by
  rw [delta_gam hg]
  exact one_pos

/-! ## 3. Feingold–Kleinschmidt–Nicolai's definition -/

/-- The adjugate of a Hermitian matrix, `[[x₁₁, −x₀₁], [−x₁₀, x₀₀]]`. -/
def adjH (Y : M2) : M2 := !![Y 1 1, -Y 0 1; -Y 1 0, Y 0 0]

theorem mul_adjH {Y : M2} (hY : Y.IsHermitian) : Y * adjH Y = (delta Y : ℍ[ℝ]) • (1 : M2) := by
  rw [eq_mkH hY, delta_mkH]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [mkH, adjH, mul_apply, Fin.sum_univ_two] <;>
    (try simp only [normSq_def']) <;> ring

theorem adjH_mul {Y : M2} (hY : Y.IsHermitian) : adjH Y * Y = (delta Y : ℍ[ℝ]) • (1 : M2) := by
  rw [eq_mkH hY, delta_mkH]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [mkH, adjH, mul_apply, Fin.sum_univ_two] <;>
    (try simp only [normSq_def']) <;> ring

theorem InO.adjH {Y : M2} (hY : InO O Y) : InO O (adjH Y) := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [RH.QuaternionRung.adjH, O.neg_mem, hY 0 0, hY 0 1, hY 1 0, hY 1 1]

/-- `δ(Y²) = (δ Y)²` for a Hermitian `Y`. -/
theorem delta_sq {Y : M2} (hY : Y.IsHermitian) : delta (Y * Y) = delta Y ^ 2 := by
  rw [eq_mkH hY]
  simp only [delta, mkH, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, head_cons,
    empty_val', cons_val_fin_one, head_fin_const, normSq_def', re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul,
    imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star, re_coe, imI_coe, imJ_coe, imK_coe]
  ring

/-- `δ(S† S) = δ(S S†)` when `δ(S S†) ≠ 0`. -/
theorem delta_conj_swap {S : M2} (h : delta (S * Sᴴ) ≠ 0) : delta (Sᴴ * S) = delta (S * Sᴴ) := by
  have h1 := delta_cong S (Sᴴ * S) (isHermitian_conjTranspose_mul_self S)
  have e : S * (Sᴴ * S) * Sᴴ = (S * Sᴴ) * (S * Sᴴ) := by simp only [Matrix.mul_assoc]
  rw [e, delta_sq (isHermitian_mul_conjTranspose_self S), sq] at h1
  exact (mul_left_cancel₀ h h1).symm

/-- **The modular group is Feingold–Kleinschmidt–Nicolai's `SL₂(O)`**: for `O` closed under conjugation, a matrix is in
`Γ` exactly when its entries are in `O` and `det(S S†) = 1`. -/
theorem mem_gam_iff (hO : ∀ x ∈ O, star x ∈ O) (S : M2) :
    (∃ g ∈ Gam O, (g : M2) = S) ↔ InO O S ∧ delta (S * Sᴴ) = 1 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg.1, hg.2.2⟩
  · rintro ⟨hS, h1⟩
    have hR : S * (Sᴴ * adjH (S * Sᴴ)) = 1 := by
      rw [← Matrix.mul_assoc, mul_adjH (isHermitian_mul_conjTranspose_self S), h1]
      simp
    have h1' : delta (Sᴴ * S) = 1 := by rw [delta_conj_swap (by rw [h1]; exact one_ne_zero), h1]
    have hL : adjH (Sᴴ * S) * Sᴴ * S = 1 := by
      rw [Matrix.mul_assoc, adjH_mul (isHermitian_conjTranspose_mul_self S), h1']
      simp
    have hLR : adjH (Sᴴ * S) * Sᴴ = Sᴴ * adjH (S * Sᴴ) := by
      calc adjH (Sᴴ * S) * Sᴴ = adjH (Sᴴ * S) * Sᴴ * (S * (Sᴴ * adjH (S * Sᴴ))) := by rw [hR, Matrix.mul_one]
        _ = adjH (Sᴴ * S) * Sᴴ * S * (Sᴴ * adjH (S * Sᴴ)) := by simp only [Matrix.mul_assoc]
        _ = Sᴴ * adjH (S * Sᴴ) := by rw [hL, Matrix.one_mul]
    have hRS : Sᴴ * adjH (S * Sᴴ) * S = 1 := by rw [← hLR, hL]
    have hSc := hS.conjTranspose hO
    refine ⟨⟨S, Sᴴ * adjH (S * Sᴴ), hR, hRS⟩, ⟨hS, ?_, h1⟩, rfl⟩
    show InO O (Sᴴ * adjH (S * Sᴴ))
    exact hSc.mul (hS.mul hSc).adjH

/-! ## 4. The Hecke operator -/

variable (O)

/-- The matrices over `O` with `δ(S S†) = n`. -/
def Hk (n : ℝ) : Set M2 := {S | InO O S ∧ delta (S * Sᴴ) = n}

variable {O}

theorem gam_mul_mem_hk {g : M2ˣ} (hg : g ∈ Gam O) {S : M2} {n : ℝ} (hS : S ∈ Hk O n) : (g : M2) * S ∈ Hk O n :=
  ⟨hg.1.mul hS.1, by rw [delta_mul_conj, delta_gam hg, hS.2, one_mul]⟩

theorem mul_gam_mem_hk {g : M2ˣ} (hg : g ∈ Gam O) {S : M2} {n : ℝ} (hS : S ∈ Hk O n) : S * (g : M2) ∈ Hk O n :=
  ⟨hS.1.mul hg.1, by rw [delta_mul_conj, delta_gam hg, hS.2, mul_one]⟩

variable (O)

/-- `R` is a set of representatives of the left cosets `Γ \ Hk O n`. -/
structure IsReps (n : ℝ) (R : Finset M2) : Prop where
  mem : ∀ r ∈ R, r ∈ Hk O n
  cover : ∀ S ∈ Hk O n, ∃ r ∈ R, ∃ g ∈ Gam O, S = (g : M2) * r
  unique : ∀ r ∈ R, ∀ r' ∈ R, ∀ g ∈ Gam O, r' = (g : M2) * r → r' = r

/-- Functions on `ℍ⁵` invariant under the modular group. -/
def IsAutomorphic (F : Pt → ℂ) : Prop := ∀ g ∈ Gam O, ∀ P, F (act (g : M2) P) = F P

/-- **The Hecke operator** for a set of representatives `R` of `Γ \ Hk O n`: `(T F)(P) = ∑_{r ∈ R} F(r · P)`. -/
def heckeOp (R : Finset M2) (F : Pt → ℂ) (P : Pt) : ℂ := ∑ r ∈ R, F (act r P)

variable {O}

theorem automorphic_mul {F : Pt → ℂ} (hF : IsAutomorphic O F) {g : M2ˣ} (hg : g ∈ Gam O) {S : M2}
    (hS : 0 < delta (S * Sᴴ)) (P : Pt) : F (act ((g : M2) * S) P) = F (act S P) := by
  rw [act_mul (delta_gam_pos hg) hS, hF g hg]

/-- **`T_n` does not depend on the representatives.** -/
theorem heckeOp_indep {n : ℝ} (hn : 0 < n) {R R' : Finset M2} (hR : IsReps O n R) (hR' : IsReps O n R')
    {F : Pt → ℂ} (hF : IsAutomorphic O F) (P : Pt) : heckeOp R F P = heckeOp R' F P := by
  classical
  have hc : ∀ r ∈ R, ∃ r' ∈ R', ∃ g ∈ Gam O, r = (g : M2) * r' := fun r hr => hR'.cover r (hR.mem r hr)
  choose! φ hφR' g hg hφ using hc
  refine Finset.sum_bij (fun r _ => φ r) (fun r hr => hφR' r hr) ?_ ?_ ?_
  · intro r₁ h₁ r₂ h₂ h12
    have e : r₂ = ((g r₂ * (g r₁)⁻¹ : M2ˣ) : M2) * r₁ := by
      calc r₂ = (g r₂ : M2) * φ r₂ := hφ r₂ h₂
        _ = (g r₂ : M2) * (((g r₁)⁻¹ : M2ˣ) * ((g r₁ : M2) * φ r₁)) := by
            rw [← Matrix.mul_assoc ((g r₁)⁻¹ : M2ˣ).val, Units.inv_mul, Matrix.one_mul, h12]
        _ = ((g r₂ * (g r₁)⁻¹ : M2ˣ) : M2) * r₁ := by
            rw [← hφ r₁ h₁, Units.val_mul, Matrix.mul_assoc]
    exact (hR.unique r₁ h₁ r₂ h₂ _ (mul_mem (hg r₂ h₂) (inv_mem (hg r₁ h₁))) e).symm
  · intro r' hr'
    obtain ⟨r, hr, h, hh, hrr⟩ := hR.cover r' (hR'.mem r' hr')
    refine ⟨r, hr, ?_⟩
    have e : r' = ((h * g r : M2ˣ) : M2) * φ r := by
      rw [Units.val_mul, Matrix.mul_assoc, ← hφ r hr, hrr]
    exact (hR'.unique (φ r) (hφR' r hr) r' hr' _ (mul_mem hh (hg r hr)) e).symm
  · intro r hr
    have hpos : 0 < delta (φ r * (φ r)ᴴ) := by rw [(hR'.mem _ (hφR' r hr)).2]; exact hn
    conv_lhs => rw [hφ r hr]
    exact automorphic_mul hF (hg r hr) hpos P

/-- Right translates of a set of representatives by `Γ` are again representatives. -/
theorem IsReps.mul_gam {n : ℝ} {R : Finset M2} (hR : IsReps O n R) {g : M2ˣ} (hg : g ∈ Gam O) :
    IsReps O n (R.image (· * (g : M2))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    exact mul_gam_mem_hk hg (hR.mem r hr)
  · intro S hS
    obtain ⟨r, hr, h, hh, e⟩ := hR.cover _ (mul_gam_mem_hk (inv_mem hg) hS)
    refine ⟨r * (g : M2), Finset.mem_image.2 ⟨r, hr, rfl⟩, h, hh, ?_⟩
    calc S = S * ((g⁻¹ : M2ˣ) : M2) * (g : M2) := by rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      _ = (h : M2) * (r * (g : M2)) := by rw [e, Matrix.mul_assoc]
  · intro x hx x' hx' h hh e
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hx'
    have e' : r' = (h : M2) * r := by
      have := congrArg (· * ((g⁻¹ : M2ˣ) : M2)) e
      simpa [Matrix.mul_assoc] using this
    rw [hR.unique r hr r' hr' h hh e']

/-- **`T_n` of an automorphic function is automorphic.** -/
theorem heckeOp_automorphic {n : ℝ} (hn : 0 < n) {R : Finset M2} (hR : IsReps O n R) {F : Pt → ℂ}
    (hF : IsAutomorphic O F) : IsAutomorphic O (heckeOp R F) := by
  classical
  intro g hg P
  have hinj : Set.InjOn (· * (g : M2)) R := fun a _ b _ h => (Units.mul_left_inj g).1 h
  calc heckeOp R F (act (g : M2) P) = ∑ r ∈ R, F (act (r * (g : M2)) P) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hpos : 0 < delta (r * rᴴ) := by rw [(hR.mem r hr).2]; exact hn
        rw [act_mul hpos (delta_gam_pos hg)]
    _ = heckeOp (R.image (· * (g : M2))) F P := by
        rw [heckeOp, Finset.sum_image hinj]
    _ = heckeOp R F P := heckeOp_indep hn (hR.mul_gam hg) hR hF P

theorem heckeOp_add (R : Finset M2) (F G : Pt → ℂ) (P : Pt) :
    heckeOp R (F + G) P = heckeOp R F P + heckeOp R G P := by
  simp [heckeOp, Finset.sum_add_distrib]

theorem heckeOp_smul (R : Finset M2) (c : ℂ) (F : Pt → ℂ) (P : Pt) :
    heckeOp R (c • F) P = c * heckeOp R F P := by
  simp [heckeOp, Finset.mul_sum]

end RH.QuaternionRung
