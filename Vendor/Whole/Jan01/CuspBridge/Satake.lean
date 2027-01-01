import Vendor.Whole.Jan01.CuspBridge.SatakeMinors
import Vendor.Whole.Jan01.CuspBridge.Component

/-!
# Cusp bridge, part B5c: the minuscule cells control the whole spherical Hecke algebra

Tom, 2027-01-01: "keep going". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

For `K` nontrivially normed ultrametric with a uniformizer `ϖ`, `K₀ = GL_n(O)` compact, a unitary `τ` of `GL_n(K)` and a
`K₀`-fixed `x`: if `x` is an eigenvector of every minuscule cell sum `∑_{W : Cell n K r} τ(W.rep)` (`r ≤ n`), then `x` is an
eigenvector of **every** Hecke operator `T_{1_{K₀gK₀}}`, hence of every `proj_{V^{K₀}} τ(g)` (`heig_of_cells`). This is the
generation step of Satake's theorem (the `T_r` and `T_n⁻¹` generate the spherical Hecke algebra), in the form used:

* `good_of_support`: a bi-invariant `f` on finitely many cosets is a combination of double-coset indicators on its support;
* `good_diag` (the triangular induction): `1_{t_r} ⋆ 1_{ϖ^μ} = c · 1_{ϖ^{μ+ω_r}} + (lower)`, with `c ≠ 0` a coset count and
  every lower double coset `K₀ϖ^νK₀` having `ν < μ + ω_r` in the dominance order (`Minors.dominance`); induction on the total
  and then on `∑_k (Sk ν n − Sk ν k)`;
* central shifts by `ϖ^c · 1` reduce every double coset to one with nonnegative exponents.

Then `satakeMatch_of_cells`: OpenAI's `SatakeMatch π v a` from the cell identities alone (the hypothesis `heig` of
`satakeMatch_of_eigen` is discharged).

Alpöge's port has the ingredients around this (`cartan_decomposition_holds`, `cartan_decomposition_unique_holds`,
`convolution_count_holds`, `hecke_algebra_GL_commutative`, `satake_transform_hecke_operator_Tj`, in
`Ports/AlpogeRow0b/Formalism/SatakeDualWeyl/`) but not the dominance of the support or the generation step; those are here.
No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Satake OAI.NumberTheory.Langlands.Challenges
open scoped Matrix

namespace RH.CuspBridge

open Spherical Minors

section diag

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

theorem diagPow_add (ϖ : Kˣ) (a b : Fin n → ℤ) : diagPow ϖ (a + b) = diagPow ϖ a * diagPow ϖ b := by
  apply Units.ext
  rw [Units.val_mul, diagPow_val, diagPow_val, diagPow_val, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [Pi.add_apply, zpow_add, Units.val_mul]

theorem diagPow_zero (ϖ : Kˣ) : diagPow ϖ (0 : Fin n → ℤ) = 1 := by
  apply Units.ext
  rw [diagPow_val, Units.val_one]
  simp

theorem diagPow_omega (ϖ : Kˣ) (r : ℕ) :
    diagPow ϖ (omega n r) = RH.GLnGalois.RamanujanSelberg.blockScalarDiagonal r ϖ := by
  apply Units.ext
  rw [diagPow_val]
  show _ = Matrix.diagonal fun a : Fin n => if (a : ℕ) < r then (ϖ : K) else 1
  congr 1; funext i
  simp only [omega]
  split_ifs <;> simp

theorem diagPow_const_central (ϖ : Kˣ) (c : ℤ) (h : MGL n K) :
    diagPow ϖ (fun _ => c) * h = h * diagPow ϖ (fun _ => c) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, diagPow_val]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

end diag

section hecke

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
variable (hc : IsCompact (K0 K n : Set (MGL n K))) (ϖ : Kˣ) (hϖ : IsUnif ϖ)
variable (τ : HilbRep (MGL n K)) (hU : τ.Unitary) {x : τ} (hx : x ∈ fixedSub (K0 K n) τ)

local notation "G" => MGL n K
local notation "K₀" => K0 K n

include hc in
theorem hfin0 : ∀ g : G, (MulAction.orbit K₀ (g : G ⧸ K₀)).Finite :=
  orbit_finite K₀ mem_K0_iff hc

variable (x) in
/-- `T f x` lies on the line `ℂx`. -/
def Good (f : G → ℂ) : Prop := ∃ c : ℂ, T K₀ τ f x = c • x

theorem T_add {f f' : G → ℂ} (sf : FinSupp K₀ f) (sf' : FinSupp K₀ f') (y : τ) :
    T K₀ τ (f + f') y = T K₀ τ f y + T K₀ τ f' y := by
  unfold T
  simp_rw [Pi.add_apply, add_smul]
  exact finsum_add_distrib (sf.subset (support_smul_sub τ _ _)) (sf'.subset (support_smul_sub τ _ _))

theorem T_smulf {f : G → ℂ} (sf : FinSupp K₀ f) (c : ℂ) (y : τ) :
    T K₀ τ (fun z => c * f z) y = c • T K₀ τ f y := by
  unfold T
  simp_rw [mul_smul]
  exact (smul_finsum' c (sf.subset (support_smul_sub τ _ _))).symm

theorem biInv_const {f : G → ℂ} (hf : BiInv K₀ f) {a z : G} (hz : z ∈ dc K₀ a) : f z = f a := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hz
  rw [hf.2 _ hq, hf.1 _ hp]

theorem self_mem_dc (a : G) : a ∈ dc K₀ a := ⟨1, (K0 K n).one_mem, 1, (K0 K n).one_mem, by group⟩

theorem ind_eq_of_mem {a b : G} (h : b ∈ dc K₀ a) : ind K₀ b = ind K₀ a := by
  classical
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  have hset : ∀ z, z ∈ dc K₀ (p * a * q) ↔ z ∈ dc K₀ a := by
    intro z
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨s * p, (K0 K n).mul_mem hs hp, q * t, (K0 K n).mul_mem hq ht, by group⟩
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨s * p⁻¹, (K0 K n).mul_mem hs ((K0 K n).inv_mem hp), q⁻¹ * t, (K0 K n).mul_mem ((K0 K n).inv_mem hq) ht, by group⟩
  funext z
  simp only [ind, hset z]

theorem ind_apply_self (a : G) : ind K₀ a a = 1 := by
  classical
  simp [ind, self_mem_dc]

theorem ind_apply_of_not_mem {a z : G} (h : z ∉ dc K₀ a) : ind K₀ a z = 0 := by
  classical
  simp [ind, h]

theorem ind_apply_of_mem {a z : G} (h : z ∈ dc K₀ a) : ind K₀ a z = 1 := by
  classical
  simp [ind, h]

include hc in
/-- **A bi-invariant function on finitely many cosets is good once the indicators of its double cosets are.** -/
theorem good_of_support (f : G → ℂ) (hf : BiInv K₀ f) (sf : FinSupp K₀ f)
    (h : ∀ y : G ⧸ K₀, f y.out ≠ 0 → Good τ x (ind K₀ y.out)) : Good τ x f := by
  classical
  have hfin := hfin0 hc
  suffices H : ∀ N (f : G → ℂ), BiInv K₀ f → ∀ sf : FinSupp K₀ f, sf.toFinset.card = N →
      (∀ y : G ⧸ K₀, f y.out ≠ 0 → Good τ x (ind K₀ y.out)) → Good τ x f from H _ f hf sf rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f hf sf hN h
  by_cases h0 : ∀ y : G ⧸ K₀, f y.out = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    unfold T
    simp [h0]
  push_neg at h0
  obtain ⟨y₀, hy₀⟩ := h0
  set c := f y₀.out with hcdef
  let g : G → ℂ := fun z => f z - c * ind K₀ y₀.out z
  have hind := ind_biInv K₀ y₀.out
  have hgbi : BiInv K₀ g := ⟨fun k hk z => by simp only [g, hf.1 k hk, hind.1 k hk],
    fun k hk z => by simp only [g, hf.2 k hk, hind.2 k hk]⟩
  have hgz : ∀ z, g z ≠ 0 → z ∉ dc K₀ y₀.out ∧ f z ≠ 0 := by
    intro z hz
    by_cases hm : z ∈ dc K₀ y₀.out
    · exfalso; apply hz
      simp only [g, ind_apply_of_mem hm, biInv_const hf hm, mul_one, ← hcdef, sub_self]
    · refine ⟨hm, ?_⟩
      have : g z = f z := by simp only [g, ind_apply_of_not_mem hm, mul_zero, sub_zero]
      rwa [← this]
  have hsupp : (Function.support fun y : G ⧸ K₀ => g y.out) ⊆
      (Function.support fun y : G ⧸ K₀ => f y.out) \ {y₀} := by
    intro y hy
    rw [Function.mem_support] at hy
    obtain ⟨hm, hfy⟩ := hgz _ hy
    refine ⟨hfy, fun hyy => hm ?_⟩
    rw [Set.mem_singleton_iff] at hyy
    rw [hyy]; exact self_mem_dc _
  have sg : FinSupp K₀ g := sf.diff.subset hsupp
  have hcard : sg.toFinset.card < N := by
    rw [← hN]
    apply Finset.card_lt_card
    rw [Set.Finite.toFinset_ssubset_toFinset]
    exact hsupp.trans_ssubset (Set.diff_singleton_ssubset.2 hy₀)
  obtain ⟨a, ha⟩ := ih _ hcard g hgbi sg rfl fun y hy => h y (hgz _ hy).2
  obtain ⟨b, hb⟩ := h y₀ hy₀
  have sind : FinSupp K₀ (ind K₀ y₀.out) := ind_finSupp K₀ hfin _
  have hfg : f = g + fun z => c * ind K₀ y₀.out z := by funext z; simp [g]
  refine ⟨a + c * b, ?_⟩
  rw [hfg, T_add τ sg (sind.subset fun y hy => by
      rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp only [h0, mul_zero]),
    T_smulf τ sind, ha, hb, add_smul, smul_smul]

theorem T_ind_one (y : τ) (hy : y ∈ fixedSub K₀ τ) : T K₀ τ (ind K₀ 1) y = y := by
  classical
  unfold T
  rw [finsum_eq_single _ (QuotientGroup.mk 1 : G ⧸ K₀)]
  · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K₀ (1 : G)
    have hmem : (QuotientGroup.mk 1 : G ⧸ K₀).out ∈ dc K₀ 1 := ⟨1, (K0 K n).one_mem, k, k.2, by rw [hk]; group⟩
    rw [ind_apply_of_mem hmem, one_smul, out_apply K₀ τ hy, map_one]; rfl
  · intro y' hy'
    have : y'.out ∉ dc K₀ 1 := by
      rintro ⟨p, hp, q, hq, e⟩
      apply hy'
      rw [← QuotientGroup.out_eq' y', e, QuotientGroup.eq]
      simpa using (K0 K n).mul_mem ((K0 K n).inv_mem hq) ((K0 K n).inv_mem hp)
    rw [ind_apply_of_not_mem this, zero_smul]

include hc in
/-- `T_{1_{z g}} = τ(z) T_{1_g}` on fixed vectors, for central `z`. -/
theorem T_ind_central {z : G} (hz : ∀ h : G, z * h = h * z) (g : G) {y : τ} (hy : y ∈ fixedSub K₀ τ) :
    T K₀ τ (ind K₀ (z * g)) y = τ.ρ z (T K₀ τ (ind K₀ g) y) := by
  classical
  have hfin := hfin0 hc
  rw [T_ind_eq K₀ τ hfin, T_ind_eq K₀ τ hfin, map_sum]
  symm
  refine Finset.sum_equiv (MulAction.toPerm z) (fun w => ?_) (fun w _ => ?_)
  · simp only [Set.Finite.mem_toFinset, MulAction.toPerm_apply]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      show (QuotientGroup.mk (k * (z * g)) : G ⧸ K₀) = QuotientGroup.mk (z * (k * g))
      rw [← mul_assoc, ← hz k, mul_assoc]
    · rintro ⟨⟨k, hk⟩, hkw⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      have e1 : w = z⁻¹ • ((⟨k, hk⟩ : K₀) • ((z * g : G) : G ⧸ K₀)) := by
        simp only at hkw
        rw [hkw, inv_smul_smul]
      rw [e1]
      show (QuotientGroup.mk (k * g) : G ⧸ K₀) = QuotientGroup.mk (z⁻¹ * (k * (z * g)))
      congr 1
      have : k * z = z * k := (hz k).symm
      calc k * g = z⁻¹ * (z * k) * g := by group
        _ = z⁻¹ * (k * z) * g := by rw [this]
        _ = z⁻¹ * (k * (z * g)) := by group
  · rw [MulAction.toPerm_apply]
    obtain ⟨k, hk, e⟩ := smul_out K₀ z w
    rw [e, rho_mul_apply, hy k hk, rho_mul_apply]

variable [∀ r, Fintype (Cell n K r)]

include hc hϖ hx in
theorem good_omega {r : ℕ} (hr : r ≤ n) (hcell : ∃ c : ℂ, ∑ W : Cell n K r, τ.ρ W.rep x = c • x) :
    Good τ x (ind K₀ (diagPow ϖ (omega n r))) := by
  obtain ⟨c, hcl⟩ := hcell
  have hfin := hfin0 hc
  refine ⟨c, ?_⟩
  rw [T_ind_eq K₀ τ hfin, ← finsum_mem_eq_finite_toFinset_sum, diagPow_omega,
    ← openai_cell_sum K₀ mem_K0_iff hr ϖ hϖ τ x hx, hcl]

include hc hϖ hU hx in
/-- **The triangular induction.** For every antitone nonnegative `λ`, `T_{1_{ϖ^λ}} x ∈ ℂx`. -/
theorem good_diag (hcell : ∀ r ≤ n, ∃ c : ℂ, ∑ W : Cell n K r, τ.ρ W.rep x = c • x) :
    ∀ N : ℕ, ∀ m : ℕ, ∀ lam : Fin n → ℤ, Antitone lam → (∀ i, 0 ≤ lam i) → ∑ i, lam i = N →
      (∑ k ∈ Finset.range n, (Sk lam n - Sk lam k)).toNat = m → Good τ x (ind K₀ (diagPow ϖ lam)) := by
  classical
  have hfin := hfin0 hc
  have hpos := unif_norm_pos ϖ
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro lam hlam hlam0 htot hmeas
  by_cases hz : lam = 0
  · subst hz
    rw [diagPow_zero]
    exact ⟨1, by rw [T_ind_one τ x hx, one_smul]⟩
  have hn : 0 < n := by
    by_contra h
    apply hz; funext i; exact absurd i.isLt (by omega)
  let i0 : Fin n := ⟨0, hn⟩
  set l0 := lam i0 with hl0
  have hl0pos : 0 < l0 := by
    by_contra hle
    apply hz; funext i
    have := hlam0 i
    show lam i = 0
    have h0 : lam i ≤ l0 := by simpa [hl0, i0] using hlam (Fin.le_def.2 (Nat.zero_le i.val) : i0 ≤ i)
    omega
  -- `r`: the multiplicity of the largest exponent
  let P : ℕ → Prop := fun j => j = n ∨ ∃ h : j < n, lam ⟨j, h⟩ < l0
  have hPn : ∃ j, P j := ⟨n, Or.inl rfl⟩
  let r := Nat.find hPn
  have hr_le : r ≤ n := Nat.find_min' hPn (Or.inl rfl)
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      have hs := Nat.find_spec hPn
      rw [show Nat.find hPn = 0 from h] at hs
      rcases hs with h1 | ⟨h1, h2⟩
      · omega
      · exact lt_irrefl _ h2
    · exact h
  have hlt : ∀ i : Fin n, i.val < r → lam i = l0 := by
    intro i hi
    have hnot := Nat.find_min hPn hi
    simp only [P, not_or, not_exists, not_lt] at hnot
    have h1 := hnot.2 i.isLt
    have h2 : lam i ≤ l0 := hlam (Fin.le_def.2 (Nat.zero_le _) : i0 ≤ i)
    exact le_antisymm h2 h1
  have hge : ∀ i : Fin n, r ≤ i.val → lam i < l0 := by
    intro i hi
    have hrn : r < n := lt_of_le_of_lt hi i.isLt
    have hs := Nat.find_spec hPn
    rcases hs with h1 | ⟨h1, h2⟩
    · exact absurd h1 (by omega)
    · exact lt_of_le_of_lt (hlam (Fin.le_def.2 hi : (⟨r, h1⟩ : Fin n) ≤ i)) h2
  -- `μ = λ − ω_r`
  let μ : Fin n → ℤ := lam - omega n r
  have hlm : lam = μ + omega n r := by funext i; simp [μ]
  have hμ : Antitone μ := by
    intro i j hij
    simp only [μ, Pi.sub_apply, omega]
    have hij' := Fin.le_def.1 hij
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · rw [if_pos hi, if_pos hj, hlt i hi, hlt j hj]
    · rw [if_pos hi, if_neg hj, hlt i hi]; have := hge j (by omega); omega
    · omega
    · rw [if_neg hi, if_neg hj]; have := hlam hij; omega
  have hμ0 : ∀ i, 0 ≤ μ i := by
    intro i
    simp only [μ, Pi.sub_apply, omega]
    by_cases hi : i.val < r
    · rw [if_pos hi, hlt i hi]; omega
    · rw [if_neg hi]; have := hlam0 i; omega
  have hsumω : 1 ≤ ∑ i, omega n r i := by
    have h1 : omega n r i0 = 1 := by simp [omega, i0, hr_pos]
    calc (1 : ℤ) = omega n r i0 := h1.symm
      _ ≤ ∑ i, omega n r i := Finset.single_le_sum (fun i _ => by simp only [omega]; split_ifs <;> norm_num)
          (Finset.mem_univ i0)
  have htotμ : ∑ i, μ i = ∑ i, lam i - ∑ i, omega n r i := by
    simp only [μ, Pi.sub_apply, Finset.sum_sub_distrib]
  have hμpos : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun i _ => hμ0 i
  have hNμ : (∑ i, μ i).toNat < N := by omega
  obtain ⟨cμ, hcμ⟩ := ihN _ hNμ _ μ hμ hμ0 (Int.toNat_of_nonneg hμpos).symm rfl
  set t := diagPow ϖ (omega n r) with ht
  obtain ⟨cr, hcr⟩ := good_omega hc ϖ hϖ τ hx hr_le (hcell r hr_le)
  set Dμ := diagPow ϖ μ with hDμ
  set Dl := diagPow ϖ lam with hDl
  have hDlt : Dl = t * Dμ := by rw [hDl, hlm, add_comm, diagPow_add]
  let F : G → ℂ := conv K₀ (ind K₀ t) (ind K₀ Dμ)
  have hit := ind_biInv K₀ t
  have him := ind_biInv K₀ Dμ
  have hFbi : BiInv K₀ F := ⟨fun k hk z => conv_left hit him.1 k hk z, fun k hk z => conv_right him.2 k hk z⟩
  -- support of the convolution
  have hFsupp : ∀ w : G, F w ≠ 0 → ∃ z : G ⧸ K₀, z.out ∈ dc K₀ t ∧ z.out⁻¹ * w ∈ dc K₀ Dμ := by
    intro w hw
    by_contra hne
    push_neg at hne
    apply hw
    refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
    by_cases h1 : z.out ∈ dc K₀ t
    · rw [ind_apply_of_not_mem (hne z h1), mul_zero]
    · rw [ind_apply_of_not_mem h1, zero_mul]
  have sF : FinSupp K₀ F := by
    refine ((hfin t).biUnion fun z _ => (hfin Dμ).image fun y => z.out • y).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    obtain ⟨z, hz1, hz2⟩ := hFsupp _ hw
    refine Set.mem_biUnion ((mem_dc_iff K₀ t z).1 hz1) ⟨z.out⁻¹ • w, ?_, smul_inv_smul _ _⟩
    rw [← mem_dc_iff]
    obtain ⟨k, hk, e⟩ := smul_out K₀ z.out⁻¹ w
    rw [e]
    obtain ⟨p, hp, q, hq, e2⟩ := hz2
    exact ⟨p, hp, q * k, (K0 K n).mul_mem hq hk, by rw [e2]; group⟩
  -- the top coefficient is a positive count
  have hF0 : F Dl ≠ 0 := by
    have hsub : (Function.support fun y : G ⧸ K₀ => ind K₀ t y.out * ind K₀ Dμ (y.out⁻¹ * Dl)) ⊆
        ((hfin t).toFinset : Set (G ⧸ K₀)) := by
      intro y hy
      rw [Function.mem_support] at hy
      rw [Set.Finite.coe_toFinset, ← mem_dc_iff]
      by_contra h1
      exact hy (by rw [ind_apply_of_not_mem h1, zero_mul])
    show (∑ᶠ y : G ⧸ K₀, ind K₀ t y.out * ind K₀ Dμ (y.out⁻¹ * Dl)) ≠ 0
    rw [finsum_eq_sum_of_support_subset _ hsub]
    have hterm : ∀ y : G ⧸ K₀, ind K₀ t y.out * ind K₀ Dμ (y.out⁻¹ * Dl) =
        if (y.out ∈ dc K₀ t ∧ y.out⁻¹ * Dl ∈ dc K₀ Dμ) then 1 else 0 := by
      intro y
      by_cases h1 : y.out ∈ dc K₀ t <;> by_cases h2 : y.out⁻¹ * Dl ∈ dc K₀ Dμ <;>
        simp [h1, h2, ind_apply_of_mem, ind_apply_of_not_mem]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_ne_zero.2 ⟨(QuotientGroup.mk t : G ⧸ K₀), ?_⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K₀ t
    refine ⟨MulAction.mem_orbit_self _, ⟨1, (K0 K n).one_mem, k, k.2, by rw [hk]; group⟩,
      ⟨(k : G)⁻¹, (K0 K n).inv_mem k.2, 1, (K0 K n).one_mem, ?_⟩⟩
    rw [hk, hDlt]; group
  -- the lower part
  let g' : G → ℂ := fun z => F z - F Dl * ind K₀ Dl z
  have hidl := ind_biInv K₀ Dl
  have hg'bi : BiInv K₀ g' := ⟨fun k hk z => by simp only [g', hFbi.1 k hk, hidl.1 k hk],
    fun k hk z => by simp only [g', hFbi.2 k hk, hidl.2 k hk]⟩
  have sDl : FinSupp K₀ (ind K₀ Dl) := ind_finSupp K₀ hfin _
  have sDl' : FinSupp K₀ (fun z => F Dl * ind K₀ Dl z) := sDl.subset fun y hy => by
    rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp only [h0, mul_zero]
  have sg' : FinSupp K₀ g' := (sF.union sDl').subset fun y hy => by
    rw [Function.mem_support] at hy
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hy (by simp only [g']; rw [h.1, h.2, sub_zero])
  have hgood' : Good τ x g' := by
    refine good_of_support hc τ g' hg'bi sg' fun y hy => ?_
    have hnot : y.out ∉ dc K₀ Dl := by
      intro hm
      apply hy
      simp only [g', ind_apply_of_mem hm, biInv_const hFbi hm, mul_one, sub_self]
    have hFy : F y.out ≠ 0 := by
      have : g' y.out = F y.out := by simp only [g', ind_apply_of_not_mem hnot, mul_zero, sub_zero]
      rwa [← this]
    obtain ⟨z, ⟨a, ha, b, hb, ez⟩, ⟨a', ha', c', hc', ew⟩⟩ := hFsupp _ hFy
    obtain ⟨k₁, hk₁, k₂, hk₂, ν, hν, ecart⟩ := cartan ϖ hϖ y.out
    have hprod : a * t * (b * a') * Dμ * c' = k₁ * diagPow ϖ ν * k₂ := by
      have hy' : y.out = (a * t * b) * (a' * Dμ * c') := by rw [← ez, ← ew]; group
      rw [← ecart, hy']; group
    have hdom : ∀ k ≤ n, Sk lam k ≤ Sk ν k := fun k hk => by
      rw [hlm]
      exact dominance ϖ hϖ hμ hν ha ((K0 K n).mul_mem hb ha') hc' hk₁ hk₂ hprod hk
    have htot' : ∑ i, ν i = ∑ i, lam i := by
      rw [total_eq ϖ hϖ ha ((K0 K n).mul_mem hb ha') hc' hk₁ hk₂ hprod, ← hlm]
    have hne : ν ≠ lam := by
      rintro rfl
      exact hnot ⟨k₁, hk₁, k₂, hk₂, ecart⟩
    have hν0 : ∀ i, 0 ≤ ν i := by
      have h1 := hdom 1 hn
      have e1 := Sk_succ_sub lam (show 0 < n from hn)
      have e2 := Sk_succ_sub ν (show 0 < n from hn)
      have z1 : Sk lam 0 = 0 := by simp only [Sk]; exact Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega)]
      have z2 : Sk ν 0 = 0 := by simp only [Sk]; exact Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega)]
      simp only [zero_add] at e1 e2
      rw [z1, sub_zero] at e1
      rw [z2, sub_zero] at e2
      have hlast : 0 ≤ ν ⟨n - 1 - 0, by omega⟩ := by
        rw [← e2]; rw [e1] at h1; have := hlam0 ⟨n - 1 - 0, by omega⟩; linarith
      intro i
      exact le_trans hlast (hν (Fin.le_def.2 (by simp; omega)))
    -- the measure drops
    have hSkle : ∀ (w : Fin n → ℤ), (∀ i, 0 ≤ w i) → ∀ k, Sk w k ≤ Sk w n := by
      intro w hw k
      simp only [Sk]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [if_pos (by omega : n ≤ i.val + n)]
      split_ifs
      · exact le_rfl
      · exact hw i
    have hSnn : Sk ν n = Sk lam n := by rw [Sk_n, Sk_n, htot']
    have hstrict : ∑ k ∈ Finset.range n, (Sk ν n - Sk ν k) < ∑ k ∈ Finset.range n, (Sk lam n - Sk lam k) := by
      have hex : ∃ k ≤ n, Sk ν k ≠ Sk lam k := by
        by_contra hall
        push_neg at hall
        exact hne (eq_of_Sk hall)
      obtain ⟨k, hk, hkne⟩ := hex
      have hkn : k < n := by
        rcases lt_or_eq_of_le hk with h | h
        · exact h
        · exact absurd (h ▸ hSnn) hkne
      apply Finset.sum_lt_sum
      · intro j hj
        rw [Finset.mem_range] at hj
        have := hdom j hj.le
        rw [hSnn]; linarith
      · refine ⟨k, Finset.mem_range.2 hkn, ?_⟩
        have := hdom k hk
        rw [hSnn]
        have : Sk lam k < Sk ν k := lt_of_le_of_ne this (Ne.symm hkne)
        linarith
    have hnn : 0 ≤ ∑ k ∈ Finset.range n, (Sk ν n - Sk ν k) :=
      Finset.sum_nonneg fun k _ => sub_nonneg.2 (hSkle ν hν0 k)
    have hmeas' : (∑ k ∈ Finset.range n, (Sk ν n - Sk ν k)).toNat < m := by
      rw [← hmeas]
      exact (Int.toNat_lt_toNat (lt_of_le_of_lt hnn hstrict)).2 hstrict
    have hgν := ihm _ hmeas' ν hν hν0 (by rw [htot', htot]) rfl
    rwa [ind_eq_of_mem ⟨k₁, hk₁, k₂, hk₂, ecart⟩]
  -- conclude
  obtain ⟨a₁, ha₁⟩ := hgood'
  have hTF : T K₀ τ F x = (cμ * cr) • x := by
    have := T_comp K₀ τ hit.2 him (ind_finSupp K₀ hfin t) (ind_finSupp K₀ hfin Dμ) hx
    rw [← this, hcμ, T_smul K₀ τ (ind_finSupp K₀ hfin t), hcr, smul_smul]
  have hFsplit : F = g' + fun z => F Dl * ind K₀ Dl z := by funext z; simp [g']
  have hsplit : T K₀ τ F x = T K₀ τ g' x + F Dl • T K₀ τ (ind K₀ Dl) x := by
    conv_lhs => rw [hFsplit]
    rw [T_add τ sg' sDl', T_smulf τ sDl]
  refine ⟨(F Dl)⁻¹ * (cμ * cr - a₁), ?_⟩
  have h2 : F Dl • T K₀ τ (ind K₀ Dl) x = (cμ * cr - a₁) • x := by
    rw [sub_smul, ← ha₁, ← hTF, hsplit, add_sub_cancel_left]
  rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hF0, one_smul]

include hc ϖ hϖ hU hx in
/-- **Every Hecke operator has `x` as an eigenvector**, given the minuscule cell sums. -/
theorem good_all (hx0 : x ≠ 0) (hcell : ∀ r ≤ n, ∃ c : ℂ, ∑ W : Cell n K r, τ.ρ W.rep x = c • x) (g : G) :
    Good τ x (ind K₀ g) := by
  classical
  have hdiag : ∀ lam : Fin n → ℤ, Antitone lam → (∀ i, 0 ≤ lam i) → Good τ x (ind K₀ (diagPow ϖ lam)) :=
    fun lam h1 h2 => good_diag hc ϖ hϖ τ hU hx hcell _ _ lam h1 h2
      (Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => h2 i)).symm rfl
  -- eigenvectors for the central elements
  have hcent : ∀ c : ℤ, ∃ a : ℂ, τ.ρ (diagPow ϖ (fun _ => c)) x = a • x := by
    have hpos : ∀ c : ℕ, ∃ a : ℂ, τ.ρ (diagPow ϖ (fun _ => (c : ℤ))) x = a • x := by
      intro c
      obtain ⟨a, ha⟩ := hdiag (fun _ => (c : ℤ)) (fun _ _ _ => le_rfl) (fun _ => by positivity)
      refine ⟨a, ?_⟩
      have := T_ind_central hc τ (diagPow_const_central ϖ (c : ℤ)) 1 hx
      rw [mul_one, T_ind_one τ x hx] at this
      rw [← this, ha]
    intro c
    rcases le_or_gt 0 c with h | h
    · obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact hpos c'
    · obtain ⟨c', hc'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -c by omega)
      obtain ⟨a, ha⟩ := hpos c'
      have hprod : diagPow ϖ (fun _ : Fin n => c) * diagPow ϖ (fun _ => (c' : ℤ)) = 1 := by
        rw [← diagPow_add, ← diagPow_zero ϖ]
        congr 1; funext i; simp only [Pi.add_apply, Pi.zero_apply]; omega
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_smul] at ha
        apply hx0
        have := hU (diagPow ϖ (fun _ => (c' : ℤ))) x
        rw [ha, norm_zero] at this
        exact norm_eq_zero.1 this.symm
      refine ⟨a⁻¹, ?_⟩
      have : x = a⁻¹ • τ.ρ (diagPow ϖ (fun _ => (c' : ℤ))) x := by rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      conv_lhs => rw [this]
      rw [map_smul, ← rho_mul_apply, hprod, map_one]; rfl
  -- shift to nonnegative exponents
  obtain ⟨k₁, hk₁, k₂, hk₂, lam, hlam, e⟩ := cartan ϖ hϖ g
  by_cases hn : n = 0
  · subst hn
    have : g = 1 := Subsingleton.elim _ _
    rw [this]; exact ⟨1, by rw [T_ind_one τ x hx, one_smul]⟩
  let c : ℤ := -lam ⟨n - 1, by omega⟩
  let z := diagPow ϖ (fun _ : Fin n => c)
  have hz : ∀ h : G, z * h = h * z := diagPow_const_central ϖ c
  have h1 : z * (k₁ * diagPow ϖ lam * k₂) = k₁ * (diagPow ϖ lam * z) * k₂ := by
    rw [← mul_assoc, ← mul_assoc, hz k₁, mul_assoc k₁ z, hz (diagPow ϖ lam)]
  have hzg : z * g ∈ dc K₀ (diagPow ϖ (lam + (fun _ : Fin n => c))) :=
    ⟨k₁, hk₁, k₂, hk₂, by rw [e, h1, diagPow_add]⟩
  have hlc : Antitone (lam + (fun _ : Fin n => c)) := fun i j hij => by
    simp only [Pi.add_apply]; linarith [hlam hij]
  have hlc0 : ∀ i, 0 ≤ (lam + (fun _ : Fin n => c)) i := fun i => by
    simp only [Pi.add_apply, c]
    have := hlam (Fin.le_def.2 (show i.val ≤ n - 1 by have := i.isLt; omega) : i ≤ (⟨n - 1, by omega⟩ : Fin n))
    linarith
  obtain ⟨a, ha⟩ := hdiag _ hlc hlc0
  rw [← ind_eq_of_mem hzg, T_ind_central hc τ hz g hx] at ha
  obtain ⟨b, hb⟩ := hcent (-c)
  have hprod : diagPow ϖ (fun _ : Fin n => -c) * z = 1 := by
    rw [← diagPow_add, ← diagPow_zero ϖ]
    congr 1; funext i; simp only [Pi.add_apply, Pi.zero_apply]; omega
  refine ⟨a * b, ?_⟩
  have : T K₀ τ (ind K₀ g) x = τ.ρ (diagPow ϖ (fun _ : Fin n => -c)) (τ.ρ z (T K₀ τ (ind K₀ g) x)) := by
    rw [← rho_mul_apply, hprod, map_one]; rfl
  rw [this, ha, map_smul, hb, smul_smul]

variable (hx0 : x ≠ 0)

include hc ϖ hϖ hU hx hx0 in
/-- **(d) `heig` from the cells.** If the `K₀`-fixed `x ≠ 0` is an eigenvector of every minuscule cell sum, then every
`proj_{V^{K₀}} τ(g) x` is a multiple of `x`. -/
theorem heig_of_cells (hcell : ∀ r ≤ n, ∃ c : ℂ, ∑ W : Cell n K r, τ.ρ W.rep x = c • x) (g : G) :
    ∃ c : ℂ, (fixedSub K₀ τ).starProjection (τ.ρ g x) = c • x := by
  obtain ⟨a, ha⟩ := good_all hc ϖ hϖ τ hU hx hx0 hcell g
  refine ⟨((N K₀ (hfin0 hc) g : ℂ))⁻¹ * a, ?_⟩
  have := proj_formula K₀ τ (hfin0 hc) hU g ⟨x, hx⟩
  rw [B_coe] at this
  rw [this]
  change ((N K₀ (hfin0 hc) g : ℂ))⁻¹ • T K₀ τ (ind K₀ g) x = _
  rw [ha, smul_smul]

end hecke

/-- **(a) Uniqueness of the Cartan exponents**, by the minors: `k₁ ϖ^ν k₂ = ϖ^{ν'}` with `k₁, k₂ ∈ GL_n(O)` and `ν, ν'`
antitone forces `ν = ν'`. (Alpöge's `cartan_unique_gen` proves the same by a pigeonhole on the determinant.) -/
theorem cartan_unique {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ} (ϖ : Kˣ) (hϖ : IsUnif ϖ)
    {ν ν' : Fin n → ℤ} (hν : Antitone ν) (hν' : Antitone ν') {k₁ k₂ : MGL n K} (h₁ : k₁ ∈ K0 K n)
    (h₂ : k₂ ∈ K0 K n) (h : k₁ * diagPow ϖ ν * k₂ = diagPow ϖ ν') : ν = ν' := by
  have hpos := unif_norm_pos ϖ
  have e : k₁ * diagPow ϖ ν * k₂ = 1 * diagPow ϖ ν' * 1 := by rw [h, one_mul, mul_one]
  refine eq_of_Sk fun k hk => (le_antisymm ?_ ?_).symm
  · have h1 := (minorBd_iff ϖ hϖ hν' (K0 K n).one_mem (K0 K n).one_mem hk _).2 le_rfl
    rw [← e] at h1
    have := (minorBd_iff ϖ hϖ hν h₁ h₂ hk _).1 h1
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hpos hϖ.lt_one).1 this
  · have h1 := (minorBd_iff ϖ hϖ hν h₁ h₂ hk _).2 le_rfl
    rw [e] at h1
    have := (minorBd_iff ϖ hϖ hν' (K0 K n).one_mem (K0 K n).one_mem hk _).1 h1
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hpos hϖ.lt_one).1 this

/-- **OpenAI's `SatakeMatch` from the cell identities alone.** For `A.Sound`, a unitary global `π`, a finite place `v`, and
a nonzero `x` fixed by `A.single v (A.K v)` whose cell sums are `(√q)^{r(n−r)} e_r(a) x` for every `r ≤ n`, with
`a.card = n`: `A.SatakeMatch π v a`. -/
theorem satakeMatch_of_cells {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n)
    (hA : A.Sound) (π : Global C n) (hU : π.Unitary) (v : FinPlace F) (x : π)
    (hx : ∀ k ∈ A.K v, π.ρ (A.single v k) x = x) (hx0 : x ≠ 0) (a : Multiset ℂ) (hcard : a.card = n)
    (hcell : ∀ r ≤ n, ∑ W : Satake.Cell n (C.K v.toPlace) r, π.ρ (A.single v W.rep) x =
      ((Real.sqrt v.q : ℂ) ^ (r * (n - r)) * a.esymm r) • x) :
    A.SatakeMatch π v a := by
  obtain ⟨ϖ, h0, h1, _, h2⟩ := hA.uniformizer v
  have hKe : A.K v = K0 (C.K v.toPlace) n :=
    Subgroup.ext fun g => (hA.integral v g).trans (mem_K0_iff g).symm
  have hc : IsCompact (K0 (C.K v.toPlace) n : Set (MGL n (C.K v.toPlace))) := hKe ▸ hA.compact v
  refine satakeMatch_of_eigen A hA π hU v x hx hx0 ?_ a hcard hcell
  intro g
  rw [hKe]
  have hxf : x ∈ fixedSub (K0 (C.K v.toPlace) n) (locRep A hA v π) := by rw [← hKe]; exact hx
  exact heig_of_cells hc (Units.mk0 ϖ (norm_pos_iff.1 h0)) ⟨h1, h2⟩ (locRep A hA v π)
    (locRep_unitary A hA v hU) hxf hx0 (fun r hr => ⟨_, hcell r hr⟩) g

end RH.CuspBridge

#print axioms RH.CuspBridge.cartan_unique
#print axioms RH.CuspBridge.good_of_support
#print axioms RH.CuspBridge.good_diag
#print axioms RH.CuspBridge.good_all
#print axioms RH.CuspBridge.heig_of_cells
#print axioms RH.CuspBridge.satakeMatch_of_cells
