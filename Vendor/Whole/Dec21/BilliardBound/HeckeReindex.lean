import Vendor.Whole.Dec21.BilliardBound.HeckeCoset

/-!
# Reindexing the cosets of `T_p` at a point

For a point `u`, the pairs `(k, g)` (`k ≤ p`, `g ∈ W`) with `α_k⁻¹ g u` in the tile correspond one-to-one to the cosets
`k'`: write `adj(α_k) A_g = B · α_{k'}` in normal form (`hnf_exists`); then `α_k⁻¹ g u = B α_{k'} u`, and `B` is the one
element of `W` that moves `α_{k'} u` into the tile. Uniqueness of the normal form (`hnf_unique`) makes the map injective,
and the normal form of the adjugate makes it onto.

* `coset_sum`: `∑_k ∑_{g : α_k⁻¹ g u ∈ tile} χ(g) Ḡ(α_k⁻¹ g u) = ∑_{k'} Ḡ(α_{k'} u)` for an odd `G`.

On the proof path: the pointwise step of `RH.BilliardBound.heckeOp_symm`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open UpperHalfPlane hiding I

open scoped MatrixGroups ComplexConjugate

/-- The element of `W` of a matrix of `GL₂(ℤ)`. -/
noncomputable def wel (A : GL (Fin 2) ℤ) : W := ⟨rho A, A, rfl⟩

theorem wel_smul (A : GL (Fin 2) ℤ) (z : ℍ) : wel A • z = rho A z := rfl

theorem chi_wel (A : GL (Fin 2) ℤ) : chi (wel A) = (A.val.det : ℤ) := chi_eq rfl

theorem eq_of_rep {g g' : W} (h : rep g' = rep g ∨ rep g' = -rep g) : g' = g := by
  apply Subtype.ext
  rw [← rho_rep g', ← rho_rep g]
  rcases h with h | h <;> rw [h]
  rw [rho_neg]

theorem det_sq_one (A : GL (Fin 2) ℤ) : ((A.val.det : ℤ) : ℂ) * ((A.val.det : ℤ) : ℂ) = 1 := by
  rcases det_cases A with h | h <;> rw [h] <;> norm_num

variable (p : ℕ) [hp : Fact p.Prime]

/-- The matrix of `α_k⁻¹ ∘ g`. -/
noncomputable def cmat (k : ℕ) (g : W) : Matrix (Fin 2) (Fin 2) ℤ := (rmat p k).adjugate * (rep g).val

theorem cmat_det (k : ℕ) (g : W) : (cmat p k g).det = p ∨ (cmat p k g).det = -p := by
  rw [cmat, Matrix.det_mul, det_adj, rmat_det]
  rcases det_cases (rep g) with h | h <;> rw [h] <;> simp

theorem adj_rmat_det_ne (k : ℕ) : (rmat p k).adjugate.det ≠ 0 := by rw [det_adj]; exact rmat_det_ne p k

theorem nact_cmat (k : ℕ) (g : W) (u : ℍ) : nact (cmat p k g) u = nact (rmat p k).adjugate (g • u) := by
  rw [cmat, nact_mul (adj_rmat_det_ne p k) (unit_det_ne _), nact_unit, rep_smul]

theorem adj_cmat (k : ℕ) (g : W) : (cmat p k g).adjugate = (adjU (rep g)).val * rmat p k := by
  rw [cmat, Matrix.adjugate_mul_distrib, adj_adj, adjU_val]

/-- The matrix `B` of the normal form `adj(α_k) A_g = B α_{k'}`. -/
noncomputable def cB (k : ℕ) (g : W) : GL (Fin 2) ℤ := Classical.choose (hnf_exists p _ (cmat_det p k g))

/-- The coset `k'` of the normal form `adj(α_k) A_g = B α_{k'}`. -/
noncomputable def cidx (k : ℕ) (g : W) : ℕ :=
  Classical.choose (Classical.choose_spec (hnf_exists p _ (cmat_det p k g)))

theorem cidx_mem (k : ℕ) (g : W) : cidx p k g ∈ Finset.range (p + 1) :=
  (Classical.choose_spec (Classical.choose_spec (hnf_exists p _ (cmat_det p k g)))).1

theorem cmat_eq (k : ℕ) (g : W) : cmat p k g = (cB p k g).val * rmat p (cidx p k g) :=
  (Classical.choose_spec (Classical.choose_spec (hnf_exists p _ (cmat_det p k g)))).2

theorem cmat_act (k : ℕ) (g : W) (u : ℍ) :
    nact (rmat p k).adjugate (g • u) = wel (cB p k g) • rgen p (cidx p k g) u := by
  rw [← nact_cmat, cmat_eq, nact_mul (unit_det_ne _) (rmat_det_ne _ _), nact_rmat p (cidx_mem p k g), nact_unit]
  rfl

theorem cB_det (k : ℕ) (g : W) : (rep g).val.det = (cB p k g).val.det := by
  have h := congrArg Matrix.det (cmat_eq p k g)
  rw [cmat, Matrix.det_mul, Matrix.det_mul, det_adj, rmat_det, rmat_det] at h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  exact mul_left_cancel₀ hp0 (by rw [h, mul_comm])

theorem pm_val {B B' : GL (Fin 2) ℤ} (h : B' = B ∨ B' = -B) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    B'.val * M = B.val * M ∨ B'.val * M = (-B).val * M := by
  rcases h with h | h <;> rw [h] <;> simp

/-- **The coset sum at a point.** -/
theorem coset_sum {G : ℍ → ℂ} (hG : Odd G) {u : ℍ}
    (hu : ∀ k ∈ Finset.range (p + 1), ∃ h : W, h • rgen p k u ∈ tile)
    (S : ℕ → Finset W)
    (hS : ∀ k ∈ Finset.range (p + 1), ∀ g : W, g ∈ S k ↔ nact (rmat p k).adjugate (g • u) ∈ tile) :
    ∑ k ∈ Finset.range (p + 1), ∑ g ∈ S k, (chi g : ℂ) * conj (G (nact (rmat p k).adjugate (g • u))) =
      ∑ k ∈ Finset.range (p + 1), conj (G (rgen p k u)) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => cidx p x.1 x.2) (fun x _ => cidx_mem p x.1 x.2) ?_ ?_ ?_
  · -- injective
    rintro ⟨k1, g1⟩ hx ⟨k2, g2⟩ hy hxy
    obtain ⟨hk1, hg1⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hk2, hg2⟩ := Finset.mem_sigma.1 hy
    simp only at hxy hk1 hk2 hg1 hg2
    have h1 := (hS k1 hk1 g1).1 hg1
    have h2 := (hS k2 hk2 g2).1 hg2
    rw [cmat_act] at h1 h2
    rw [← hxy] at h2
    have hw : wel (cB p k2 g2) = wel (cB p k1 g1) := by
      have := eq_one_of_mem_tile h1 (g := wel (cB p k2 g2) * (wel (cB p k1 g1))⁻¹)
        (by rwa [mul_smul, inv_smul_smul])
      exact mul_inv_eq_one.1 this
    have hB := rho_eq_rho (congrArg Subtype.val hw).symm
    have hc : cmat p k2 g2 = cmat p k1 g1 ∨ cmat p k2 g2 = -cmat p k1 g1 := by
      rw [cmat_eq p k2 g2, cmat_eq p k1 g1, ← hxy]
      rcases hB with h | h <;> rw [h] <;> simp
    have hadj : (adjU (rep g2)).val * rmat p k2 = (adjU (rep g1)).val * rmat p k1 ∨
        (adjU (rep g2)).val * rmat p k2 = (-adjU (rep g1)).val * rmat p k1 := by
      rw [← adj_cmat, ← adj_cmat]
      rcases hc with h | h
      · left; rw [h]
      · right; rw [h, adj_neg, adj_cmat, Units.val_neg, neg_mul]
    have hk : k2 = k1 ∧ (adjU (rep g2) = adjU (rep g1) ∨ adjU (rep g2) = -adjU (rep g1)) := by
      rcases hadj with h | h
      · obtain ⟨a, b⟩ := hnf_unique p hk2 hk1 h; exact ⟨a, Or.inl b⟩
      · obtain ⟨a, b⟩ := hnf_unique p hk2 hk1 h; exact ⟨a, Or.inr b⟩
    have hrep : rep g2 = rep g1 ∨ rep g2 = -rep g1 := by
      rcases hk.2 with h | h
      · left
        apply Units.ext
        have := congrArg (fun A : GL (Fin 2) ℤ => A.val.adjugate) h
        simpa only [adjU_val, adj_adj] using this
      · right
        apply Units.ext
        have := congrArg (fun A : GL (Fin 2) ℤ => A.val.adjugate) h
        simpa only [adjU_val, adj_adj, Units.val_neg, adj_neg] using this
    have hg : g2 = g1 := eq_of_rep hrep
    subst hg
    rw [hk.1]
  · -- onto
    intro k' hk'
    obtain ⟨h, hh⟩ := hu k' hk'
    set M : Matrix (Fin 2) (Fin 2) ℤ := (rep h).val * rmat p k' with hM
    have hMdet : M.adjugate.det = p ∨ M.adjugate.det = -p := by
      rw [det_adj, hM, Matrix.det_mul, rmat_det]
      rcases det_cases (rep h) with e | e <;> rw [e] <;> simp
    obtain ⟨C, k, hk, hC⟩ := hnf_exists p _ hMdet
    have hM2 : M = (rmat p k).adjugate * (adjU C).val := by
      rw [← adj_adj M, hC, Matrix.adjugate_mul_distrib, adjU_val]
    set g : W := wel (adjU C) with hg
    have hmem : nact (rmat p k).adjugate (g • u) ∈ tile := by
      rw [hg, wel_smul, ← nact_unit, ← nact_mul (adj_rmat_det_ne p k) (unit_det_ne _), ← hM2, hM,
        nact_mul (unit_det_ne _) (rmat_det_ne p k'), nact_rmat p hk', nact_unit, rep_smul]
      exact hh
    refine ⟨⟨k, g⟩, Finset.mem_sigma.2 ⟨hk, (hS k hk g).2 hmem⟩, ?_⟩
    simp only
    have hrg : rep g = adjU C ∨ rep g = -adjU C := rho_eq_rho (by rw [rho_rep]; rfl)
    have hcm : cmat p k g = (rep h).val * rmat p k' ∨ cmat p k g = (-rep h).val * rmat p k' := by
      rw [cmat]
      rcases hrg with e | e
      · left; rw [e, ← hM2]
      · right; rw [e, Units.val_neg, Matrix.mul_neg, ← hM2, hM, Units.val_neg, neg_mul]
    rcases hcm with e | e
    · rw [cmat_eq] at e; exact (hnf_unique p (cidx_mem p k g) hk' e).1
    · rw [cmat_eq] at e; exact (hnf_unique p (cidx_mem p k g) hk' e).1
  · -- the terms
    rintro ⟨k, g⟩ hx
    simp only
    rw [cmat_act, hG, chi_wel, chi_eq (rho_rep g), cB_det p k g, map_mul, Complex.conj_ofReal]
    have h := det_sq_one (cB p k g)
    simp only [Complex.ofReal_intCast] at h ⊢
    rw [← mul_assoc, h, one_mul]

end RH.BilliardBound
