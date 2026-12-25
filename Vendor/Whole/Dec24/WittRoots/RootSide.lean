import Vendor.Whole.Dec24.WittRoots.Classify
import Vendor.Whole.Dec24.WittRoots.RootBound
import Vendor.Whole.Dec24.WittRoots.SimpleRoots
import Vendor.Whole.Dec24.WittRoots.Identify
import Vendor.Whole.Dec24.D16Rung.Reciprocity

/-!
# The root side of Witt's classification in rank 16

From `RH.WittSixteen.RootData A` (480 roots) and `GoodLat A`, the lattice is `E8 ⊕ E8` or `D16⁺`
(`witt_of_rootData`; Tom: "yes go after WittRank16"); the theta side, `RH.WittSixteen.rootData_of_goodLat`, gives the
root data of every `GoodLat` lattice. The simple roots of the roots of `A` (`SimpleRootsExist`) have a
positive-definite diagram on `n ≤ 16` nodes whose lattice has at least as many roots as `A`, so at least 480; a
positive-definite diagram on `n ≤ 16` nodes has at most `30 n` roots (`RootBound`), so `n = 16`, and with 480 roots it is
`E₈ + E₈` or `D₁₆` (`RootBound480`); the lattice is then `latA H2` or `latA d16Gen` (`IdentifyE8E8`, `IdentifyD16`).
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix RH.WittSixteen

/-- **E₈ + E₈ identified** (target of `Identify.lean`). -/
def IdentifyE8E8 : Prop :=
  ∀ {A : AddSubgroup (Fin 16 → ℚ)}, RH.D16Rung.GoodLat A → ∀ α : Fin 16 → Fin 16 → ℚ, (∀ i, α i ∈ A) →
    (∀ i j, α i ⬝ᵥ α j = 2 * (e8e8.cartan i j : ℚ)) → RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.D16Rung.H2)

/-- **D₁₆⁺ identified** (target of `Identify.lean`). -/
def IdentifyD16 : Prop :=
  ∀ {A : AddSubgroup (Fin 16 → ℚ)}, RH.D16Rung.GoodLat A → ∀ α : Fin 16 → Fin 16 → ℚ, (∀ i, α i ∈ A) →
    (∀ i j, α i ⬝ᵥ α j = 2 * ((dDiag 16).cartan i j : ℚ)) → RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.CodeLadder.d16Gen)

/-- The norm of an integer combination of the simple roots is twice its Cartan norm. -/
theorem SimpleSystem.dot_sum {A : AddSubgroup (Fin 16 → ℚ)} (S : SimpleSystem A) (c : Fin S.n → ℤ) :
    (∑ i, (c i : ℚ) • S.α i) ⬝ᵥ (∑ i, (c i : ℚ) • S.α i) = 2 * ((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ) : ℚ) := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, S.gram, smul_eq_mul]
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.D.cartan_symm j i]
  ring

/-- **The diagram of a simple system is positive definite.** -/
theorem SimpleSystem.posDef {A : AddSubgroup (Fin 16 → ℚ)} (S : SimpleSystem A) : S.D.PosDef := by
  intro c hc
  have hv : (∑ i, (c i : ℚ) • S.α i) ≠ 0 := by
    intro h0
    apply hc
    funext i
    have := (Fintype.linearIndependent_iff.1 S.indep) (fun i => (c i : ℚ)) h0 i
    exact_mod_cast this
  have hpos : 0 < (∑ i, (c i : ℚ) • S.α i) ⬝ᵥ (∑ i, (c i : ℚ) • S.α i) := by
    have h0 : 0 ≤ (∑ i, (c i : ℚ) • S.α i) ⬝ᵥ (∑ i, (c i : ℚ) • S.α i) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hv
  rw [S.dot_sum] at hpos
  have : (0 : ℚ) < ((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ) : ℚ) := by linarith
  exact_mod_cast this

/-- At most 16 simple roots in `ℚ¹⁶`. -/
theorem SimpleSystem.n_le {A : AddSubgroup (Fin 16 → ℚ)} (S : SimpleSystem A) : S.n ≤ 16 := by
  have := S.indep.fintype_card_le_finrank
  simpa using this

/-- **The lattice's roots inject into the diagram's roots.** -/
theorem SimpleSystem.ncard_le {A : AddSubgroup (Fin 16 → ℚ)} (S : SimpleSystem A) (hfin : S.D.roots.Finite) :
    (rootsOf A).ncard ≤ S.D.roots.ncard := by
  classical
  let co : (Fin 16 → ℚ) → (Fin S.n → ℤ) := fun r =>
    if h : r ∈ rootsOf A then Classical.choose (S.span r h) else 0
  have hco : ∀ r ∈ rootsOf A, r = ∑ i, ((co r i : ℤ) : ℚ) • S.α i := by
    intro r hr
    simp only [co, dif_pos hr]
    exact Classical.choose_spec (S.span r hr)
  refine Set.ncard_le_ncard_of_injOn co (fun r hr => ?_) (fun r hr s hs hrs => ?_) hfin
  · show co r ⬝ᵥ (S.D.cartan *ᵥ co r) = 2
    have h4 := hr.2
    rw [hco r hr, S.dot_sum] at h4
    have : (((co r ⬝ᵥ (S.D.cartan *ᵥ co r) : ℤ)) : ℚ) = 2 := by linarith
    exact_mod_cast this
  · rw [hco r hr, hco s hs, hrs]

/-- Relabelling a simple system along a diagram isomorphism. -/
theorem gram_of_iso {n : ℕ} {D D' : Diagram n} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i j, D.adj (σ i) (σ j) = D'.adj i j)
    (α : Fin n → Fin 16 → ℚ) (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (D.cartan i j : ℚ)) :
    ∀ i j, α (σ i) ⬝ᵥ α (σ j) = 2 * (D'.cartan i j : ℚ) := by
  intro i j
  rw [hg]
  simp only [Diagram.cartan, Matrix.of_apply, σ.injective.eq_iff, hσ]

/-- **The root side of Witt's classification in rank 16**: an even unimodular lattice of `ℚ¹⁶` with 480 roots is
`E8 ⊕ E8` or `D16⁺`, on the four parts named as hypotheses. -/
theorem witt_of_rootData_of (hS : SimpleRootsExist) (hB : RootBound) (hB480 : RootBound480) (hE : IdentifyE8E8)
    (hD : IdentifyD16) {A : AddSubgroup (Fin 16 → ℚ)} (hA : RH.D16Rung.GoodLat A) (h : RootData A) :
    RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.D16Rung.H2) ∨
      RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.CodeLadder.d16Gen) := by
  obtain ⟨S⟩ := hS A hA.integral h.finite
  have hn := S.n_le
  obtain ⟨hfin, hle⟩ := hB S.n hn S.D S.posDef
  have h480 : 480 ≤ S.D.roots.ncard := h.card ▸ S.ncard_le hfin
  have hn16 : S.n = 16 := by omega
  obtain ⟨n, α, mem, D, gram, indep, span⟩ := S
  simp only at hn16 hfin hle h480
  subst hn16
  have hPD : D.PosDef := SimpleSystem.posDef ⟨16, α, mem, D, gram, indep, span⟩
  rcases hB480 D hPD h480 with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · exact Or.inl (hE hA (fun i => α (σ i)) (fun i => (mem (σ i)).1) (gram_of_iso σ hσ α gram))
  · exact Or.inr (hD hA (fun i => α (σ i)) (fun i => (mem (σ i)).1) (gram_of_iso σ hσ α gram))

/-- **The root side of Witt's classification in rank 16**: an even unimodular lattice of `ℚ¹⁶` with the root data of the
theta series (480 roots) is `E8 ⊕ E8` or `D16⁺`. The four parts: `simpleRootsExist`, `rootBound` and `rootBound480`
on `classifyConnected`, `identify_e8e8` and `identify_d16`. -/
theorem witt_of_rootData {A : AddSubgroup (Fin 16 → ℚ)} (hA : RH.D16Rung.GoodLat A) (h : RootData A) :
    RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.D16Rung.H2) ∨
      RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.CodeLadder.d16Gen) :=
  witt_of_rootData_of simpleRootsExist (rootBound classifyConnected) (rootBound480 classifyConnected)
    (fun hA α hα hg => identify_e8e8 hA α hα hg) (fun hA α hα hg => identify_d16 hA α hα hg) hA h

end RH.WittRoots

#print axioms RH.WittRoots.witt_of_rootData
