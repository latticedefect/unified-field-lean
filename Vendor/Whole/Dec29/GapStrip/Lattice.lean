import Vendor.Whole.Dec29.GapStrip.Strip
import Vendor.Whole.Dec29.ZeroFree.Coupling

/-!
# The strip of the lattice theory: no zeros round the real couplings below 1/18

Tom, 2026-12-29: "the gap is the strip".

`RH.ZeroFree.NoZeros` was a hypothesis. Here it is a theorem at strong coupling, by `Strip.lean`: a plaquette has four links, a link lies in at most six plaquettes, so the condition `d k B < 1` reads `6 · 3 · B < 1`.

* **`strip_sites`**: for every `B < 1/18` there is one `δ > 0` such that the Wilson partition function at a complex coupling `z` has no zero for `|Re z| ≤ B`, `|Im z| ≤ δ`, **for every `SU(N)`, every finite set of sites and every four injective shifts**.
* **`log_sites`**: there it is `e^w` with `|w| ≤ C |z| |X|`, one `C` for all `N` and all volumes.
* **`noZeros_base`**: `NoZeros N 0 B δ`, for every `N`, with no hypothesis.
* **`gap_by_strip`**: the gap at every `0 ≤ β < 1/18` and every `N` with the start only at `β ≤ 1/245761`: the strip carries it the rest of the way (`RH.ZeroFree.smallBox_of_noZeros`).

**What it is not.** The range of the gap does not move: the gap is known for every `SU(N)` up to `1/14` and for `SU(2)` up to `11/25`. What moves is the strip, from nowhere to `1/18`. Between `1/18` and those couplings the gap is proved and the strip is not. Past them `NoZeros` stays open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

noncomputable section

namespace RH.GapStrip

open MeasureTheory StatementsV3 Set RH.TransferOperator RH.OneBox RH.ZeroFree

/-- The six planes. -/
abbrev Pl : Type := {p : Fin 4 × Fin 4 // p.1 < p.2}

theorem sum_planes (F : Fin 4 → Fin 4 → ℝ) : ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), F μ ν = ∑ p : Pl, F p.1.1 p.1.2 := by
  simp only [Finset.sum_filter]
  rw [← Fintype.sum_prod_type' (f := fun μ ν => if μ < ν then F μ ν else 0), ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) fun p : Fin 4 × Fin 4 => F p.1 p.2)

section sites

variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X] (sh : Fin 4 → X → X)

/-- The links of a plaquette. -/
def lkS (p : X × Pl) : Finset (X × Fin 4) := {(p.1, p.2.1.1), (sh p.2.1.1 p.1, p.2.1.2), (sh p.2.1.2 p.1, p.2.1.1), (p.1, p.2.1.2)}

/-- The real part of the normalised trace round a plaquette. -/
def trS (N : ℕ) (p : X × Pl) (U : X × Fin 4 → SUN N) : ℝ := 1 - plaq N (plaq4 sh (Function.curry U) p.1 p.2.1.1 p.2.1.2)

theorem card_lkS (p : X × Pl) : (lkS sh p).card ≤ 3 + 1 := Finset.card_le_four

theorem sys_trS : Sys (lkS sh) Finset.univ (trS sh N) where
  cont p := by
    have hc : Continuous fun U : X × Fin 4 → SUN N => (Function.curry U : X → Fin 4 → SUN N) := continuous_pi fun x => continuous_pi fun μ => continuous_apply (x, μ)
    exact continuous_const.sub ((continuous_plaq4 sh p.1 p.2.1.1 p.2.1.2).comp hc)
  le p U := by
    unfold trS
    have h1 := plaq_nonneg N (plaq4 sh (Function.curry U) p.1 p.2.1.1 p.2.1.2)
    have h2 := RH.OneBox.plaq_le_two N (plaq4 sh (Function.curry U) p.1 p.2.1.1 p.2.1.2)
    rw [abs_le]; constructor <;> linarith
  dep p U V h := by
    have h' : ∀ i ∈ lkS sh p, U i = V i := fun i hi => h i (by simpa using hi)
    unfold trS plaq4
    simp only [Function.curry]
    rw [h' (p.1, p.2.1.1) (by simp [lkS]), h' (sh p.2.1.1 p.1, p.2.1.2) (by simp [lkS]), h' (sh p.2.1.2 p.1, p.2.1.1) (by simp [lkS]), h' (p.1, p.2.1.2) (by simp [lkS])]

/-- The planes that contain a direction. -/
theorem card_planes (ρ : Fin 4) : (Finset.univ.filter fun q : Pl => q.1.1 = ρ ∨ q.1.2 = ρ).card = 3 := by
  revert ρ; decide

/-- **A link lies in at most six plaquettes.** -/
theorem card_through (hsh : ∀ μ, Function.Injective (sh μ)) (a : X × Fin 4) : (Finset.univ.filter fun p => a ∈ lkS sh p).card ≤ 6 := by
  classical
  obtain ⟨y, ρ⟩ := a
  set T := Finset.univ.filter fun q : Pl => q.1.1 = ρ ∨ q.1.2 = ρ
  set S₁ := Finset.univ.filter fun p : X × Pl => p.1 = y ∧ (p.2.1.1 = ρ ∨ p.2.1.2 = ρ)
  set S₂ := Finset.univ.filter fun p : X × Pl => (p.2.1.2 = ρ ∧ sh p.2.1.1 p.1 = y) ∨ (p.2.1.1 = ρ ∧ sh p.2.1.2 p.1 = y)
  have h1 : S₁.card ≤ T.card := Finset.card_le_card_of_injOn Prod.snd (fun p hp => by
    have := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, this.2⟩)) fun p hp q hq e => by
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2.1
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.1
    exact Prod.ext (h1.trans h2.symm) e
  have h2 : S₂.card ≤ T.card := Finset.card_le_card_of_injOn Prod.snd (fun p hp => by
    have := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, this.elim (fun h => Or.inr h.1) fun h => Or.inl h.1⟩)) fun p hp q hq e => by
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    obtain ⟨x, pl⟩ := p
    obtain ⟨x', pl'⟩ := q
    obtain rfl : pl = pl' := e
    have hlt := pl.2
    refine Prod.ext ?_ rfl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hsh _ (h1.2.trans h2.2.symm)
    · exact absurd (h2.1.trans h1.1.symm) hlt.ne
    · exact absurd (h1.1.trans h2.1.symm) hlt.ne
    · exact hsh _ (h1.2.trans h2.2.symm)
  have h3 : (Finset.univ.filter fun p => (y, ρ) ∈ lkS sh p) ⊆ S₁ ∪ S₂ := fun p hp => by
    have h := (Finset.mem_filter.1 hp).2
    simp only [lkS, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h with h | h | h | h
    · exact Or.inl ⟨h.1.symm, Or.inl h.2.symm⟩
    · exact Or.inr (Or.inl ⟨h.2.symm, h.1.symm⟩)
    · exact Or.inr (Or.inr ⟨h.2.symm, h.1.symm⟩)
    · exact Or.inl ⟨h.1.symm, Or.inr h.2.symm⟩
  have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  have h5 : T.card = 3 := card_planes ρ
  omega

theorem act4_trS (U : X × Fin 4 → SUN N) : act4 sh (Function.curry U) = 6 * Fintype.card X - ∑ p, trS sh N p U := by
  have h6 : Fintype.card Pl = 6 := by decide
  unfold act4 trS
  simp only [sum_planes]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, h6, Fintype.sum_prod_type]
  push_cast
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- **The Wilson partition function is the system of `Strip.lean`**, up to `e^{−6 z |X|}`. -/
theorem siteZc_eq_ZZ (z : ℂ) : siteZc N sh z = Complex.exp (-(z * (6 * Fintype.card X))) * ZZ (sunHaar N) z (trS sh N) := by
  rw [siteZc_eq, ← (RH.TransferOperator.measurePreserving_curry (ι := X) (κ := Fin 4) (sunHaar N)).integral_comp' (f := MeasurableEquiv.curry X (Fin 4) (SUN N))]
  unfold ZZ wt
  rw [← integral_const_mul]
  congr 1
  funext U
  rw [← Complex.exp_add]
  congr 1
  have := act4_trS (N := N) sh U
  show -(z * ((act4 sh (Function.curry U) : ℝ) : ℂ)) = _
  rw [this]
  push_cast; ring

end sites

/-- **The strip.** One width for every `SU(N)` and every volume. -/
theorem strip_sites {B : ℝ} (hB0 : 0 ≤ B) (hB : B < 1 / 18) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (N : ℕ) (X : Type) [Fintype X] (sh : Fin 4 → X → X), (∀ μ, Function.Injective (sh μ)) →
    ∀ z : ℂ, |z.re| ≤ B → |z.im| ≤ δ → siteZc N sh z ≠ 0 ∧ ∃ w : ℂ, siteZc N sh z = Complex.exp w ∧ ‖w‖ ≤ C * ‖z‖ * Fintype.card X := by
  classical
  obtain ⟨θ, δ, h0, h1, hδ, h⟩ := width (d := 6) (k := 3) hB0 (by push_cast; linarith)
  set q := (1 / Real.cos θ ^ 2) ^ (3 + 1)
  have q0 : 0 ≤ q := by positivity
  refine ⟨δ, 6 + 6 * q, hδ, by positivity, fun N X _ sh hsh z hz1 hz2 => ?_⟩
  obtain ⟨w, w1, w2⟩ := good_log (sunHaar N) (β := z) (card_through sh hsh) (card_lkS sh) h0 h1 (h z hz1 hz2) (sys_trS (N := N) sh)
  have e : siteZc N sh z = Complex.exp (-(z * (6 * Fintype.card X)) + w) := by rw [siteZc_eq_ZZ, w1, Complex.exp_add]
  refine ⟨e ▸ Complex.exp_ne_zero _, _, e, (norm_add_le _ _).trans ?_⟩
  have h6 : (Fintype.card (X × Pl) : ℝ) = Fintype.card X * 6 := by
    rw [Fintype.card_prod, show Fintype.card Pl = 6 by decide]; push_cast; ring
  rw [h6] at w2
  have n1 : ‖-(z * (6 * (Fintype.card X : ℂ)))‖ = ‖z‖ * (6 * Fintype.card X) := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_natCast]; norm_num
  rw [n1]
  calc _ ≤ ‖z‖ * (6 * Fintype.card X) + ‖z‖ * (Fintype.card X * 6 * q) := add_le_add le_rfl w2
    _ = _ := by ring

theorem boxSh_injective (t a b c : ℕ) (μ : Fin 4) : Function.Injective (boxSh t a b c μ) := by
  have hr : ∀ n : ℕ, Function.Injective (finRotate n) := fun n => (finRotate n).injective
  refine Fin.cases ?_ (fun i => ?_) μ
  · rintro ⟨x, p⟩ ⟨y, q⟩ h
    simp only [boxSh, Fin.cases_zero, Prod.mk.injEq] at h
    exact Prod.ext (hr t h.1) h.2
  · rintro ⟨x, p⟩ ⟨y, q⟩ h
    simp only [boxSh, Fin.cases_succ, Prod.mk.injEq] at h
    refine Prod.ext h.1 ?_
    have h2 := h.2
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨q1, q2, q3⟩ := q
    fin_cases i <;> simp [sliceSh] at h2 ⊢ <;> tauto

/-- **No zeros near the real couplings below `1/18`**, for every `SU(N)`: the hypothesis of `RH.ZeroFree.gap_of_noZeros` where it can be proved. -/
theorem noZeros_base {B : ℝ} (hB0 : 0 ≤ B) (hB : B < 1 / 18) : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, NoZeros N (-B) B δ := by
  obtain ⟨δ, C, hδ, -, h⟩ := strip_sites hB0 hB
  refine ⟨δ, hδ, fun N => ⟨0, fun a _ z z1 z2 z3 => ⟨?_, ?_⟩⟩⟩
  · exact (h N _ _ (boxSh_injective _ _ _ _) z (abs_le.2 ⟨z1, z2⟩) z3.le).1
  · exact (h N _ _ (boxSh_injective _ _ _ _) z (abs_le.2 ⟨z1, z2⟩) z3.le).1

/-- **The gap carried by the strip**: from the start at `β ≤ 1/245761` to every `β < 1/18`, for every `SU(N)`. -/
theorem gap_by_strip (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1 / 18) : UniformGap N β := by
  have hs : ∀ s ∈ Icc (0 : ℝ) (1 / 245761), SmallBox N s := fun s hs => smallBox_strong N hs.1 (hs.2.trans_lt (by norm_num))
  rcases le_total β (1 / 245761) with h | h
  · exact uniformGap_of_smallBox hβ (hs β ⟨hβ, h⟩)
  obtain ⟨δ, hδ, hz⟩ := noZeros_base (B := (β + 1 / 18) / 2) (by linarith) (by linarith)
  obtain ⟨a₀, h2⟩ := hz N
  set δ' := min δ ((1 / 18 - β) / 2)
  have h3 : NoZeros N 0 (β + δ') δ' := ⟨a₀, fun a ha z z1 z2 z3 => h2 a ha z (by linarith) (z2.trans (by linarith [min_le_right δ ((1 / 18 - β) / 2)])) (z3.trans_le (min_le_left _ _))⟩
  exact uniformGap_of_smallBox hβ (smallBox_of_noZeros le_rfl (by norm_num) (lt_min hδ (by linarith)) hs h3 β ⟨hβ, le_rfl⟩)

end RH.GapStrip

end

#print axioms RH.GapStrip.strip_sites
#print axioms RH.GapStrip.noZeros_base
#print axioms RH.GapStrip.gap_by_strip
