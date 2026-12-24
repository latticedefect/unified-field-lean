import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Moebius
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupling

/-!
# Which symmetries of the table survive the coupling

Functions of `N` points of the half plane. `hamH ε G = ∑_i −y_i²Δ_i G + ε (∑_i d(z_i, z_{i+1})²) G` is the coupled
operator; `lapAt_eq_lapH` says it is the operator of the core.

* `hamH_W`: it commutes with the diagonal action of the reflection group `W` of the table.
* `heckeDiag p`: the diagonal Hecke operator, `G ↦ ∑_α G(α z_0, …, α z_{N−1})` over the `p + 1` maps of the tree's `T_p`;
  `hamH_heckeDiag`: it commutes with the coupled operator.
* `heckeDiag_odd`: it preserves the functions with `G(g z) = χ(g) G(z)` for the diagonal action.
* `coupling_moved`: the coupling is not invariant under `W` acting on one point alone.
* `heckeH_not_comm`: the Hecke operator acting on one point alone does not commute with the coupling, even after the
  coupling is made invariant under `W` at each point.

On the proof path: with one point of space every `T_p` is conserved; with coupled points only the diagonal ones are.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Set UpperHalfPlane Filter RH.BilliardBound RH.HeckeTau

open scoped Topology ComplexConjugate MatrixGroups

variable {N : ℕ}

/-! ## 1. Functions of `N` points of `ℍ` -/

/-- A function of `N` points of `ℍ` as a function of `N` complex numbers. -/
def exN (G : (Fin N → ℍ) → ℂ) (ζ : Fin N → ℂ) : ℂ := G fun k => ofComplex (ζ k)

/-- A function of `N` points of class `C²`. -/
def C2N (G : (Fin N → ℍ) → ℂ) : Prop := ContDiffOn ℝ 2 (exN G) (upN N)

/-- The hyperbolic Laplacian in the point `i`. -/
def lapH (i : Fin N) (G : (Fin N → ℍ) → ℂ) (z : Fin N → ℍ) : ℂ := lap1 (fun w => G (Function.update z i w)) (z i)

/-- **The coupled operator** `∑_i −y_i²Δ_i + ε ∑_i d(z_i, z_{i+1})²` on functions of `N` points. -/
def hamH (ε : ℝ) (G : (Fin N → ℍ) → ℂ) (z : Fin N → ℍ) : ℂ := ∑ i, lapH i G z + ε * (coupling z * G z)

/-- The Laplacian here is the one of the energy form. -/
theorem lapAt_eq_lapH (F : (Fin N → ℂ) → ℂ) (i : Fin N) (z : Fin N → ℍ) :
    lapAt i F z = lapH i (fun z => F (cz z)) z := by
  refine hypLap_congr (F := sl F (cz z) i) (G := fun w => F (cz (Function.update z i (ofComplex w))))
    (fun w hw => ?_) (z i)
  show sl F (cz z) i w = F (cz (Function.update z i (ofComplex w)))
  rw [F_update F, ofComplex_apply_of_im_pos hw]

theorem C2N.slice {G : (Fin N → ℍ) → ℂ} (h : C2N G) (z : Fin N → ℍ) (i : Fin N) :
    C2 fun w => G (Function.update z i w) := by
  refine (sl_contDiffOn h (cz_mem z) i).congr fun w hw => ?_
  show G _ = G _
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Function.update_of_ne hk, cz, ofComplex_apply]

/-- The maps of `ℍ` that preserve the distance and commute with the Laplacian. -/
structure IsSym (α : ℍ → ℍ) : Prop where
  dist_eq : ∀ z w, dist (α z) (α w) = dist z w
  lap_eq : ∀ φ : ℍ → ℂ, C2 φ → ∀ z, lap1 (fun w => φ (α w)) z = lap1 φ (α z)
  c2 : ∀ φ : ℍ → ℂ, C2 φ → C2 fun w => φ (α w)

theorem isSym_W (g : W) : IsSym fun z => g • z :=
  ⟨fun z w => dist_smul g z w, fun _ h z => lap1_W h g z, fun _ h => C2_W h g⟩

theorem isSym_gen (a d : ℕ+) (b : ℤ) : IsSym (gen a d b) := by
  refine ⟨fun z w => ?_, fun φ h z => lap1_GL h (agl_det a d b) z, fun φ h => C2_GL h (agl_det a d b)⟩
  have h := uu_gen a d b z w
  rw [uu_cosh, uu_cosh] at h
  exact Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg (by linarith)

/-- **A map of `ℍ` applied to all the points at once commutes with the coupled operator.** -/
theorem hamH_diag {α : ℍ → ℍ} (hα : IsSym α) (ε : ℝ) {G : (Fin N → ℍ) → ℂ} (hG : C2N G) (z : Fin N → ℍ) :
    hamH ε (fun z => G fun k => α (z k)) z = hamH ε G fun k => α (z k) := by
  have h1 : ∀ i, lapH i (fun z => G fun k => α (z k)) z = lapH i G fun k => α (z k) := fun i => by
    have e : (fun w => G fun k => α (Function.update z i w k)) =
        fun w => (fun u => G (Function.update (fun k => α (z k)) i u)) (α w) := by
      funext w
      congr 1
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    rw [lapH, e]
    exact hα.lap_eq _ (hG.slice _ i) (z i)
  have h2 : coupling (fun k => α (z k)) = coupling z := by
    simp only [coupling, gap, hα.dist_eq]
  rw [hamH, hamH, h2]
  simp only [h1]

/-- **The coupled operator commutes with the diagonal action of the reflection group of the table.** -/
theorem hamH_W (g : W) (ε : ℝ) {G : (Fin N → ℍ) → ℂ} (hG : C2N G) (z : Fin N → ℍ) :
    hamH ε (fun z => G fun k => g • z k) z = hamH ε G fun k => g • z k := hamH_diag (isSym_W g) ε hG z

/-! ## 2. The diagonal Hecke operators -/

section hecke

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The diagonal Hecke operator**: `G(p z) + ∑_{j<p} G((z + j)/p)`, the same map applied to every point. -/
def heckeDiag (G : (Fin N → ℍ) → ℂ) (z : Fin N → ℍ) : ℂ :=
  G (fun k => up p (z k)) + ∑ j ∈ Finset.range p, G fun k => down p j (z k)

theorem isSym_up : IsSym (up p) := by
  rw [show up p = gen (pp p) 1 0 from funext (up_eq p)]; exact isSym_gen _ _ _

theorem isSym_down (j : ℤ) : IsSym (down p j) := by
  rw [show down p j = gen 1 (pp p) j from funext (down_eq p j)]; exact isSym_gen _ _ _

theorem lap1_comb {φ χ : ℍ → ℂ} (hφ : C2 φ) (hχ : C2 χ) (z : ℍ) :
    lap1 (fun w => φ w + χ w) z = lap1 φ z + lap1 χ z := by
  have h1 := WeylLaw.pxx_comb (c := 1) hφ hχ (p := (z.re, z.im)) z.im_pos
  have h2 := WeylLaw.pyy_comb (c := 1) hφ hχ (p := (z.re, z.im)) z.im_pos
  have e : (fun w : ℂ => φ (ofComplex w) + χ (ofComplex w)) =
      WeylLaw.comb 1 (fun w : ℂ => φ (ofComplex w)) fun w : ℂ => χ (ofComplex w) := by
    funext w; simp [WeylLaw.comb]
  have k : ∀ ψ : ℂ → ℂ, RH.Paths.Scattering.hypLap ψ z =
      -((z.im : ℂ) ^ 2) * (pxx ψ (z.re, z.im) + pyy ψ (z.re, z.im)) := fun ψ => by
    have := hypLap_eq ψ (z.re, z.im)
    simpa only [coe_xy] using this
  rw [lap1, lap1, lap1, e, k, k, k, h1, h2]
  ring

theorem lap1_sum {ι : Type*} (s : Finset ι) {φ : ι → ℍ → ℂ} (h : ∀ j, C2 (φ j)) (z : ℍ) :
    lap1 (fun w => ∑ j ∈ s, φ j w) z = ∑ j ∈ s, lap1 (φ j) z ∧ C2 fun w => ∑ j ∈ s, φ j w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨by simp [lap1, RH.Paths.Scattering.hypLap], contDiffOn_const⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨by rw [lap1_comb (h a) ih.2, ih.1], (h a).add ih.2⟩

/-- A map applied to every point keeps the slices of class `C²`. -/
theorem slice_diag {α : ℍ → ℍ} (hα : IsSym α) {G : (Fin N → ℍ) → ℂ} (hG : C2N G) (z : Fin N → ℍ) (i : Fin N) :
    C2 fun w => G fun k => α (Function.update z i w k) := by
  have e : (fun w => G fun k => α (Function.update z i w k)) =
      fun w => (fun u => G (Function.update (fun k => α (z k)) i u)) (α w) := by
    funext w
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [e]
  exact hα.c2 _ (hG.slice _ i)

/-- **The diagonal Hecke operators commute with the coupled operator.** -/
theorem hamH_heckeDiag (ε : ℝ) {G : (Fin N → ℍ) → ℂ} (hG : C2N G) (z : Fin N → ℍ) :
    hamH ε (heckeDiag p G) z = heckeDiag p (hamH ε G) z := by
  have h1 : ∀ i, lapH i (heckeDiag p G) z = lapH i (fun z => G fun k => up p (z k)) z +
      ∑ j ∈ Finset.range p, lapH i (fun z => G fun k => down p (j : ℤ) (z k)) z := fun i => by
    have h2 := lap1_sum (Finset.range p) (φ := fun (j : ℕ) w => G fun k => down p (j : ℤ) (Function.update z i w k))
      (fun j => slice_diag (isSym_down p j) hG z i) (z i)
    exact (lap1_comb (slice_diag (isSym_up p) hG z i) h2.2 (z i)).trans (by rw [h2.1]; rfl)
  have h3 : hamH ε (heckeDiag p G) z = hamH ε (fun z => G fun k => up p (z k)) z +
      ∑ j ∈ Finset.range p, hamH ε (fun z => G fun k => down p (j : ℤ) (z k)) z := by
    simp only [hamH, h1, Finset.sum_add_distrib, heckeDiag, mul_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  rw [h3, heckeDiag, hamH_diag (isSym_up p) ε hG]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hamH_diag (isSym_down p j) ε hG z

/-! ### They act on the odd functions of the diagonal action -/

/-- `G(g z) = χ(g) G(z)` for every element of `W` acting on all the points at once. -/
def DiagOdd (G : (Fin N → ℍ) → ℂ) : Prop := ∀ (g : W) (z : Fin N → ℍ), G (fun k => g • z k) = (chi g : ℂ) * G z

variable {p}

theorem heckeDiag_S {G : (Fin N → ℍ) → ℂ} (hS : ∀ (γ : SL(2, ℤ)) (z : Fin N → ℍ), G (fun k => γ • z k) = G z)
    (z : Fin N → ℍ) : heckeDiag p G (fun k => ModularGroup.S • z k) = heckeDiag p G z := by
  have hA : G (fun k => up p (ModularGroup.S • z k)) = G fun k => down p 0 (z k) := by simp only [up_S, hS]
  have hB0 : G (fun k => down p ((0 : ℕ) : ℤ) (ModularGroup.S • z k)) = G fun k => up p (z k) := by
    simp only [Nat.cast_zero, down0_S, hS]
  have hBj : ∀ j ∈ Finset.Ico 1 p, G (fun k => down p (j : ℤ) (ModularGroup.S • z k)) =
      G fun k => down p ((jbar p j : ℕ) : ℤ) (z k) := by
    intro j hj
    obtain ⟨m, hm⟩ := dvd_jbar hj
    have h : (j : ℤ) * (jbar p j : ℤ) + 1 = p * (m : ℤ) := by exact_mod_cast hm
    simp only [← gam_smul (j : ℤ) (jbar p j : ℤ) m h, hS]
  have hsum : ∑ j ∈ Finset.Ico 1 p, G (fun k => down p (j : ℤ) (ModularGroup.S • z k)) =
      ∑ j ∈ Finset.Ico 1 p, G fun k => down p (j : ℤ) (z k) := by
    rw [Finset.sum_congr rfl hBj]
    exact Finset.sum_nbij' (jbar p) (jbar p) (fun j hj ↦ jbar_mem hj) (fun j hj ↦ jbar_mem hj)
      (fun j hj ↦ jbar_jbar hj) (fun j hj ↦ jbar_jbar hj) (fun _ _ ↦ rfl)
  have hsplit : ∀ g : ℕ → ℂ, ∑ j ∈ Finset.range p, g j = g 0 + ∑ j ∈ Finset.Ico 1 p, g j := fun g ↦ by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.out.pos]
  unfold heckeDiag
  rw [hsplit, hsplit, hA, hB0, hsum]
  simp only [Nat.cast_zero]
  ring

theorem vadd_one_eq (z : ℍ) : (1 : ℝ) +ᵥ z = ModularGroup.T • z := (modular_T_smul z).symm

theorem int_vadd_inv {G : (Fin N → ℍ) → ℂ} (hS : ∀ (γ : SL(2, ℤ)) (z : Fin N → ℍ), G (fun k => γ • z k) = G z)
    (n : ℕ) (z : Fin N → ℍ) : G (fun k => ((n : ℕ) : ℝ) +ᵥ z k) = G z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (fun k => ((n + 1 : ℕ) : ℝ) +ᵥ z k) = fun k => ModularGroup.T • (((n : ℕ) : ℝ) +ᵥ z k) := by
      funext k
      rw [← vadd_one_eq, vadd_vadd]
      congr 1
      push_cast
      ring
    rw [e, hS, ih]

theorem heckeDiag_T {G : (Fin N → ℍ) → ℂ} (hS : ∀ (γ : SL(2, ℤ)) (z : Fin N → ℍ), G (fun k => γ • z k) = G z)
    (z : Fin N → ℍ) : heckeDiag p G (fun k => ModularGroup.T • z k) = heckeDiag p G z := by
  have hup : ∀ τ : ℍ, up p (ModularGroup.T • τ) = ((p : ℕ) : ℝ) +ᵥ up p τ := fun τ => by
    rw [← vadd_one_eq]; ext; simp [coe_up, coe_vadd]; ring
  have hdown : ∀ (j : ℕ) (τ : ℍ), down p j (ModularGroup.T • τ) = down p ((j + 1 : ℕ) : ℤ) τ := fun j τ => by
    rw [← vadd_one_eq]; ext; simp [coe_down, coe_vadd]; ring
  have hlast : ∀ τ : ℍ, down p ((p : ℕ) : ℤ) τ = ModularGroup.T • down p ((0 : ℕ) : ℤ) τ := fun τ => by
    rw [← vadd_one_eq]; ext; simp [coe_down, coe_vadd]; field_simp [p_ne_zero p]; ring
  set f : ℕ → ℂ := fun j ↦ G fun k => down p (j : ℤ) (z k) with hf
  have hl : f p = f 0 := by simp only [hf, hlast, hS]
  have key : ∑ j ∈ Finset.range p, f (j + 1) = ∑ j ∈ Finset.range p, f j := by
    have h1 := Finset.sum_range_succ' f p
    have h2 := Finset.sum_range_succ f p
    linear_combination -h1 + h2 + hl
  unfold heckeDiag
  simp only [hup, hdown]
  rw [int_vadd_inv hS]
  congr 1

theorem heckeDiag_J {G : (Fin N → ℍ) → ℂ} (hS : ∀ (γ : SL(2, ℤ)) (z : Fin N → ℍ), G (fun k => γ • z k) = G z)
    (hJ : ∀ z : Fin N → ℍ, G (fun k => J • z k) = -G z) (z : Fin N → ℍ) :
    heckeDiag p G (fun k => J • z k) = -heckeDiag p G z := by
  set f : ℕ → ℂ := fun j ↦ G fun k => down p (j : ℤ) (z k) with hf
  have hlast : ∀ τ : ℍ, down p ((p : ℕ) : ℤ) τ = ModularGroup.T • down p ((0 : ℕ) : ℤ) τ := fun τ => by
    rw [← vadd_one_eq]; ext; simp [coe_down, coe_vadd]; field_simp [p_ne_zero p]; ring
  have hl : f p = f 0 := by simp only [hf, hlast, hS]
  have hd : ∀ j ∈ Finset.range p, G (fun k => down p (j : ℤ) (J • z k)) = -f (p - j) := fun j hj => by
    have hjp : j ≤ p := (Finset.mem_range.1 hj).le
    have e : ∀ τ : ℍ, down p ((p - j : ℕ) : ℤ) τ = ModularGroup.T • down p (-(j : ℤ)) τ := fun τ => by
      rw [← vadd_one_eq]; ext; simp [coe_down, coe_vadd, Nat.cast_sub hjp]; field_simp [p_ne_zero p]; ring
    simp only [hf, down_J, hJ, e, hS]
  have key : ∑ j ∈ Finset.range p, f (p - j) = ∑ j ∈ Finset.range p, f j := by
    have h1 : ∑ j ∈ Finset.range p, f (p - j) = ∑ j ∈ Finset.range p, f (j + 1) := by
      rw [← Finset.sum_range_reflect (fun j => f (j + 1))]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      congr 1
      omega
    have h2 := Finset.sum_range_succ' f p
    have h3 := Finset.sum_range_succ f p
    linear_combination h1 - h2 + h3 + hl
  unfold heckeDiag
  rw [Finset.sum_congr rfl hd, Finset.sum_neg_distrib, key]
  simp only [up_J, hJ]
  ring

/-- **The diagonal Hecke operators act on the odd functions of the diagonal action of `W`.** -/
theorem heckeDiag_odd {G : (Fin N → ℍ) → ℂ} (hG : DiagOdd G) : DiagOdd (heckeDiag p G) := by
  have hS : ∀ (γ : SL(2, ℤ)) (z : Fin N → ℍ), G (fun k => γ • z k) = G z := fun γ z => by
    obtain ⟨g, h1, h2⟩ := exists_W_SL γ
    have := hG g z
    simp only [h2, h1, Complex.ofReal_one, one_mul] at this
    exact this
  have hJ : ∀ z : Fin N → ℍ, G (fun k => J • z k) = -G z := fun z => by
    obtain ⟨g, h1, h2⟩ := exists_W_J
    have := hG g z
    simp only [h2, h1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at this
    exact this
  -- invariance under `SL₂(ℤ)` from its two generators
  have hSL : ∀ (γ : SL(2, ℤ)) (z : Fin N → ℍ), heckeDiag p G (fun k => γ • z k) = heckeDiag p G z := by
    intro γ
    let K : Subgroup SL(2, ℤ) :=
      { carrier := {γ | ∀ z : Fin N → ℍ, heckeDiag p G (fun k => γ • z k) = heckeDiag p G z}
        one_mem' := fun z => by simp only [one_smul]
        mul_mem' := fun {a b} ha hb z => by
          simp only [mul_smul]
          rw [ha fun k => b • z k, hb]
        inv_mem' := fun {a} ha z => by
          rw [← ha fun k => a⁻¹ • z k]
          simp only [smul_inv_smul] }
    have h : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤ K :=
      (Subgroup.closure_le K).2 (by rintro _ (rfl | rfl); exacts [heckeDiag_S hS, heckeDiag_T hS])
    rw [SpecialLinearGroup.SL2Z_generators] at h
    exact h (Subgroup.mem_top γ)
  intro g z
  obtain ⟨s, h | h⟩ := W_cases g
  · simp only [h.2, h.1, hSL]
    simp
  · simp only [h.2, h.1]
    rw [heckeDiag_J hS hJ fun k => s • z k, hSL]
    simp

end hecke

/-! ## 3. One point alone -/

/-- The point `3/10 + 10i` of the table. -/
def zA : ℍ := ⟨((3 / 10 : ℝ) : ℂ) + ((10 : ℝ) : ℂ) * Complex.I, mem_upper (by norm_num)⟩

theorem zA_re : zA.re = 3 / 10 := by simp [zA, UpperHalfPlane.re]

theorem zA_im : zA.im = 10 := by simp [zA, UpperHalfPlane.im]

theorem mem_tile_of {z : ℍ} (h1 : 0 < z.re) (h2 : z.re < 1 / 2) (h3 : 1 < z.im) : z ∈ tile := by
  refine ⟨h1, h2, ?_⟩
  rw [Complex.normSq_apply]
  show 1 < z.re * z.re + z.im * z.im
  nlinarith

theorem zA_mem : zA ∈ tile := mem_tile_of (by rw [zA_re]; norm_num) (by rw [zA_re]; norm_num) (by rw [zA_im]; norm_num)

/-- **The coupling is not invariant under `W` acting on one point alone.** -/
theorem coupling_moved : ∃ (g : W) (z : Fin 2 → ℍ), coupling (Function.update z 0 (g • z 0)) ≠ coupling z := by
  obtain ⟨g, -, hg⟩ := exists_W_J
  refine ⟨g, fun _ => zA, ?_⟩
  have h0 : coupling (fun _ : Fin 2 => zA) = 0 := by simp [coupling, gap]
  rw [h0]
  refine ne_of_gt (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, ?_⟩)
  have h1 : g • zA ≠ zA := fun h => by
    have := congrArg UpperHalfPlane.re h
    rw [hg, J_re, zA_re] at this
    norm_num at this
  have h2 : (finRotate 2) 0 = 1 := by decide
  have h3 : 0 < dist (g • zA) zA := dist_pos.2 h1
  simp only [gap, h2, Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  positivity

open Classical in
/-- The representative in the table of a point of `ℍ` (the point itself if it lies on an image of a wall). -/
def foldT (z : ℍ) : ℍ := if h : ∃ g : W, g • z ∈ tile then Classical.choose h • z else z

theorem foldT_of_mem {z : ℍ} {g : W} (h : g • z ∈ tile) : foldT z = g • z := by
  have he : ∃ g : W, g • z ∈ tile := ⟨g, h⟩
  have hc : Classical.choose he • z ∈ tile := Classical.choose_spec he
  have h1 : g * (Classical.choose he)⁻¹ = 1 := by
    refine eq_one_of_mem_tile hc ?_
    rw [smul_smul, inv_mul_cancel_right]
    exact h
  rw [foldT, dif_pos he, mul_inv_eq_one.1 h1]

/-- **The coupling of `L²` of the table, as a function on the half planes**: the coupling of the representatives in the
table, invariant under `W` at each point. -/
def couplingW (z : Fin N → ℍ) : ℝ := coupling fun k => foldT (z k)

/-- The Hecke operator `T_p` of the tree acting on the point `i` alone. -/
def heckeH (i : Fin N) (p : ℕ) [Fact p.Prime] (G : (Fin N → ℍ) → ℂ) (z : Fin N → ℍ) : ℂ :=
  heckeOp p (fun w => G (Function.update z i w)) (z i)

/-- Odd in each point separately: the functions of the state space of `N` points on the table, extended to `ℍᴺ`. -/
def OddEach (G : (Fin N → ℍ) → ℂ) : Prop := ∀ (i : Fin N) (z : Fin N → ℍ), RH.BilliardBound.Odd fun w => G (Function.update z i w)

/-- **The Hecke operator at one point does not commute with the coupling**, already for two points and `p = 2`: there is a
function, odd in each point, at which the two orders give different values. -/
theorem heckeH_not_comm : ∃ (G : (Fin 2 → ℍ) → ℂ) (z : Fin 2 → ℍ), OddEach G ∧
    heckeH 0 2 (fun z => (couplingW z : ℂ) * G z) z ≠ (couplingW z : ℂ) * heckeH 0 2 G z := by
  classical
  -- the image `z/2` lies in the table; `2z` and `(z + 1)/2` are carried into it with different heights or abscissas
  have hdr : ∀ j : ℤ, (down 2 j zA).re = (3 / 10 + j) / 2 := fun j => by
    have h := congrArg Complex.re (coe_down 2 j zA)
    have e : ((zA : ℂ) + j) / ((2 : ℕ) : ℂ) = (((zA.re + j) / 2 : ℝ) : ℂ) + ((zA.im / 2 : ℝ) : ℂ) * Complex.I := by
      rw [← coe_xy zA]; push_cast; ring
    rw [e] at h
    simpa [zA_re] using h
  have hdi : ∀ j : ℤ, (down 2 j zA).im = 5 := fun j => by
    have h := congrArg Complex.im (coe_down 2 j zA)
    have e : ((zA : ℂ) + j) / ((2 : ℕ) : ℂ) = (((zA.re + j) / 2 : ℝ) : ℂ) + ((zA.im / 2 : ℝ) : ℂ) * Complex.I := by
      rw [← coe_xy zA]; push_cast; ring
    rw [e] at h
    have h' : (down 2 j zA).im = zA.im / 2 := by simpa using h
    rw [h', zA_im]; norm_num
  have hur : (up 2 zA).re = 6 / 10 := by
    have h := congrArg Complex.re (coe_up 2 zA)
    have h' : (up 2 zA).re = 2 * zA.re := by simpa using h
    rw [h', zA_re]; norm_num
  have hui : (up 2 zA).im = 20 := by
    have h := congrArg Complex.im (coe_up 2 zA)
    have h' : (up 2 zA).im = 2 * zA.im := by simpa using h
    rw [h', zA_im]; norm_num
  set q : ℍ := down 2 0 zA with hq
  have hqm : q ∈ tile := mem_tile_of (by rw [hdr]; norm_num) (by rw [hdr]; norm_num) (by rw [hdi]; norm_num)
  -- `z ↦ 1 − z̄` as an element of `W`
  obtain ⟨gJ, hJ1, hJ2⟩ := exists_W_J
  obtain ⟨gT, hT1, hT2⟩ := exists_W_SL ModularGroup.T
  have hr : ∀ w : ℍ, ((gT * gJ) • w).re = 1 - w.re ∧ ((gT * gJ) • w).im = w.im := fun w => by
    rw [mul_smul, hT2, hJ2, ← vadd_one_eq, vadd_re, vadd_im, J_re, J_im]
    exact ⟨by ring, rfl⟩
  let fq : ℍ → ℂ := ext fun w => if w = q then 1 else 0
  let fz : ℍ → ℂ := ext fun w => if w = zA then 1 else 0
  have hfq : fq q = 1 := by simp only [fq]; rw [ext_of_mem_tile hqm, if_pos rfl]
  have hfz : fz zA = 1 := by simp only [fz]; rw [ext_of_mem_tile zA_mem, if_pos rfl]
  have hzero : ∀ w : ℍ, 1 / 2 < w.re → w.re < 1 → 1 < w.im → (1 - w.re, w.im) ≠ (q.re, q.im) → fq w = 0 := by
    intro w h1 h2 h3 h4
    have hm : (gT * gJ) • w ∈ tile :=
      mem_tile_of (by rw [(hr w).1]; linarith) (by rw [(hr w).1]; linarith) (by rw [(hr w).2]; exact h3)
    simp only [fq]
    rw [ext_of_mem hm, if_neg, mul_zero]
    intro h
    refine h4 ?_
    rw [← h, (hr w).1, (hr w).2]
  have hup0 : fq (up 2 zA) = 0 := hzero _ (by rw [hur]; norm_num) (by rw [hur]; norm_num) (by rw [hui]; norm_num) (by
    rw [hur, hui, hdr, hdi]; norm_num)
  have hd1 : fq (down 2 1 zA) = 0 := hzero _ (by rw [hdr]; norm_num) (by rw [hdr]; norm_num) (by rw [hdi]; norm_num) (by
    rw [hdr, hdi, hdr, hdi]; norm_num)
  refine ⟨fun z => fq (z 0) * fz (z 1), fun _ => zA, ?_, ?_⟩
  · intro i z g w
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [show fq (g • w) = (chi g : ℂ) * fq w from ext_odd _ g w]
      ring
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      rw [show fz (g • w) = (chi g : ℂ) * fz w from ext_odd _ g w]
      ring
  · have h1 : (1 : Fin 2) ≠ 0 := by decide
    have hz0 : couplingW (fun _ : Fin 2 => zA) = 0 := by simp [couplingW, coupling, gap]
    have hL : heckeH 0 2 (fun z : Fin 2 → ℍ => (couplingW z : ℂ) * (fq (z 0) * fz (z 1))) (fun _ => zA) =
        (couplingW (Function.update (fun _ : Fin 2 => zA) 0 q) : ℂ) := by
      simp only [heckeH, heckeOp, Function.update_self, Function.update_of_ne h1, hfz, mul_one]
      rw [hup0, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, Nat.cast_one]
      rw [hd1, ← hq, hfq]
      ring
    rw [hL, hz0]
    simp only [Complex.ofReal_zero, zero_mul]
    rw [Complex.ofReal_ne_zero]
    refine ne_of_gt (show 0 < ∑ i : Fin 2, gap i (fun k => foldT (Function.update (fun _ : Fin 2 => zA) 0 q k)) ^ 2 from
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, ?_⟩)
    have h2 : (finRotate 2) 0 = 1 := by decide
    have k : ∀ w ∈ tile, foldT w = w := fun w hw => by
      have := foldT_of_mem (z := w) (g := 1) (by rwa [one_smul])
      rwa [one_smul] at this
    simp only [gap, h2, Function.update_self, Function.update_of_ne h1]
    rw [k q hqm, k zA zA_mem]
    have h3 : q ≠ zA := fun h => by
      have := congrArg UpperHalfPlane.im h
      rw [hdi, zA_im] at this
      norm_num at this
    have h4 : 0 < dist q zA := dist_pos.2 h3
    positivity

end RH.GravityLaw.ManyPoints
