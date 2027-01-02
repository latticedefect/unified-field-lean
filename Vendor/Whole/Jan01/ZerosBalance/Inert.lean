import Vendor.Whole.Dec23.FltInputs.Applied
import Vendor.Nov06.MaximalLam1
import Theorems.Thm_RH_MaximalLam1_isMaximalOrder_Lam1
import Theorems.Thm_RH_Thesis_Ricci_CMOrders_mem_Lam1

/-!
# `End(E₁₇₂₈) ≅ Lam1 m` at every inert prime `p = 4m + 3`

Tom, 2027-01-02: "close the open items" (item 3a of `dag/plans/2027-01-02_balance_open_items_todo.md`). At `11` the curve
`j = 1728` was matched to the class of `O = Lam1 2` by the Brandt diagonal at `2` (join 973); at a general `p` the
diagonal does not single it out. Here the curve's own endomorphisms do: for every prime `p = 4m + 3 ≥ 7` and every elliptic
curve with `j = 1728` over an algebraically closed field algebraic over `𝔽_p`, the endomorphism ring is `Lam1 m`.

* **the inputs, all in the tree**: Deuring's matching of the endomorphism ring with a maximal order, with no FLT hypothesis
  (`RH.FltInputs.OggShtuka.deuringEnd_of_flt`); the quarter turn `ι` and Frobenius `π` of `y² = x³ − x` with `ι² = −1`,
  `π² = −p`, `πι = −ιπ` (`RH.FltInputs.OggShtuka.schwarzschild_quaternion_algClosed`); the rational isomorphism of two
  curves with the same `j` (`RH.OggShtuka.exists_rational_iso_of_j_eq`) and conjugation along it
  (`conj_mem_rationalEndSubring`); supersingularity of `y² = x³ − x` (`schCurve_supersingular`);
* **the quaternion step** (`classify`): a maximal order of `ℍ(−1, −p)` containing `i` and `j` is `Lam1 m` or its image
  under `σ : i ↦ i, j ↦ k`. Its elements are `½(A + Bi + Cj + Dk)` with `A² + B² + pC² + pD² ≡ 0 (mod 4)`, so their
  parities are those of `Lam1` or those of `σ Lam1`; one element outside `Lam1` puts `(1 + k)/2` in the order;
* **the automorphism** `ψ : i ↦ θ(ι), j ↦ θ(π)` (`QuaternionAlgebra.Basis.liftHom`, bijective since the algebra is
  definite) carries the curve's order to one containing `i`, `j`; **`end_eq_Lam1`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ZerosBalance.Inert

open scoped Quaternion
open QuaternionAlgebra RH.Thesis.Ricci.CMOrders

variable (m : ℤ)

/-! ## 1. Lattices carried by an automorphism -/

/-- The image `e(Λ)` of a lattice under an algebra automorphism. -/
def mapE (e : BB m ≃ₐ[ℚ] BB m) (Λ : Submodule ℤ (BB m)) : Submodule ℤ (BB m) :=
  Λ.comap e.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap

variable {m}

theorem mem_mapE {e : BB m ≃ₐ[ℚ] BB m} {Λ : Submodule ℤ (BB m)} {y : BB m} :
    y ∈ mapE m e Λ ↔ e.symm y ∈ Λ := Iff.rfl

theorem mapE_eq_map (e : BB m ≃ₐ[ℚ] BB m) (Λ : Submodule ℤ (BB m)) :
    mapE m e Λ = Λ.map e.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap := by
  ext y
  rw [mem_mapE, Submodule.mem_map]
  constructor
  · intro hy
    exact ⟨e.symm y, hy, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    simpa using hz

/-- An algebra automorphism carries orders to orders. -/
theorem isOrder_mapE (e : BB m ≃ₐ[ℚ] BB m) {Λ : Submodule ℤ (BB m)} (h : IsOrder Λ) : IsOrder (mapE m e Λ) where
  one_mem := by rw [mem_mapE, map_one]; exact h.one_mem
  mul_mem := fun x y hx hy => by rw [mem_mapE, map_mul]; exact h.mul_mem hx hy
  spanTop := by
    rw [eq_top_iff]
    intro y _
    have hy : e.symm y ∈ Submodule.span ℚ (Λ : Set (BB m)) := by rw [h.spanTop]; trivial
    have hmap := Submodule.mem_map_of_mem (f := e.toLinearMap) hy
    rw [Submodule.map_span] at hmap
    have : e.toLinearMap (e.symm y) ∈ Submodule.span ℚ (mapE m e Λ : Set (BB m)) := by
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨z, hz, rfl⟩
      show e.symm (e.toLinearMap z) ∈ Λ
      simpa using hz
    simpa using this
  fg := by rw [mapE_eq_map]; exact h.fg.map _

/-- An algebra automorphism carries maximal orders to maximal orders. -/
theorem isMaximalOrder_mapE (e : BB m ≃ₐ[ℚ] BB m) {Λ : Submodule ℤ (BB m)} (h : IsMaximalOrder Λ) :
    IsMaximalOrder (mapE m e Λ) := by
  refine ⟨isOrder_mapE e h.1, fun Λ' hΛ' hle => ?_⟩
  have h1 : Λ ≤ mapE m e.symm Λ' := by
    intro x hx
    rw [mem_mapE, AlgEquiv.symm_symm]
    exact hle (by rw [mem_mapE, AlgEquiv.symm_apply_apply]; exact hx)
  have h2 := h.2 _ (isOrder_mapE e.symm hΛ') h1
  ext y
  rw [mem_mapE, ← h2, mem_mapE, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]

/-! ## 2. Algebra maps of the definite algebra are automorphisms -/

variable (m)

theorem mul_star_eq (x : BB m) : x * star x =
    algebraMap ℚ (BB m) (x.re ^ 2 + x.imI ^ 2 + (4 * m + 3) * x.imJ ^ 2 + (4 * m + 3) * x.imK ^ 2) := by
  rw [RH.MaximalLam1.algebraMap_eq_mk_vendored]
  ext <;> simp <;> ring

theorem algHom_injective (hm : (0 : ℚ) < 4 * m + 3) (f : BB m →ₐ[ℚ] BB m) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := congrArg f (mul_star_eq m x)
  rw [map_mul, hx, zero_mul, AlgHom.commutes] at h
  have hn : x.re ^ 2 + x.imI ^ 2 + (4 * m + 3) * x.imJ ^ 2 + (4 * m + 3) * x.imK ^ 2 = 0 := by
    have := congrArg QuaternionAlgebra.re h
    rw [RH.MaximalLam1.algebraMap_eq_mk_vendored] at this
    simpa using this.symm
  have hJ := mul_nonneg hm.le (sq_nonneg x.imJ)
  have hK := mul_nonneg hm.le (sq_nonneg x.imK)
  have h0 : x.re ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI]
  have h1 : x.imI ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI]
  have h2 : (4 * (m : ℚ) + 3) * x.imJ ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI]
  have h3 : (4 * (m : ℚ) + 3) * x.imK ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI]
  have e0 : x.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp h0
  have e1 : x.imI = 0 := pow_eq_zero_iff two_ne_zero |>.mp h1
  have e2 : x.imJ = 0 := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h2).resolve_left hm.ne')
  have e3 : x.imK = 0 := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h3).resolve_left hm.ne')
  ext <;> simp [e0, e1, e2, e3]

/-- An algebra endomorphism of `ℍ(−1, −(4m + 3))` as an automorphism. -/
def equivOf (hm : (0 : ℚ) < 4 * m + 3) (f : BB m →ₐ[ℚ] BB m) : BB m ≃ₐ[ℚ] BB m :=
  AlgEquiv.ofBijective f (show Function.Bijective f from ⟨algHom_injective m hm f, by
    have hi : Function.Injective f.toLinearMap := algHom_injective m hm f
    exact LinearMap.injective_iff_surjective.mp hi⟩)

theorem equivOf_apply (hm : (0 : ℚ) < 4 * m + 3) (f : BB m →ₐ[ℚ] BB m) (x : BB m) : equivOf m hm f x = f x := by
  rw [equivOf, AlgEquiv.coe_ofBijective]

/-! ## 3. The two maximal orders containing `ℤ⟨1, i, j, k⟩` -/

def qj : BB m := ⟨0, 0, 1, 0⟩
def qk : BB m := ⟨0, 0, 0, 1⟩
def g2 : BB m := ⟨1 / 2, 0, 0, 1 / 2⟩
def g3 : BB m := ⟨0, 1 / 2, 1 / 2, 0⟩

/-- `i ↦ i`, `j ↦ k`. -/
def sigmaBasis : QuaternionAlgebra.Basis (BB m) (-1 : ℚ) 0 (-(4 * (m : ℚ) + 3)) where
  i := f1 m
  j := qk m
  k := f1 m * qk m
  i_mul_i := by ext <;> simp [f1]
  j_mul_j := by ext <;> simp [qk]
  i_mul_j := rfl
  j_mul_i := by ext <;> simp [f1, qk]

/-- The automorphism `σ : i ↦ i, j ↦ k` (conjugation by `1 + i`). -/
def sigma (hm : (0 : ℚ) < 4 * m + 3) : BB m ≃ₐ[ℚ] BB m := equivOf m hm (sigmaBasis m).liftHom

theorem sigma_apply (hm : (0 : ℚ) < 4 * m + 3) (x : BB m) :
    sigma m hm x = algebraMap ℚ (BB m) x.re + x.imI • f1 m + x.imJ • qk m + x.imK • (f1 m * qk m) := by
  rw [sigma, equivOf_apply, QuaternionAlgebra.Basis.liftHom_apply]; rfl

theorem sigma_f0 (hm : (0 : ℚ) < 4 * m + 3) : sigma m hm (f0 m) = 1 := by
  rw [sigma_apply, RH.MaximalLam1.algebraMap_eq_mk_vendored]; ext <;> simp [f0, f1, qk]

theorem sigma_f1 (hm : (0 : ℚ) < 4 * m + 3) : sigma m hm (f1 m) = f1 m := by
  rw [sigma_apply, RH.MaximalLam1.algebraMap_eq_mk_vendored]; ext <;> simp [f1, qk]

theorem sigma_f2 (hm : (0 : ℚ) < 4 * m + 3) : sigma m hm (f2 m) = g2 m := by
  rw [sigma_apply, RH.MaximalLam1.algebraMap_eq_mk_vendored]; ext <;> simp [f1, f2, qk, g2]

theorem sigma_f3 (hm : (0 : ℚ) < 4 * m + 3) : sigma m hm (f3 m) = f1 m * g2 m := by
  rw [sigma_apply, RH.MaximalLam1.algebraMap_eq_mk_vendored]; ext <;> simp [f1, f3, qk, g2]

theorem f1_mul_qj : f1 m * qj m = qk m := by ext <;> simp [f1, qj, qk]

theorem g2_eq : g2 m = f1 m * g3 m + 1 := by ext <;> simp [f1, g2, g3] <;> norm_num

variable {m}

/-- The decidable equality of `ZMod 4` by its own computation (a classical instance in the import cone otherwise wins). -/
local instance (priority := 100000) zmod4DecEq : DecidableEq (ZMod 4) := instDecidableEqFin 4

theorem int_mem {O : Submodule ℤ (BB m)} (hO : IsOrder O) (hi : f1 m ∈ O) (hj : qj m ∈ O) (a b c d : ℤ) :
    (⟨a, b, c, d⟩ : BB m) ∈ O := by
  have hk : qk m ∈ O := f1_mul_qj m ▸ hO.mul_mem hi hj
  have e : (⟨a, b, c, d⟩ : BB m) = a • (1 : BB m) + b • f1 m + c • qj m + d • qk m := by
    ext <;> simp [f1, qj, qk]
  rw [e]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ hO.one_mem) (Submodule.smul_mem _ _ hi))
    (Submodule.smul_mem _ _ hj)) (Submodule.smul_mem _ _ hk)

/-- The parities of `½(A + Bi + Cj + Dk)` with `A² + B² + 3C² + 3D² ≡ 0 (mod 4)`: those of `Lam1`, or `(1 + k)/2`,
or `(i + j)/2`. -/
theorem parity_cases : ∀ a b c d : ZMod 4, a ^ 2 + b ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 = 0 →
    ((a - c = 0 ∨ a - c = 2) ∧ (b - d = 0 ∨ b - d = 2)) ∨
    ((a - 1 = 0 ∨ a - 1 = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) ∧ (d - 1 = 0 ∨ d - 1 = 2)) ∨
    ((a = 0 ∨ a = 2) ∧ (b - 1 = 0 ∨ b - 1 = 2) ∧ (c - 1 = 0 ∨ c - 1 = 2) ∧ (d = 0 ∨ d = 2)) := by decide

theorem parity_split (p : ℕ) (hp3 : p % 4 = 3) (A B C D n : ℤ)
    (h : A ^ 2 + B ^ 2 + p * C ^ 2 + p * D ^ 2 = 4 * n) :
    (2 ∣ A - C ∧ 2 ∣ B - D) ∨ (2 ∣ A - 1 ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ D - 1) ∨
      (2 ∣ A ∧ 2 ∣ B - 1 ∧ 2 ∣ C - 1 ∧ 2 ∣ D) := by
  have hp4 : ((p : ℕ) : ZMod 4) = 3 := by
    have : ((p : ℕ) : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
    rw [hp3] at this; rw [this]; rfl
  have Z := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at Z
  rw [hp4, show (4 : ZMod 4) = 0 by decide, zero_mul] at Z
  have two := fun (x : ℤ) (hx : (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2) =>
    RH.MaximalLam1.two_dvd_of_zmod4_vendored (x := x) hx
  rcases parity_cases _ _ _ _ Z with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨two _ (by push_cast; exact h1), two _ (by push_cast; exact h2)⟩
  · exact Or.inr (Or.inl ⟨two _ (by push_cast; exact h1), two _ h2, two _ h3, two _ (by push_cast; exact h4)⟩)
  · exact Or.inr (Or.inr ⟨two _ h1, two _ (by push_cast; exact h2), two _ (by push_cast; exact h3), two _ h4⟩)

/-- The arithmetic of an element of an order containing `ℤ⟨1, i, j, k⟩`: twice its coordinates are integers `A, B, C, D`
with `A² + B² + pC² + pD² = 4 nrd`. -/
theorem half_coords (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (q0 q1 q2 q3 : ℚ) (t0 t1 u w n : ℤ)
    (h0 : 2 * q0 = t0) (h1 : 2 * q1 = t1) (h2 : 2 * p * q2 = u) (h3 : 2 * p * q3 = w)
    (hn : q0 ^ 2 + q1 ^ 2 + p * q2 ^ 2 + p * q3 ^ 2 = n) :
    ∃ c d : ℤ, 2 * q2 = c ∧ 2 * q3 = d ∧ t0 ^ 2 + t1 ^ 2 + p * c ^ 2 + p * d ^ 2 = 4 * n := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq0 : q0 = t0 / 2 := by linarith
  have hq1 : q1 = t1 / 2 := by linarith
  have hE : ((p : ℤ) * (t0 ^ 2 + t1 ^ 2) + u ^ 2 + w ^ 2 : ℤ) = 4 * p * n := by
    have hq2 : q2 = u / (2 * p) := by rw [← h2]; field_simp
    have hq3 : q3 = w / (2 * p) := by rw [← h3]; field_simp
    rw [hq0, hq1, hq2, hq3] at hn
    have : (((p : ℤ) * (t0 ^ 2 + t1 ^ 2) + u ^ 2 + w ^ 2 : ℤ) : ℚ) = ((4 * p * n : ℤ) : ℚ) := by
      push_cast; rw [← hn]; field_simp; ring
    exact_mod_cast this
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ :=
    RH.MaximalLam1.dvd_of_sq_add_sq_vendored p hp3 u w ⟨4 * n - t0 ^ 2 - t1 ^ 2, by linarith⟩
  have hc' : (u : ℚ) = p * c := by exact_mod_cast hc
  have hd' : (w : ℚ) = p * d := by exact_mod_cast hd
  have hq2 : 2 * q2 = c := mul_left_cancel₀ hp0 (by linear_combination h2 + hc')
  have hq3 : 2 * q3 = d := mul_left_cancel₀ hp0 (by linear_combination h3 + hd')
  refine ⟨c, d, hq2, hq3, ?_⟩
  have hq2' : q2 = c / 2 := by linarith
  have hq3' : q3 = d / 2 := by linarith
  rw [hq0, hq1, hq2', hq3'] at hn
  have : ((t0 ^ 2 + t1 ^ 2 + p * c ^ 2 + p * d ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
    push_cast; linear_combination 4 * hn
  exact_mod_cast this

/-- **A maximal order of `ℍ(−1, −p)` containing `i` and `j` is `Lam1 m` or `σ(Lam1 m)`**, `p = 4m + 3`. -/
theorem classify (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3) (hm : (0 : ℚ) < 4 * m + 3)
    (O : Submodule ℤ (BB m)) (hO : IsMaximalOrder O) (hi : f1 m ∈ O) (hj : qj m ∈ O) :
    O = Lam1 m ∨ O = mapE m (sigma m hm) (Lam1 m) := by
  have hP : (4 * (m : ℚ) + 3) = p := by exact_mod_cast hpm.symm
  have hp3 : p % 4 = 3 := by omega
  have hmax1 : IsMaximalOrder (Lam1 m) := RH.MaximalLam1.isMaximalOrder_Lam1 (m := m) p hpm
  by_cases hall : O ≤ Lam1 m
  · exact Or.inl (hO.2 _ hmax1.1 hall).symm
  right
  obtain ⟨x, hx, hxL⟩ := SetLike.not_le_iff_exists.mp hall
  have hk : qk m ∈ O := f1_mul_qj m ▸ hO.1.mul_mem hi hj
  have hint : ∀ y ∈ O, (∃ n : ℤ, 2 * y.re = n) ∧ ∃ n : ℤ, RH.MaximalLam1.nrd m y = n := fun y hy =>
    RH.MaximalLam1.trd_nrd_int_vendored m y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hO.1 hy)
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hO.1.mul_mem hx hi)
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hO.1.mul_mem hx hj)
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hO.1.mul_mem hx hk)
  simp [f1, qj, qk] at ht1 ht2 ht3
  simp only [RH.MaximalLam1.nrd] at hn
  have h1' : 2 * x.imI = ((-t1 : ℤ) : ℚ) := by push_cast; linear_combination -ht1
  obtain ⟨c, d, hc, hd, hQ⟩ := half_coords p hp3 x.re x.imI x.imJ x.imK t0 (-t1) (-t2) (-t3) n ht0 h1'
    (by push_cast; linear_combination -ht2 - 2 * x.imJ * hP)
    (by push_cast; linear_combination -ht3 - 2 * x.imK * hP)
    (by linear_combination hn - (x.imJ ^ 2 + x.imK ^ 2) * hP)
  push_cast at h1'
  -- `(1 + k)/2` is in `O`
  have hg2 : g2 m ∈ O := by
    rcases parity_split p hp3 t0 (-t1) c d n hQ with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩ |
        ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩
    · have ha' : (t0 : ℚ) - c = 2 * a := by exact_mod_cast ha
      have hb' : -(t1 : ℚ) - d = 2 * b := by exact_mod_cast hb
      exact absurd (mem_Lam1.2 ⟨a, b, c, d, by ext <;> simp [f0, f1, f2, f3] <;> linarith⟩) hxL
    · have ha' : (t0 : ℚ) - 1 = 2 * a := by exact_mod_cast ha
      have hb' : -(t1 : ℚ) = 2 * b := by exact_mod_cast hb
      have hc'' : (c : ℚ) = 2 * c' := by exact_mod_cast hc'
      have hd'' : (d : ℚ) - 1 = 2 * d' := by exact_mod_cast hd'
      have e : g2 m = x - ⟨a, b, c', d'⟩ := by ext <;> simp [g2] <;> linarith
      rw [e]; exact sub_mem hx (int_mem hO.1 hi hj a b c' d')
    · have ha' : (t0 : ℚ) = 2 * a := by exact_mod_cast ha
      have hb' : -(t1 : ℚ) - 1 = 2 * b := by exact_mod_cast hb
      have hc'' : (c : ℚ) - 1 = 2 * c' := by exact_mod_cast hc'
      have hd'' : (d : ℚ) = 2 * d' := by exact_mod_cast hd'
      have e : g3 m = x - ⟨a, b, c', d'⟩ := by ext <;> simp [g3] <;> linarith
      have hg3 : g3 m ∈ O := by rw [e]; exact sub_mem hx (int_mem hO.1 hi hj a b c' d')
      rw [g2_eq]; exact add_mem (hO.1.mul_mem hi hg3) hO.1.one_mem
  -- so `σ(Lam1 m) ≤ O`, and both are maximal
  have hLam : Lam1 m ≤ mapE m (sigma m hm).symm O := by
    rw [Lam1, Submodule.span_le]
    rintro w (rfl | rfl | rfl | rfl)
    all_goals rw [SetLike.mem_coe, mem_mapE, AlgEquiv.symm_symm]
    · rw [sigma_f0]; exact hO.1.one_mem
    · rw [sigma_f1]; exact hi
    · rw [sigma_f2]; exact hg2
    · rw [sigma_f3]; exact hO.1.mul_mem hi hg2
  have hle : mapE m (sigma m hm) (Lam1 m) ≤ O := by
    intro y hy
    rw [mem_mapE] at hy
    have := hLam hy
    rwa [mem_mapE, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at this
  exact (isMaximalOrder_mapE (sigma m hm) hmax1).2 O hO.1 hle

/-! ## 4. The curve -/

theorem j_of {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] {c : K} (h : W.c₄ ^ 3 = c * W.Δ) :
    W.j = c := by
  have hΔ : W.Δ ≠ 0 := by rw [← WeierstrassCurve.coe_Δ']; exact W.Δ'.ne_zero
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', h, mul_comm c, ← mul_assoc,
    inv_mul_cancel₀ hΔ, one_mul]

theorem sch_j {K : Type} [Field K] [(RH.OggShtuka.schCurve K).IsElliptic] : (RH.OggShtuka.schCurve K).j = 1728 :=
  j_of _ (by simp [RH.OggShtuka.schCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num)

section Curve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- Conjugation `f ↦ μ⁻¹ ∘ f ∘ μ` along a rational isomorphism `μ : W ≅ X₀`, as a ring map of endomorphism rings. -/
def cE (W X₀ : WeierstrassCurve κ) (μ : (W.baseChange κ).toAffine.Point ≃+ (X₀.baseChange κ).toAffine.Point)
    (hμ : μ.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ W X₀)
    (hμs : μ.symm.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ X₀ W) :
    ↥(WeierstrassCurve.rationalEndSubring κ X₀) →+* ↥(WeierstrassCurve.rationalEndSubring κ W) where
  toFun f := ⟨RH.OggShtuka.conjEnd W X₀ μ f, RH.OggShtuka.conj_mem_rationalEndSubring W X₀ μ hμ hμs f.2⟩
  map_one' := Subtype.ext (AddMonoidHom.ext fun P => μ.symm_apply_apply P)
  map_mul' f g := Subtype.ext (AddMonoidHom.ext fun P => by
    show μ.symm ((f : AddMonoid.End (X₀.baseChange κ).toAffine.Point)
        ((g : AddMonoid.End (X₀.baseChange κ).toAffine.Point) (μ P))) =
      μ.symm ((f : AddMonoid.End (X₀.baseChange κ).toAffine.Point)
        (μ (μ.symm ((g : AddMonoid.End (X₀.baseChange κ).toAffine.Point) (μ P)))))
    rw [AddEquiv.apply_symm_apply])
  map_zero' := Subtype.ext (AddMonoidHom.ext fun _ => map_zero μ.symm)
  map_add' f g := Subtype.ext (AddMonoidHom.ext fun _ => map_add μ.symm _ _)

end Curve

/-- An injective ring map onto `Λ`, followed by an automorphism carrying `Λ` to `Lam1 m`, is an injective ring map onto
`Lam1 m`. -/
theorem range_of_equiv {R : Type*} [Ring R] (θ : R →+* BB m) (hθ : Function.Injective θ) (Λ : Submodule ℤ (BB m))
    (hθΛ : Set.range θ = (Λ : Set (BB m))) (τ : BB m ≃ₐ[ℚ] BB m) (hτ : ∀ y, y ∈ Lam1 m ↔ τ.symm y ∈ Λ) :
    ∃ θ' : R →+* BB m, Function.Injective θ' ∧ Set.range θ' = (Lam1 m : Set (BB m)) := by
  refine ⟨(τ : BB m →+* BB m).comp θ, fun a b h => hθ (τ.injective h), ?_⟩
  ext y
  simp only [Set.mem_range, RingHom.coe_comp, Function.comp_apply, SetLike.mem_coe]
  rw [hτ]
  constructor
  · rintro ⟨f, rfl⟩
    have : θ f ∈ (Λ : Set (BB m)) := hθΛ ▸ ⟨f, rfl⟩
    simpa using this
  · intro hy
    have : τ.symm y ∈ Set.range θ := by rw [hθΛ]; exact hy
    obtain ⟨f, hf⟩ := this
    exact ⟨f, by simp [hf]⟩

/-- **`End(E) ≅ Lam1 m` for every elliptic curve with `j = 1728` at every prime `p = 4m + 3 ≥ 7`**, over an
algebraically closed field algebraic over `𝔽_p`: there is an injective ring map from its endomorphisms to `ℍ(−1, −p)`
with image exactly `Lam1 m = ⟨1, i, (1 + j)/2, (i + k)/2⟩`. -/
theorem end_eq_Lam1 (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3) (hp5 : 5 ≤ p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (W : WeierstrassCurve κ) [W.IsElliptic] (hW : W.j = 1728) :
    ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ W) →+* BB m,
      Function.Injective θ ∧ Set.range θ = (Lam1 m : Set (BB m)) := by
  classical
  have hp : p.Prime := Fact.out
  have hp4 : p % 4 = 3 := by omega
  have hP : (4 * (m : ℚ) + 3) = p := by exact_mod_cast hpm.symm
  have hm : (0 : ℚ) < 4 * m + 3 := by rw [hP]; exact_mod_cast hp.pos
  haveI : (RH.OggShtuka.schCurve κ).IsElliptic := RH.OggShtuka.schCurve_isElliptic (κ := κ) (p := p) (by omega)
  have hj : W.j = (RH.OggShtuka.schCurve κ).j := by rw [hW, sch_j]
  have hss := RH.OggShtuka.noTorsion_of_j_eq W _ hj (RH.OggShtuka.schCurve_supersingular (p := p) (κ := κ) hp4)
  have hdef := RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family p hp hp4
  rw [← hP] at hdef
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ :=
    RH.FltInputs.OggShtuka.deuringEnd_of_flt p κ (-1) (-(4 * (m : ℚ) + 3)) hdef W hss
  obtain ⟨ι, π, hιι, hππ, hπι⟩ := RH.FltInputs.OggShtuka.schwarzschild_quaternion_algClosed p hp4 hp5 κ
  obtain ⟨μ, hμ, hμs⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq W (RH.OggShtuka.schCurve κ) hj
  let c := cE W (RH.OggShtuka.schCurve κ) μ hμ hμs
  have huu : θ (c ι) * θ (c ι) = -1 := by
    have := congrArg (fun z => θ (c z)) hιι; simpa [map_mul] using this
  have hvv : θ (c π) * θ (c π) = -(p : BB m) := by
    have := congrArg (fun z => θ (c z)) hππ; simpa [map_mul] using this
  have hvu : θ (c π) * θ (c ι) = -(θ (c ι) * θ (c π)) := by
    have := congrArg (fun z => θ (c z)) hπι; simpa [map_mul] using this
  -- the automorphism `i ↦ θ(ι)`, `j ↦ θ(π)`
  let b : QuaternionAlgebra.Basis (BB m) (-1 : ℚ) 0 (-(4 * (m : ℚ) + 3)) :=
    { i := θ (c ι)
      j := θ (c π)
      k := θ (c ι) * θ (c π)
      i_mul_i := by rw [huu]; simp
      j_mul_j := by rw [hvv]; ext <;> simp <;> linarith
      i_mul_j := rfl
      j_mul_i := by rw [hvu]; simp }
  let ψ := equivOf m hm b.liftHom
  have hψi : ψ (f1 m) = θ (c ι) := by
    rw [equivOf_apply, QuaternionAlgebra.Basis.liftHom_apply]; simp [QuaternionAlgebra.Basis.lift, f1, b]
  have hψj : ψ (qj m) = θ (c π) := by
    rw [equivOf_apply, QuaternionAlgebra.Basis.liftHom_apply]; simp [QuaternionAlgebra.Basis.lift, qj, b]
  have hmemΛ : ∀ f, θ f ∈ Λ := fun f => by rw [← SetLike.mem_coe, ← hθΛ]; exact ⟨f, rfl⟩
  have hi : f1 m ∈ mapE m ψ.symm Λ := by rw [mem_mapE, AlgEquiv.symm_symm, hψi]; exact hmemΛ _
  have hj' : qj m ∈ mapE m ψ.symm Λ := by rw [mem_mapE, AlgEquiv.symm_symm, hψj]; exact hmemΛ _
  rcases classify p hpm hm _ (isMaximalOrder_mapE ψ.symm hΛ) hi hj' with h | h
  · refine range_of_equiv θ hθ Λ hθΛ ψ.symm fun y => ?_
    rw [← h]; rfl
  · refine range_of_equiv θ hθ Λ hθΛ (ψ.symm.trans (sigma m hm).symm) fun y => ?_
    rw [show (y ∈ Lam1 m) ↔ sigma m hm y ∈ mapE m (sigma m hm) (Lam1 m) by
      rw [mem_mapE, AlgEquiv.symm_apply_apply], ← h, mem_mapE]
    simp [AlgEquiv.symm_trans_apply]

end RH.ZerosBalance.Inert
