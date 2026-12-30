import Vendor.Whole.Dec30.HermiteJoin.Twin

/-!
# The low-temperature limit: at zero temperature the partition function picks the densest lattice

Tom 2026-12-30: "Build the Hermite join".

`Ẑ_Γ(β) = Σ_{x ∈ Γ} e^{−πβ‖x‖²}` (`twinZ`) is the twin partition function of `Twin.lean` and also the throat over `Γ` up to a
factor (`Throat.lean`). As `β → ∞` it is `1 + N₁ e^{−πβ min(Γ)²} + …`: the lattice with the larger minimum has the smaller
partition function. So, lattice by lattice, Hermite's bound is the zero-temperature limit of a minimisation of `Ẑ`:

* **`summable_gauss`**: the Gaussian `e^{−a‖x‖²}` is summable over every lattice of `ℝⁿ`, `a > 0` (the port's proof for `ℝ²⁴`,
  written for every `n`).
* **`twinZ_le_of_min`**, **`twinZ_ge_of_vec`**: the two sides. If every nonzero vector of `M` has length at least `m`, then
  `Ẑ_M(β) ≤ 1 + e^{−π(β−1)m²} Ẑ_M(1)` for `β ≥ 1`; if `w ∈ L` is nonzero, `Ẑ_L(β) ≥ 1 + 2 e^{−πβ‖w‖²}` (the terms `0, w, −w`).
* **`eventually_twinZ_lt`**: if `L` has a nonzero vector shorter than every nonzero vector of `M`, then `Ẑ_M(β) < Ẑ_L(β)` for all
  large `β`.
* **`twinZ_eq_of_isometric`**: isometric lattices have the same partition function at every `β`.
* **`leech_coldest`**, **`leech_coldest_iff`**: among the lattices of `ℝ²⁴` of covolume 1, the Leech lattice has the smallest
  partition function at low temperature, strictly below every lattice not isometric to it; and a lattice of covolume 1 fails to lie
  strictly above Leech at low temperature exactly when it is isometric to Leech.
* **`e8_coldest_of_short`**, **`e8_dichotomy`**: in `ℝ⁸`, a lattice of covolume 1 either has a nonzero vector shorter than `√2`,
  and then lies strictly above `E8` at low temperature (this half needs only `E8`'s minimum, no covolume and no packing theorem), or
  has minimum exactly `√2`; `E8Unique.lean` shows the second case is `E8` (`e8_coldest_iff`).

**What it teaches.** The packing problem is the ground state of the Gaussian partition function on lattices: as the temperature
goes to zero `Ẑ` sees only the shortest vectors, and the theorem of Viazovska and Cohn–Kumar–Miller–Radchenko in dimension 24
says the Leech lattice wins that limit, uniquely.

**What it does not say.** The comparison holds for each lattice at large enough `β`, and the threshold depends on the lattice:
it is not uniform, since lattices near Leech need larger `β`. That Leech minimises `Ẑ` at every `β` among all periodic
configurations of density 1 is universal optimality (Cohn, Kumar, Miller, Radchenko, Viazovska), which needs their Fourier
interpolation formulas. It is in the tree from their Lemma 6.2 as a named statement (`RH.EnergyLP.twinZ_leech_le`,
`RH.EnergyLP.leech_energy_le`); the interpolation itself is not in the port.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HermiteJoin

open Real MeasureTheory Filter Topology Metric Asymptotics

variable {n : ℕ}

/-! ## 1. The Gaussian is summable over every lattice -/

/-- The points of a discrete lattice of norm at most `R` form a finite set. -/
theorem finite_norm_le (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] (R : ℝ) :
    {z : L | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ R}.Finite := by
  let e : L ↪ EuclideanSpace ℝ (Fin n) := ⟨fun z : L => (z : EuclideanSpace ℝ (Fin n)), Subtype.val_injective⟩
  have h : e ⁻¹' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ (L : Set (EuclideanSpace ℝ (Fin n)))) =
      {z : L | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ R} := by
    ext z
    simp [e]
  rw [← h]
  exact (finite_closedBall_inter L R).preimage_embedding e

/-- **The Gaussian `e^{−a‖x‖²}` is summable over every lattice of `ℝⁿ`**, for `a > 0`. -/
theorem summable_gauss (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] {a : ℝ}
    (ha : 0 < a) : Summable fun x : L => Real.exp (-a * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
  let r : ℝ := -Module.finrank ℤ L - 2
  have hr : r < -Module.finrank ℤ L := by linarith
  have hS : Summable fun z : L => (‖z‖ : ℝ) ^ r := ZLattice.summable_norm_rpow (L := L) r hr
  have hdecay : (fun x : ℝ => Real.exp (-a * x ^ 2)) =o[atTop] fun x : ℝ => x ^ r := by
    simpa [add_zero] using rexp_neg_quadratic_isLittleO_rpow_atTop (a := -a) (by linarith) (b := 0) r
  rcases hdecay.isBigO.exists_pos with ⟨C, hC, hCb⟩
  rcases Filter.eventually_atTop.1 hCb.bound with ⟨R, hR⟩
  have hfin : {z : L | ‖(z : EuclideanSpace ℝ (Fin n))‖ < R}.Finite :=
    (finite_norm_le L R).subset fun z hz => by
      simp only [Set.mem_ofPred_eq] at hz ⊢
      exact le_of_lt hz
  refine Summable.of_norm_bounded_eventually (hS.mul_left C) ?_
  refine Filter.eventually_cofinite.2 (hfin.subset ?_)
  intro z hz
  by_contra hsmall
  apply hz
  have hzR : R ≤ ‖(z : EuclideanSpace ℝ (Fin n))‖ := le_of_not_gt hsmall
  have h1 := hR _ hzR
  have hp : 0 ≤ ‖(z : EuclideanSpace ℝ (Fin n))‖ ^ r := Real.rpow_nonneg (norm_nonneg _) r
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_of_nonneg hp] at h1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact h1

/-! ## 2. The two sides of the comparison -/

/-- **The partition function of a lattice of minimum `m`**: `Ẑ_M(β) ≤ 1 + e^{−π(β−1)m²} Ẑ_M(1)` for `β ≥ 1`. -/
theorem twinZ_le_of_min (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M] [IsZLattice ℝ M] {m : ℝ}
    (hm : 0 ≤ m) (hM : ∀ x ∈ M, x ≠ 0 → m ≤ ‖x‖) {β : ℝ} (hβ : 1 ≤ β) :
    twinZ M β ≤ 1 + Real.exp (-(π * (β - 1)) * m ^ 2) * twinZ M 1 := by
  classical
  rw [twinZ_eq, twinZ_eq]
  set B := Real.exp (-(π * (β - 1)) * m ^ 2) with hB
  have hs1 : Summable fun x : M => Real.exp (-(π * 1) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
    summable_gauss M (by positivity)
  have hsβ : Summable fun x : M => Real.exp (-(π * β) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
    summable_gauss M (by nlinarith [Real.pi_pos])
  have hind : HasSum (fun x : M => if x = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have hbound : ∀ x : M, Real.exp (-(π * β) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ≤
      (if x = 0 then (1 : ℝ) else 0) + B * Real.exp (-(π * 1) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [if_true, ZeroMemClass.coe_zero, norm_zero]
      have : 0 ≤ B * Real.exp (-(π * 1) * 0 ^ 2) := by positivity
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero] at this ⊢
      linarith
    · rw [if_neg hx, zero_add]
      have hx' : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h => hx (Subtype.ext (by simpa using h))
      have hsq : m ^ 2 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := pow_le_pow_left₀ hm (hM x x.2 hx') 2
      rw [hB, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hβ)) (sub_nonneg.2 hsq)]
  calc ∑' x : M, Real.exp (-(π * β) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)
      ≤ ∑' x : M, ((if x = 0 then (1 : ℝ) else 0) +
          B * Real.exp (-(π * 1) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) :=
        hsβ.tsum_le_tsum hbound (hind.summable.add (hs1.mul_left B))
    _ = 1 + B * ∑' x : M, Real.exp (-(π * 1) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
        rw [hind.summable.tsum_add (hs1.mul_left B), hind.tsum_eq, tsum_mul_left]

/-- **A nonzero vector `w` bounds the partition function below**: `Ẑ_L(β) ≥ 1 + 2 e^{−πβ‖w‖²}`. -/
theorem twinZ_ge_of_vec (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ L) (hw0 : w ≠ 0) {β : ℝ} (hβ : 0 < β) :
    1 + 2 * Real.exp (-(π * β) * ‖w‖ ^ 2) ≤ twinZ L β := by
  classical
  rw [twinZ_eq]
  have hs : Summable fun x : L => Real.exp (-(π * β) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
    summable_gauss L (by positivity)
  set z0 : L := 0
  set zw : L := ⟨w, hw⟩
  set zn : L := ⟨-w, L.neg_mem hw⟩
  have hnw : -w ≠ 0 := neg_ne_zero.2 hw0
  have hww : w ≠ -w := by
    intro h
    have h2 : (2 : ℝ) • w = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel w
    exact hw0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have h1 : z0 ∉ ({zw, zn} : Finset L) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hw0 ?_, fun h => hnw ?_⟩
    · have := congrArg Subtype.val h; simpa [z0, zw] using this.symm
    · have := congrArg Subtype.val h; simpa [z0, zn] using this.symm
  have h2 : zw ∉ ({zn} : Finset L) := by
    simp only [Finset.mem_singleton]
    intro h
    exact hww (congrArg Subtype.val h)
  have hsum := hs.sum_le_tsum ({z0, zw, zn} : Finset L) (fun _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hsum
  have ez0 : ((z0 : L) : EuclideanSpace ℝ (Fin n)) = 0 := rfl
  have ezw : ((zw : L) : EuclideanSpace ℝ (Fin n)) = w := rfl
  have ezn : ((zn : L) : EuclideanSpace ℝ (Fin n)) = -w := rfl
  rw [ez0, ezw, ezn, norm_zero, norm_neg] at hsum
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero] at hsum
  linarith

/-! ## 3. At low temperature the larger minimum wins -/

/-- **The low-temperature comparison**: if `L` has a nonzero vector shorter than every nonzero vector of `M`, then
`Ẑ_M(β) < Ẑ_L(β)` for every large `β`. -/
theorem eventually_twinZ_lt (L M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology M] [IsZLattice ℝ M] {m : ℝ} (hM : ∀ x ∈ M, x ≠ 0 → m ≤ ‖x‖) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ L) (hw0 : w ≠ 0) (hwm : ‖w‖ < m) : ∀ᶠ β in atTop, twinZ M β < twinZ L β := by
  have hm : 0 < m := lt_of_le_of_lt (norm_nonneg w) hwm
  set A := twinZ M 1 with hA
  set δ := m ^ 2 - ‖w‖ ^ 2 with hδdef
  have hδ : 0 < δ := by
    have := pow_lt_pow_left₀ hwm (norm_nonneg w) two_ne_zero
    linarith
  have ht : Tendsto (fun β : ℝ => Real.exp (π * δ * β)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually_gt_atTop (Real.exp (π * m ^ 2) * A / 2), eventually_ge_atTop 1] with β hβK hβ1
  have hup := twinZ_le_of_min M hm.le hM hβ1
  have hlo := twinZ_ge_of_vec L hw hw0 (by linarith : (0 : ℝ) < β)
  have hP : 0 < Real.exp (-(π * β) * m ^ 2) := Real.exp_pos _
  have e1 : Real.exp (-(π * (β - 1)) * m ^ 2) = Real.exp (π * m ^ 2) * Real.exp (-(π * β) * m ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(π * β) * ‖w‖ ^ 2) = Real.exp (π * δ * β) * Real.exp (-(π * β) * m ^ 2) := by
    rw [← Real.exp_add]; congr 1; rw [hδdef]; ring
  have hlt : Real.exp (π * m ^ 2) * A < 2 * Real.exp (π * δ * β) := by linarith
  have key : Real.exp (-(π * (β - 1)) * m ^ 2) * A < 2 * Real.exp (-(π * β) * ‖w‖ ^ 2) := by
    rw [e1, e2]
    calc Real.exp (π * m ^ 2) * Real.exp (-(π * β) * m ^ 2) * A
        = (Real.exp (π * m ^ 2) * A) * Real.exp (-(π * β) * m ^ 2) := by ring
      _ < (2 * Real.exp (π * δ * β)) * Real.exp (-(π * β) * m ^ 2) := mul_lt_mul_of_pos_right hlt hP
      _ = 2 * (Real.exp (π * δ * β) * Real.exp (-(π * β) * m ^ 2)) := by ring
  linarith

/-- **Isometric lattices have the same partition function.** -/
theorem twinZ_eq_of_isometric (L M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (he : e '' (L : Set (EuclideanSpace ℝ (Fin n))) = (M : Set (EuclideanSpace ℝ (Fin n)))) (β : ℝ) :
    twinZ L β = twinZ M β := by
  have hmem : ∀ x ∈ L, e x ∈ M := fun x hx => by
    have : e x ∈ e '' (L : Set (EuclideanSpace ℝ (Fin n))) := Set.mem_image_of_mem e hx
    rwa [he] at this
  have h0 : e 0 ∈ M := hmem 0 L.zero_mem
  let φ : L → M := fun x => ⟨e x - e 0, M.sub_mem (hmem x x.2) h0⟩
  have hnorm : ∀ x : L, ‖((φ x : M) : EuclideanSpace ℝ (Fin n))‖ = ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
    intro x
    show ‖e x - e 0‖ = _
    rw [← dist_eq_norm, e.dist_eq, dist_zero_right]
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [φ, sub_left_inj] at h
    exact Subtype.ext (e.injective h)
  have hsurj : Function.Surjective φ := by
    intro y
    have hy : (y : EuclideanSpace ℝ (Fin n)) + e 0 ∈ e '' (L : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [he]; exact M.add_mem y.2 h0
    obtain ⟨x, hx, hxe⟩ := hy
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    show e x - e 0 = y
    rw [hxe, add_sub_cancel_right]
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  rw [twinZ_eq, twinZ_eq, ← (Equiv.ofBijective φ hbij).tsum_eq]
  refine tsum_congr fun x => ?_
  show Real.exp (-(π * β) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
    Real.exp (-(π * β) * ‖((φ x : M) : EuclideanSpace ℝ (Fin n))‖ ^ 2)
  rw [hnorm]

/-! ## 4. Dimension 24: Leech is the cold minimum -/

/-- **Leech has the smallest partition function at low temperature**: below every lattice of `ℝ²⁴` of covolume 1 not
isometric to it, for all large `β`. -/
theorem leech_coldest (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hU : ZLattice.covolume Γ = 1)
    (hΓ : ¬ ∃ e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24),
        e '' (Γ : Set (EuclideanSpace ℝ (Fin 24))) = (SPPort.SpherePacking.Dim24.LeechLattice : Set _)) :
    ∀ᶠ β in atTop, twinZ SPPort.SpherePacking.Dim24.LeechLattice β < twinZ Γ β := by
  obtain ⟨w, hw, hw0, hw2⟩ := exists_short_of_not_leech Γ hU hΓ
  exact eventually_twinZ_lt Γ SPPort.SpherePacking.Dim24.LeechLattice leech_extremal.2 hw hw0 hw2

/-- **The cold minimum is exactly Leech**: a lattice of `ℝ²⁴` of covolume 1 is isometric to Leech exactly when it does not
lie strictly above Leech at low temperature. -/
theorem leech_coldest_iff (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hU : ZLattice.covolume Γ = 1) :
    (∃ e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24),
        e '' (Γ : Set (EuclideanSpace ℝ (Fin 24))) = (SPPort.SpherePacking.Dim24.LeechLattice : Set _)) ↔
      ¬ ∀ᶠ β in atTop, twinZ SPPort.SpherePacking.Dim24.LeechLattice β < twinZ Γ β := by
  constructor
  · rintro ⟨e, he⟩ h
    obtain ⟨β, hβ⟩ := h.exists
    rw [twinZ_eq_of_isometric Γ _ e he β] at hβ
    exact lt_irrefl _ hβ
  · intro h
    by_contra hΓ
    exact h (leech_coldest Γ hU hΓ)

/-! ## 5. Dimension 8 -/

/-- **A lattice with a vector shorter than `√2` lies strictly above `E8` at low temperature.** -/
theorem e8_coldest_of_short (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {w : EuclideanSpace ℝ (Fin 8)} (hw : w ∈ Γ) (hw0 : w ≠ 0) (hws : ‖w‖ < Real.sqrt 2) :
    ∀ᶠ β in atTop, twinZ SPPort.E8Lattice β < twinZ Γ β :=
  eventually_twinZ_lt Γ SPPort.E8Lattice e8_norm_ge hw hw0 hws

/-- **The two cases in dimension 8**: a lattice of covolume 1 has a nonzero vector shorter than `√2`, or minimum exactly
`√2`. -/
theorem e8_dichotomy (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hU : ZLattice.covolume Γ = 1) :
    (∃ w ∈ Γ, w ≠ 0 ∧ ‖w‖ < Real.sqrt 2) ∨
      ((∀ w ∈ Γ, w ≠ 0 → Real.sqrt 2 ≤ ‖w‖) ∧ ∃ w ∈ Γ, w ≠ 0 ∧ ‖w‖ = Real.sqrt 2) := by
  by_cases h : ∃ w ∈ Γ, w ≠ 0 ∧ ‖w‖ < Real.sqrt 2
  · exact Or.inl h
  · push Not at h
    refine Or.inr ⟨h, ?_⟩
    obtain ⟨v, hv, hv0, hv2⟩ := hermite_eight_unimodular Γ hU
    refine ⟨v, hv, hv0, le_antisymm ?_ (h v hv hv0)⟩
    rw [← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt hv2

end RH.HermiteJoin
