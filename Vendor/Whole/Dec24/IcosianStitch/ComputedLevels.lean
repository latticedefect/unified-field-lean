import Vendor.Whole.Dec23.QueensKerr.IcosianLevels

/-!
# The icosian level at 31, 41, 61 is the computed one

`RH.QueensKerr.IcoLevel.family` is the Hecke operator at `3` on the classes of any icosian level, the orbits of the 120 units
and the scalars on the unimodular vectors; its gap `RH.QueensKerr.IcoLevel.gap` takes the bound of Ramanujan as its one input.
`RH.QueensKerr.fam31`, `fam41`, `fam61` are the operator on the projective lines of `𝔽₃₁`, `𝔽₄₁`, `𝔽₆₁`, computed by the kernel,
with the bound `ramanujan31`, `ramanujan41`, `ramanujan61`. Here the two are the same family.

* `ramanujan_of_equiv`: the bound of Ramanujan passes along a reindexing that keeps the counts and scales the masses.
* `mass_eq_of_row`: two families with the same counts have proportional masses, once one row of counts has no zero.
* `mkLevel`: the level over a ring with `φ ↦ r`, `i ↦ [[0, −1], [1, 0]]`, `j ↦ [[a, b], [b, −a]]`; its reduction acts on vectors
  by `vmul` (`mkLevel_red`).
* `exists_equiv`: over `𝔽_p`, a level whose reduction acts by `vmul`, and a table of labels on `P¹(𝔽_p)` invariant under the
  units, reached from one representative per label and counting the ten neighbours as a family `G` with one row of counts
  with no zero and masses adding up to `p + 1`, has its classes in bijection with the labels, with the counts of `G` and the
  masses `p − 1` times those of `G`.
* `level31`, `level41`, `level61`: the levels with the splittings of `lv31`, `lv41`, `lv61`; `family31`, `family41`, `family61`:
  their families are `fam31`, `fam41`, `fam61` with masses `30`, `40`, `60` times; `ramanujan_level31` …: the bound holds; and
  `gap_level31` …: the gap at every matter eigenvalue, with no input.
-/

set_option autoImplicit false

namespace RH.IcosianStitch

open GoldenIcosian YangMills RH.QueensKerr Matrix

/-! ## Ramanujan along a reindexing -/

/-- **The bound of Ramanujan passes along a reindexing** that keeps `q` and the counts and scales the masses by `c > 0`.
It carries the bound proved on the computed tables to the family of the icosian classes at every level that matches them. -/
theorem ramanujan_of_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (F : HalfStepFamily ι) (G : HalfStepFamily κ)
    (e : ι ≃ κ) (hq : F.q = G.q) (hc : ∀ i j, F.count i j = G.count (e i) (e j)) {c : ℝ} (hc0 : 0 < c)
    (hm : ∀ i, F.mass i = c * G.mass (e i)) (hG : G.Ramanujan) : F.Ramanujan := by
  intro u hu
  have h1 : ∑ i, F.mass i * u i = c * ∑ k, G.mass k * u (e.symm k) := by
    rw [← e.sum_comp (fun k => G.mass k * u (e.symm k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply, hm]
    ring
  have hw0 : ∑ k, G.mass k * u (e.symm k) = 0 := by
    rw [h1] at hu
    exact (mul_eq_zero.1 hu).resolve_left hc0.ne'
  have h := hG _ hw0
  have hin : ∀ i, ∑ j, (F.count i j : ℝ) * u j = ∑ l, (G.count (e i) l : ℝ) * u (e.symm l) := by
    intro i
    rw [← e.sum_comp (fun l => (G.count (e i) l : ℝ) * u (e.symm l))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.symm_apply_apply, hc]
  have hL : ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 =
      c * ∑ k, G.mass k * (∑ l, (G.count k l : ℝ) * u (e.symm l)) ^ 2 := by
    rw [← e.sum_comp (fun k => G.mass k * (∑ l, (G.count k l : ℝ) * u (e.symm l)) ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hin, hm]
    ring
  have hR : ∑ i, F.mass i * u i ^ 2 = c * ∑ k, G.mass k * u (e.symm k) ^ 2 := by
    rw [← e.sum_comp (fun k => G.mass k * u (e.symm k) ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply, hm]
    ring
  rw [hL, hR, hq]
  calc c * ∑ k, G.mass k * (∑ l, (G.count k l : ℝ) * u (e.symm l)) ^ 2
      ≤ c * (4 * (G.q : ℝ) * ∑ k, G.mass k * u (e.symm k) ^ 2) := mul_le_mul_of_nonneg_left h hc0.le
    _ = 4 * (G.q : ℝ) * (c * ∑ k, G.mass k * u (e.symm k) ^ 2) := by ring

/-- **The counts fix the masses up to one factor**: two families with the same counts along `e`, one row `k₀` of which has no
zero count, have masses in the ratio `F.mass (e⁻¹ k₀) / G.mass k₀`. It gives the scale of the icosian family against the
computed one from Eichler's balance alone. -/
theorem mass_eq_of_row {ι κ : Type*} [Fintype ι] [Fintype κ] (F : HalfStepFamily ι) (G : HalfStepFamily κ)
    (e : ι ≃ κ) (hc : ∀ i j, F.count i j = G.count (e i) (e j)) (k0 : κ) (hrow : ∀ k, G.count k0 k ≠ 0) (i : ι) :
    F.mass i = F.mass (e.symm k0) / G.mass k0 * G.mass (e i) := by
  have hF := F.balance (e.symm k0) i
  have hG := G.balance k0 (e i)
  rw [hc, hc, Equiv.apply_symm_apply] at hF
  have ha : (0 : ℝ) < G.count k0 (e i) := by exact_mod_cast Nat.pos_of_ne_zero (hrow (e i))
  have hb : (G.count (e i) k0 : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hG
    exact (mul_pos (G.mass_pos k0) ha).ne' hG
  have hk := G.mass_pos k0
  rw [div_mul_eq_mul_div, eq_div_iff hk.ne']
  apply mul_right_cancel₀ hb
  linear_combination (-G.mass k0) * hF + F.mass (e.symm k0) * hG

/-! ## A level given by its splitting -/

section Ring

variable {R : Type} [CommRing R]

/-- **The level with `φ ↦ r` and the splitting `i ↦ [[0, −1], [1, 0]]`, `j ↦ [[a, b], [b, −a]]`**, for `a² + b² = −1`. It is
the level of `RH.QueensKerr.exists_fieldLevel` with the splitting chosen, so that it can be matched with a computed table. -/
def mkLevel (r a b : R) (hr : r * r = r + 1) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hab : a * a + b * b = -1) : IcoLevel R where
  r := r
  hr := hr
  two := h2
  three := h3
  split :=
    { i := !![0, -1; 1, 0]
      j := !![a, b; b, -a]
      k := !![0, -1; 1, 0] * !![a, b; b, -a]
      i_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | linear_combination hab | ring
      i_mul_j := rfl
      j_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }

/-- `a + bφ ↦ a + b r`. -/
def zrC (r : R) (z : Z2) : R := (z.1 : R) + (z.2 : R) * r

/-- The matrix of an icosian under the splitting `(r, a, b)`, applied to a vector `(x, y)`. -/
def vmul (r a b : R) (q : Q8) (v : R × R) : R × R :=
  ((zrC r q.x0 + a * zrC r q.x2 - b * zrC r q.x3) * v.1 + (-zrC r q.x1 + b * zrC r q.x2 + a * zrC r q.x3) * v.2,
   (zrC r q.x1 + b * zrC r q.x2 + a * zrC r q.x3) * v.1 + (zrC r q.x0 - a * zrC r q.x2 + b * zrC r q.x3) * v.2)

/-- A vector of `R²` as a pair. -/
def toP (v : Fin 2 → R) : R × R := (v 0, v 1)

/-- **The reduction of `mkLevel` acts by `vmul`.** -/
theorem mkLevel_red (r a b : R) (hr : r * r = r + 1) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hab : a * a + b * b = -1) (q : Q8) (v : Fin 2 → R) :
    toP ((mkLevel r a b hr h2 h3 hab).red q *ᵥ v) = vmul r a b q (toP v) := by
  simp only [IcoLevel.red, QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift, IcoLevel.qr,
    IcoLevel.zr, mkLevel, vmul, zrC, toP]
  rw [Algebra.algebraMap_eq_smul_one]
  refine Prod.ext ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem vmul_smul (r a b : R) (q : Q8) (c x y : R) :
    vmul r a b q (c * x, c * y) = (c * (vmul r a b q (x, y)).1, c * (vmul r a b q (x, y)).2) := by
  simp only [vmul]
  refine Prod.ext ?_ ?_ <;> ring

end Ring

/-- A group acting on a set, generated by `S`: a function invariant under the generators is invariant under the subgroup. -/
theorem invariant_closure {G X Y : Type} [Group G] [MulAction G X] {S : Set G} (f : X → Y)
    (hS : ∀ s ∈ S, ∀ x, f (s • x) = f x) {g : G} (hg : g ∈ Subgroup.closure S) (x : X) : f (g • x) = f x := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem s hs => exact hS s hs x
  | one => rw [one_smul]
  | mul g h _ _ ihg ihh => rw [mul_smul, ihg, ihh]
  | inv g _ ih => rw [← ih (g⁻¹ • x), smul_inv_smul]

theorem units_length : units.length = 120 := by decide +kernel

theorem unitAt_mem (k : Fin 120) : unitAt k ∈ units := by
  have hk : (k : ℕ) < units.length := by rw [units_length]; exact k.2
  rw [unitAt, List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem exists_unitAt {u : Q8} (hu : u ∈ units) : ∃ k : Fin 120, unitAt k = u := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
  refine ⟨⟨i, by rw [← units_length]; exact hi⟩, ?_⟩
  rw [unitAt, List.getD_eq_getElem _ _ hi]

/-! ## The projective line of `𝔽_p` -/

section Field

variable {p : ℕ} [hp : Fact p.Prime]

/-- The inverse by Fermat, through the natural numbers. -/
def finv (t : ZMod p) : ZMod p := ((t.val ^ (p - 2) % p : ℕ) : ZMod p)

/-- **The point of `P¹(𝔽_p)` of a vector**: `x / y` for `y ≠ 0` and `∞ = p` for `y = 0`. -/
def pt (v : ZMod p × ZMod p) : ℕ := if v.2 = 0 then p else (v.1 * finv v.2).val

/-- **The representative vector of a point**: `(k, 1)` for `k < p`, `(1, 0)` for `∞`. -/
def repv (k : ℕ) : ZMod p × ZMod p := if k < p then ((k : ZMod p), 1) else (1, 0)

theorem finv_eq (t : ZMod p) : finv t = t ^ (p - 2) := by
  rw [finv, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]

theorem fermat_inv {t : ZMod p} (ht : t ≠ 0) : t ^ (p - 2) = t⁻¹ := by
  have h1 := ZMod.pow_card_sub_one_eq_one ht
  have hp2 : p - 1 = p - 2 + 1 := by have := hp.out.two_le; omega
  rw [hp2, pow_succ] at h1
  exact eq_inv_of_mul_eq_one_left h1

theorem pt_of_ne {v : ZMod p × ZMod p} (h : v.2 ≠ 0) : pt v = (v.1 / v.2).val := by
  rw [pt, if_neg h, finv_eq, fermat_inv h, div_eq_mul_inv]

theorem pt_of_eq {v : ZMod p × ZMod p} (h : v.2 = 0) : pt v = p := by
  rw [pt, if_pos h]

theorem pt_le (v : ZMod p × ZMod p) : pt v ≤ p := by
  by_cases h : v.2 = 0
  · rw [pt_of_eq h]
  · rw [pt_of_ne h]; exact (ZMod.val_lt _).le

theorem pt_smul {c : ZMod p} (hc : c ≠ 0) (x y : ZMod p) : pt (c * x, c * y) = pt (x, y) := by
  by_cases h : y = 0
  · rw [pt_of_eq (show (c * x, c * y).2 = 0 by simp [h]), pt_of_eq (show (x, y).2 = 0 from h)]
  · rw [pt_of_ne (show (c * x, c * y).2 ≠ 0 from mul_ne_zero hc h), pt_of_ne (show (x, y).2 ≠ 0 from h)]
    congr 1
    exact mul_div_mul_left x y hc

theorem pt_repv {k : ℕ} (hk : k ≤ p) : pt (repv k : ZMod p × ZMod p) = k := by
  unfold repv
  split_ifs with h
  · rw [pt_of_ne (show ((k : ZMod p), (1 : ZMod p)).2 ≠ 0 from one_ne_zero), div_one, ZMod.val_natCast,
      Nat.mod_eq_of_lt h]
  · rw [pt_of_eq rfl]; omega

/-- **Every nonzero vector is a scalar times the representative of its point.** -/
theorem eq_smul_repv {v : ZMod p × ZMod p} (hv : v ≠ (0, 0)) :
    ∃ c : ZMod p, c ≠ 0 ∧ v = (c * (repv (pt v)).1, c * (repv (pt v)).2) := by
  by_cases h : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h)
    refine ⟨v.1, h1, ?_⟩
    rw [pt_of_eq h, repv, if_neg (lt_irrefl p)]
    exact Prod.ext (by simp) (by simp [h])
  · refine ⟨v.2, h, ?_⟩
    rw [pt_of_ne h, repv, if_pos (ZMod.val_lt _), ZMod.natCast_zmod_val]
    exact Prod.ext (by simp only; field_simp) (by simp)

/-- **Two nonzero vectors at the same point are proportional.** -/
theorem eq_smul_of_pt_eq {v w : ZMod p × ZMod p} (hv : v ≠ (0, 0)) (hw : w ≠ (0, 0)) (h : pt v = pt w) :
    ∃ c : ZMod p, c ≠ 0 ∧ v = (c * w.1, c * w.2) := by
  obtain ⟨c₁, hc₁, e₁⟩ := eq_smul_repv hv
  obtain ⟨c₂, hc₂, e₂⟩ := eq_smul_repv hw
  rw [h] at e₁
  refine ⟨c₁ / c₂, div_ne_zero hc₁ hc₂, ?_⟩
  rw [e₁]
  conv_rhs => rw [e₂]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp

/-! ## Unimodular vectors over `𝔽_p` -/

theorem toP_ne_zero (x : Uni (ZMod p)) : toP x.1 ≠ (0, 0) := by
  intro h
  obtain ⟨w, hw⟩ := x.2
  have h0 : x.1 0 = 0 := congrArg Prod.fst h
  have h1 : x.1 1 = 0 := congrArg Prod.snd h
  rw [dotProduct, Fin.sum_univ_two, h0, h1] at hw
  simp at hw

theorem uni_iff (v : Fin 2 → ZMod p) : (∃ w : Fin 2 → ZMod p, w ⬝ᵥ v = 1) ↔ v ≠ 0 := by
  constructor
  · rintro ⟨w, hw⟩ rfl
    simp at hw
  · intro hv
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨![0, (v 1)⁻¹], by simp [dotProduct, Fin.sum_univ_two, h1]⟩
    · exact ⟨![(v 0)⁻¹, 0], by simp [dotProduct, Fin.sum_univ_two, h0]⟩

/-- The representative of a point as a unimodular vector. -/
def repvU (k : ℕ) : Uni (ZMod p) :=
  ⟨![(repv k : ZMod p × ZMod p).1, (repv k : ZMod p × ZMod p).2], by
    unfold repv
    split_ifs
    · exact ⟨![0, 1], by simp [dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨![1, 0], by simp [dotProduct, Fin.sum_univ_two]⟩⟩

theorem toP_repvU (k : ℕ) : toP (repvU k : Uni (ZMod p)).1 = repv k := by
  simp [toP, repvU]

theorem card_uni : Fintype.card (Uni (ZMod p)) = p ^ 2 - 1 := by
  have e : Uni (ZMod p) ≃ {v : Fin 2 → ZMod p // ¬ v = 0} := Equiv.subtypeEquivRight fun v => uni_iff v
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_unique]

/-! ## The classes of a level against a table -/

section Level

variable (L : IcoLevel (ZMod p)) (r a b : ZMod p) (lv : Level)

/-- The label of a unimodular vector: the table's label of its point. -/
def lab (x : Uni (ZMod p)) : ℕ := lv.clsOf (pt (toP x.1))

variable {L r a b lv}

theorem lab_smul_uU (hL : ∀ q v, toP (L.red q *ᵥ v) = vmul r a b q (toP v))
    (hinv : ∀ u ∈ units, ∀ k ≤ p, lv.clsOf (pt (vmul r a b u (repv k))) = lv.clsOf k) (k : Fin 120)
    (x : Uni (ZMod p)) : lab lv (L.uU k • x) = lab lv x := by
  obtain ⟨c, hc, hx⟩ := eq_smul_repv (toP_ne_zero x)
  have e1 : toP (L.uU k • x).1 = vmul r a b (unitAt k) (toP x.1) := hL _ _
  have e2 : pt (vmul r a b (unitAt k) (toP x.1)) = pt (vmul r a b (unitAt k) (repv (pt (toP x.1)))) := by
    conv_lhs => rw [hx]
    rw [vmul_smul, pt_smul hc]
  unfold lab
  rw [e1, e2]
  exact hinv _ (unitAt_mem k) _ (pt_le _)

theorem lab_smul_sU (c : (ZMod p)ˣ) (x : Uni (ZMod p)) : lab lv (sU c • x) = lab lv x := by
  have e1 : toP (sU c • x).1 = ((c : ZMod p) * (toP x.1).1, (c : ZMod p) * (toP x.1).2) := by
    show toP ((sU c : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ x.1) = _
    rw [sU_val, Algebra.algebraMap_eq_smul_one]
    simp [toP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold lab
  rw [e1, pt_smul c.ne_zero]

theorem lab_smul (hL : ∀ q v, toP (L.red q *ᵥ v) = vmul r a b q (toP v))
    (hinv : ∀ u ∈ units, ∀ k ≤ p, lv.clsOf (pt (vmul r a b u (repv k))) = lv.clsOf k)
    {g : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ} (hg : g ∈ Subgroup.closure L.steps.S) (x : Uni (ZMod p)) :
    lab lv (g • x) = lab lv x := by
  refine invariant_closure (lab lv) ?_ hg x
  rintro s (⟨k, rfl⟩ | ⟨c, rfl⟩) y
  · exact lab_smul_uU hL hinv k y
  · exact lab_smul_sU c y

/-- **Every vector is in the class of the representative of its label**, when every point is reached by a unit from the
representative of its label. -/
theorem cls_eq_rep (hL : ∀ q v, toP (L.red q *ᵥ v) = vmul r a b q (toP v))
    (htr : ∀ k ≤ p, ∃ u ∈ units, pt (vmul r a b u (repv (lv.rep.getD (lv.clsOf k) 0))) = k) (x : Uni (ZMod p)) :
    L.steps.cls x = L.steps.cls (repvU (lv.rep.getD (lab lv x) 0)) := by
  obtain ⟨u, hu, hpt⟩ := htr (pt (toP x.1)) (pt_le _)
  obtain ⟨k, rfl⟩ := exists_unitAt hu
  set y : Uni (ZMod p) := L.uU k • repvU (lv.rep.getD (lab lv x) 0) with hy
  have ey : toP y.1 = vmul r a b (unitAt k) (repv (lv.rep.getD (lab lv x) 0)) := by
    rw [hy, ← toP_repvU]
    exact hL _ _
  obtain ⟨c, hc, hxy⟩ := eq_smul_of_pt_eq (toP_ne_zero x) (toP_ne_zero y) (by rw [ey]; exact hpt.symm)
  have hx : x = sU (Units.mk0 c hc) • y := by
    apply Subtype.ext
    show x.1 = (sU (Units.mk0 c hc) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ y.1
    rw [sU_val, Algebra.algebraMap_eq_smul_one]
    funext i
    fin_cases i
    · simpa [toP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrArg Prod.fst hxy
    · simpa [toP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrArg Prod.snd hxy
  conv_lhs => rw [hx]
  rw [L.steps.cls_smul (Subgroup.subset_closure (Or.inr ⟨_, rfl⟩)), hy,
    L.steps.cls_smul (Subgroup.subset_closure (Or.inl ⟨_, rfl⟩))]

variable {n : ℕ}

/-- The labels of the classes. -/
noncomputable def clsEquiv (hL : ∀ q v, toP (L.red q *ᵥ v) = vmul r a b q (toP v))
    (hlt : ∀ k ≤ p, lv.clsOf k < n)
    (hinv : ∀ u ∈ units, ∀ k ≤ p, lv.clsOf (pt (vmul r a b u (repv k))) = lv.clsOf k)
    (htr : ∀ k ≤ p, ∃ u ∈ units, pt (vmul r a b u (repv (lv.rep.getD (lv.clsOf k) 0))) = k)
    (hrep : ∀ m : Fin n, lv.rep.getD m 0 ≤ p ∧ lv.clsOf (lv.rep.getD m 0) = m) : L.steps.Cls ≃ Fin n where
  toFun := Quotient.lift (fun x => (⟨lab lv x, hlt _ (pt_le _)⟩ : Fin n)) (by
    rintro x y ⟨g, rfl⟩
    exact Fin.ext (lab_smul hL hinv g.2 y))
  invFun m := L.steps.cls (repvU (lv.rep.getD m 0))
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h x => exact (cls_eq_rep hL htr x).symm
  right_inv m := by
    apply Fin.ext
    show lv.clsOf (pt (toP (repvU (lv.rep.getD m 0) : Uni (ZMod p)).1)) = m
    rw [toP_repvU, pt_repv (hrep m).1, (hrep m).2]

theorem clsEquiv_cls (hL : ∀ q v, toP (L.red q *ᵥ v) = vmul r a b q (toP v))
    (hlt : ∀ k ≤ p, lv.clsOf k < n)
    (hinv : ∀ u ∈ units, ∀ k ≤ p, lv.clsOf (pt (vmul r a b u (repv k))) = lv.clsOf k)
    (htr : ∀ k ≤ p, ∃ u ∈ units, pt (vmul r a b u (repv (lv.rep.getD (lv.clsOf k) 0))) = k)
    (hrep : ∀ m : Fin n, lv.rep.getD m 0 ≤ p ∧ lv.clsOf (lv.rep.getD m 0) = m) (x : Uni (ZMod p)) :
    ((clsEquiv hL hlt hinv htr hrep (L.steps.cls x) : Fin n) : ℕ) = lab lv x := rfl

/-- **The classes of a level are the labels of a table**, with the counts of a family `G` and masses `p − 1` times those
of `G`: the labels are invariant under the units (`hinv`), every point is reached by a unit from the representative of its
label (`htr`), the representatives carry their labels (`hrep`), the ten neighbours of each representative fall on the
labels as the counts of `G` (`hcnt`), one row of `G` has no zero count, and the masses of `G` add up to `p + 1`. It joins
`RH.QueensKerr.IcoLevel.family`, defined at every level by orbits, to a family computed on `P¹(𝔽_p)`. -/
theorem exists_equiv (hL : ∀ q v, toP (L.red q *ᵥ v) = vmul r a b q (toP v)) (G : HalfStepFamily (Fin n))
    (hlt : ∀ k ≤ p, lv.clsOf k < n)
    (hinv : ∀ u ∈ units, ∀ k ≤ p, lv.clsOf (pt (vmul r a b u (repv k))) = lv.clsOf k)
    (htr : ∀ k ≤ p, ∃ u ∈ units, pt (vmul r a b u (repv (lv.rep.getD (lv.clsOf k) 0))) = k)
    (hrep : ∀ m : Fin n, lv.rep.getD m 0 ≤ p ∧ lv.clsOf (lv.rep.getD m 0) = m)
    (hcnt : ∀ l m : Fin n, (List.ofFn fun c : Fin 10 =>
      if lv.clsOf (pt (vmul r a b (nbrAt c) (repv (lv.rep.getD l 0)))) = m then 1 else 0).sum = G.count l m)
    (k0 : Fin n) (hrow : ∀ m, G.count k0 m ≠ 0) (hsum : ∑ m, G.mass m = (p : ℝ) + 1) :
    ∃ e : L.steps.Cls ≃ Fin n, (∀ i j, L.family.count i j = G.count (e i) (e j)) ∧
      ∀ i, L.family.mass i = ((p : ℝ) - 1) * G.mass (e i) := by
  set e := clsEquiv hL hlt hinv htr hrep with he
  have hcount : ∀ i j, L.family.count i j = G.count (e i) (e j) := by
    intro i j
    have hi : L.steps.cls i.out = L.steps.cls (repvU (lv.rep.getD (e i) 0)) := by
      rw [show L.steps.cls i.out = i from Quotient.out_eq i]
      exact (e.left_inv i).symm
    show L.steps.cnt i.out j = _
    rw [L.steps.cnt_eq hi, ← hcnt (e i) (e j), List.sum_ofFn]
    unfold HalfSteps.cnt
    refine Finset.sum_congr rfl fun c _ => ?_
    have key : L.steps.cls (L.steps.A c • repvU (lv.rep.getD (e i) 0)) = j ↔
        lv.clsOf (pt (vmul r a b (nbrAt c) (repv (lv.rep.getD (e i) 0)))) = e j := by
      rw [← e.injective.eq_iff, Fin.ext_iff, he, clsEquiv_cls]
      unfold lab
      have : toP (L.steps.A c • repvU (lv.rep.getD (e i) 0) : Uni (ZMod p)).1 =
          vmul r a b (nbrAt c) (repv (lv.rep.getD (e i) 0)) := by
        rw [← toP_repvU]
        exact hL _ _
      rw [this]
    simp only [key]
  refine ⟨e, hcount, ?_⟩
  have hm := mass_eq_of_row L.family G e hcount k0 hrow
  set c := L.family.mass (e.symm k0) / G.mass k0 with hc
  have htot : ∑ i, L.family.mass i = (p : ℝ) ^ 2 - 1 := by
    have h1 : ∑ i, L.steps.size i = Fintype.card (Uni (ZMod p)) := by
      unfold HalfSteps.size
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one]
    have h2 : (1 : ℕ) ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
    show ∑ i, (L.steps.size i : ℝ) = _
    rw [← Nat.cast_sum, h1, card_uni, Nat.cast_sub h2]
    push_cast
    ring
  have hcv : c = (p : ℝ) - 1 := by
    have h1 : ∑ i, L.family.mass i = c * ((p : ℝ) + 1) := by
      rw [← hsum, Finset.mul_sum, ← e.sum_comp (fun m => c * G.mass m)]
      exact Finset.sum_congr rfl fun i _ => hm i
    rw [htot] at h1
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have : ((p : ℝ) - 1) * ((p : ℝ) + 1) = c * ((p : ℝ) + 1) := by rw [← h1]; ring
    exact (mul_right_cancel₀ hp1.ne' this).symm
  intro i
  rw [hm i, hcv]

end Level

end Field

/-- `√9 = 3`, the square root of the norm of the inert prime `3`. -/
theorem sqrt_nine : √(9 : ℝ) = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ## The three computed levels -/

attribute [local instance] prime31 prime41 prime61

/-- **The level `31`**: `φ ↦ 13`, `j ↦ [[4, 13], [13, −4]]`, the splitting of `lv31`. -/
def level31 : IcoLevel (ZMod 31) :=
  mkLevel 13 4 13 (by decide) (isUnit_iff_ne_zero.2 (by decide)) (isUnit_iff_ne_zero.2 (by decide)) (by decide)

/-- **The level `41`**: `φ ↦ 7`, `j ↦ [[0, 9], [9, 0]]`, the splitting of `lv41`. -/
def level41 : IcoLevel (ZMod 41) :=
  mkLevel 7 0 9 (by decide) (isUnit_iff_ne_zero.2 (by decide)) (isUnit_iff_ne_zero.2 (by decide)) (by decide)

/-- **The level `61`**: `φ ↦ 18`, `j ↦ [[0, 11], [11, 0]]`, the splitting of `lv61`. -/
def level61 : IcoLevel (ZMod 61) :=
  mkLevel 18 0 11 (by decide) (isUnit_iff_ne_zero.2 (by decide)) (isUnit_iff_ne_zero.2 (by decide)) (by decide)

/-- The kernel's checks at the level `31` against `lv31`: the labels are below 2, invariant under the 120 units, every point is
reached from the representative of its label, the representatives carry their labels, and the ten neighbours count as
`T31`. -/
theorem check31 : (∀ k ≤ 31, lv31.clsOf k < 2) ∧
    (∀ u ∈ units, ∀ k ≤ 31, lv31.clsOf (pt (vmul (13 : ZMod 31) 4 13 u (repv k))) = lv31.clsOf k) ∧
    (∀ k ≤ 31, ∃ u ∈ units, pt (vmul (13 : ZMod 31) 4 13 u (repv (lv31.rep.getD (lv31.clsOf k) 0))) = k) ∧
    (∀ m : Fin 2, lv31.rep.getD m 0 ≤ 31 ∧ lv31.clsOf (lv31.rep.getD m 0) = m) ∧
    (∀ l m : Fin 2, (List.ofFn fun c : Fin 10 =>
      if lv31.clsOf (pt (vmul (13 : ZMod 31) 4 13 (nbrAt c) (repv (lv31.rep.getD l 0)))) = m then 1 else 0).sum =
        fam31.count l m) := by
  decide +kernel

theorem level31_red (q : Q8) (v : Fin 2 → ZMod 31) : toP (level31.red q *ᵥ v) = vmul 13 4 13 q (toP v) :=
  mkLevel_red _ _ _ _ _ _ _ q v

theorem mass31_sum : ∑ m, fam31.mass m = ((31 : ℕ) : ℝ) + 1 := by
  simp [fam31, size31, Fin.sum_univ_two]
  norm_num

/-- **The icosian family at the level `31` is `fam31`**: its classes are the two labels of `lv31`, its counts are `T31`,
and its masses are `30` times the sizes of `fam31`. It joins `RH.QueensKerr.IcoLevel.family`, the operator at `3` defined by
orbits at every level, to the table `RH.QueensKerr.fam31` computed on `P¹(𝔽_31)`. -/
theorem family31 : ∃ e : level31.steps.Cls ≃ Fin 2, (∀ i j, level31.family.count i j = fam31.count (e i) (e j)) ∧
    ∀ i, level31.family.mass i = 30 * fam31.mass (e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := check31
  obtain ⟨e, hc, hm⟩ := exists_equiv level31_red fam31 h1 h2 h3 h4 h5 0 (by decide +kernel) mass31_sum
  exact ⟨e, hc, fun i => by rw [hm i]; norm_num⟩

/-- **The bound of Ramanujan at the level `31`**: the named input of `RH.QueensKerr.IcoLevel.gap`, discharged at this level by
`RH.QueensKerr.ramanujan31` through `family31`. -/
theorem ramanujan_level31 : level31.family.Ramanujan := by
  obtain ⟨e, hc, hm⟩ := family31
  exact ramanujan_of_equiv level31.family fam31 e rfl hc (by norm_num : (0 : ℝ) < 30) hm ramanujan31

/-- **A level above `31` with `φ ↦ 13` has the bound of Ramanujan**, in the form of `RH.QueensKerr.levels_computed`. -/
theorem exists_level31 : ∃ L : IcoLevel (ZMod 31), L.r = 13 ∧ L.family.Ramanujan :=
  ⟨level31, rfl, ramanujan_level31⟩

/-- **The gap at the level `31`, with no input**: every matter eigenvalue of the operator at `3` is `6 cos θ` at a real angle
and stays `(√9 − 1)² = 4` below the vacuum's touch. It is `RH.QueensKerr.IcoLevel.gap` with its input `ramanujan_level31`. -/
theorem gap_level31 {v : level31.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level31.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level31.family.mass i * v i = 0)
    (hne : v ≠ 0) :
    (∃ θ : ℝ, lam = 6 * Real.cos θ) ∧
      2 * √(level31.family.q : ℝ) * (Real.cosh (RH.TouchStep.touch ((level31.family.q : ℝ) + 1)) - 1) ≤
        2 * √(level31.family.q : ℝ) * Real.cosh (RH.TouchStep.touch ((level31.family.q : ℝ) + 1)) - |lam| ∧
      2 * √(level31.family.q : ℝ) * (Real.cosh (RH.TouchStep.touch ((level31.family.q : ℝ) + 1)) - 1) = 4 :=
  level31.gap ramanujan_level31 hv hperp hne

/-- The kernel's checks at the level `41` against `lv41`: the labels are below 2, invariant under the 120 units, every point is
reached from the representative of its label, the representatives carry their labels, and the ten neighbours count as
`T41`. -/
theorem check41 : (∀ k ≤ 41, lv41.clsOf k < 2) ∧
    (∀ u ∈ units, ∀ k ≤ 41, lv41.clsOf (pt (vmul (7 : ZMod 41) 0 9 u (repv k))) = lv41.clsOf k) ∧
    (∀ k ≤ 41, ∃ u ∈ units, pt (vmul (7 : ZMod 41) 0 9 u (repv (lv41.rep.getD (lv41.clsOf k) 0))) = k) ∧
    (∀ m : Fin 2, lv41.rep.getD m 0 ≤ 41 ∧ lv41.clsOf (lv41.rep.getD m 0) = m) ∧
    (∀ l m : Fin 2, (List.ofFn fun c : Fin 10 =>
      if lv41.clsOf (pt (vmul (7 : ZMod 41) 0 9 (nbrAt c) (repv (lv41.rep.getD l 0)))) = m then 1 else 0).sum =
        fam41.count l m) := by
  decide +kernel

theorem level41_red (q : Q8) (v : Fin 2 → ZMod 41) : toP (level41.red q *ᵥ v) = vmul 7 0 9 q (toP v) :=
  mkLevel_red _ _ _ _ _ _ _ q v

theorem mass41_sum : ∑ m, fam41.mass m = ((41 : ℕ) : ℝ) + 1 := by
  simp [fam41, size41, Fin.sum_univ_two]
  norm_num

/-- **The icosian family at the level `41` is `fam41`**: its classes are the two labels of `lv41`, its counts are `T41`,
and its masses are `40` times the sizes of `fam41`. It joins `RH.QueensKerr.IcoLevel.family`, the operator at `3` defined by
orbits at every level, to the table `RH.QueensKerr.fam41` computed on `P¹(𝔽_41)`. -/
theorem family41 : ∃ e : level41.steps.Cls ≃ Fin 2, (∀ i j, level41.family.count i j = fam41.count (e i) (e j)) ∧
    ∀ i, level41.family.mass i = 40 * fam41.mass (e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := check41
  obtain ⟨e, hc, hm⟩ := exists_equiv level41_red fam41 h1 h2 h3 h4 h5 0 (by decide +kernel) mass41_sum
  exact ⟨e, hc, fun i => by rw [hm i]; norm_num⟩

/-- **The bound of Ramanujan at the level `41`**: the named input of `RH.QueensKerr.IcoLevel.gap`, discharged at this level by
`RH.QueensKerr.ramanujan41` through `family41`. -/
theorem ramanujan_level41 : level41.family.Ramanujan := by
  obtain ⟨e, hc, hm⟩ := family41
  exact ramanujan_of_equiv level41.family fam41 e rfl hc (by norm_num : (0 : ℝ) < 40) hm ramanujan41

/-- **A level above `41` with `φ ↦ 7` has the bound of Ramanujan**, in the form of `RH.QueensKerr.levels_computed`. -/
theorem exists_level41 : ∃ L : IcoLevel (ZMod 41), L.r = 7 ∧ L.family.Ramanujan :=
  ⟨level41, rfl, ramanujan_level41⟩

/-- **The gap at the level `41`, with no input**: every matter eigenvalue of the operator at `3` is `6 cos θ` at a real angle
and stays `(√9 − 1)² = 4` below the vacuum's touch. It is `RH.QueensKerr.IcoLevel.gap` with its input `ramanujan_level41`. -/
theorem gap_level41 {v : level41.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level41.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level41.family.mass i * v i = 0)
    (hne : v ≠ 0) :
    (∃ θ : ℝ, lam = 6 * Real.cos θ) ∧
      2 * √(level41.family.q : ℝ) * (Real.cosh (RH.TouchStep.touch ((level41.family.q : ℝ) + 1)) - 1) ≤
        2 * √(level41.family.q : ℝ) * Real.cosh (RH.TouchStep.touch ((level41.family.q : ℝ) + 1)) - |lam| ∧
      2 * √(level41.family.q : ℝ) * (Real.cosh (RH.TouchStep.touch ((level41.family.q : ℝ) + 1)) - 1) = 4 :=
  level41.gap ramanujan_level41 hv hperp hne

/-- The kernel's checks at the level `61` against `lv61`: the labels are below 3, invariant under the 120 units, every point is
reached from the representative of its label, the representatives carry their labels, and the ten neighbours count as
`T61`. -/
theorem check61 : (∀ k ≤ 61, lv61.clsOf k < 3) ∧
    (∀ u ∈ units, ∀ k ≤ 61, lv61.clsOf (pt (vmul (18 : ZMod 61) 0 11 u (repv k))) = lv61.clsOf k) ∧
    (∀ k ≤ 61, ∃ u ∈ units, pt (vmul (18 : ZMod 61) 0 11 u (repv (lv61.rep.getD (lv61.clsOf k) 0))) = k) ∧
    (∀ m : Fin 3, lv61.rep.getD m 0 ≤ 61 ∧ lv61.clsOf (lv61.rep.getD m 0) = m) ∧
    (∀ l m : Fin 3, (List.ofFn fun c : Fin 10 =>
      if lv61.clsOf (pt (vmul (18 : ZMod 61) 0 11 (nbrAt c) (repv (lv61.rep.getD l 0)))) = m then 1 else 0).sum =
        fam61.count l m) := by
  decide +kernel

theorem level61_red (q : Q8) (v : Fin 2 → ZMod 61) : toP (level61.red q *ᵥ v) = vmul 18 0 11 q (toP v) :=
  mkLevel_red _ _ _ _ _ _ _ q v

theorem mass61_sum : ∑ m, fam61.mass m = ((61 : ℕ) : ℝ) + 1 := by
  simp [fam61, size61, Fin.sum_univ_three]
  norm_num

/-- **The icosian family at the level `61` is `fam61`**: its classes are the three labels of `lv61`, its counts are `T61`,
and its masses are `60` times the sizes of `fam61`. It joins `RH.QueensKerr.IcoLevel.family`, the operator at `3` defined by
orbits at every level, to the table `RH.QueensKerr.fam61` computed on `P¹(𝔽_61)`. -/
theorem family61 : ∃ e : level61.steps.Cls ≃ Fin 3, (∀ i j, level61.family.count i j = fam61.count (e i) (e j)) ∧
    ∀ i, level61.family.mass i = 60 * fam61.mass (e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := check61
  obtain ⟨e, hc, hm⟩ := exists_equiv level61_red fam61 h1 h2 h3 h4 h5 0 (by decide +kernel) mass61_sum
  exact ⟨e, hc, fun i => by rw [hm i]; norm_num⟩

/-- **The bound of Ramanujan at the level `61`**: the named input of `RH.QueensKerr.IcoLevel.gap`, discharged at this level by
`RH.QueensKerr.ramanujan61` through `family61`. -/
theorem ramanujan_level61 : level61.family.Ramanujan := by
  obtain ⟨e, hc, hm⟩ := family61
  exact ramanujan_of_equiv level61.family fam61 e rfl hc (by norm_num : (0 : ℝ) < 60) hm ramanujan61

/-- **A level above `61` with `φ ↦ 18` has the bound of Ramanujan**, in the form of `RH.QueensKerr.levels_computed`. -/
theorem exists_level61 : ∃ L : IcoLevel (ZMod 61), L.r = 18 ∧ L.family.Ramanujan :=
  ⟨level61, rfl, ramanujan_level61⟩

/-- **The gap at the level `61`, with no input**: every matter eigenvalue of the operator at `3` is `6 cos θ` at a real angle
and stays `(√9 − 1)² = 4` below the vacuum's touch. It is `RH.QueensKerr.IcoLevel.gap` with its input `ramanujan_level61`. -/
theorem gap_level61 {v : level61.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level61.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level61.family.mass i * v i = 0)
    (hne : v ≠ 0) :
    (∃ θ : ℝ, lam = 6 * Real.cos θ) ∧
      2 * √(level61.family.q : ℝ) * (Real.cosh (RH.TouchStep.touch ((level61.family.q : ℝ) + 1)) - 1) ≤
        2 * √(level61.family.q : ℝ) * Real.cosh (RH.TouchStep.touch ((level61.family.q : ℝ) + 1)) - |lam| ∧
      2 * √(level61.family.q : ℝ) * (Real.cosh (RH.TouchStep.touch ((level61.family.q : ℝ) + 1)) - 1) = 4 :=
  level61.gap ramanujan_level61 hv hperp hne

end RH.IcosianStitch
