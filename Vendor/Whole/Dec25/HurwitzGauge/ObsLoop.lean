import Vendor.Whole.Dec25.HurwitzGauge.ObsStrip

/-!
# A Wilson loop on the 4D lattice at strong coupling, uniformly in the volume

`f` is a continuous class function on `SU(2)`, invariant under inversion, with `|f - 1| ≤ ε < 1`. The theory has `SU(2)` links on
`(ℤ/L)⁴` with product Haar measure and the weight `f` on every face; `faceExp f F` is the expectation of `F`. `loopHol U x μ ν T` is
the holonomy round the `T × 1` rectangle at `x` in the plane `(μ, ν)`, and `loopVar n` its normalised character of spin `n/2`.

* **`loop_expansion`**: for `n ≥ 1`, `L ≥ 3`, `T ≤ L` and any plane,
  `|⟨W_n(T × 1)⟩ - c^T| ≤ (|c| + κ(ε))^T / (1 - ε)^{11 T} - |c|^T`, `c = cf f n = ∫ f χ_n/(n + 1)`,
  `κ(ε) = ((1+ε)⁵ - 1)² + ε ((1+ε)¹⁰ - 1) ≤ 1984 ε²` (`kap_le`).
* **`loop_upper`**: `|⟨W_n(T × 1)⟩| ≤ ((|c| + κ(ε))/(1 - ε)^{11})^T`, at every `T ≤ L`.

The constants do not depend on `L`. The leading term is the surface of least area, one coefficient a plaquette. The correction in
each plaquette is of second order in `ε`, because a surface that leaves the sheet covers the two links `b_j`, `t_j` with two faces.

**What it uses of the lattice.** A link lies on six faces (`card_on_le`); a face that contains two of the `2T` links of the long sides
is a plaquette of the sheet (`on_bb`, `on_tt`, `on_bt`), for which `L ≥ 3` and `T ≤ L` are needed.

**What it is not.** The loop has width one. For a loop of width and length both large the leading surface at integer spin is not the
sheet: a tube of cross-section one plaquette along the perimeter has about `8 (R + T)` faces and screens the source, since the
product of two representations of spin `m/2` contains spin `n/2` for even `n ≤ 2m`. That is an argument, not a theorem here. So no bound `C^{R+T} c^{RT}` is claimed for large rectangles.

**Triviality.** The theorem holds for any such `f`, Wilson's weight included; the only thing it knows of `f` is `ε` and `c`.

Used by name: `Face`, `hol`, `continuous_face`, `Free`, `latticeHaar` (`Dec23/CubeGlue`), `Strip`, `strip_exact` (`ObsStrip.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped Classical

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.CubeGlue

variable {L : ℕ}

/-! ## Faces at a link -/

/-- The link `l` is on the boundary of the face `p`. -/
def On (l : Link L) (p : Face L) : Prop :=
  (p.1, p.2.1.1) = l ∨ (latticeShift p.1 p.2.1.1, p.2.1.2) = l ∨ (latticeShift p.1 p.2.1.2, p.2.1.1) = l ∨ (p.1, p.2.1.2) = l

theorem free_face {l : Link L} {p : Face L} (h : ¬ On l p) : Free l fun U : LatticeConfig 2 L => hol U p := by
  simp only [On, not_or] at h
  exact (((Free.link h.1).mul (Free.link h.2.1)).mul (Free.link h.2.2.1).inv).mul (Free.link h.2.2.2).inv

/-- The face at `y` in the plane of `μ` and `ρ`, in either order. -/
def sqF (y : LatticeSite L) (μ ρ : Fin 4) : Face L :=
  if h : μ < ρ then (y, ⟨(μ, ρ), h⟩) else if h : ρ < μ then (y, ⟨(ρ, μ), h⟩) else (y, ⟨(0, 1), by decide⟩)

theorem face_eq_sqF (x : LatticeSite L) {α γ : Fin 4} (h : α < γ) :
    ((x, ⟨(α, γ), h⟩) : Face L) = sqF x α γ ∧ ((x, ⟨(α, γ), h⟩) : Face L) = sqF x γ α := by
  constructor
  · rw [sqF, dif_pos h]
  · rw [sqF, dif_neg h.asymm, dif_pos h]

theorem weight_sqF {f : SUN 2 → ℝ} (hi : ∀ U, f U⁻¹ = f U) (U : LatticeConfig 2 L) (y : LatticeSite L) {μ ρ : Fin 4} (h : μ ≠ ρ) :
    f (hol U (sqF y μ ρ)) = f (plaquetteHolonomy U y μ ρ) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [sqF, dif_pos h']; rfl
  · rw [sqF, dif_neg h'.asymm, dif_pos h', ← hi]
    congr 1
    simp only [hol, plaquetteHolonomy]; group

/-- The two faces of a direction at a link. -/
theorem on_face {y : LatticeSite L} {μ : Fin 4} {p : Face L} (h : On (y, μ) p) :
    ∃ ρ, ρ ≠ μ ∧ (p = sqF y μ ρ ∨ p = sqF (y - Pi.single ρ 1) μ ρ) := by
  obtain ⟨x, ⟨⟨α, γ⟩, hαγ⟩⟩ := p
  have hαγ' : α < γ := hαγ
  rcases h with h | h | h | h <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h <;> simp only at h1 h2 <;> subst h2
  · exact ⟨γ, hαγ'.ne', Or.inl (by rw [← h1]; exact (face_eq_sqF x hαγ').1)⟩
  · refine ⟨α, hαγ'.ne, Or.inr ?_⟩
    rw [← h1, latticeShift, add_sub_cancel_right]; exact (face_eq_sqF x hαγ').2
  · refine ⟨γ, hαγ'.ne', Or.inr ?_⟩
    rw [← h1, latticeShift, add_sub_cancel_right]; exact (face_eq_sqF x hαγ').1
  · exact ⟨α, hαγ'.ne, Or.inl (by rw [← h1]; exact (face_eq_sqF x hαγ').2)⟩

/-- **A face through two parallel links** is the plaquette between them. -/
theorem on_two {y z : LatticeSite L} {μ : Fin 4} {p : Face L} (h : On (y, μ) p) (h' : On (z, μ) p) (hyz : y ≠ z) :
    ∃ ρ, ρ ≠ μ ∧ ((z = latticeShift y ρ ∧ p = sqF y μ ρ) ∨ (y = latticeShift z ρ ∧ p = sqF z μ ρ)) := by
  obtain ⟨x, ⟨⟨α, γ⟩, hαγ⟩⟩ := p
  have hαγ' : α < γ := hαγ
  have e1 := (face_eq_sqF x hαγ').1
  have e2 := (face_eq_sqF x hαγ').2
  rcases h with h | h | h | h <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h <;> simp only at h1 h2 <;> subst h2 <;>
    rcases h' with h' | h' | h' | h' <;> obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h' <;> simp only at h3 h4 <;>
    first
    | exact absurd (h1.symm.trans h3) hyz
    | exact absurd h4 hαγ'.ne
    | exact absurd h4 hαγ'.ne'
    | exact ⟨γ, hαγ'.ne', Or.inl ⟨by rw [← h1, ← h3], by rw [← h1]; exact e1⟩⟩
    | exact ⟨γ, hαγ'.ne', Or.inr ⟨by rw [← h1, ← h3], by rw [← h3]; exact e1⟩⟩
    | exact ⟨α, hαγ'.ne, Or.inl ⟨by rw [← h1, ← h3], by rw [← h1]; exact e2⟩⟩
    | exact ⟨α, hαγ'.ne, Or.inr ⟨by rw [← h1, ← h3], by rw [← h3]; exact e2⟩⟩

variable [NeZero L]

/-- **At most six faces meet at a link** of the 4D lattice. -/
theorem card_on_le (l : Link L) : (Finset.univ.filter (On l)).card ≤ 6 := by
  obtain ⟨y, μ⟩ := l
  have hsub : Finset.univ.filter (On (y, μ)) ⊆ (((Finset.univ : Finset (Fin 4)).erase μ) ×ˢ (Finset.univ : Finset Bool)).image
      fun q => sqF (if q.2 then y else y - Pi.single q.1 1) μ q.1 := by
    intro p hp
    obtain ⟨ρ, hρ, h | h⟩ := on_face (Finset.mem_filter.1 hp).2
    · exact Finset.mem_image.2 ⟨(ρ, true), by simp [hρ], by simp [h]⟩
    · exact Finset.mem_image.2 ⟨(ρ, false), by simp [hρ], by simp [h]⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-! ## The links of the strip -/

section geometry

variable (x : LatticeSite L) (μ ν : Fin 4)

/-- The `j`-th site along `μ`. -/
def st (j : ℕ) : LatticeSite L := x + Pi.single μ (j : ZMod L)

/-- The links of one long side. -/
def bL (j : ℕ) : Link L := (st x μ j, μ)

/-- The links of the other long side. -/
def tL (j : ℕ) : Link L := (latticeShift (st x μ j) ν, μ)

/-- The rungs. -/
def eL (j : ℕ) : Link L := (st x μ j, ν)

variable {x μ ν}

theorem st_apply_self (j : ℕ) : st x μ j μ = x μ + j := by simp [st]

theorem st_apply_ne (h : ν ≠ μ) (j : ℕ) : st x μ j ν = x ν := by simp [st, h]

theorem st_succ (j : ℕ) : latticeShift (st x μ j) μ = st x μ (j + 1) := by
  rw [latticeShift, st, st, add_assoc, ← Pi.single_add]; push_cast; rfl

theorem cast_inj_of_lt {i j : ℕ} (hi : i < L) (hj : j < L) (h : (i : ZMod L) = j) : i = j := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact Nat.ModEq.eq_of_lt_of_lt h hi hj

theorem st_inj {i j : ℕ} (hi : i < L) (hj : j < L) (h : st x μ i μ = st x μ j μ) : i = j := by
  rw [st_apply_self, st_apply_self] at h
  exact cast_inj_of_lt hi hj (add_left_cancel h)

theorem on_bb {i j : ℕ} (hi : i < L) (hj : j < L) {p : Face L} (h : On (bL x μ i) p) (h' : On (bL x μ j) p) : i = j := by
  by_contra hij
  have hne : st x μ i ≠ st x μ j := fun e => hij (st_inj hi hj (congrFun e μ))
  obtain ⟨ρ, hρ, ⟨e, -⟩ | ⟨e, -⟩⟩ := on_two h h' hne
  · have := congrFun e μ
    rw [shift_of_ne _ hρ.symm] at this
    exact hij (st_inj hi hj this.symm)
  · have := congrFun e μ
    rw [shift_of_ne _ hρ.symm] at this
    exact hij (st_inj hi hj this)

theorem on_tt (hμν : μ ≠ ν) {i j : ℕ} (hi : i < L) (hj : j < L) {p : Face L} (h : On (tL x μ ν i) p) (h' : On (tL x μ ν j) p) :
    i = j := by
  by_contra hij
  have key : ∀ k, latticeShift (st x μ k) ν μ = st x μ k μ := fun k => shift_of_ne _ hμν
  have hne : latticeShift (st x μ i) ν ≠ latticeShift (st x μ j) ν := fun e => hij (st_inj (x := x) hi hj (by
    have := congrFun e μ
    rwa [key, key] at this))
  obtain ⟨ρ, hρ, ⟨e, -⟩ | ⟨e, -⟩⟩ := on_two h h' hne
  · have := congrFun e μ
    rw [shift_of_ne _ hρ.symm, key, key] at this
    exact hij (st_inj hi hj this.symm)
  · have := congrFun e μ
    rw [shift_of_ne _ hρ.symm, key, key] at this
    exact hij (st_inj hi hj this)

theorem on_bt (hL : 3 ≤ L) (hμν : μ ≠ ν) {i j : ℕ} (hi : i < L) (hj : j < L) {p : Face L} (h : On (bL x μ i) p)
    (h' : On (tL x μ ν j) p) : i = j ∧ p = sqF (st x μ i) μ ν := by
  have h1 : (1 : ZMod L) ≠ 0 := one_ne (by omega)
  have h2 : (1 : ZMod L) + 1 ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
  have kμ : latticeShift (st x μ j) ν μ = st x μ j μ := shift_of_ne _ hμν
  have kν : latticeShift (st x μ j) ν ν = x ν + 1 := by rw [shift_self, st_apply_ne hμν.symm]
  have iν : st x μ i ν = x ν := st_apply_ne hμν.symm i
  have hne : st x μ i ≠ latticeShift (st x μ j) ν := fun e => by
    have := congrFun e ν
    rw [kν, iν] at this
    exact h1 (by simpa using this)
  obtain ⟨ρ, hρ, ⟨e, hp⟩ | ⟨e, -⟩⟩ := on_two h h' hne
  · have e1 := congrFun e μ
    rw [shift_of_ne _ hρ.symm, kμ] at e1
    have e2 := congrFun e ν
    rw [kν] at e2
    have hρν : ρ = ν := by
      by_contra hc
      rw [shift_of_ne _ (Ne.symm hc), iν] at e2
      exact h1 (by simpa using e2)
    exact ⟨st_inj hi hj e1.symm, by rw [hp, hρν]⟩
  · exfalso
    have e2 := congrFun e ν
    by_cases hc : ρ = ν
    · subst hc
      rw [shift_self, kν, iν, add_assoc] at e2
      exact h2 (by simpa using e2)
    · rw [shift_of_ne _ (Ne.symm hc), kν, iν] at e2
      exact h1 (by simpa using e2)

theorem on_b_sq (hμν : μ ≠ ν) (j : ℕ) : On (bL x μ j) (sqF (st x μ j) μ ν) := by
  rcases lt_or_gt_of_ne hμν with h | h
  · rw [sqF, dif_pos h]; exact Or.inl rfl
  · rw [sqF, dif_neg h.asymm, dif_pos h]; exact Or.inr (Or.inr (Or.inr rfl))

theorem on_t_sq (hμν : μ ≠ ν) (j : ℕ) : On (tL x μ ν j) (sqF (st x μ j) μ ν) := by
  rcases lt_or_gt_of_ne hμν with h | h
  · rw [sqF, dif_pos h]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [sqF, dif_neg h.asymm, dif_pos h]; exact Or.inr (Or.inl rfl)

end geometry

/-! ## Products of weights near one -/

theorem prod_near {ι : Type*} (s : Finset ι) {a : ι → ℝ} {ε : ℝ} (h : ∀ i, |a i - 1| ≤ ε) :
    |∏ i ∈ s, a i - 1| ≤ (1 + ε) ^ s.card - 1 ∧ |∏ i ∈ s, a i| ≤ (1 + ε) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h0 : 0 ≤ ε := (abs_nonneg _).trans (h i)
    have h1 : |a i| ≤ 1 + ε := by have := abs_add_le (a i - 1) 1; rw [sub_add_cancel, abs_one] at this; linarith [h i]
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    constructor
    · have e : a i * ∏ i ∈ s, a i - 1 = (a i - 1) * ∏ i ∈ s, a i + (∏ i ∈ s, a i - 1) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul (h i) ih.2 (abs_nonneg _) h0
      linarith [ih.1]
    · rw [abs_mul]
      have := mul_le_mul h1 ih.2 (abs_nonneg _) (by linarith)
      linarith

theorem prod_near_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ i, |a i - 1| ≤ ε) {m : ℕ} (hm : s.card ≤ m) :
    |∏ i ∈ s, a i - 1| ≤ (1 + ε) ^ m - 1 := by
  have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ε) hm
  linarith [(prod_near s h).1]

theorem prod_ge {ι : Type*} (s : Finset ι) {a : ι → ℝ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (h : ∀ i, |a i - 1| ≤ ε) {m : ℕ}
    (hm : s.card ≤ m) : (1 - ε) ^ m ≤ ∏ i ∈ s, a i := by
  refine (pow_le_pow_of_le_one (by linarith) (by linarith) hm).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by linarith) fun i _ => by linarith [(abs_le.1 (h i)).1]

/-- **The second-order part**: `((1+ε)⁵ - 1)² + ε ((1+ε)¹⁰ - 1)`. -/
def kap (ε : ℝ) : ℝ := ((1 + ε) ^ 5 - 1) ^ 2 + ε * ((1 + ε) ^ 10 - 1)

theorem pow_sub_one_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (m : ℕ) : 0 ≤ (1 + ε) ^ m - 1 := by
  linarith [one_le_pow₀ (n := m) (by linarith : (1 : ℝ) ≤ 1 + ε)]

theorem kap_nonneg {ε : ℝ} (h0 : 0 ≤ ε) : 0 ≤ kap ε :=
  add_nonneg (sq_nonneg _) (mul_nonneg h0 (pow_sub_one_nonneg h0 10))

theorem pow_sub_one_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (m : ℕ) : (1 + ε) ^ m - 1 ≤ (2 ^ m - 1) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    rw [pow_succ, pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg h0 (sub_nonneg.2 h1))]

theorem kap_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : kap ε ≤ 1984 * ε ^ 2 := by
  have a := pow_sub_one_le h0 h1 5
  have b := pow_sub_one_le h0 h1 10
  have a' := pow_le_pow_left₀ (pow_sub_one_nonneg h0 5) a 2
  have b' := mul_le_mul_of_nonneg_left b h0
  unfold kap
  norm_num at a' b' ⊢
  nlinarith

/-! ## The strip in the lattice -/

section strip

variable (x : LatticeSite L) (μ ν : Fin 4) (f : SUN 2 → ℝ)

/-- The faces at `b_j` other than the plaquette of the sheet. -/
def sideB (j : ℕ) : Finset (Face L) := (Finset.univ.filter (On (bL x μ j))).erase (sqF (st x μ j) μ ν)

/-- The faces at `t_j` other than the plaquette of the sheet. -/
def sideT (j : ℕ) : Finset (Face L) := (Finset.univ.filter (On (tL x μ ν j))).erase (sqF (st x μ j) μ ν)

variable {x μ ν f}

theorem mem_sideB {j : ℕ} {p : Face L} : p ∈ sideB x μ ν j ↔ p ≠ sqF (st x μ j) μ ν ∧ On (bL x μ j) p := by simp [sideB]

theorem mem_sideT {j : ℕ} {p : Face L} : p ∈ sideT x μ ν j ↔ p ≠ sqF (st x μ j) μ ν ∧ On (tL x μ ν j) p := by simp [sideT]

theorem card_sideB (hμν : μ ≠ ν) (j : ℕ) : (sideB x μ ν j).card ≤ 5 := by
  rw [sideB, Finset.card_erase_of_mem (by simp [on_b_sq hμν])]
  have := card_on_le (bL x μ j); omega

theorem card_sideT (hμν : μ ≠ ν) (j : ℕ) : (sideT x μ ν j).card ≤ 5 := by
  rw [sideT, Finset.card_erase_of_mem (by simp [on_t_sq hμν])]
  have := card_on_le (tL x μ ν j); omega

theorem free_prod {s : Finset (Face L)} {l : Link L} (h : ∀ p ∈ s, ¬ On l p) :
    Free l fun U : LatticeConfig 2 L => ∏ p ∈ s, f (hol U p) := fun U g =>
  Finset.prod_congr rfl fun p hp => congrArg f (free_face (h p hp) U g)

theorem continuous_prod_face (hf : Continuous f) (s : Finset (Face L)) :
    Continuous fun U : LatticeConfig 2 L => ∏ p ∈ s, f (hol U p) :=
  continuous_finsetProd _ fun p _ => hf.comp (continuous_face p)

/-- **The strip of `T` plaquettes along `μ`, one step wide in the direction `ν`**, in the lattice with the weight `f`. -/
def latStrip (hf : Continuous f) (hL : 3 ≤ L) (hμν : μ ≠ ν) {T : ℕ} (hT : T ≤ L) (x : LatticeSite L) : Strip L T where
  b := bL x μ
  t := tL x μ ν
  e := eL x μ ν
  β j U := ∏ p ∈ sideB x μ ν j, f (hol U p)
  τ j U := ∏ p ∈ sideT x μ ν j, f (hol U p)
  cβ j := continuous_prod_face hf _
  cτ j := continuous_prod_face hf _
  bb i j hi hj h e := h (on_bb (hi.trans_le hT) (hj.trans_le hT) (on_b_sq hμν i) (e ▸ on_b_sq (x := x) hμν i))
  tt i j hi hj h e := h (on_tt hμν (hi.trans_le hT) (hj.trans_le hT) (on_t_sq hμν i) (e ▸ on_t_sq (x := x) hμν i))
  bt i j hi hj e := by
    have h1 := congrFun (Prod.ext_iff.1 e).1 ν
    simp only [bL, tL] at h1
    rw [shift_self, st_apply_ne hμν.symm, st_apply_ne hμν.symm] at h1
    exact one_ne (L := L) (by omega) (by simpa using h1)
  eb i j e := hμν (Prod.ext_iff.1 e).2.symm
  et i j e := hμν (Prod.ext_iff.1 e).2.symm
  fβ j hj := free_prod fun p hp h => (mem_sideB.1 hp).1
    (on_bt hL hμν (hj.trans_le hT) (hj.trans_le hT) (mem_sideB.1 hp).2 h).2
  fτ j hj := free_prod fun p hp h => (mem_sideT.1 hp).1
    (on_bt hL hμν (hj.trans_le hT) (hj.trans_le hT) h (mem_sideT.1 hp).2).2
  fβ' i j hi hj h := ⟨free_prod fun p hp h' => h (on_bb (hi.trans_le hT) (hj.trans_le hT) h' (mem_sideB.1 hp).2),
    free_prod fun p hp h' => h (on_bt hL hμν (hj.trans_le hT) (hi.trans_le hT) (mem_sideB.1 hp).2 h').1.symm⟩
  fτ' i j hi hj h := ⟨free_prod fun p hp h' => h (on_bt hL hμν (hi.trans_le hT) (hj.trans_le hT) h' (mem_sideT.1 hp).2).1,
    free_prod fun p hp h' => h (on_tt hμν (hi.trans_le hT) (hj.trans_le hT) h' (mem_sideT.1 hp).2)⟩

/-- All the faces at the long sides of the plaquette `j`. -/
def cell (x : LatticeSite L) (μ ν : Fin 4) (j : ℕ) : Finset (Face L) :=
  insert (sqF (st x μ j) μ ν) (sideB x μ ν j ∪ sideT x μ ν j)

theorem on_of_mem_cell (hμν : μ ≠ ν) {j : ℕ} {p : Face L} (h : p ∈ cell x μ ν j) : On (bL x μ j) p ∨ On (tL x μ ν j) p := by
  rcases Finset.mem_insert.1 h with rfl | h
  · exact Or.inl (on_b_sq hμν j)
  · rcases Finset.mem_union.1 h with h | h
    · exact Or.inl (mem_sideB.1 h).2
    · exact Or.inr (mem_sideT.1 h).2

theorem mem_cell_of_on {j : ℕ} {p : Face L} (h : On (bL x μ j) p ∨ On (tL x μ ν j) p) : p ∈ cell x μ ν j := by
  by_cases hp : p = sqF (st x μ j) μ ν
  · rw [hp]; exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
    exact h.imp (fun h => mem_sideB.2 ⟨hp, h⟩) fun h => mem_sideT.2 ⟨hp, h⟩

theorem card_cell (hμν : μ ≠ ν) (j : ℕ) : (cell x μ ν j).card ≤ 11 := by
  have h1 := Finset.card_insert_le (sqF (st x μ j) μ ν) (sideB x μ ν j ∪ sideT x μ ν j)
  have h2 := Finset.card_union_le (sideB x μ ν j) (sideT x μ ν j)
  have h3 := card_sideB (x := x) hμν j
  have h4 := card_sideT (x := x) hμν j
  unfold cell; omega

theorem disjoint_cell (hL : 3 ≤ L) (hμν : μ ≠ ν) {i j : ℕ} (hi : i < L) (hj : j < L) (h : i ≠ j) :
    Disjoint (cell x μ ν i) (cell x μ ν j) := by
  refine Finset.disjoint_left.2 fun p h1 h2 => h ?_
  rcases on_of_mem_cell hμν h1 with a | a <;> rcases on_of_mem_cell hμν h2 with b | b
  · exact on_bb hi hj a b
  · exact (on_bt hL hμν hi hj a b).1
  · exact (on_bt hL hμν hj hi b a).1.symm
  · exact on_tt hμν hi hj a b

theorem sq_latStrip (hf : Continuous f) (hL : 3 ≤ L) (hμν : μ ≠ ν) {T : ℕ} (hT : T ≤ L) (j : ℕ) (U : LatticeConfig 2 L) :
    (latStrip hf hL hμν hT x).sq j U = plaquetteHolonomy U (st x μ j) μ ν := by
  simp only [Strip.sq, latStrip, lk, bL, tL, eL, plaquetteHolonomy, st_succ, mul_assoc]

theorem G_latStrip (hf : Continuous f) (hi : ∀ U, f U⁻¹ = f U) (hL : 3 ≤ L) (hμν : μ ≠ ν) {T : ℕ} (hT : T ≤ L) {j : ℕ} (hj : j < T)
    (U : LatticeConfig 2 L) : (latStrip hf hL hμν hT x).G f j U = ∏ p ∈ cell x μ ν j, f (hol U p) := by
  have hd : Disjoint (sideB x μ ν j) (sideT x μ ν j) := Finset.disjoint_left.2 fun p h1 h2 =>
    (mem_sideB.1 h1).1 (on_bt hL hμν (hj.trans_le hT) (hj.trans_le hT) (mem_sideB.1 h1).2 (mem_sideT.1 h2).2).2
  rw [cell, Finset.prod_insert (by simp [mem_sideB, mem_sideT]), Finset.prod_union hd, Strip.G, sq_latStrip,
    weight_sqF hi U _ hμν, mul_assoc]
  rfl

/-- The faces that are not at a long side. -/
def rest (x : LatticeSite L) (μ ν : Fin 4) (T : ℕ) : Finset (Face L) := ((Finset.range T).biUnion (cell x μ ν))ᶜ

theorem weight_split (hf : Continuous f) (hi : ∀ U, f U⁻¹ = f U) (hL : 3 ≤ L) (hμν : μ ≠ ν) {T : ℕ} (hT : T ≤ L)
    (U : LatticeConfig 2 L) :
    ∏ p, f (hol U p) = (latStrip hf hL hμν hT x).M f T U * ∏ p ∈ rest x μ ν T, f (hol U p) := by
  rw [← Finset.prod_mul_prod_compl ((Finset.range T).biUnion (cell x μ ν)), Finset.prod_biUnion fun i hi' j hj' h =>
    disjoint_cell hL hμν ((Finset.mem_range.1 hi').trans_le hT) ((Finset.mem_range.1 hj').trans_le hT) h]
  congr 1
  exact Finset.prod_congr rfl fun j hj => (G_latStrip hf hi hL hμν hT (Finset.mem_range.1 hj) U).symm

theorem low_rest (hf : Continuous f) (hL : 3 ≤ L) (hμν : μ ≠ ν) {T : ℕ} (hT : T ≤ L) :
    (latStrip hf hL hμν hT x).Low T fun U => ∏ p ∈ rest x μ ν T, f (hol U p) := by
  refine ⟨continuous_prod_face hf _, fun i hi => ?_⟩
  have h : ∀ p ∈ rest x μ ν T, ¬ (On (bL x μ i) p ∨ On (tL x μ ν i) p) := fun p hp h =>
    Finset.mem_compl.1 hp (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, mem_cell_of_on h⟩)
  exact ⟨free_prod fun p hp h' => h p hp (Or.inl h'), free_prod fun p hp h' => h p hp (Or.inr h')⟩

theorem abs_K_le (hf : Continuous f) (hL : 3 ≤ L) (hμν : μ ≠ ν) {T : ℕ} (hT : T ≤ L) {ε : ℝ} (hε : ∀ U, |f U - 1| ≤ ε) (j : ℕ)
    (U : LatticeConfig 2 L) : |(latStrip hf hL hμν hT x).K f j U| ≤ kap ε := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hε 1)
  have hB := prod_near_le (sideB x μ ν j) h0 (fun p => hε (hol U p)) (card_sideB hμν j)
  have hT' := prod_near_le (sideT x μ ν j) h0 (fun p => hε (hol U p)) (card_sideT hμν j)
  set B := ∏ p ∈ sideB x μ ν j, f (hol U p)
  set C := ∏ p ∈ sideT x μ ν j, f (hol U p)
  have ha := pow_sub_one_nonneg h0 5
  have h1 : |(B - 1) * (C - 1)| ≤ ((1 + ε) ^ 5 - 1) ^ 2 := by
    rw [abs_mul, pow_two]; exact mul_le_mul hB hT' (abs_nonneg _) ha
  have h2 : |B * C - 1| ≤ (1 + ε) ^ 10 - 1 := by
    have e : B * C - 1 = (B - 1) * (C - 1) + (B - 1) + (C - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 hB)) hT').trans (le_of_eq ?_))
    ring
  show |(B - 1) * (C - 1) + (f ((latStrip hf hL hμν hT x).sq j U) - 1) * (B * C - 1)| ≤ _
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul]
  exact mul_le_mul (hε _) h2 (abs_nonneg _) h0

end strip

/-! ## The loop -/

/-- **The expectation of `F` in the 4D theory with `SU(2)` links and the weight `f` on every face.** -/
def faceExp (L : ℕ) [NeZero L] (f : SUN 2 → ℝ) (F : LatticeConfig 2 L → ℝ) : ℝ :=
  (∫ U, F U * ∏ p, f (hol U p) ∂latticeHaar 2 L) / ∫ U, ∏ p, f (hol U p) ∂latticeHaar 2 L

/-- A constant factor of the weight drops out of every expectation. -/
theorem faceExp_smul {a : ℝ} (ha : a ≠ 0) (f : SUN 2 → ℝ) (F : LatticeConfig 2 L → ℝ) :
    faceExp L (fun U => a * f U) F = faceExp L f F := by
  unfold faceExp
  have e : ∀ U : LatticeConfig 2 L, F U * ∏ p : Face L, a * f (hol U p) = a ^ Fintype.card (Face L) * (F U * ∏ p, f (hol U p)) :=
    fun U => by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring
  have e' : ∀ U : LatticeConfig 2 L, ∏ p : Face L, a * f (hol U p) = a ^ Fintype.card (Face L) * ∏ p, f (hol U p) :=
    fun U => by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have h1 : ∫ U : LatticeConfig 2 L, F U * ∏ p : Face L, a * f (hol U p) ∂latticeHaar 2 L =
      a ^ Fintype.card (Face L) * ∫ U, F U * ∏ p, f (hol U p) ∂latticeHaar 2 L := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ e)
  have h2 : ∫ U : LatticeConfig 2 L, ∏ p : Face L, a * f (hol U p) ∂latticeHaar 2 L =
      a ^ Fintype.card (Face L) * ∫ U, ∏ p, f (hol U p) ∂latticeHaar 2 L := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ e')
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero _ ha)]

/-- **The holonomy round the `T × 1` rectangle** at `x` in the plane `(μ, ν)`: `T` steps along `μ`, one along `ν`, and back. -/
def loopHol (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) (T : ℕ) : SUN 2 :=
  Strip.row (bL x μ) T U * lk (eL x μ ν T) U * (Strip.row (tL x μ ν) T U)⁻¹ * (lk (eL x μ ν 0) U)⁻¹

/-- **The Wilson loop of spin `n/2`** round the `T × 1` rectangle, normalised to `1` at the identity. -/
def loopVar (n : ℕ) (x : LatticeSite L) (μ ν : Fin 4) (T : ℕ) (U : LatticeConfig 2 L) : ℝ :=
  chiK n (loopHol U x μ ν T) / ((n : ℝ) + 1)

/-- The loop round one plaquette is the character of the plaquette. -/
theorem loopHol_one (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) : loopHol U x μ ν 1 = plaquetteHolonomy U x μ ν := by
  have h0 : st x μ 0 = x := by simp [st]
  have h1 : st x μ 1 = latticeShift x μ := by rw [← st_succ, h0]
  simp [loopHol, Strip.row, lk, bL, tL, eL, plaquetteHolonomy, h0, h1]

theorem two_le_inv_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a * b ≤ 1) : 2 ≤ a⁻¹ + b⁻¹ := by
  have h1 : 1 ≤ a⁻¹ * b⁻¹ := by rw [← mul_inv]; exact (one_le_inv₀ (mul_pos ha hb)).2 h
  have h2 := inv_pos.2 ha
  have h3 := inv_pos.2 hb
  nlinarith [sq_nonneg (a⁻¹ - b⁻¹)]

theorem prod_range_bounds {g : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (T : ℕ) (h : ∀ j, j < T → a ≤ g j ∧ g j ≤ b) :
    a ^ T ≤ ∏ j ∈ Finset.range T, g j ∧ ∏ j ∈ Finset.range T, g j ≤ b ^ T := by
  have e : ∀ c : ℝ, c ^ T = ∏ _j ∈ Finset.range T, c := fun c => by rw [Finset.prod_const, Finset.card_range]
  rw [e a, e b]
  exact ⟨Finset.prod_le_prod (fun _ _ => ha) fun j hj => (h j (Finset.mem_range.1 hj)).1,
    Finset.prod_le_prod (fun j hj => ha.trans (h j (Finset.mem_range.1 hj)).1) fun j hj => (h j (Finset.mem_range.1 hj)).2⟩

theorem loopVar_eq_V {f : SUN 2 → ℝ} (hf : Continuous f) (hL : 3 ≤ L) {T : ℕ} (hT : T ≤ L) (x : LatticeSite L) {μ ν : Fin 4}
    (hμν : μ ≠ ν) (n : ℕ) (U : LatticeConfig 2 L) :
    loopVar n x μ ν T U = (latStrip hf hL hμν hT x).V n T (fun U => (lk (eL x μ ν 0) U)⁻¹) (lk (eL x μ ν T)) U := by
  have e : ∀ A B C E : SUN 2, chiK n (A * B * C * E) = chiK n (E * A * B * C) := fun A B C E => by
    rw [chiK_mul_comm]; simp only [mul_assoc]
  exact congrArg (· / ((n : ℝ) + 1)) (e _ _ _ _)

set_option maxHeartbeats 1600000 in
/-- **The Wilson loop of width one at strong coupling, in four dimensions, uniformly in the volume.** For a class weight within `ε < 1`
of the constant, `n ≥ 1`, any side `L ≥ 3` and length `T ≤ L`, the loop of spin `n/2` is `c^T`, `c = ∫ f χ_n/(n+1)`, up to
`(|c| + κ(ε))^T/(1 - ε)^{11T} - |c|^T`, with `κ(ε) ≤ 1984 ε²`. -/
theorem loop_expansion {f : SUN 2 → ℝ} (hf : Continuous f) (hc : ∀ g U, f (g * U * g⁻¹) = f U) (hi : ∀ U, f U⁻¹ = f U) {ε : ℝ}
    (hε1 : ε < 1) (hε : ∀ U, |f U - 1| ≤ ε) {n : ℕ} (hn : 1 ≤ n) (hL : 3 ≤ L) {T : ℕ} (hT : T ≤ L) (x : LatticeSite L) {μ ν : Fin 4}
    (hμν : μ ≠ ν) :
    |faceExp L f (loopVar n x μ ν T) - cf f n ^ T| ≤ ((|cf f n| + kap ε) / (1 - ε) ^ 11) ^ T - |cf f n| ^ T := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hε 1)
  have hq : 0 < 1 - ε := by linarith
  set d := latStrip hf hL hμν hT x with hd
  let R : LatticeConfig 2 L → ℝ := fun U => ∏ p ∈ rest x μ ν T, f (hol U p)
  have hR : d.Low T R := low_rest hf hL hμν hT
  have hRpos : ∀ U, 0 < R U := fun U =>
    (pow_pos hq _).trans_le (prod_ge (rest x μ ν T) h0 hε1 (fun p => hε (hol U p)) le_rfl)
  have hMb : ∀ U, ((1 - ε) ^ 11) ^ T ≤ d.M f T U ∧ d.M f T U ≤ ((1 + ε) ^ 11) ^ T := fun U => by
    refine prod_range_bounds (pow_pos hq 11).le T fun j hj => ?_
    rw [G_latStrip hf hi hL hμν hT hj]
    have h1 := prod_near_le (cell x μ ν j) h0 (fun p => hε (hol U p)) (card_cell hμν j)
    exact ⟨prod_ge _ h0 hε1 (fun p => hε (hol U p)) (card_cell hμν j), by linarith [(abs_le.1 h1).2]⟩
  have hMlo := fun U => (hMb U).1
  have hMhi := fun U => (hMb U).2
  have : (latticeHaar 2 L).IsOpenPosMeasure := by unfold latticeHaar; infer_instance
  set I := ∫ U, R U ∂latticeHaar 2 L with hI
  set Z := ∫ U, ∏ p, f (hol U p) ∂latticeHaar 2 L with hZ
  have hIpos : 0 < I := hR.1.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun U => (hRpos U).le) (x := fun _ _ => 1) (hRpos _).ne'
  have hZM : Z = ∫ U, d.M f T U * R U ∂latticeHaar 2 L :=
    integral_congr_ae (ae_of_all _ fun U => weight_split hf hi hL hμν hT U)
  have cM := Strip.continuous_M (d := d) hf T
  set lo := ((1 - ε) ^ 11) ^ T with hlo
  set hh := ((1 + ε) ^ 11) ^ T with hhh
  have hlo0 : 0 < lo := by positivity
  have hhh0 : 0 < hh := by positivity
  have hZlo : lo * I ≤ Z := by
    rw [hZM, hI, ← integral_const_mul]
    exact integral_mono (intble (continuous_const.mul hR.1)) (intble (cM.mul hR.1)) fun U =>
      mul_le_mul_of_nonneg_right (hMlo U) (hRpos U).le
  have hZhi : Z ≤ hh * I := by
    rw [hZM, hI, ← integral_const_mul]
    exact integral_mono (intble (cM.mul hR.1)) (intble (continuous_const.mul hR.1)) fun U =>
      mul_le_mul_of_nonneg_right (hMhi U) (hRpos U).le
  have hZ0 : 0 < Z := (mul_pos hlo0 hIpos).trans_le hZlo
  -- the numerator
  have hN : ∫ U, loopVar n x μ ν T U * ∏ p, f (hol U p) ∂latticeHaar 2 L =
      ∫ U, d.V n T (fun U => (lk (d.e 0) U)⁻¹) (lk (d.e T)) U * d.M f T U * R U ∂latticeHaar 2 L := by
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    show loopVar n x μ ν T U * ∏ p, f (hol U p) = _
    rw [weight_split hf hi hL hμν hT U, ← mul_assoc, loopVar_eq_V hf hL hT x hμν]
    rfl
  have hex := Strip.strip_exact (d := d) hf hc hn (kap_nonneg h0) (fun j _ U => abs_K_le hf hL hμν hT hε j U) T le_rfl hR
  have hRabs : ∫ U, |R U| ∂latticeHaar 2 L = I := integral_congr_ae (ae_of_all _ fun U => abs_of_pos (hRpos U))
  rw [← hN, hRabs] at hex
  set N := ∫ U, loopVar n x μ ν T U * ∏ p, f (hol U p) ∂latticeHaar 2 L with hNdef
  set c := cf f n with hcdef
  set r := I / Z with hr
  have hr0 : 0 < r := div_pos hIpos hZ0
  have hr1 : r ≤ lo⁻¹ := by rw [hr, div_le_iff₀ hZ0, ← div_eq_inv_mul, le_div_iff₀ hlo0]; linarith
  have hr2 : hh⁻¹ ≤ r := by rw [hr, le_div_iff₀ hZ0, ← div_eq_inv_mul, div_le_iff₀ hhh0]; linarith
  have hE : faceExp L f (loopVar n x μ ν T) = N / Z := rfl
  have h1 : |N / Z - r * c ^ T| ≤ r * ((|c| + kap ε) ^ T - |c| ^ T) := by
    have e : N / Z - r * c ^ T = (N - c ^ T * I) / Z := by rw [hr]; ring
    rw [e, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
    refine hex.trans (le_of_eq ?_)
    rw [hr]; field_simp
  have hgap : 0 ≤ (|c| + kap ε) ^ T - |c| ^ T :=
    sub_nonneg.2 (pow_le_pow_left₀ (abs_nonneg _) (by linarith [kap_nonneg h0]) T)
  have h2 : |r - 1| ≤ lo⁻¹ - 1 := by
    have hprod : lo * hh ≤ 1 := by
      rw [hlo, hhh, ← mul_pow, ← mul_pow]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (mul_nonneg hq.le (by linarith)) (by nlinarith))
    have := two_le_inv_add_inv hlo0 hhh0 hprod
    rw [abs_le]; constructor <;> linarith
  rw [hE, div_pow, ← hlo]
  have e : N / Z - c ^ T = (N / Z - r * c ^ T) + (r - 1) * c ^ T := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow]
  calc _ ≤ lo⁻¹ * ((|c| + kap ε) ^ T - |c| ^ T) + (lo⁻¹ - 1) * |c| ^ T :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_right hr1 hgap)) (mul_le_mul_of_nonneg_right h2 (by positivity))
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **The loop decays at every length** at least as fast as `(|c| + κ(ε))/(1 - ε)^{11}` a plaquette, uniformly in the volume. -/
theorem loop_upper {f : SUN 2 → ℝ} (hf : Continuous f) (hc : ∀ g U, f (g * U * g⁻¹) = f U) (hi : ∀ U, f U⁻¹ = f U) {ε : ℝ}
    (hε1 : ε < 1) (hε : ∀ U, |f U - 1| ≤ ε) {n : ℕ} (hn : 1 ≤ n) (hL : 3 ≤ L) {T : ℕ} (hT : T ≤ L) (x : LatticeSite L) {μ ν : Fin 4}
    (hμν : μ ≠ ν) : |faceExp L f (loopVar n x μ ν T)| ≤ ((|cf f n| + kap ε) / (1 - ε) ^ 11) ^ T := by
  have h := loop_expansion hf hc hi hε1 hε hn hL hT x hμν
  have h1 := abs_add_le (faceExp L f (loopVar n x μ ν T) - cf f n ^ T) (cf f n ^ T)
  rw [sub_add_cancel, abs_pow] at h1
  linarith

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.on_bt
#print axioms RH.HurwitzGauge.card_on_le
#print axioms RH.HurwitzGauge.loop_expansion
#print axioms RH.HurwitzGauge.loop_upper
