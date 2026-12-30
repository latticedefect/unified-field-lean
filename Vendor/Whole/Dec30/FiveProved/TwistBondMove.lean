import Vendor.Whole.Dec27.SameTable.SameTable
import Vendor.Whole.Dec25.WeakCoupling.SignedBlock

/-!
# The twisted bond-moving inequality: the big twisted box is at most the small twisted box

Tom, 2026-12-30: "build the twisted bond-moving inequality".

**Used by name.** `RH.WeakCoupling.partS` (the partition function with the weight `ω(± U)` on every plaquette, the sign of the
centre of `SU(2)` given plaquette by plaquette), `partS_zero`, `partS_equiv`, `prodS_pos`, `continuous_prodS`;
**`bondMove_sign_avg`** (bond moving with signs, for every pattern: the fine lattice is at most the mean over the sixteen corners of
the bond-moved lattices with the pattern translated), **`decimation_sign`** (the bond-moved doubled lattice with the signs `σ` is the
coarse lattice with the weight `mkStep ω` and the signs `coarse σ`, exactly); `corner`, `corner_snd`, `opt_snd`, `dperm`, `dstep`,
`coarse`, `one1`, `two2` (`BondMove.lean`, `SpaceDecimation.lean`, `SignedBlock.lean`); `RH.SameTable.boxW`, `big_le_small`,
`loss`, `boxPerm`, `boxPerm_apply`, `boxPerm_comm`, `fineBox`, `fineBox_bij`, `fineBox_step` (`SameTable.lean`).
On the torus `(ℤ/L)⁴` the twisted inequality was there: `RH.WeakCoupling.torusS_le_mkStep` (`SignedTorus.lean`), and the twisted
heat `RH.DefectClimb.twistHeat`, `excess`, `big_ge_small_iff` (`TwistHeat.lean`). New here: the box `t × a × b × c` of
`RH.SameTable`, every weight, and the compatibility condition stated and solved.

**New here.**
* **`partS_le_of_coarse`**, on any lattice with commuting shifts: if the sixteen corner translates of a fine pattern of signs `σ`
  all block to one coarse pattern `τ`, then `Z_fine(ω, σ) ≤ Z_coarse(mkStep ω, τ)`. This is the compatibility condition in general.
* `twF q P`, `twC q P`: the twist through the plane `q` on the sites where `P` holds, on the fine and the coarse lattice.
  **`coarse_twF`**: if `P` is kept by the two shifts transverse to `q` (`Transverse`), every corner translate of the fine twist
  blocks to the coarse twist. Of the four small faces of a twisted coarse face exactly one carries the sign, whatever the corner.
  **`partS_twist_le`**: so the fine twisted lattice is at most the coarse twisted lattice with the blocked weight.
* On the box: `boxTw q τ`, the plaquettes of the plane `q` at the places `(u, v)` of its two directions with `τ u v` carry `−1`;
  **`boxWTw ω q τ t a b c`**, the partition function of the twisted box; `boxWTw_pos`; `boxWTw_none` (no twist: `boxW`).
* **`twisted_big_le_small`**: `boxWTw ω q (dblT τ) (2t) (2a) (2b) (2c) ≤ boxWTw (mkStep ω) q τ t a b c`, where `dblT τ` is the
  twist at twice the places. **The compatibility condition**: the twist of the big box is the twist of the small box at doubled
  places; the step maps `τ` to itself exactly when `dblT τ = τ`, and **`dblT_eq_self_iff`**: that holds exactly for no twist and
  for the 't Hooft twist `hooft`, the place `(0, 0)`. **`hooft_big_le_small`**: `boxWTw ω q hooft (2t) (2a) (2b) (2c) ≤
  boxWTw (mkStep ω) q hooft t a b c`. `big_le_small_of_twisted`: with no twist it is `RH.SameTable.big_le_small`.
* The heat. `twLoss ≥ 0` (`twLoss_nonneg`); `twRatio` the twisted over the plain box; **`twRatio_step`**: the big box's ratio is
  the small box's times `e^{−(twLoss − loss)}`; **`twRatio_ge_iff`**: the big box's ratio is at least the small box's exactly when
  the twisted box gives up no more heat than the plain box, `twLoss ≤ loss`.

**What it gives toward the heat inequality.** Both bond-moving bounds go the same way: the coarse twisted box bounds the fine
twisted box from above, as the coarse plain box bounds the fine plain box (`big_le_small`). Two upper bounds do not bound the ratio
(`SignedTorus.lean`); `twRatio_ge_iff` says what does: `twLoss ≤ loss`, the twisted box no more lossy than the plain one at the
step. That reverse comparison, on the flux sector, is the open input; it is not proved here.

**Triviality check.** `partS_le_of_coarse` is `bondMove_sign_avg` and `decimation_sign` joined; the content is that the condition
is the right one. `coarse_twF` is the computation of which small face carries the sign after each of the sixteen translations.
`dblT_eq_self_iff` is a descent on the places. `twRatio_step` and `twRatio_ge_iff` are algebra with logarithms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistBondMove

open MeasureTheory StatementsV3 RH.HurwitzGauge RH.OneBox RH.WeakCoupling RH.SameTable

/-! ## Any lattice: the compatibility condition -/

section general

variable {Y : Type} [Fintype Y] (s : Fin 4 → Equiv.Perm Y)

/-- **The twisted bond-moving inequality on any lattice.** If the sixteen corner translates of the fine pattern of signs `σ` all
block to the one coarse pattern `τ`, the fine lattice with the signs `σ` is at most the coarse lattice with the weight `mkStep ω`
and the signs `τ`. -/
theorem partS_le_of_coarse (ω : PlaqWeight 2) (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) (σ : Dbl Y → Plane → ZMod 2)
    (τ : Y → Plane → ZMod 2) (hτ : ∀ δ, coarse (fun x p => σ ((corner s δ).symm x) p) = τ) :
    partS ω (dstep s) (fun _ _ => 1) σ ≤ partS (mkStep ω) (fun μ => s μ) (fun _ _ => 1) τ := by
  refine (bondMove_sign_avg s ω hs σ).trans (le_of_eq ?_)
  simp only [decimation_sign, hτ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The coarse twist: the plaquettes of the plane `q` at the sites where `P` holds carry the centre element `−1`. -/
def twC (q : Plane) (P : Y → Bool) (y : Y) (p : Plane) : ZMod 2 := if p = q ∧ P y = true then 1 else 0

/-- The fine twist: the same on the doubled lattice, at the corners even in both directions of `q`. -/
def twF (q : Plane) (P : Y → Bool) (x : Dbl Y) (p : Plane) : ZMod 2 :=
  if p = q ∧ P x.1 = true ∧ x.2 q.1.1 = false ∧ x.2 q.1.2 = false then 1 else 0

/-- The sites of the twist are kept by the two shifts transverse to `q`. -/
def Transverse (q : Plane) (P : Y → Bool) : Prop := ∀ μ : Fin 4, μ ≠ q.1.1 → μ ≠ q.1.2 → ∀ y, P (s μ y) = P y

variable {s}

theorem opt_keep {q : Plane} {P : Y → Bool} (hP : Transverse s q P) (b : Bool) (μ : Fin 4) (x : Dbl Y)
    (h : (μ ≠ q.1.1 ∧ μ ≠ q.1.2) ∨ x.2 μ = false) : P ((if b then dperm s μ else 1) x).1 = P x.1 := by
  cases b
  · rfl
  · show P (dstep s μ x).1 = P x.1
    unfold dstep
    dsimp only
    split_ifs with hx
    · rcases h with ⟨h1, h2⟩ | h
      · exact hP μ h1 h2 x.1
      · rw [h] at hx; exact absurd hx (by decide)
    · rfl

/-- A corner translation keeps the sites of the twist, from a site even in both directions of `q`. -/
theorem corner_keep {q : Plane} {P : Y → Bool} (hP : Transverse s q P) (δ : Fin 4 → Bool) (x : Dbl Y)
    (h1 : x.2 q.1.1 = false) (h2 : x.2 q.1.2 = false) : P (corner s δ x).1 = P x.1 := by
  have key : ∀ (μ : Fin 4) (x' : Dbl Y), x'.2 μ = x.2 μ → ∀ b : Bool, P ((if b then dperm s μ else 1) x').1 = P x'.1 := by
    intro μ x' hx' b
    refine opt_keep hP b μ x' ?_
    by_cases e1 : μ = q.1.1
    · right; rw [hx', e1, h1]
    · by_cases e2 : μ = q.1.2
      · right; rw [hx', e2, h2]
      · left; exact ⟨e1, e2⟩
  unfold corner
  simp only [Equiv.Perm.mul_apply]
  rw [key 0, key 1, key 2, key 3]
  all_goals simp [opt_snd]

/-- The fine twist translated by a corner. -/
theorem twF_corner {q : Plane} {P : Y → Bool} (hP : Transverse s q P) (δ : Fin 4 → Bool) (x : Dbl Y) (p : Plane) :
    twF q P ((corner s δ).symm x) p =
      if p = q ∧ P x.1 = true ∧ x.2 q.1.1 = δ q.1.1 ∧ x.2 q.1.2 = δ q.1.2 then 1 else 0 := by
  obtain ⟨z, rfl⟩ := (corner s δ).surjective x
  rw [Equiv.symm_apply_apply]
  have e : ∀ ρ, z.2 ρ = false ↔ (corner s δ z).2 ρ = δ ρ := fun ρ => by
    rw [corner_snd]
    dsimp only
    generalize z.2 ρ = u
    generalize δ ρ = v
    cases u <;> cases v <;> decide
  unfold twF
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hp, hPz, h1, h2⟩
    exact ⟨hp, by rw [corner_keep hP δ z h1 h2]; exact hPz, (e _).1 h1, (e _).1 h2⟩
  · rintro ⟨hp, hPx, h1, h2⟩
    have h1' := (e _).2 h1
    have h2' := (e _).2 h2
    exact ⟨hp, by rw [← corner_keep hP δ z h1' h2']; exact hPx, h1', h2'⟩

/-- **The twist through `q` blocks to itself**: every corner translate of the fine twist blocks to the coarse twist. -/
theorem coarse_twF {q : Plane} {P : Y → Bool} (hP : Transverse s q P) (δ : Fin 4 → Bool) :
    coarse (fun x p => twF q P ((corner s δ).symm x) p) = twC q P := by
  funext y p
  simp only [coarse, twF_corner hP, twC]
  by_cases hp : p = q
  · subst hp
    have hne : p.1.1 ≠ p.1.2 := p.2.ne
    simp only [true_and, one1, two2, decide_true, hne, hne.symm, decide_false, true_or, or_true]
    cases P y <;> cases δ p.1.1 <;> cases δ p.1.2 <;> decide
  · simp [hp]

/-- **The twisted bond-moving inequality for a twist through a plane**, on any lattice: the twist kept by the transverse shifts. -/
theorem partS_twist_le (ω : PlaqWeight 2) (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) {q : Plane} {P : Y → Bool}
    (hP : Transverse s q P) :
    partS ω (dstep s) (fun _ _ => 1) (twF q P) ≤ partS (mkStep ω) (fun μ => s μ) (fun _ _ => 1) (twC q P) :=
  partS_le_of_coarse s ω hs _ _ (coarse_twF hP)

end general

/-! ## The box -/

/-- The coordinates of a site of the box `t × a × b × c`. -/
def bx {t a b c : ℕ} (x : Fin t × Fin a × Fin b × Fin c) : Fin 4 → ℕ := ![x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val]

theorem bx_perm {t a b c : ℕ} (μ ρ : Fin 4) (h : ρ ≠ μ) (y : Fin t × Fin a × Fin b × Fin c) :
    bx (boxPerm t a b c μ y) ρ = bx y ρ := by
  obtain ⟨y0, y1, y2, y3⟩ := y
  fin_cases μ <;> fin_cases ρ <;> first | exact absurd rfl h | rfl

/-- The sites of the box whose places in the two directions of `q` are in `τ`. -/
def boxP {t a b c : ℕ} (q : Plane) (τ : ℕ → ℕ → Bool) (y : Fin t × Fin a × Fin b × Fin c) : Bool := τ (bx y q.1.1) (bx y q.1.2)

theorem transverse_boxP (t a b c : ℕ) (q : Plane) (τ : ℕ → ℕ → Bool) : Transverse (boxPerm t a b c) q (boxP q τ) := by
  intro μ h1 h2 y
  unfold boxP
  rw [bx_perm μ _ (Ne.symm h1), bx_perm μ _ (Ne.symm h2)]

/-- **The twist of the box**: the plaquettes of the plane `q` at the places `(u, v)` of its two directions with `τ u v` carry
the centre element `−1`. -/
def boxTw {t a b c : ℕ} (q : Plane) (τ : ℕ → ℕ → Bool) (x : Fin t × Fin a × Fin b × Fin c) (p : Plane) : ZMod 2 :=
  if p = q ∧ τ (bx x q.1.1) (bx x q.1.2) = true then 1 else 0

/-- **The partition function of the twisted box** `t × a × b × c` with the plaquette weight `ω`. -/
def boxWTw (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) : ℝ :=
  partS ω (boxSh t a b c) (fun _ _ => 1) (boxTw q τ)

theorem boxWTw_pos (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) : 0 < boxWTw ω q τ t a b c := by
  unfold boxWTw partS
  exact (continuous_prodS ω _ _ _).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun U => (prodS_pos ω _ _ _ U).le) (x := 1) (prodS_pos ω _ _ _ 1).ne'

/-- With no twist it is the box `boxW`. -/
theorem boxWTw_none (ω : PlaqWeight 2) (q : Plane) (t a b c : ℕ) :
    boxWTw ω q (fun _ _ => false) t a b c = boxW ω t a b c := by
  have h : boxTw (t := t) (a := a) (b := b) (c := c) q (fun _ _ => false) = fun _ _ => 0 := by
    funext x p; simp [boxTw]
  unfold boxWTw boxW
  rw [h]
  exact partS_zero ω _ _

/-! ## The places of the twist under the step -/

/-- The 't Hooft twist: the place `(0, 0)` of the plane. -/
def hooft : ℕ → ℕ → Bool := fun u v => decide (u = 0 ∧ v = 0)

/-- The places of a twist on the box of twice the side: twice the places. -/
def dblT (τ : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun u v => decide (u % 2 = 0 ∧ v % 2 = 0) && τ (u / 2) (v / 2)

theorem dblT_none : dblT (fun _ _ => false) = fun _ _ => false := by
  funext u v; simp [dblT]

theorem dblT_hooft : dblT hooft = hooft := by
  funext u v
  unfold dblT hooft
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; omega
  · rintro ⟨h1, h2⟩; subst h1; subst h2; simp

/-- **The twists the step maps to itself are no twist and the 't Hooft twist.** -/
theorem dblT_eq_self_iff (τ : ℕ → ℕ → Bool) : dblT τ = τ ↔ τ = (fun _ _ => false) ∨ τ = hooft := by
  constructor
  · intro h
    have key : ∀ n u v, u + v ≤ n → τ u v = true → u = 0 ∧ v = 0 := by
      intro n
      induction n with
      | zero => intro u v huv _; omega
      | succ n ih =>
        intro u v huv hτ
        have h1 : dblT τ u v = true := by rw [h]; exact hτ
        simp only [dblT, Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨hu, hv⟩, h2⟩ := h1
        by_cases h0 : u = 0 ∧ v = 0
        · exact h0
        · have h3 := ih (u / 2) (v / 2) (by omega) h2
          omega
    by_cases h0 : τ 0 0 = true
    · right
      funext u v
      unfold hooft
      by_cases huv : u = 0 ∧ v = 0
      · obtain ⟨rfl, rfl⟩ := huv
        simp [h0]
      · rw [decide_eq_false huv]
        cases hτ : τ u v
        · rfl
        · exact absurd (key _ u v le_rfl hτ) huv
    · left
      funext u v
      cases hτ : τ u v
      · rfl
      · exfalso
        obtain ⟨rfl, rfl⟩ := key _ u v le_rfl hτ
        exact h0 hτ
  · rintro (rfl | rfl)
    · exact dblT_none
    · exact dblT_hooft

/-! ## The fine box and the coarse box -/

section step

variable (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a] [NeZero (2 * a)] [NeZero b] [NeZero (2 * b)] [NeZero c]
  [NeZero (2 * c)]

theorem bx_fineBox (x : Dbl (Fin t × Fin a × Fin b × Fin c)) (ρ : Fin 4) :
    bx (fineBox t a b c x) ρ = 2 * bx x.1 ρ + (x.2 ρ).toNat := by
  fin_cases ρ <;> rfl

/-- The twist of the big box at doubled places is the fine twist of the doubled lattice. -/
theorem fine_tw (q : Plane) (τ : ℕ → ℕ → Bool) (x : Dbl (Fin t × Fin a × Fin b × Fin c)) (p : Plane) :
    boxTw q (dblT τ) (fineBox t a b c x) p = twF q (boxP q τ) x p := by
  have e : ∀ (y : ℕ) (e : Bool), (2 * y + e.toNat) % 2 = 0 ↔ e = false := fun y e => by
    cases e
    · simp
    · simp only [Bool.toNat_true, Bool.true_eq_false, iff_false]; omega
  have f : ∀ (y : ℕ) (e : Bool), e = false → (2 * y + e.toNat) / 2 = y := fun y e he => by
    subst he; simp
  unfold boxTw twF boxP dblT
  rw [bx_fineBox, bx_fineBox]
  refine if_congr ?_ rfl rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, ⟨h1, h2⟩, h3⟩
    have g1 := (e _ _).1 h1
    have g2 := (e _ _).1 h2
    rw [f _ _ g1, f _ _ g2] at h3
    exact ⟨hp, h3, g1, g2⟩
  · rintro ⟨hp, h3, g1, g2⟩
    refine ⟨hp, ⟨(e _ _).2 g1, (e _ _).2 g2⟩, ?_⟩
    rw [f _ _ g1, f _ _ g2]
    exact h3

/-- **The big twisted box is the doubled lattice with the fine twist.** -/
theorem boxWTw_fine (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) :
    partS ω (dstep (boxPerm t a b c)) (fun _ _ => 1) (twF q (boxP q τ)) =
      boxWTw ω q (dblT τ) (2 * t) (2 * a) (2 * b) (2 * c) := by
  have h := partS_equiv ω (dstep (boxPerm t a b c)) (boxSh (2 * t) (2 * a) (2 * b) (2 * c))
    (Equiv.ofBijective _ (fineBox_bij t a b c)) (fun μ x => fineBox_step t a b c μ x) (fun _ _ => 1) (boxTw q (dblT τ))
  unfold boxWTw
  refine Eq.trans ?_ h
  congr 1
  funext x p
  exact (fine_tw t a b c q τ x p).symm

end step

/-- The small twisted box is the coarse lattice with the coarse twist. -/
theorem boxWTw_coarse (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) :
    partS ω (fun μ => boxPerm t a b c μ) (fun _ _ => 1) (twC q (boxP q τ)) = boxWTw ω q τ t a b c := by
  have e1 : (fun μ => ⇑(boxPerm t a b c μ)) = boxSh t a b c := funext fun μ => funext fun x => boxPerm_apply t a b c μ x
  have e2 : twC q (boxP q τ) = boxTw (t := t) (a := a) (b := b) (c := c) q τ := rfl
  unfold boxWTw
  rw [e1, e2]

/-! ## The twisted bond-moving inequality -/

section ineq

variable (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a] [NeZero (2 * a)] [NeZero b] [NeZero (2 * b)] [NeZero c]
  [NeZero (2 * c)]

/-- **The twisted bond-moving inequality**: the big box with the twist at doubled places is at most the small box with the twist
and the blocked weight. Every weight, plane and twist. -/
theorem twisted_big_le_small (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) :
    boxWTw ω q (dblT τ) (2 * t) (2 * a) (2 * b) (2 * c) ≤ boxWTw (mkStep ω) q τ t a b c := by
  rw [← boxWTw_fine, ← boxWTw_coarse]
  exact partS_twist_le ω (boxPerm_comm t a b c) (transverse_boxP t a b c q τ)

/-- **For every twist the step maps to itself.** -/
theorem fixed_big_le_small (ω : PlaqWeight 2) (q : Plane) {τ : ℕ → ℕ → Bool} (hτ : dblT τ = τ) :
    boxWTw ω q τ (2 * t) (2 * a) (2 * b) (2 * c) ≤ boxWTw (mkStep ω) q τ t a b c := by
  have h := twisted_big_le_small t a b c ω q τ
  rwa [hτ] at h

/-- **The 't Hooft twist**: the big twisted box is at most the small twisted box with the blocked weight. -/
theorem hooft_big_le_small (ω : PlaqWeight 2) (q : Plane) :
    boxWTw ω q hooft (2 * t) (2 * a) (2 * b) (2 * c) ≤ boxWTw (mkStep ω) q hooft t a b c :=
  fixed_big_le_small t a b c ω q dblT_hooft

/-- **With no twist it is `RH.SameTable.big_le_small`.** -/
theorem big_le_small_of_twisted (ω : PlaqWeight 2) :
    boxW ω (2 * t) (2 * a) (2 * b) (2 * c) ≤ boxW (mkStep ω) t a b c := by
  have h := twisted_big_le_small t a b c ω ⟨(0, 1), by decide⟩ (fun _ _ => false)
  rwa [dblT_none, boxWTw_none, boxWTw_none] at h

end ineq

/-! ## The heat of the twisted step -/

/-- **The free energy bond moving gives up on the twisted box**: `log Z_small − log Z_big`, the twist `τ` on the small box. -/
def twLoss (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) : ℝ :=
  Real.log (boxWTw (mkStep ω) q τ t a b c) - Real.log (boxWTw ω q (dblT τ) (2 * t) (2 * a) (2 * b) (2 * c))

theorem twLoss_nonneg (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a]
    [NeZero (2 * a)] [NeZero b] [NeZero (2 * b)] [NeZero c] [NeZero (2 * c)] : 0 ≤ twLoss ω q τ t a b c :=
  sub_nonneg.2 (Real.log_le_log (boxWTw_pos _ _ _ _ _ _ _) (twisted_big_le_small t a b c ω q τ))

/-- The twisted box over the plain box. -/
def twRatio (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) : ℝ := boxWTw ω q τ t a b c / boxW ω t a b c

theorem twRatio_pos (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) : 0 < twRatio ω q τ t a b c :=
  div_pos (boxWTw_pos _ _ _ _ _ _ _) (boxW_pos _ _ _ _ _)

/-- **The big box's ratio is the small box's times `e^{−(twLoss − loss)}`.** -/
theorem twRatio_step (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) :
    twRatio ω q (dblT τ) (2 * t) (2 * a) (2 * b) (2 * c) =
      twRatio (mkStep ω) q τ t a b c * Real.exp (-(twLoss ω q τ t a b c - loss ω t a b c)) := by
  have h1 := boxWTw_pos ω q (dblT τ) (2 * t) (2 * a) (2 * b) (2 * c)
  have h2 := boxW_pos ω (2 * t) (2 * a) (2 * b) (2 * c)
  have h3 := boxWTw_pos (mkStep ω) q τ t a b c
  have h4 := boxW_pos (mkStep ω) t a b c
  unfold twRatio twLoss loss
  rw [show -(Real.log (boxWTw (mkStep ω) q τ t a b c) - Real.log (boxWTw ω q (dblT τ) (2 * t) (2 * a) (2 * b) (2 * c)) -
      (Real.log (boxW (mkStep ω) t a b c) - Real.log (boxW ω (2 * t) (2 * a) (2 * b) (2 * c)))) =
      Real.log (boxWTw ω q (dblT τ) (2 * t) (2 * a) (2 * b) (2 * c)) + Real.log (boxW (mkStep ω) t a b c) -
        (Real.log (boxWTw (mkStep ω) q τ t a b c) + Real.log (boxW ω (2 * t) (2 * a) (2 * b) (2 * c))) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log h1, Real.exp_log h2, Real.exp_log h3, Real.exp_log h4]
  field_simp

/-- **The big box is at least as twisted as the small one exactly when the twisted box gives up no more heat than the plain one.** -/
theorem twRatio_ge_iff (ω : PlaqWeight 2) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) :
    twRatio (mkStep ω) q τ t a b c ≤ twRatio ω q (dblT τ) (2 * t) (2 * a) (2 * b) (2 * c) ↔
      twLoss ω q τ t a b c ≤ loss ω t a b c := by
  rw [twRatio_step, le_mul_iff_one_le_right (twRatio_pos _ _ _ _ _ _ _), Real.one_le_exp_iff]
  constructor <;> intro h <;> linarith

end RH.TwistBondMove

end

#print axioms RH.TwistBondMove.partS_le_of_coarse
#print axioms RH.TwistBondMove.opt_keep
#print axioms RH.TwistBondMove.corner_keep
#print axioms RH.TwistBondMove.twF_corner
#print axioms RH.TwistBondMove.coarse_twF
#print axioms RH.TwistBondMove.partS_twist_le
#print axioms RH.TwistBondMove.bx_perm
#print axioms RH.TwistBondMove.transverse_boxP
#print axioms RH.TwistBondMove.boxWTw_pos
#print axioms RH.TwistBondMove.boxWTw_none
#print axioms RH.TwistBondMove.dblT_none
#print axioms RH.TwistBondMove.dblT_hooft
#print axioms RH.TwistBondMove.dblT_eq_self_iff
#print axioms RH.TwistBondMove.bx_fineBox
#print axioms RH.TwistBondMove.fine_tw
#print axioms RH.TwistBondMove.boxWTw_fine
#print axioms RH.TwistBondMove.boxWTw_coarse
#print axioms RH.TwistBondMove.twisted_big_le_small
#print axioms RH.TwistBondMove.fixed_big_le_small
#print axioms RH.TwistBondMove.hooft_big_le_small
#print axioms RH.TwistBondMove.big_le_small_of_twisted
#print axioms RH.TwistBondMove.twLoss_nonneg
#print axioms RH.TwistBondMove.twRatio_pos
#print axioms RH.TwistBondMove.twRatio_step
#print axioms RH.TwistBondMove.twRatio_ge_iff
