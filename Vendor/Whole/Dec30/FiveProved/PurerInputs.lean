import Vendor.Whole.Dec29.TwoEnds.ManyVacua

/-!
# The two inputs `known_not_enough` left out, brought in: one vacuum at each side and the centre symmetry

Tom, 2026-12-30: "Bring them in".

`RH.TwoEnds.known_not_enough` showed that reflection positivity with the symmetry of the axes (`Box`), the volume bound
(`Extensive`) and the bond-moving inequality (`Known`) do not bound the fine box defect by the coarse one: `m` equal vacua have it
all. Its docstring names the two proved facts it left out: at each finite side the vacuum is simple
(`RH.TransferOperator.transfer_hasRatio`), and the centre symmetry splits the states into electric-flux sectors with the vacuum in
the sector with no flux (`RH.CentreFlux.vacuum_centre_even`, `RH.OneBox.Twist3.leafB_le`, `spectral_leaf`, `sum_leafB`). Here they
are brought in, and the answer is that the no-go extends.

**Used by name.** `RH.TwoEnds.Known` and the style of `known_not_enough`; `RH.OneBox.Box`, `Spectral` (`Box.spec`);
`RH.WeakCoupling.Extensive`, `site`; `RH.SameTable.defB`, `boxW`, `Purer` (`purer_iff_defZ`: `Purer` is literally the comparison
of `defZ` below for `Zf = boxW ω`, `Zc = boxW (mkStep ω)`).

**New here.**
* `VacCentre z`: `z n = ∑ λ_i^n` with `λ_i ≥ 0`, a simple top eigenvalue `λ_{i₀} > 0` with every other `λ_i ≤ r λ_{i₀}`, `r < 1`
  (the spectral form of `HasRatio`), and a label of every eigenvalue by its electric flux in the three directions, the vacuum
  with no flux, each flux sector a sum of powers no larger than the sector with no flux (the form of `Twist3.leafB_le`).
  `VacuumCentre Z`: this at every slice `a × b × c` with sides `≥ 1`; with `Box` it holds in all four directions
  (`VacuumCentre.every`).
* `phases p q`: a vacuum and a flux phase, `Z(t, a, b, c) = p^V + q^V`, `V = t a b c`, the flux phase in the sector odd in the
  first direction. For `0 ≤ q < p` it has `Box`, `Extensive` and `VacuumCentre` (`box_phases`, `extensive_phases`,
  `vacuumCentre_phases`); its ratio at the slice `a × b × c` is `(q/p)^{abc} < 1`.
  `defZ_phases`: its box defect is `2u/(1 + u)²` with `u = (q/p)^{L(2L)³}`; `twoDef_le_iff`: this is increasing in `u`.
* **`known_not_enough_with_vacuum_centre`**: a fine theory and a coarse theory with everything of `Known`, both with one vacuum
  at every side and the centre sectors, the coarse box of defect `0` at every side, the fine box of positive defect at every
  side; so the fine defect at `2L₀` exceeds the coarse one at `L₀` for every `L₀ ≥ 1`: `Purer`'s inequality fails at every box.
* **`not_enough_up_to_half`**: at any box `L₀ ≥ 1` and for any `d < 1/2`, such a pair with the coarse defect `0` and the fine
  defect at `2L₀` above `d`.
* **`purer_phases_iff`**: inside the family, with fine `(p_f, q_f)` and coarse `(p_c, q_c)`, the inequality of `Purer` holds at
  `L₀ ≥ 1` exactly when `p_c q_f¹⁶ ≤ q_c p_f¹⁶`, i.e. `p_c/p_f¹⁶ ≤ q_c/q_f¹⁶`: the step must raise the weight per coarse site of the
  flux phase at least as much as that of the vacuum. With `σ = log(p/q)`, the flux phase's free energy per site above the
  vacuum: `σ_c ≤ 2⁴ σ_f`.
* **`purer_of_cold_vacuum`**: if the step loses nothing on the vacuum (`p_c = p_f¹⁶`), bond moving alone forces the inequality.

**What it teaches.** Every input on the list is a property of one theory alone, except bond moving, which is one-sided. One
vacuum at each side and the centre sectors constrain how a theory's weight sits in its sectors, and say nothing about how the step
moves weight between sectors; the box defect is exactly the weight off the vacuum. So `Purer` needs a sector-resolved statement
about the step itself: the heat bond moving gives up must fall on the flux (or excited) sector at least as strongly, per site, as
on the vacuum. In the phase model this is `σ_c ≤ 16 σ_f`; it has the shape of the tree's leading-order reading in
`RH.YMLight.mk_outruns_iff` (`m_c ≤ 2 m_f` for the tubes, the factor `2` for a mass, `2⁴` here for a free energy per site). The
failure comes from heat on the vacuum alone (`purer_of_cold_vacuum`).

**What it is not.** `phases` is not a gauge theory. One structural fact of the real lattice is not in `VacCentre`: 't Hooft's
duality, by which the twisted partition function is itself a sum of powers in the direction of the flux
(`RH.CentreFlux.tw_box_eq` writes it as the seam partition function `seamZ`). `phases` does not have it: **`not_spectral_twist`**,
its twisted function `p^V − q^V` is not a sum of powers in a side, since a sum of powers has `z(4) ≤ z(2)²` (`Spectral.sq_le`).
Whether `Known`, one vacuum, the centre and the duality together are enough is not settled here. `VacuumCentre` for Wilson's lattice is not proved here either: its pieces are
`transfer_hasRatio`, `vacuum_centre_even` and `FluxThree` for the cubic and box slices.

**Test for triviality.** The structure is read off by hand from two eigenvalues; `defZ_phases` is algebra; the monotonicity is
`2v(1 + u)² − 2u(1 + v)² = 2(v − u)(1 − uv)`. The content is the choice of the model and the criterion `purer_phases_iff`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PurerInputs

open RH.OneBox RH.WeakCoupling RH.SameTable RH.HurwitzGauge RH.TwoEnds

/-! ## The defect of a function of four periods -/

/-- The box defect `1 − Z(2L, 2L, 2L, 2L)/Z(L, 2L, 2L, 2L)²`. -/
def defZ (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : ℝ := 1 - Z (2 * L) (2 * L) (2 * L) (2 * L) / Z L (2 * L) (2 * L) (2 * L) ^ 2

theorem defB_eq_defZ (ω : PlaqWeight 2) (L₀ : ℕ) : defB ω L₀ = defZ (boxW ω) L₀ := rfl

/-- **`Purer` is the comparison of `defZ` for the weight and its step.** -/
theorem purer_iff_defZ (ω : PlaqWeight 2) (L₀ : ℕ) :
    Purer ω L₀ ↔ defZ (boxW ω) (2 * L₀) ≤ defZ (boxW (mkStep ω)) L₀ := Iff.rfl

/-! ## One vacuum at each side and the centre sectors -/

/-- **One vacuum and the centre on one slice**: `z n = ∑ λ_i^n` (`n ≥ 2`, `λ_i ≥ 0`), a simple top eigenvalue `λ_{i₀} > 0` with
every other `λ_i ≤ r λ_{i₀}`, `r < 1`, and an electric flux `flux i` in the three directions for each eigenvalue, the vacuum with
none, each flux sector a sum of powers no larger than the sector with no flux. -/
def VacCentre (z : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (lam : ι → ℝ) (flux : ι → Bool × Bool × Bool) (i₀ : ι) (r : ℝ),
    (∀ i, 0 ≤ lam i) ∧ (∀ n, 2 ≤ n → HasSum (fun i => lam i ^ n) (z n)) ∧
    0 < lam i₀ ∧ 0 ≤ r ∧ r < 1 ∧ (∀ i, i ≠ i₀ → lam i ≤ r * lam i₀) ∧ flux i₀ = (true, true, true) ∧
    ∃ zs : Bool × Bool × Bool → ℕ → ℝ, ∀ e n, 2 ≤ n →
      HasSum (fun i => if flux i = e then lam i ^ n else 0) (zs e n) ∧ zs e n ≤ zs (true, true, true) n

/-- **One vacuum and the centre at every slice** with sides `≥ 1`. -/
def VacuumCentre (Z : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → VacCentre fun t => Z t a b c

/-- With the symmetry of the axes, in every direction. -/
theorem VacuumCentre.every {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (hB : Box Z) (h : VacuumCentre Z) {t a b c : ℕ} (ht : 1 ≤ t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    VacCentre (fun x => Z x a b c) ∧ VacCentre (fun x => Z t x b c) ∧ VacCentre (fun x => Z t a x c) ∧
      VacCentre (fun x => Z t a b x) := by
  refine ⟨h a b c ha hb hc, ?_, ?_, ?_⟩
  · have e : (fun x => Z t x b c) = fun x => Z x t b c := funext fun x => hB.swap₁ t x b c
    rw [e]; exact h t b c ht hb hc
  · have e : (fun x => Z t a x c) = fun x => Z x t a c :=
      funext fun x => (hB.swap₂ t a x c).trans (hB.swap₁ t x a c)
    rw [e]; exact h t a c ht ha hc
  · have e : (fun x => Z t a b x) = fun x => Z x t a b :=
      funext fun x => ((hB.swap₃ t a b x).trans (hB.swap₂ t a x b)).trans (hB.swap₁ t x a b)
    rw [e]; exact h t a b ht ha hb

/-! ## A vacuum and a flux phase -/

/-- **A vacuum and a flux phase**: `p^V + q^V`, `V = t a b c`. -/
def phases (p q : ℝ) (t a b c : ℕ) : ℝ := p ^ (t * a * b * c) + q ^ (t * a * b * c)

theorem phases_eq (p q : ℝ) (a b c n : ℕ) : phases p q n a b c = (p ^ (a * b * c)) ^ n + (q ^ (a * b * c)) ^ n := by
  unfold phases
  rw [← pow_mul, ← pow_mul, show a * b * c * n = n * a * b * c by ring]

theorem hasSum_phases (p q : ℝ) (a b c n : ℕ) :
    HasSum (fun i : Bool => (cond i (p ^ (a * b * c)) (q ^ (a * b * c))) ^ n) (phases p q n a b c) := by
  have h := hasSum_fintype fun i : Bool => (cond i (p ^ (a * b * c)) (q ^ (a * b * c))) ^ n
  rwa [Fintype.sum_bool, cond_true, cond_false, ← phases_eq] at h

theorem box_phases {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : Box (phases p q) where
  pos t a b c := by unfold phases; positivity
  spec a b c := ⟨Bool, fun i => cond i (p ^ (a * b * c)) (q ^ (a * b * c)),
    fun i => by cases i; exacts [pow_nonneg hq _, pow_nonneg hp.le _], fun n _ => hasSum_phases p q a b c n⟩
  swap₁ t a b c := by simp only [phases, show a * t * b * c = t * a * b * c by ring]
  swap₂ t a b c := by simp only [phases, show t * b * a * c = t * a * b * c by ring]
  swap₃ t a b c := by simp only [phases, show t * a * c * b = t * a * b * c by ring]

theorem extensive_phases {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : Extensive (phases p q) := by
  refine ⟨-Real.log p, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 4 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have h1 : Real.log (p ^ (L * L * L * L)) ≤ Real.log (phases p q L L L L) :=
    Real.log_le_log (by positivity) (le_add_of_nonneg_right (pow_nonneg hq _))
  rw [Real.log_pow] at h1
  have e : Real.log p * (L : ℝ) ^ 4 = ((L * L * L * L : ℕ) : ℝ) * Real.log p := by push_cast; ring
  unfold site
  rw [neg_neg, le_div_iff₀ hL0]
  linarith

theorem vol_pos {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : a * b * c ≠ 0 :=
  (Nat.mul_pos (Nat.mul_pos ha hb) hc).ne'

/-- **The phases have one vacuum at every side and the centre sectors**, the flux phase odd in the first direction. -/
theorem vacuumCentre_phases {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hqp : q < p) : VacuumCentre (phases p q) := by
  intro a b c ha hb hc
  have hk := vol_pos ha hb hc
  have hP : 0 < p ^ (a * b * c) := pow_pos hp _
  have hQ : 0 ≤ q ^ (a * b * c) := pow_nonneg hq _
  have hQP : q ^ (a * b * c) ≤ p ^ (a * b * c) := pow_le_pow_left₀ hq hqp.le _
  refine ⟨Bool, fun i => cond i (p ^ (a * b * c)) (q ^ (a * b * c)), fun i => cond i (true, true, true) (false, true, true),
    true, (q / p) ^ (a * b * c), fun i => ?_, fun n _ => hasSum_phases p q a b c n, hP,
    pow_nonneg (div_nonneg hq hp.le) _, pow_lt_one₀ (div_nonneg hq hp.le) ((div_lt_one hp).2 hqp) hk, fun i hi => ?_, rfl,
    fun e n => ∑ i : Bool, if cond i (true, true, true) (false, true, true) = e then
      (cond i (p ^ (a * b * c)) (q ^ (a * b * c))) ^ n else 0,
    fun e n _ => ⟨hasSum_fintype _, ?_⟩⟩
  · cases i; exacts [hQ, hP.le]
  · cases i
    · show q ^ (a * b * c) ≤ (q / p) ^ (a * b * c) * p ^ (a * b * c)
      rw [div_pow, div_mul_cancel₀ _ hP.ne']
    · exact absurd rfl hi
  · have h1 : (q ^ (a * b * c)) ^ n ≤ (p ^ (a * b * c)) ^ n := pow_le_pow_left₀ hQ hQP _
    have h2 : 0 ≤ (q ^ (a * b * c)) ^ n := pow_nonneg hQ _
    have h3 : 0 ≤ (p ^ (a * b * c)) ^ n := pow_nonneg hP.le _
    obtain ⟨e1, e2, e3⟩ := e
    cases e1 <;> cases e2 <;> cases e3 <;> simp <;> linarith

/-! ## The defect of the phases -/

/-- `2u/(1 + u)²`: the defect of two weights in the ratio `u`. -/
def twoDef (u : ℝ) : ℝ := 2 * u / (1 + u) ^ 2

theorem twoDef_le_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v < 1) : twoDef u ≤ twoDef v ↔ u ≤ v := by
  unfold twoDef
  rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
  constructor
  · intro h
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith [mul_pos (sub_pos.2 hc') (sub_pos.2 huv)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 huv.le)]

/-- **The defect of the phases is `2u/(1 + u)²`, `u = (q/p)^{L(2L)³}`.** -/
theorem defZ_phases {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (L : ℕ) :
    defZ (phases p q) L = twoDef ((q / p) ^ (L * (2 * L) * (2 * L) * (2 * L))) := by
  unfold defZ twoDef phases
  have e2 : 2 * L * (2 * L) * (2 * L) * (2 * L) = (L * (2 * L) * (2 * L) * (2 * L)) * 2 := by ring
  rw [e2, pow_mul, pow_mul, div_pow]
  have hP : 0 < p ^ (L * (2 * L) * (2 * L) * (2 * L)) := pow_pos hp _
  have hQ : 0 ≤ q ^ (L * (2 * L) * (2 * L) * (2 * L)) := pow_nonneg hq _
  have hS : 0 < p ^ (L * (2 * L) * (2 * L) * (2 * L)) + q ^ (L * (2 * L) * (2 * L) * (2 * L)) := by positivity
  field_simp
  ring

theorem vol4_ne_zero {L : ℕ} (hL : 1 ≤ L) : L * (2 * L) * (2 * L) * (2 * L) ≠ 0 := by
  have : 0 < L := hL
  positivity

/-- The coarse theory `phases 1 0` (one eigenvalue `1`) is pure at every side. -/
theorem defZ_trivial {L : ℕ} (hL : 1 ≤ L) : defZ (phases 1 0) L = 0 := by
  rw [defZ_phases one_pos le_rfl, zero_div, zero_pow (vol4_ne_zero hL)]
  simp [twoDef]

/-- **A vacuum and a flux phase at the weight `1/2` per site against the pure theory: everything of `Known`.** -/
theorem known_phases {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) : Known (phases (1 / 2) q) (phases 1 0) where
  box := box_phases (by norm_num) hq
  extensive := extensive_phases (by norm_num) hq
  coarse_pos := (box_phases one_pos le_rfl).pos
  moved t a b c ht ha hb hc := by
    have hW : 2 * t * (2 * a) * (2 * b) * (2 * c) ≠ 0 := by
      have : 0 < t := ht
      have : 0 < a := ha
      have : 0 < b := hb
      have : 0 < c := hc
      positivity
    have hV : t * a * b * c ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ht ha) hb) hc).ne'
    unfold phases
    rw [one_pow, zero_pow hV]
    have h1 : (1 / 2 : ℝ) ^ (2 * t * (2 * a) * (2 * b) * (2 * c)) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hW
    have h2 : q ^ (2 * t * (2 * a) * (2 * b) * (2 * c)) ≤ q := pow_le_of_le_one hq (by linarith) hW
    linarith

/-! ## The no-go with one vacuum and the centre -/

/-- **One vacuum at each side and the centre symmetry do not give `Purer` either**: a pair with everything of `Known`, both
with one vacuum at every side and the centre sectors, the coarse box pure at every side, the fine box impure at every side, so
the fine defect at `2L₀` exceeds the coarse one at `L₀` for every `L₀ ≥ 1`. -/
theorem known_not_enough_with_vacuum_centre : ∃ Zf Zc : ℕ → ℕ → ℕ → ℕ → ℝ, Known Zf Zc ∧ Box Zc ∧ Extensive Zc ∧
    VacuumCentre Zf ∧ VacuumCentre Zc ∧ (∀ L, 1 ≤ L → defZ Zc L = 0) ∧ (∀ L, 1 ≤ L → 0 < defZ Zf L) ∧
    ∀ L₀, 1 ≤ L₀ → defZ Zc L₀ < defZ Zf (2 * L₀) := by
  have hf : ∀ L, 1 ≤ L → 0 < defZ (phases (1 / 2) (1 / 4)) L := fun L _ => by
    rw [defZ_phases (by norm_num) (by norm_num)]
    unfold twoDef
    positivity
  refine ⟨phases (1 / 2) (1 / 4), phases 1 0, known_phases (by norm_num) (by norm_num), box_phases one_pos le_rfl,
    extensive_phases one_pos le_rfl, vacuumCentre_phases (by norm_num) (by norm_num) (by norm_num),
    vacuumCentre_phases one_pos le_rfl one_pos, fun L hL => defZ_trivial hL, hf, fun L₀ hL₀ => ?_⟩
  rw [defZ_trivial hL₀]
  exact hf _ (by omega)

/-- **The fine defect is not bounded below `1/2` either**: at any box `L₀ ≥ 1` and for any `d < 1/2`, a pair with all the inputs,
the coarse box pure, and the fine defect at `2L₀` above `d`. -/
theorem not_enough_up_to_half {L₀ : ℕ} (hL : 1 ≤ L₀) {d : ℝ} (hd : d < 1 / 2) :
    ∃ Zf Zc : ℕ → ℕ → ℕ → ℕ → ℝ, Known Zf Zc ∧ Box Zc ∧ Extensive Zc ∧ VacuumCentre Zf ∧ VacuumCentre Zc ∧
      (∀ L, 1 ≤ L → defZ Zc L = 0) ∧ d < defZ Zf (2 * L₀) := by
  obtain ⟨d', hd'⟩ : ∃ d' : ℝ, d' = max d 0 := ⟨_, rfl⟩
  have hd0 : 0 ≤ d' := by rw [hd']; exact le_max_right _ _
  have hd1 : d' < 1 / 2 := by rw [hd']; exact max_lt hd (by norm_num)
  have hdd : d ≤ d' := by rw [hd']; exact le_max_left _ _
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (1 + 2 * d') / 2 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hu1 : u < 1 := by rw [hu]; linarith
  have hg : d' < twoDef u := by
    unfold twoDef
    rw [lt_div_iff₀ (pow_pos (by linarith) 2), hu]
    nlinarith [mul_pos (sub_pos.2 hd1) (by nlinarith [sq_nonneg d'] : (0 : ℝ) < d' ^ 2 + 7 / 2 * d' + 2)]
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * L₀ * (2 * (2 * L₀)) * (2 * (2 * L₀)) * (2 * (2 * L₀)) := ⟨_, rfl⟩
  have hW0 : W ≠ 0 := by
    rw [hW]
    have : 0 < L₀ := hL
    positivity
  have hWpos : (0 : ℝ) < (W : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hW0))
  obtain ⟨x, hx0, hx1, hxW⟩ : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ x ^ W = u :=
    ⟨u ^ (W : ℝ)⁻¹, Real.rpow_nonneg hu0 _, Real.rpow_lt_one hu0 hu1 hWpos, Real.rpow_inv_natCast_pow hu0 hW0⟩
  refine ⟨phases (1 / 2) (x / 2), phases 1 0, known_phases (by linarith) (by linarith), box_phases one_pos le_rfl,
    extensive_phases one_pos le_rfl, vacuumCentre_phases (by norm_num) (by linarith) (by linarith),
    vacuumCentre_phases one_pos le_rfl one_pos, fun L hL => defZ_trivial hL, ?_⟩
  rw [defZ_phases (by norm_num) (by linarith), show x / 2 / (1 / 2) = x by ring, ← hW, hxW]
  linarith

/-! ## What the step must do: the criterion inside the family -/

/-- **`Purer`'s inequality for the phases holds exactly when the step raises the flux phase's weight per site at least as much
as the vacuum's**: `p_c q_f¹⁶ ≤ q_c p_f¹⁶`. -/
theorem purer_phases_iff {pf qf pc qc : ℝ} (hpf : 0 < pf) (hqf : 0 ≤ qf) (hqpf : qf < pf) (hpc : 0 < pc) (hqc : 0 ≤ qc)
    (hqpc : qc < pc) {L₀ : ℕ} (hL : 1 ≤ L₀) :
    defZ (phases pf qf) (2 * L₀) ≤ defZ (phases pc qc) L₀ ↔ pc * qf ^ 16 ≤ qc * pf ^ 16 := by
  rw [defZ_phases hpf hqf, defZ_phases hpc hqc]
  have e : 2 * L₀ * (2 * (2 * L₀)) * (2 * (2 * L₀)) * (2 * (2 * L₀)) = 16 * (L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀)) := by ring
  rw [e, pow_mul]
  have hV0 := vol4_ne_zero hL
  have hf0 : 0 ≤ (qf / pf) ^ 16 := pow_nonneg (div_nonneg hqf hpf.le) _
  have hf1 : (qf / pf) ^ 16 < 1 := pow_lt_one₀ (div_nonneg hqf hpf.le) ((div_lt_one hpf).2 hqpf) (by norm_num)
  have hc0 : 0 ≤ qc / pc := div_nonneg hqc hpc.le
  have hc1 : qc / pc < 1 := (div_lt_one hpc).2 hqpc
  have hu0 : 0 ≤ ((qf / pf) ^ 16) ^ (L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀)) := pow_nonneg hf0 _
  have hu1 : ((qf / pf) ^ 16) ^ (L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀)) < 1 := pow_lt_one₀ hf0 hf1 hV0
  have hv0 : 0 ≤ (qc / pc) ^ (L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀)) := pow_nonneg hc0 _
  have hv1 : (qc / pc) ^ (L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀)) < 1 := pow_lt_one₀ hc0 hc1 hV0
  rw [twoDef_le_iff hu0 hv0 ((mul_le_of_le_one_right hu0 hv1.le).trans_lt hu1), pow_le_pow_iff_left₀ hf0 hc0 hV0, div_pow,
    div_le_div_iff₀ (pow_pos hpf 16) hpc, mul_comm (qf ^ 16) pc]

/-- **No heat on the vacuum, no failure**: if the coarse vacuum weighs exactly the moved fine one (`p_c = p_f¹⁶`), bond moving
alone gives `Purer`'s inequality. -/
theorem purer_of_cold_vacuum {pf qf qc : ℝ} (hpf : 0 < pf) (hqf : 0 ≤ qf) (hqpf : qf < pf) (hqc : 0 ≤ qc)
    (hqpc : qc < pf ^ 16) (hK : Known (phases pf qf) (phases (pf ^ 16) qc)) {L₀ : ℕ} (hL : 1 ≤ L₀) :
    defZ (phases pf qf) (2 * L₀) ≤ defZ (phases (pf ^ 16) qc) L₀ := by
  have hm := hK.moved 1 1 1 1 le_rfl le_rfl le_rfl le_rfl
  have e1 : phases pf qf (2 * 1) (2 * 1) (2 * 1) (2 * 1) = pf ^ 16 + qf ^ 16 := by norm_num [phases]
  have e2 : phases (pf ^ 16) qc 1 1 1 1 = pf ^ 16 + qc := by norm_num [phases]
  rw [e1, e2] at hm
  rw [purer_phases_iff hpf hqf hqpf (pow_pos hpf 16) hqc hqpc hL, mul_comm (pf ^ 16) (qf ^ 16)]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hpf.le 16)

/-! ## What the phases lack -/

/-- **The phases do not have 't Hooft's duality**: their twisted function `p^V − q^V` (the sector with no flux minus the sector
with flux) is not a sum of powers in a side, as the duality would make it; a sum of powers has `z(4) ≤ z(2)²`. -/
theorem not_spectral_twist {p q : ℝ} (hq : 0 < q) (hqp : q < p) {t b c : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ¬ Spectral fun a => p ^ (t * a * b * c) - q ^ (t * a * b * c) := by
  intro h
  have h4 : p ^ (t * (2 * 2) * b * c) - q ^ (t * (2 * 2) * b * c) ≤ (p ^ (t * 2 * b * c) - q ^ (t * 2 * b * c)) ^ 2 :=
    h.sq_le le_rfl
  have e4 : t * (2 * 2) * b * c = t * b * c * 4 := by ring
  have e2 : t * 2 * b * c = t * b * c * 2 := by ring
  rw [e4, e2, pow_mul p _ 4, pow_mul q _ 4, pow_mul p _ 2, pow_mul q _ 2] at h4
  have hQ : 0 < q ^ (t * b * c) := pow_pos hq _
  have hQP : q ^ (t * b * c) < p ^ (t * b * c) := pow_lt_pow_left₀ hqp hq.le (vol_pos ht hb hc)
  have hQP2 : (q ^ (t * b * c)) ^ 2 < (p ^ (t * b * c)) ^ 2 := pow_lt_pow_left₀ hQP hQ.le two_ne_zero
  nlinarith [mul_pos (pow_pos hQ 2) (sub_pos.2 hQP2)]

end RH.PurerInputs

end

#print axioms RH.PurerInputs.purer_iff_defZ
#print axioms RH.PurerInputs.VacuumCentre.every
#print axioms RH.PurerInputs.box_phases
#print axioms RH.PurerInputs.extensive_phases
#print axioms RH.PurerInputs.vacuumCentre_phases
#print axioms RH.PurerInputs.twoDef_le_iff
#print axioms RH.PurerInputs.defZ_phases
#print axioms RH.PurerInputs.defZ_trivial
#print axioms RH.PurerInputs.known_phases
#print axioms RH.PurerInputs.known_not_enough_with_vacuum_centre
#print axioms RH.PurerInputs.not_enough_up_to_half
#print axioms RH.PurerInputs.purer_phases_iff
#print axioms RH.PurerInputs.purer_of_cold_vacuum
#print axioms RH.PurerInputs.not_spectral_twist
