import Vendor.Whole.Dec29.FractalFabric.Drain

/-!
# The way down, and what is left

The second half of `Drain.lean`: the path from the steady flux to rest (`settles`), the signs that stay (`rest_faces`, `rest_count`), why they cannot go (`same_parity`, `area_le`), and light, which cannot drain (`light_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GlugRest

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects

/-! ## The way down -/

/-- What `q` units make each face turn. -/
def turn (L q : ℕ) : ℝ := q * π / (L : ℝ) ^ 2

/-- The turn of each face on the way: first held, then falling to nothing. -/
def kOf (L q : ℕ) (s : ℝ) : ℝ := turn L q * (1 - max (s - 1) 0)

/-- The turn that is common to all links along the second side. -/
def cOf (L q : ℕ) (s : ℝ) : ℝ := (q * π / L - kOf L q s * L) / 2

/-- The closing link: first it is turned until it reverses the axis of the flux, then it stays. -/
def WOf (s : ℝ) : SUN 2 := rot ax2 (π / 2 * min s 1)

/-- The way. -/
def way (L : ℕ) [NeZero L] (q : ℕ) (s : ℝ) : LatticeConfig 2 L := field L q (kOf L q s) (cOf L q s) (WOf s)

/-- The steady flux: every link is a turn about one axis. -/
def steady (L : ℕ) [NeZero L] (q : ℕ) : LatticeConfig 2 L := field L q (turn L q) 0 1

variable {L : ℕ} [NeZero L]

lemma way_c (q : ℕ) (s : ℝ) : 2 * cOf L q s = q * π / L - kOf L q s * L := by unfold cOf; ring

lemma way_early (q : ℕ) {s : ℝ} (hs : s ≤ 1) : kOf L q s = turn L q ∧ cOf L q s = 0 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h : kOf L q s = turn L q := by unfold kOf; rw [max_eq_right (by linarith)]; ring
  refine ⟨h, ?_⟩
  unfold cOf; rw [h]; unfold turn; field_simp; ring

lemma way_W (q : ℕ) (s : ℝ) : WOf s * R (cOf L q s) * (WOf s)⁻¹ = R (-cOf L q s) := by
  rcases le_total s 1 with hs | hs
  · rw [(way_early q hs).2, neg_zero, R_zero]; group
  · have : WOf s = J := by unfold WOf J; rw [min_eq_right hs, mul_one]
    rw [this, J_rev]

lemma way_zero (q : ℕ) : way L q 0 = steady L q := by
  unfold way steady
  rw [(way_early q zero_le_one).1, (way_early q zero_le_one).2]
  congr 1
  unfold WOf; rw [min_eq_left zero_le_one, mul_zero, rot_zero]

lemma continuous_way (q : ℕ) : Continuous (way L q) := by
  have hk : Continuous (kOf L q) := by unfold kOf; fun_prop
  have hc : Continuous (cOf L q) := by unfold cOf; fun_prop
  have hW : Continuous WOf := (continuous_rot ax2).comp (by fun_prop)
  refine continuous_pi fun x => continuous_pi fun μ => ?_
  unfold way field
  split_ifs
  · exact continuous_R.comp ((hk.mul continuous_const).add hc)
  · exact continuous_const.mul hW
  · exact continuous_const

lemma way_price (q : ℕ) (s : ℝ) : twistedAction (tw q) (way L q s) = (L : ℝ) ^ 4 * (1 - cos (kOf L q s)) := price q (way_c q s) (way_W q s)

lemma turn_mem {q : ℕ} (h : (q : ℝ) ≤ (L : ℝ) ^ 2) : 0 ≤ turn L q ∧ turn L q ≤ π := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by have := NeZero.pos L; positivity
  unfold turn
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hL, mul_comm]
  exact mul_le_mul_of_nonneg_left h pi_pos.le

lemma kOf_mem {q : ℕ} (h : (q : ℝ) ≤ (L : ℝ) ^ 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 2) : kOf L q s ∈ Set.Icc (0 : ℝ) π := by
  obtain ⟨h0, h1⟩ := turn_mem h
  have a : 0 ≤ max (s - 1) 0 := le_max_right _ _
  have b : max (s - 1) 0 ≤ 1 := max_le (by linarith [hs.2]) zero_le_one
  unfold kOf
  exact ⟨mul_nonneg h0 (by linarith), (mul_le_of_le_one_right h0 (by linarith)).trans h1⟩

/-- **One glug, start to finish**: from the steady flux of `q` units a continuous path on which the price never rises, falls strictly in its second half, and ends at nothing; at every moment every face of every parallel sheet turns by the same amount. -/
theorem settles {q : ℕ} (h : (q : ℝ) ≤ (L : ℝ) ^ 2) :
    Continuous (way L q) ∧ way L q 0 = steady L q ∧ AntitoneOn (fun s => twistedAction (tw q) (way L q s)) (Set.Icc 0 2) ∧
      (0 < q → StrictAntiOn (fun s => twistedAction (tw q) (way L q s)) (Set.Icc 1 2)) ∧ twistedAction (tw q) (way L q 2) = 0 ∧
        (∀ s x, plaquetteHolonomy (way L q s) x 0 1 = cs (twBit (tw q) x 0 1) * R (kOf L q s)) ∧
          ∀ s x, ∀ μ ν : Fin 4, μ < ν → ν ≠ 1 → plaquetteHolonomy (way L q s) x μ ν = 1 := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 4 := by have := NeZero.pos L; positivity
  obtain ⟨h0, h1⟩ := turn_mem h
  refine ⟨continuous_way q, way_zero q, fun s hs t ht hst => ?_, fun hq s hs t ht hst => ?_, ?_, fun s x => face_turn q (way_c q s) (way_W q s) x, fun s x μ ν hμν hν => face_flat q _ _ _ x hμν hν⟩
  · simp only [way_price]
    have hk : kOf L q t ≤ kOf L q s := by
      unfold kOf
      exact mul_le_mul_of_nonneg_left (by linarith [max_le_max_right (0 : ℝ) (by linarith : s - 1 ≤ t - 1)]) h0
    have := strictAntiOn_cos.antitoneOn (kOf_mem h ht) (kOf_mem h hs) hk
    exact mul_le_mul_of_nonneg_left (by linarith) hL.le
  · simp only [way_price]
    have hp : 0 < turn L q := by have := NeZero.pos L; unfold turn; positivity
    have hk : kOf L q t < kOf L q s := by
      unfold kOf
      rw [max_eq_left (by linarith [ht.1]), max_eq_left (by linarith [hs.1])]
      exact mul_lt_mul_of_pos_left (by linarith) hp
    have := strictAntiOn_cos (kOf_mem h ⟨by linarith [ht.1], ht.2⟩) (kOf_mem h ⟨by linarith [hs.1], hs.2⟩) hk
    exact mul_lt_mul_of_pos_left (by linarith) hL
  · rw [way_price]
    have : kOf L q 2 = 0 := by unfold kOf; rw [max_eq_left (by norm_num)]; ring
    rw [this, cos_zero]; ring

/-! ## What is left -/

lemma negOne_ne : (negOne : SUN 2) ≠ 1 := fun h => by
  have h1 := congrArg c0 h
  rw [c_negOne.1, c_one.1] at h1; norm_num at h1

lemma cs_iff (s : ZMod 2) : cs s = negOne ↔ s = 1 := by
  rcases zmod2_cases s with e | e <;> rw [e]
  · rw [cs_zero]; exact ⟨fun h => absurd h.symm negOne_ne, fun h => absurd h (by decide)⟩
  · rw [cs_one]; simp

/-- **At rest every face is flat but for the sign**: with an odd number of units it stands on one face of each parallel sheet, with an even number on none. -/
theorem rest_faces (q : ℕ) (x : LatticeSite L) :
    (plaquetteHolonomy (way L q 2) x 0 1 = negOne ↔ Odd q ∧ x 0 = 0 ∧ x 1 = 0) ∧ (plaquetteHolonomy (way L q 2) x 0 1 = 1 ∨ plaquetteHolonomy (way L q 2) x 0 1 = negOne) := by
  have hk : kOf L q 2 = 0 := by unfold kOf; rw [max_eq_left (by norm_num)]; ring
  have h : plaquetteHolonomy (way L q 2) x 0 1 = cs (twBit (tw q) x 0 1) := by
    have := face_turn q (way_c (L := L) q 2) (way_W q 2) x
    rw [show R (kOf L q 2) = 1 by rw [hk, R_zero], mul_one] at this
    exact this
  have hb : twBit (tw q) x 0 1 = if x 0 = 0 ∧ x 1 = 0 then (q : ZMod 2) else 0 := rfl
  rw [h]
  constructor
  · rw [cs_iff, hb]
    split_ifs with hx
    · rw [ZMod.natCast_eq_one_iff_odd]; exact ⟨fun ho => ⟨ho, hx⟩, fun ho => ho.1⟩
    · exact ⟨fun ho => absurd ho (by decide), fun ho => absurd ho.2 hx⟩
  · rcases zmod2_cases (twBit (tw q) x 0 1) with e | e <;> rw [e]
    · exact Or.inl cs_zero
    · exact Or.inr cs_one

/-- The signs on the sheet through `x` along `μ`, `ν`. -/
def sheetSum (b : LatticeSite L → ZMod 2) (μ ν : Fin 4) (x : LatticeSite L) : ZMod 2 := ∑ j ∈ range L, ∑ i ∈ range L, b (steps μ i (steps ν j x))

/-- The lines round a sheet whose faces are signs commute up to the sum of the signs. -/
theorem lines_rel {U : LatticeConfig 2 L} {b : LatticeSite L → ZMod 2} {μ ν : Fin 4} (hb : ∀ x, plaquetteHolonomy U x μ ν = cs (b x)) (x : LatticeSite L) :
    TwinObjects.Rel (sheetSum b μ ν x) (line U μ L x) (line U ν L x) := by
  have h1 : ∀ x, line U μ L x * U x ν = cs (∑ i ∈ range L, b (steps μ i x)) * (U x ν * line U μ L (latticeShift x ν)) := fun x => by
    have := line_link hb L x
    rwa [steps_period] at this
  have h2 := line_line h1 L x
  rw [steps_period] at h2
  exact h2

lemma rel_move {s a b : ZMod 2} {A B A' B' g : SUN 2} (h : TwinObjects.Rel s A B) (hA : A * g = cs a * (g * A')) (hB : B * g = cs b * (g * B')) : TwinObjects.Rel s A' B' := by
  have eA : A' = cs a * (g⁻¹ * A * g) := by
    rw [mul_assoc g⁻¹, hA, ← mul_assoc g⁻¹, ← cs_comm, mul_assoc (cs a), ← mul_assoc g⁻¹, inv_mul_cancel, one_mul, ← mul_assoc, cs_mul_self, one_mul]
  have eB : B' = cs b * (g⁻¹ * B * g) := by
    rw [mul_assoc g⁻¹, hB, ← mul_assoc g⁻¹, ← cs_comm, mul_assoc (cs b), ← mul_assoc g⁻¹, inv_mul_cancel, one_mul, ← mul_assoc, cs_mul_self, one_mul]
  unfold TwinObjects.Rel at h ⊢
  rw [eA, eB, cs_mul_cs_mul, cs_mul_cs_mul, add_comm b a, show g⁻¹ * A * g * (g⁻¹ * B * g) = g⁻¹ * (A * B) * g by group, h, show g⁻¹ * B * g * (g⁻¹ * A * g) = g⁻¹ * (B * A) * g by group,
    ← mul_assoc g⁻¹, ← cs_comm, mul_assoc (cs s), mul_assoc (cs s), ← mul_assoc, ← mul_assoc, ← cs_add]
  rw [add_comm (a + b) s, cs_add]
  simp only [mul_assoc]

/-- **In a field whose faces are all signs, the parity on a sheet is the same on every parallel sheet.** -/
theorem same_parity {U : LatticeConfig 2 L} {b : Fin 4 → Fin 4 → LatticeSite L → ZMod 2} (hb : ∀ μ ν x, μ ≠ ν → plaquetteHolonomy U x μ ν = cs (b μ ν x))
    {μ ν ρ : Fin 4} (h1 : μ ≠ ν) (h2 : μ ≠ ρ) (h3 : ν ≠ ρ) (x : LatticeSite L) : sheetSum (b μ ν) μ ν (latticeShift x ρ) = sheetSum (b μ ν) μ ν x := by
  have hA := line_link (fun y => hb μ ρ y h2) L x
  have hB := line_link (fun y => hb ν ρ y h3) L x
  rw [steps_period] at hA hB
  exact TwinObjects.Rel.unique (lines_rel (fun y => hb μ ν y h1) _) (rel_move (lines_rel (fun y => hb μ ν y h1) x) hA hB)

lemma steps_parity {U : LatticeConfig 2 L} {b : Fin 4 → Fin 4 → LatticeSite L → ZMod 2} (hb : ∀ μ ν x, μ ≠ ν → plaquetteHolonomy U x μ ν = cs (b μ ν x))
    {μ ν ρ : Fin 4} (h1 : μ ≠ ν) (h2 : μ ≠ ρ) (h3 : ν ≠ ρ) (k : ℕ) (x : LatticeSite L) : sheetSum (b μ ν) μ ν (steps ρ k x) = sheetSum (b μ ν) μ ν x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [steps_succ, ih, same_parity hb h1 h2 h3]

/-- **An odd flux needs a sign on every parallel sheet**, so at least `L²` of them. -/
theorem area_le {U : LatticeConfig 2 L} {b : Fin 4 → Fin 4 → LatticeSite L → ZMod 2} (hb : ∀ μ ν x, μ ≠ ν → plaquetteHolonomy U x μ ν = cs (b μ ν x))
    (h : sheetSum (b 0 1) 0 1 (0 : LatticeSite L) = 1) : L ^ 2 ≤ (univ.filter fun x : LatticeSite L => b 0 1 x = 1).card := by
  have key : ∀ p : ZMod L × ZMod L, ∃ x ∈ univ.filter (fun x : LatticeSite L => b 0 1 x = 1), (x 2, x 3) = p := by
    rintro ⟨u, v⟩
    have h1 : sheetSum (b 0 1) 0 1 (steps 2 u.val (steps 3 v.val (0 : LatticeSite L))) = 1 := by
      rw [steps_parity hb (by decide) (by decide) (by decide), steps_parity hb (by decide) (by decide) (by decide), h]
    have h2 : sheetSum (b 0 1) 0 1 (steps 2 u.val (steps 3 v.val (0 : LatticeSite L))) ≠ 0 := by rw [h1]; decide
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h2
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hj
    refine ⟨_, mem_filter.2 ⟨mem_univ _, (zmod2_cases _).resolve_left hi⟩, ?_⟩
    simp [steps_eq]
  have hc : (univ : Finset (ZMod L × ZMod L)).card = L ^ 2 := by rw [card_univ, Fintype.card_prod, ZMod.card, sq]
  rw [← hc]
  exact card_le_card_of_surjOn (fun x : LatticeSite L => (x 2, x 3)) fun p _ => by
    obtain ⟨x, hx, he⟩ := key p
    exact ⟨x, by exact_mod_cast hx, he⟩

/-- **The drained unit has exactly `L²` of them**, the least there can be. -/
theorem rest_count {q : ℕ} (hq : Odd q) : (univ.filter fun x : LatticeSite L => plaquetteHolonomy (way L q 2) x 0 1 = negOne).card = L ^ 2 := by
  have e : (univ.filter fun x : LatticeSite L => plaquetteHolonomy (way L q 2) x 0 1 = negOne) = univ.filter fun x : LatticeSite L => x 0 = 0 ∧ x 1 = 0 :=
    filter_congr fun x _ => by rw [(rest_faces q x).1]; exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
  rw [e]
  have hc : (univ : Finset (ZMod L × ZMod L)).card = L ^ 2 := by rw [card_univ, Fintype.card_prod, ZMod.card, sq]
  rw [← hc]
  refine card_nbij' (fun x => (x 2, x 3)) (fun p => ![0, 0, p.1, p.2]) (fun _ _ => mem_univ _) (fun p _ => by simp) (fun x hx => ?_) fun p _ => rfl
  obtain ⟨h0, h1⟩ := (mem_filter.1 hx).2
  funext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · rfl
  · rfl

/-- **A closed sheet of SU(2) takes any even turn**: for every `k` there is a field on which each face of the sheet turns by `k` and all others are flat. -/
theorem any_turn (k : ℝ) : ∃ U : LatticeConfig 2 L, (∀ x, plaquetteHolonomy U x 0 1 = R k) ∧ ∀ x, ∀ μ ν : Fin 4, μ < ν → ν ≠ 1 → plaquetteHolonomy U x μ ν = 1 := by
  refine ⟨field L 0 k (-(k * L / 2)) J, fun x => ?_, fun x μ ν hμν hν => face_flat 0 _ _ _ x hμν hν⟩
  have h := face_turn (L := L) 0 (k := k) (c := -(k * L / 2)) (W := J) (by push_cast; ring) (J_rev _) x
  have hb : twBit (tw 0) x 0 1 = 0 := by
    show (if x 0 = 0 ∧ x 1 = 0 then ((0 : ℕ) : ZMod 2) else 0) = 0
    simp
  rwa [hb, cs_zero, one_mul] at h

/-! ## Light -/

/-- The turns of the faces of a closed sheet multiply to `1` where turns commute. -/
theorem light_total {G : Type*} [CommGroup G] (a b : ZMod L × ZMod L → G) : ∏ p : ZMod L × ZMod L, a p * b (p.1 + 1, p.2) * (a (p.1, p.2 + 1))⁻¹ * (b p)⁻¹ = 1 := by
  have h1 : ∏ p : ZMod L × ZMod L, b (p.1 + 1, p.2) = ∏ p, b p := ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.refl _)).prod_comp b
  have h2 : ∏ p : ZMod L × ZMod L, a (p.1, p.2 + 1) = ∏ p, a p := ((Equiv.refl _).prodCongr (Equiv.addRight (1 : ZMod L))).prod_comp a
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_inv_distrib, prod_inv_distrib, h1, h2, mul_inv_cancel_comm, mul_inv_cancel]

/-- **Light cannot drain**: an even turn `k` of every face of a closed sheet has `L² k` a whole number of full turns. -/
theorem light_holds (a b : ZMod L × ZMod L → Circle) {k : ℝ} (h : ∀ p, a p * b (p.1 + 1, p.2) * (a (p.1, p.2 + 1))⁻¹ * (b p)⁻¹ = Circle.exp k) : ∃ n : ℤ, (L : ℝ) ^ 2 * k = n * (2 * π) := by
  have h1 := light_total a b
  rw [prod_congr rfl fun p _ => h p, prod_const, card_univ, Fintype.card_prod, ZMod.card] at h1
  have h2 : Circle.exp ((L : ℝ) ^ 2 * k) = 1 := by
    have : ∀ m : ℕ, Circle.exp k ^ m = Circle.exp (m * k) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, ← Circle.exp_add]; congr 1; push_cast; ring
    rw [this] at h1
    rw [← h1]; congr 1; push_cast; ring
  exact Circle.exp_eq_one.1 h2

end RH.GlugRest

end

#print axioms RH.GlugRest.settles
#print axioms RH.GlugRest.rest_faces
#print axioms RH.GlugRest.same_parity
#print axioms RH.GlugRest.area_le
#print axioms RH.GlugRest.rest_count
#print axioms RH.GlugRest.any_turn
#print axioms RH.GlugRest.light_holds
