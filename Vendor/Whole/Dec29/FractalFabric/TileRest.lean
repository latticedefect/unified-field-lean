import Vendor.Whole.Dec29.FractalFabric.TileField
import Vendor.Whole.Dec29.FractalFabric.ClogStringGrid
import Vendor.Whole.Dec29.TwistedTorus.Box

/-!
# All tiles at rest are alike

* **`sheet_rigid`**: two flat fields on a closed `l × l` sheet with one unit of flux are gauge transforms of each other. Their two lines round the sheet anticommute, and any two such pairs are turned into each other (`RH.TwistedTorus.quat_pair`).
* **`tile_rigid`**: so a tile at rest with no clog is a gauge transform of the standard one, the same flat sheet at every place and nothing along `2` and `3`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.ClogString RH.GlugRest

variable {l : ℕ} [NeZero l]

/-! ## A flat sheet -/

/-- A flat field on the sheet, one unit of flux through it. -/
def Flat (u v : Sh l → G) : Prop := ∀ x : Sh l, u x * v (x.1 + 1, x.2) * (u (x.1, x.2 + 1))⁻¹ * (v x)⁻¹ = cs (if x = (0, 0) then 1 else 0)

/-- The sheet as a field on `(ℤ/l)⁴`. -/
def lift4 (u v : Sh l → G) : LatticeConfig 2 l := fun x μ => if μ = 0 then u (x 0, x 1) else if μ = 1 then v (x 0, x 1) else 1

lemma lift4_face {u v : Sh l → G} (h : Flat u v) (x : LatticeSite l) : plaquetteHolonomy (lift4 u v) x 0 1 = cs (twBit oneUnit x 0 1) := by
  have h1 := h (x 0, x 1)
  have e : twBit oneUnit x 0 1 = if (x 0, x 1) = ((0, 0) : Sh l) then 1 else 0 := by
    show (if x 0 = 0 ∧ x 1 = 0 then oneUnit (plane 0 1) else 0) = _
    have : oneUnit (plane 0 1) = 1 := by decide
    rw [this]; simp only [Prod.mk.injEq]
  rw [e, ← h1]
  unfold plaquetteHolonomy lift4
  simp [latticeShift]

/-- **The two lines round a flat sheet anticommute.** -/
lemma flat_pair {u v : Sh l → G} (h : Flat u v) : line (lift4 u v) 0 l 0 * line (lift4 u v) 1 l 0 = negOne * (line (lift4 u v) 1 l 0 * line (lift4 u v) 0 l 0) := by
  have h1 := lines_rel (U := lift4 u v) (lift4_face h) 0
  rw [RH.Clog.sheet_sign oneUnit (by decide) 0] at h1
  have : oneUnit (plane 0 1) = 1 := by decide
  rw [this] at h1
  unfold TwinObjects.Rel at h1
  rwa [cs_one] at h1

/-- The gauge transformation, along the first side and then along the second. -/
def row (u u' : Sh l → G) (g : G) : ℕ → G
  | 0 => g
  | a + 1 => (u ((a : ZMod l), 0))⁻¹ * row u u' g a * u' ((a : ZMod l), 0)

/-- And up from there. -/
def col (u v u' v' : Sh l → G) (g : G) (a : ℕ) : ℕ → G
  | 0 => row u u' g a
  | b + 1 => (v ((a : ZMod l), (b : ZMod l)))⁻¹ * col u v u' v' g a b * v' ((a : ZMod l), (b : ZMod l))

lemma row_line (u v u' v' : Sh l → G) (g : G) (n : ℕ) : ∀ (a : ℕ) (x : LatticeSite l), x 0 = a → x 1 = 0 →
    line (lift4 u v) 0 n x * row u u' g (a + n) = row u u' g a * line (lift4 u' v') 0 n x := by
  induction n with
  | zero => intro a x _ _; simp [line]
  | succ n ih =>
    intro a x h0 h1
    have := ih (a + 1) (latticeShift x 0) (by simp [latticeShift, h0]) (by simp [latticeShift, h1])
    rw [show a + (n + 1) = a + 1 + n by ring, line, line, mul_assoc, this]
    simp only [row, lift4, if_true, h0, h1]; group

lemma col_line (u v u' v' : Sh l → G) (g : G) (n : ℕ) : ∀ (b : ℕ) (x : LatticeSite l), x 0 = 0 → x 1 = b →
    line (lift4 u v) 1 n x * col u v u' v' g 0 (b + n) = col u v u' v' g 0 b * line (lift4 u' v') 1 n x := by
  induction n with
  | zero => intro b x _ _; simp [line]
  | succ n ih =>
    intro b x h0 h1
    have := ih (b + 1) (latticeShift x 1) (by simp [latticeShift, h0]) (by simp [latticeShift, h1])
    rw [show b + (n + 1) = b + 1 + n by ring, line, line, mul_assoc, this]
    simp only [col, lift4, if_true, show (1 : Fin 4) ≠ 0 by decide, if_false, h0, h1, Nat.cast_zero]; group

/-- **Any two flat sheets with one unit of flux are gauge transforms of each other.** -/
theorem sheet_rigid {u v u' v' : Sh l → G} (h : Flat u v) (h' : Flat u' v') : ∃ g : Sh l → G, ∀ x : Sh l, u x = g x * u' x * (g (x.1 + 1, x.2))⁻¹ ∧ v x = g x * v' x * (g (x.1, x.2 + 1))⁻¹ := by
  obtain ⟨c, c1, c2⟩ := RH.TwistedTorus.quat_pair (flat_pair h)
  obtain ⟨c', c1', c2'⟩ := RH.TwistedTorus.quat_pair (flat_pair h')
  set g₀ := c * c'⁻¹ with hg
  set A := line (lift4 u v) 0 l 0
  set B := line (lift4 u v) 1 l 0
  set A' := line (lift4 u' v') 0 l 0
  set B' := line (lift4 u' v') 1 l 0
  have p1 : A * g₀ = g₀ * A' := by
    have : A' = c' * RH.TwistedTorus.eI * c'⁻¹ := by rw [← c1']; group
    rw [this, hg, ← mul_assoc, c1]; group
  have p2 : B * g₀ = g₀ * B' := by
    have : B' = c' * RH.TwistedTorus.eJ * c'⁻¹ := by rw [← c2']; group
    rw [this, hg, ← mul_assoc, c2]; group
  set k := col u v u' v' g₀ with hk
  have cl : ((l : ℕ) : ZMod l) = 0 := ZMod.natCast_self l
  have r0 : row u u' g₀ l = g₀ := by
    have := row_line u v u' v' g₀ l 0 0 (by simp) (by simp)
    rw [zero_add] at this
    have e : A * row u u' g₀ l = A * g₀ := this.trans p1.symm
    exact mul_left_cancel e
  have k0 : k 0 l = g₀ := by
    have := col_line u v u' v' g₀ l 0 0 (by simp) (by simp)
    rw [zero_add] at this
    have e : B * k 0 l = B * g₀ := this.trans p2.symm
    exact mul_left_cancel e
  -- one step along the first side, at every height
  have s1 : ∀ a b : ℕ, u ((a : ZMod l), (b : ZMod l)) * k (a + 1) b = k a b * u' ((a : ZMod l), (b : ZMod l)) := fun a b => by
    induction b with
    | zero =>
      show u (a, ((0 : ℕ) : ZMod l)) * row u u' g₀ (a + 1) = row u u' g₀ a * u' (a, ((0 : ℕ) : ZMod l))
      rw [Nat.cast_zero, row]; group
    | succ b ih =>
      have f := h ((a : ZMod l), (b : ZMod l))
      have f' := h' ((a : ZMod l), (b : ZMod l))
      simp only at f f'
      set m := cs (if ((a : ZMod l), (b : ZMod l)) = ((0, 0) : Sh l) then 1 else 0) with hm
      have hmm : m * m = 1 := cs_mul_self _
      have hmc : ∀ X, m * X = X * m := fun X => cs_comm _ X
      show u (a, ((b + 1 : ℕ) : ZMod l)) * ((v (((a + 1 : ℕ) : ZMod l), b))⁻¹ * k (a + 1) b * v' (((a + 1 : ℕ) : ZMod l), b)) = ((v (a, b))⁻¹ * k a b * v' (a, b)) * u' (a, ((b + 1 : ℕ) : ZMod l))
      push_cast
      have e1 : u ((a : ZMod l), (b : ZMod l) + 1) * (v ((a : ZMod l) + 1, b))⁻¹ = m * ((v (a, b))⁻¹ * u (a, b)) := by
        have : u (a, b) * v ((a : ZMod l) + 1, b) = m * v (a, b) * u ((a : ZMod l), (b : ZMod l) + 1) := by rw [← f]; group
        have e : u ((a : ZMod l), (b : ZMod l) + 1) = (v (a, b))⁻¹ * (m * (u (a, b) * v ((a : ZMod l) + 1, b))) := by
          rw [this, mul_assoc m, ← mul_assoc m, hmm, one_mul, inv_mul_cancel_left]
        rw [e, ← mul_assoc (v (a, b))⁻¹ m, ← hmc (v (a, b))⁻¹]; group
      have e2 : u' (a, b) * v' ((a : ZMod l) + 1, b) = m * (v' (a, b) * u' ((a : ZMod l), (b : ZMod l) + 1)) := by rw [← f']; group
      calc _ = (u ((a : ZMod l), (b : ZMod l) + 1) * (v ((a : ZMod l) + 1, b))⁻¹) * k (a + 1) b * v' ((a : ZMod l) + 1, b) := by group
        _ = m * (v (a, b))⁻¹ * (u (a, b) * k (a + 1) b) * v' ((a : ZMod l) + 1, b) := by rw [e1]; group
        _ = m * (v (a, b))⁻¹ * k a b * (u' (a, b) * v' ((a : ZMod l) + 1, b)) := by rw [ih]; group
        _ = m * ((v (a, b))⁻¹ * k a b) * (m * (v' (a, b) * u' ((a : ZMod l), (b : ZMod l) + 1))) := by rw [e2]; group
        _ = m * m * (((v (a, b))⁻¹ * k a b) * (v' (a, b) * u' ((a : ZMod l), (b : ZMod l) + 1))) := by rw [mul_assoc m, ← mul_assoc _ m, ← hmc]; group
        _ = _ := by rw [hmm]; group
  have pr : ∀ a : ℕ, row u u' g₀ (a + l) = row u u' g₀ a := fun a => by
    induction a with
    | zero => rw [zero_add, r0]; rfl
    | succ a ih => rw [show a + 1 + l = a + l + 1 by ring, row, row, ih]; push_cast; rw [cl, add_zero]
  have pa : ∀ a b : ℕ, k (a + l) b = k a b := fun a b => by
    induction b with
    | zero => exact pr a
    | succ b ih =>
      show (v (((a + l : ℕ) : ZMod l), b))⁻¹ * k (a + l) b * v' (((a + l : ℕ) : ZMod l), b) = _
      rw [ih]; push_cast; rw [cl, add_zero]; rfl
  have p0 : ∀ a : ℕ, k a l = k a 0 := fun a => by
    induction a with
    | zero => rw [k0]; rfl
    | succ a ih =>
      have h1 := s1 a l
      have h2 := s1 a 0
      rw [cl, ih] at h1
      rw [Nat.cast_zero] at h2
      exact mul_left_cancel (h1.trans h2.symm)
  have pb : ∀ a b : ℕ, k a (b + l) = k a b := fun a b => by
    induction b with
    | zero => rw [zero_add]; exact p0 a
    | succ b ih =>
      rw [show b + 1 + l = b + l + 1 by ring]
      show (v (a, ((b + l : ℕ) : ZMod l)))⁻¹ * k a (b + l) * v' (a, ((b + l : ℕ) : ZMod l)) = _
      rw [ih]; push_cast; rw [cl, add_zero]; rfl
  have wrap : ∀ z : ZMod l, (z + 1).val = z.val + 1 ∨ ((z + 1).val = 0 ∧ z.val + 1 = l) := fun z => by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (ZMod.val_lt z)) with hz | hz
    · left
      have : z + 1 = ((z.val + 1 : ℕ) : ZMod l) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast_of_lt hz]
    · right
      have : z + 1 = ((z.val + 1 : ℕ) : ZMod l) := by push_cast; rw [ZMod.natCast_zmod_val]
      refine ⟨?_, hz⟩
      rw [this, show z.val + 1 = l from hz, cl, ZMod.val_zero]
  refine ⟨fun x => k x.1.val x.2.val, fun x => ⟨?_, ?_⟩⟩
  · have h1 := s1 x.1.val x.2.val
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
    have h2 : k (x.1 + 1).val x.2.val = k (x.1.val + 1) x.2.val := by
      rcases wrap x.1 with h | ⟨h, h3⟩
      · rw [h]
      · rw [h, h3]; have := pa 0 x.2.val; rw [zero_add] at this; exact this.symm
    show u x = k x.1.val x.2.val * u' x * (k (x.1 + 1).val x.2.val)⁻¹
    rw [h2, ← h1]; group
  · have h2 : k x.1.val (x.2 + 1).val = k x.1.val (x.2.val + 1) := by
      rcases wrap x.2 with h | ⟨h, h3⟩
      · rw [h]
      · rw [h, h3]; exact (p0 _).symm
    show v x = k x.1.val x.2.val * v' x * (k x.1.val (x.2 + 1).val)⁻¹
    rw [h2]
    show v x = k x.1.val x.2.val * v' x * ((v (((x.1.val : ℕ) : ZMod l), ((x.2.val : ℕ) : ZMod l)))⁻¹ * k x.1.val x.2.val * v' (((x.1.val : ℕ) : ZMod l), ((x.2.val : ℕ) : ZMod l)))⁻¹
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; group

/-! ## The tile -/

/-- The standard tile at rest: the same sheet at every place. -/
def std (u v : Sh l → G) : Fld l := fun x _ _ μ => if μ = 0 then u x else if μ = 1 then v x else 1

/-- The transport over the long sheet: along the wall `j = 0`, then up. -/
def trI (F : Fld l) (x : Sh l) : ℕ → G
  | 0 => 1
  | i + 1 => trI F x i * F x i 0 2

/-- And up from there. -/
def tr (F : Fld l) (x : Sh l) (i : ℕ) : ℕ → G
  | 0 => trI F x i
  | j + 1 => tr F x i j * F x i j 3

/-- **A tile at rest is a gauge transform of the standard one.** -/
theorem tile_rigid {b : ℕ} (hb : 2 ≤ b) (p : ℕ × ℕ) {F : Fld l} (h : act b p 0 F = 0) {u v : Sh l → G} (hf : Flat u v) :
    ∃ g : Sh l → ℕ → ℕ → G, ∀ x i j μ, used b i j μ → F x i j μ = ga g (std u v) x i j μ := by
  have t2 : ∀ (x : Sh l) (i j : ℕ), i < b → j ≤ b → tr F x i j * F x i j 2 = tr F x (i + 1) j := fun x i j hi hj => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ih := ih (by omega)
      have f := rest_face h x hi (show j < b by omega) (show (2 : Fin 4) < 3 by decide) (by unfold tf; simp)
      have b0 : bit p 0 x i j 2 3 = 0 := by unfold bit; simp
      rw [b0, cs_zero] at f
      have f' : F x i j 2 * F x (i + 1) j 3 * (F x i (j + 1) 2)⁻¹ * (F x i j 3)⁻¹ = 1 := f
      have f2 : F x i j 3 * F x i (j + 1) 2 = F x i j 2 * F x (i + 1) j 3 := by
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at f'; exact f'.symm
      show tr F x i j * F x i j 3 * F x i (j + 1) 2 = tr F x (i + 1) j * F x (i + 1) j 3
      rw [mul_assoc, f2, ← mul_assoc, ih]
  set F' := ga (tr F) F with hF'
  have e2 : ∀ (x : Sh l) (i j : ℕ), i < b → j ≤ b → F' x i j 2 = 1 := fun x i j hi hj => by
    show tr F x i j * F x i j 2 * (tr F x (i + 1) j)⁻¹ = 1
    rw [t2 x i j hi hj, mul_inv_cancel]
  have e3 : ∀ (x : Sh l) (i j : ℕ), F' x i j 3 = 1 := fun x i j => by
    show tr F x i j * F x i j 3 * (tr F x i (j + 1))⁻¹ = 1
    exact mul_inv_cancel _
  have h' : act b p 0 F' = 0 := by rw [hF', act_gauge]; exact h
  have bz : ∀ (x : Sh l) (i j : ℕ) (μ ν : Fin 4), ν ≠ 1 → bit p 0 x i j μ ν = 0 := fun x i j μ ν hν => by unfold bit; simp [hν]
  have sI : ∀ (x : Sh l) (i j : ℕ) (μ : Fin 4), μ < 2 → i < b → 1 ≤ j → j < b → F' x (i + 1) j μ = F' x i j μ := fun x i j μ hμ hi h1 hj => by
    have f := rest_face h' x hi hj hμ (by unfold tf; simp [h1])
    rw [bz _ _ _ _ _ (by decide), cs_zero] at f
    have s1 : si μ i = i := by unfold si; rw [if_neg hμ.ne]
    have s2 : sj μ j = j := by unfold sj; rw [if_neg (by rintro rfl; exact absurd hμ (by decide))]
    have f' : F' x i j μ * F' (sx μ x) (si μ i) (sj μ j) 2 * (F' x (i + 1) j μ)⁻¹ * (F' x i j 2)⁻¹ = 1 := f
    rw [s1, s2, e2 _ _ _ hi hj.le, e2 _ _ _ hi hj.le, mul_one, inv_one, mul_one] at f'
    exact (mul_inv_eq_one.1 f').symm
  have sJ : ∀ (x : Sh l) (i j : ℕ) (μ : Fin 4), μ < 2 → 1 ≤ i → i < b → j < b → F' x i (j + 1) μ = F' x i j μ := fun x i j μ hμ h1 hi hj => by
    have hμ3 : μ < 3 := lt_trans hμ (by decide)
    have f := rest_face h' x hi hj hμ3 (by unfold tf; simp [h1])
    rw [bz _ _ _ _ _ (by decide), cs_zero] at f
    have f' : F' x i j μ * F' (sx μ x) (si μ i) (sj μ j) 3 * (F' x i (j + 1) μ)⁻¹ * (F' x i j 3)⁻¹ = 1 := f
    rw [e3, e3, mul_one, inv_one, mul_one] at f'
    exact (mul_inv_eq_one.1 f').symm
  have same : ∀ (x : Sh l) (i j : ℕ) (μ : Fin 4), μ < 2 → used b i j μ → F' x i j μ = F' x 1 1 μ := fun x i j μ hμ hu => by
    obtain ⟨hi, hj, -, -, h5⟩ := hu
    have rI : ∀ (j : ℕ), 1 ≤ j → j < b → ∀ i ≤ b, F' x i j μ = F' x 0 j μ := fun j h1 h2 i => by
      induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; rw [sI x i j μ hμ (by omega) h1 h2, ih (by omega)]
    have rJ : ∀ (i : ℕ), 1 ≤ i → i < b → ∀ j ≤ b, F' x i j μ = F' x i 0 μ := fun i h1 h2 j => by
      induction j with
      | zero => intro _; rfl
      | succ j ih => intro hj; rw [sJ x i j μ hμ h1 h2 (by omega), ih (by omega)]
    rcases h5 hμ.ne (by rintro rfl; exact absurd hμ (by decide)) with ⟨a, c⟩ | ⟨a, c⟩
    · rw [rJ i a c j hj, ← rJ i a c 1 (by omega), rI 1 le_rfl (by omega) i hi, ← rI 1 le_rfl (by omega) 1 (by omega)]
    · rw [rI j a c i hi, ← rI j a c 1 (by omega), rJ 1 le_rfl (by omega) j hj, ← rJ 1 le_rfl (by omega) 1 (by omega)]
  have fl : Flat (fun x => F' x 1 1 0) fun x => F' x 1 1 1 := fun x => by
    have f := rest_face h' x (show 1 < b by omega) (show 1 < b by omega) (show (0 : Fin 4) < 1 by decide) (by unfold tf; simp)
    have b1 : bit p 0 x 1 1 0 1 = if x = (0, 0) then 1 else 0 := by unfold bit; simp
    rw [b1] at f
    exact f
  obtain ⟨g, hg⟩ := sheet_rigid fl hf
  refine ⟨fun x i j => (tr F x i j)⁻¹ * g x, fun x i j μ hu => ?_⟩
  have back : F x i j μ = (tr F x i j)⁻¹ * F' x i j μ * tr F (sx μ x) (si μ i) (sj μ j) := by rw [hF']; unfold ga; group
  have goal : F' x i j μ = g x * std u v x i j μ * (g (sx μ x))⁻¹ := by
    rcases four μ with rfl | rfl | rfl | rfl
    · rw [same x i j 0 (by decide) hu]; exact (hg x).1
    · rw [same x i j 1 (by decide) hu]; exact (hg x).2
    · rw [e2 x i j (hu.2.2.1 rfl) hu.2.1]; simp [std, sx]
    · rw [e3 x i j]; simp [std, sx]
  rw [back, goal]
  unfold ga; group

end RH.ThickClog

end

#print axioms RH.ThickClog.sheet_rigid
#print axioms RH.ThickClog.tile_rigid
