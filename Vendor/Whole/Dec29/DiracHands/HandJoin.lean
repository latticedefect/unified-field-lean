import Vendor.Whole.Dec29.DiracHands.HandOver
import Vendor.Whole.Dec29.FractalFabric.ClogLimit

/-!
# The hand-over in one frame: what the short ring gives up, the long faces take

Tom, 2026-12-29: "prove the hand-over in Lean", then "join the two frames into one theorem".

`HandOver.lean` had the two steps on two frames: the short sheet's Stokes identity on the tile's `SU(2)` sheet (`RH.ThickClog.stokes`,
`ring_le_faces`), and the matching of faces in a one-handed field of unit quaternions (`RH.DiracHands.one_hand_turns`). Here both are on one frame:
an `SU(2)` field `V` on any finite lattice `A` with steps `e`, its faces signed by a twist `tw` (the bit of each face, as the tile's `bit` and the
twisted torus's `twBit` are).

* `plaqA`, `curlS`, `wayS`, **`handS`**: the face, its curl relative to its sign, as a unit quaternion through `RH.ClogLimit.qt`, and the defect of
  one hand with every face measured against its sign. **`handS_zero_twist`**: with no twist it is `RH.DiracHands.hand` of the field read as unit
  quaternions.
* **`norm_curlS`**: the signed curl of a face is how far the face is from its sign, `far(face, sign)`, the tile's measure (`fc_far`).
* **`matchS`**: in a field with no defect of one hand, every face is exactly as far from its sign as its crossed face.
* `sh0`, `sh1`, **`sface_sheet`**: the short sheet through a place `x`, the two steps `e 0`, `e 1` closing after `l` steps, read as the tile's
  sheet; its faces are the field's.
* **`ring_le_facesB`**: Stokes with any signs: the commutator of the two lines is within `Σ far(face, sign)` of the sheet's total sign.
* **`hand_over_one`**, the one theorem: in a field that is one-handed relative to its twist, at every place the commutator of the two short lines
  is within `Σ far(long face, its sign)` of the flip the sheet's twist gives, the sum over the long faces across the corner from each face of the
  sheet. **`free_ring_long`**: if the lines commute and the sheet carries one twist, those long faces turn by at least `2` in all;
  **`ring_rests`**: if they are all at their signs, the ring carries its whole flip.
* **`hand_over_approx`**, the same for any field, the defect of one hand charged: the commutator is within `Σ far(long face, its sign) +
  l² √(8 · defect)` of the flip (`term_le`: one term of the defect is at most the whole). So it holds for a field near one hand, as the cheapest
  closed clog is in the limit.

**What it teaches.** The flip cannot leave the short ring except through the long plane: the ring's lines can depart from the flip only by as
much as the long faces crossed with the sheet turn. At the walls, where the long plane is at rest, the ring carries the flip; at the clog, where
the ring is free, the long faces have taken a turn of at least `2`. That is the hand-over, as one inequality.

**Not here.** How small the defect of one hand relative to its twist is for the cheapest clog between walls at rest: `hand_over_approx` charges
it, `hand_over_one` assumes it zero. The closed clog is one-handed in the limit (`RH.ClogLimit.cheapest_one_hand`), in `RH.DiracHands.hand` on the double.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HandJoin

open Finset Quaternion StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP RH.ClogLimit RH.Clog RH.ClogString RH.ThickClog RH.TwinObjects RH.GlugRest

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A)

/-! ## The frame -/

/-- The path of two links from `x`, first along `a`, then along `b`. -/
def path (V : A → Fin 4 → G) (x : A) (a b : Fin 4) : G := V x a * V (x + e a) b

/-- The face at `x` in the plane `a, b`. -/
def plaqA (V : A → Fin 4 → G) (x : A) (a b : Fin 4) : G := path e V x a b * (path e V x b a)⁻¹

/-- The curl of a face relative to its sign, as a unit quaternion. -/
def curlS (V : A → Fin 4 → G) (tw : A → Fin 4 → Fin 4 → ZMod 2) (a b : Fin 4) (x : A) : Q :=
  qt (path e V x a b) - qt (cs (tw x a b) * path e V x b a)

/-- The way round the cell at `x`. -/
def wayS (V : A → Fin 4 → G) (x : A) : Q := qt (V x 0 * V (x + e 0) 1 * V (x + e 0 + e 1) 2 * V (x + e 0 + e 1 + e 2) 3)

/-- **The defect of one hand, relative to the twist.** -/
def handS (tw : A → Fin 4 → Fin 4 → ZMod 2) (σ : ℝ) (V : A → Fin 4 → G) : ℝ :=
  ∑ x, 1 / 4 * S4 fun a b c d =>
    |lc a b c d| * (‖curlS e V tw a b x - (σ * lc a b c d) • (wayS e V x * star (curlS e V tw c d (x + e a + e b)))‖ ^ 2 / 2)

/-- **With no twist it is the defect of one hand of the field read as unit quaternions.** -/
theorem handS_zero_twist (σ : ℝ) (V : A → Fin 4 → G) :
    handS e (fun _ _ _ => 0) σ V = RH.DiracHands.hand e σ (fun x μ => qt (V x μ)) := by
  have hc : ∀ (a b : Fin 4) (x : A), curlS e V (fun _ _ _ => 0) a b x = curl e (fun x μ => qt (V x μ)) a b x := fun a b x => by
    unfold curlS path curl; rw [cs_zero, one_mul, qt_mul, qt_mul]
  have hw : ∀ x : A, wayS e V x = RH.ClogLimit.way e (fun x μ => qt (V x μ)) x := fun x => by
    unfold wayS RH.ClogLimit.way RH.ClogLimit.word; rw [qt_mul, qt_mul, qt_mul]
  unfold handS RH.DiracHands.hand
  simp only [hc, hw]

lemma far_eq_norm (X Y : G) : ‖qt X - qt Y‖ = far X Y :=
  (pow_left_inj₀ (norm_nonneg _) (far_nonneg X Y) two_ne_zero).1 (qt_far X Y)

/-- **The signed curl is how far the face is from its sign.** -/
theorem norm_curlS (V : A → Fin 4 → G) (tw : A → Fin 4 → Fin 4 → ZMod 2) (a b : Fin 4) (x : A) :
    ‖curlS e V tw a b x‖ = far (plaqA e V x a b) (cs (tw x a b)) := by
  unfold curlS
  rw [far_eq_norm, ← far_right (path e V x b a)⁻¹, mul_inv_cancel_right]
  rfl

lemma wayS_unit (V : A → Fin 4 → G) (x : A) : ‖wayS e V x‖ = 1 := qt_unit _

/-- With no defect, every face is its crossed face carried round the corner, both relative to their signs. -/
theorem faceS_of_hand {tw : A → Fin 4 → Fin 4 → ZMod 2} {σ : ℝ} {V : A → Fin 4 → G} (h : handS e tw σ V = 0) (x : A) (a b c d : Fin 4)
    (hl : lc a b c d ≠ 0) : curlS e V tw a b x = (σ * lc a b c d) • (wayS e V x * star (curlS e V tw c d (x + e a + e b))) := by
  set F : A → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun x a b c d =>
    |lc a b c d| * (‖curlS e V tw a b x - (σ * lc a b c d) • (wayS e V x * star (curlS e V tw c d (x + e a + e b)))‖ ^ 2 / 2) with hF
  have F0 : ∀ x a b c d, 0 ≤ F x a b c d := fun x a b c d => mul_nonneg (abs_nonneg _) (by positivity)
  have hx : S4 (F x) = 0 := by
    have hsum : ∑ y, 1 / 4 * S4 (F y) = 0 := h
    have hy : ∀ y ∈ (univ : Finset A), 0 ≤ 1 / 4 * S4 (F y) := fun y _ =>
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 _ _ _ _ _)
    have := (sum_eq_zero_iff_of_nonneg hy).1 hsum x (mem_univ x)
    linarith
  have e4 : F x a b c d = 0 := by
    unfold S4 at hx
    have g1 := (sum_eq_zero_iff_of_nonneg fun a' _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 x a' _ _ _).1 hx a (mem_univ a)
    have g2 := (sum_eq_zero_iff_of_nonneg fun b' _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 x a b' _ _).1 g1 b (mem_univ b)
    have g3 := (sum_eq_zero_iff_of_nonneg fun c' _ => sum_nonneg fun _ _ => F0 x a b c' _).1 g2 c (mem_univ c)
    exact (sum_eq_zero_iff_of_nonneg fun d' _ => F0 x a b c d').1 g3 d (mem_univ d)
  have habs : 0 < |lc a b c d| := abs_pos.2 hl
  have hn : ‖curlS e V tw a b x - (σ * lc a b c d) • (wayS e V x * star (curlS e V tw c d (x + e a + e b)))‖ ^ 2 = 0 := by
    have : |lc a b c d| * (‖curlS e V tw a b x - (σ * lc a b c d) • (wayS e V x * star (curlS e V tw c d (x + e a + e b)))‖ ^ 2 / 2) = 0 := e4
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 habs.ne'
    · linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hn))

/-- **With one hand every face is matched**: each face is exactly as far from its sign as its crossed face. -/
theorem matchS {tw : A → Fin 4 → Fin 4 → ZMod 2} {σ : ℝ} (hσ : |σ| = 1) {V : A → Fin 4 → G} (h : handS e tw σ V = 0) (x : A)
    {a b c d : Fin 4} (hl : lc a b c d ≠ 0) :
    far (plaqA e V x a b) (cs (tw x a b)) = far (plaqA e V (x + e a + e b) c d) (cs (tw (x + e a + e b) c d)) := by
  rw [← norm_curlS, ← norm_curlS, faceS_of_hand e h x a b c d hl]
  have hlc : |lc a b c d| = 1 := by rcases RH.DiracHands.lc_cases a b c d with h0 | h0 | h0 <;> simp_all
  simp only [norm_smul, norm_mul, Quaternion.norm_star, wayS_unit, Real.norm_eq_abs]
  rw [hσ, hlc]; ring

/-! ## Stokes with any signs -/

variable {l : ℕ} [NeZero l]

lemma strip_farB (u v : Sh l → G) (β : ℕ → ℕ → ZMod 2) (b n : ℕ) :
    far (stripL u v b n) (cs (∑ a ∈ range n, β a b)) ≤ ∑ a ∈ range n, far (sface u v a b) (cs (β a b)) := by
  induction n with
  | zero => simp [stripL, cs_zero, far_self]
  | succ n ih =>
    rw [stripL, sum_range_succ, add_comm (∑ a ∈ range n, β a b), cs_add, sum_range_succ]
    calc far (rowL u b n * sface u v n b * (rowL u b n)⁻¹ * stripL u v b n) (cs (β n b) * cs (∑ a ∈ range n, β a b))
        = far (rowL u b n * sface u v n b * (rowL u b n)⁻¹ * stripL u v b n)
            (rowL u b n * cs (β n b) * (rowL u b n)⁻¹ * cs (∑ a ∈ range n, β a b)) := by rw [conj_cs]
      _ ≤ far (rowL u b n * sface u v n b * (rowL u b n)⁻¹) (rowL u b n * cs (β n b) * (rowL u b n)⁻¹) +
            far (stripL u v b n) (cs (∑ a ∈ range n, β a b)) := far_mul _ _ _ _
      _ ≤ _ := by rw [far_conj]; linarith

lemma tot_farB (u v : Sh l → G) (β : ℕ → ℕ → ZMod 2) (n : ℕ) :
    far (zTot u v n) (cs (∑ b ∈ range n, ∑ a ∈ range l, β a b)) ≤ ∑ b ∈ range n, ∑ a ∈ range l, far (sface u v a b) (cs (β a b)) := by
  induction n with
  | zero => simp [zTot, cs_zero, far_self]
  | succ n ih =>
    rw [zTot, sum_range_succ, cs_add, sum_range_succ]
    calc far (zTot u v n * zStrip u v n) (cs (∑ b ∈ range n, ∑ a ∈ range l, β a b) * cs (∑ a ∈ range l, β a n))
        ≤ far (zTot u v n) (cs (∑ b ∈ range n, ∑ a ∈ range l, β a b)) + far (zStrip u v n) (cs (∑ a ∈ range l, β a n)) := far_mul _ _ _ _
      _ ≤ _ := by
          have hs := strip_farB u v β n l
          have hc := far_conj (colL v 0 n) (stripL u v n l) (cs (∑ a ∈ range l, β a n))
          rw [conj_cs] at hc
          have e : far (zStrip u v n) (cs (∑ a ∈ range l, β a n)) = far (stripL u v n l) (cs (∑ a ∈ range l, β a n)) := by
            unfold zStrip; exact hc
          linarith

lemma cs_inv (s : ZMod 2) : (cs s)⁻¹ = cs s := inv_eq_of_mul_eq_one_left (cs_mul_self s)

/-- **Stokes with any signs**: the commutator of the two lines is within `Σ far(face, sign)` of the sheet's total sign. -/
theorem ring_le_facesB (u v : Sh l → G) (β : ℕ → ℕ → ZMod 2) :
    far (colL v 0 l * rowL u 0 l * (colL v 0 l)⁻¹ * (rowL u 0 l)⁻¹) (cs (∑ b ∈ range l, ∑ a ∈ range l, β a b)) ≤
      ∑ b ∈ range l, ∑ a ∈ range l, far (sface u v a b) (cs (β a b)) := by
  rw [stokes, ← cs_inv, far_inv]
  exact tot_farB u v β l

/-! ## The short sheet through a place -/

lemma nsmul_mod {g : A} (hg : l • g = 0) (a : ℕ) : (a % l) • g = a • g := by
  conv_rhs => rw [← Nat.mod_add_div a l]
  rw [add_nsmul, mul_comm, mul_smul, hg, smul_zero, add_zero]

/-- The links of the short sheet through `x` along `e 0`. -/
def sh0 (l : ℕ) (V : A → Fin 4 → G) (x : A) : Sh l → G := fun p => V (x + p.1.val • e 0 + p.2.val • e 1) 0

/-- And along `e 1`. -/
def sh1 (l : ℕ) (V : A → Fin 4 → G) (x : A) : Sh l → G := fun p => V (x + p.1.val • e 0 + p.2.val • e 1) 1

lemma shl_sh (h0 : l • e 0 = 0) (h1 : l • e 1 = 0) (V : A → Fin 4 → G) (x : A) (μ : Fin 4) (a b : ℕ) :
    V (x + ((a : ZMod l)).val • e 0 + ((b : ZMod l)).val • e 1) μ = V (x + a • e 0 + b • e 1) μ := by
  rw [ZMod.val_natCast, ZMod.val_natCast, nsmul_mod h0, nsmul_mod h1]

/-- **The faces of the short sheet are the field's.** -/
theorem sface_sheet (h0 : l • e 0 = 0) (h1 : l • e 1 = 0) (V : A → Fin 4 → G) (x : A) (a b : ℕ) :
    sface (sh0 e l V x) (sh1 e l V x) a b = plaqA e V (x + a • e 0 + b • e 1) 0 1 := by
  unfold sface shl sh0 sh1 plaqA path
  rw [shl_sh e h0 h1 V x 0 a b, shl_sh e h0 h1 V x 1 (a + 1) b, shl_sh e h0 h1 V x 0 a (b + 1), shl_sh e h0 h1 V x 1 a b]
  have k1 : x + (a + 1) • e 0 + b • e 1 = x + a • e 0 + b • e 1 + e 0 := by rw [succ_nsmul]; abel
  have k2 : x + a • e 0 + (b + 1) • e 1 = x + a • e 0 + b • e 1 + e 1 := by rw [succ_nsmul]; abel
  rw [k1, k2]
  group

/-! ## The one theorem -/

lemma lc_0123 : lc 0 1 2 3 = 1 := by
  have h : lcz 0 1 2 3 = 1 := by decide
  unfold lc; rw [h]; norm_num

/-- **The hand-over, in one frame.** In a field with no defect of one hand relative to its twist, at every place the commutator of the two short
lines is within the total turn of the long faces across the corners of the sheet's faces of the flip that the sheet's twist gives. -/
theorem hand_over_one (h0 : l • e 0 = 0) (h1 : l • e 1 = 0) {tw : A → Fin 4 → Fin 4 → ZMod 2} {σ : ℝ} (hσ : |σ| = 1) {V : A → Fin 4 → G}
    (h : handS e tw σ V = 0) (x : A) :
    far (colL (sh1 e l V x) 0 l * rowL (sh0 e l V x) 0 l * (colL (sh1 e l V x) 0 l)⁻¹ * (rowL (sh0 e l V x) 0 l)⁻¹)
        (cs (∑ b ∈ range l, ∑ a ∈ range l, tw (x + a • e 0 + b • e 1) 0 1)) ≤
      ∑ b ∈ range l, ∑ a ∈ range l,
        far (plaqA e V (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3) (cs (tw (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3)) := by
  refine (ring_le_facesB (sh0 e l V x) (sh1 e l V x) (fun a b => tw (x + a • e 0 + b • e 1) 0 1)).trans
    (le_of_eq (sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_))
  rw [sface_sheet e h0 h1]
  exact matchS e hσ h (x + a • e 0 + b • e 1) (a := 0) (b := 1) (c := 2) (d := 3) (by rw [lc_0123]; norm_num)

/-- One term of the defect is at most the whole: the matching of a face of the short sheet with its long face fails by at most `√(8 · defect)`. -/
lemma term_le {tw : A → Fin 4 → Fin 4 → ZMod 2} {σ : ℝ} (V : A → Fin 4 → G) (y : A) :
    ‖curlS e V tw 0 1 y - (σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1)))‖ ≤ √(8 * handS e tw σ V) := by
  set F : A → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun x a b c d =>
    |lc a b c d| * (‖curlS e V tw a b x - (σ * lc a b c d) • (wayS e V x * star (curlS e V tw c d (x + e a + e b)))‖ ^ 2 / 2) with hF
  have F0 : ∀ x a b c d, 0 ≤ F x a b c d := fun x a b c d => mul_nonneg (abs_nonneg _) (by positivity)
  have hS : ∀ x, F x 0 1 2 3 ≤ S4 (F x) := fun x => by
    unfold S4
    refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 x a _ _ _) (mem_univ 0))
    refine le_trans ?_ (single_le_sum (fun b _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 x 0 b _ _) (mem_univ 1))
    refine le_trans ?_ (single_le_sum (fun c _ => sum_nonneg fun _ _ => F0 x 0 1 c _) (mem_univ 2))
    exact single_le_sum (fun d _ => F0 x 0 1 2 d) (mem_univ 3)
  have hy : 1 / 4 * S4 (F y) ≤ handS e tw σ V :=
    single_le_sum (f := fun x => 1 / 4 * S4 (F x)) (fun x _ => mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 _ _ _ _ _)) (mem_univ y)
  have hF0 : F y 0 1 2 3 = ‖curlS e V tw 0 1 y - (σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1)))‖ ^ 2 / 2 := by
    rw [hF]; simp only [lc_0123, abs_one, one_mul]
  have hsq : ‖curlS e V tw 0 1 y - (σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1)))‖ ^ 2 ≤ 8 * handS e tw σ V := by
    have := hS y; linarith
  have := Real.abs_le_sqrt hsq
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- **The hand-over for a field near one hand.** At every place the commutator of the two short lines is within the total turn of the long faces
across the corners of the sheet's faces, plus `l² √(8 · defect)`, of the flip the sheet's twist gives. -/
theorem hand_over_approx (h0 : l • e 0 = 0) (h1 : l • e 1 = 0) {tw : A → Fin 4 → Fin 4 → ZMod 2} {σ : ℝ} (hσ : |σ| = 1) (V : A → Fin 4 → G)
    (x : A) :
    far (colL (sh1 e l V x) 0 l * rowL (sh0 e l V x) 0 l * (colL (sh1 e l V x) 0 l)⁻¹ * (rowL (sh0 e l V x) 0 l)⁻¹)
        (cs (∑ b ∈ range l, ∑ a ∈ range l, tw (x + a • e 0 + b • e 1) 0 1)) ≤
      ∑ b ∈ range l, ∑ a ∈ range l,
          far (plaqA e V (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3) (cs (tw (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3)) +
        (l : ℝ) ^ 2 * √(8 * handS e tw σ V) := by
  refine (ring_le_facesB (sh0 e l V x) (sh1 e l V x) (fun a b => tw (x + a • e 0 + b • e 1) 0 1)).trans ?_
  have key : ∀ a b : ℕ, far (sface (sh0 e l V x) (sh1 e l V x) a b) (cs (tw (x + a • e 0 + b • e 1) 0 1)) ≤
      far (plaqA e V (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3) (cs (tw (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3)) + √(8 * handS e tw σ V) := by
    intro a b
    set y := x + a • e 0 + b • e 1
    rw [sface_sheet e h0 h1, ← norm_curlS, ← norm_curlS]
    have hlc : |lc 0 1 2 3| = 1 := by rw [lc_0123, abs_one]
    have hq : ‖(σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1)))‖ = ‖curlS e V tw 2 3 (y + e 0 + e 1)‖ := by
      simp only [norm_smul, norm_mul, Quaternion.norm_star, wayS_unit, Real.norm_eq_abs]
      rw [hσ, hlc]; ring
    have ht := term_le e (tw := tw) (σ := σ) V y
    have hs := norm_le_insert' (curlS e V tw 0 1 y) ((σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1))))
    linarith [norm_sub_norm_le (curlS e V tw 0 1 y) ((σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1))))]
  calc ∑ b ∈ range l, ∑ a ∈ range l, far (sface (sh0 e l V x) (sh1 e l V x) a b) (cs (tw (x + a • e 0 + b • e 1) 0 1))
      ≤ ∑ b ∈ range l, ∑ a ∈ range l, (far (plaqA e V (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3) (cs (tw (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3)) +
          √(8 * handS e tw σ V)) := sum_le_sum fun b _ => sum_le_sum fun a _ => key a b
    _ = _ := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        ring

/-- **A free ring is paid for by the long plane**: if the short lines commute and the sheet carries one twist, the long faces crossed with it turn
by at least `2` in all. -/
theorem free_ring_long (h0 : l • e 0 = 0) (h1 : l • e 1 = 0) {tw : A → Fin 4 → Fin 4 → ZMod 2} {σ : ℝ} (hσ : |σ| = 1) {V : A → Fin 4 → G}
    (h : handS e tw σ V = 0) (x : A) (htw : ∑ b ∈ range l, ∑ a ∈ range l, tw (x + a • e 0 + b • e 1) 0 1 = 1)
    (hc : colL (sh1 e l V x) 0 l * rowL (sh0 e l V x) 0 l = rowL (sh0 e l V x) 0 l * colL (sh1 e l V x) 0 l) :
    2 ≤ ∑ b ∈ range l, ∑ a ∈ range l,
        far (plaqA e V (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3) (cs (tw (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3)) := by
  have hh := hand_over_one e h0 h1 hσ h x
  have hone : colL (sh1 e l V x) 0 l * rowL (sh0 e l V x) 0 l * (colL (sh1 e l V x) 0 l)⁻¹ * (rowL (sh0 e l V x) 0 l)⁻¹ = 1 := by
    rw [hc]; group
  rw [hone, htw, cs_one, far_one_negOne] at hh
  exact hh

/-- **Where the long plane rests, the ring carries its whole flip**: if every long face crossed with the sheet is at its sign, the commutator of
the short lines is the sheet's flip. -/
theorem ring_rests (h0 : l • e 0 = 0) (h1 : l • e 1 = 0) {tw : A → Fin 4 → Fin 4 → ZMod 2} {σ : ℝ} (hσ : |σ| = 1) {V : A → Fin 4 → G}
    (h : handS e tw σ V = 0) (x : A)
    (hr : ∀ a b : ℕ, plaqA e V (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3 = cs (tw (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3)) :
    far (colL (sh1 e l V x) 0 l * rowL (sh0 e l V x) 0 l * (colL (sh1 e l V x) 0 l)⁻¹ * (rowL (sh0 e l V x) 0 l)⁻¹)
        (cs (∑ b ∈ range l, ∑ a ∈ range l, tw (x + a • e 0 + b • e 1) 0 1)) = 0 := by
  refine le_antisymm ?_ (far_nonneg _ _)
  have hh := hand_over_one e h0 h1 hσ h x
  simp only [hr, far_self, sum_const_zero] at hh
  exact hh

end RH.HandJoin

end

#print axioms RH.HandJoin.handS_zero_twist
#print axioms RH.HandJoin.matchS
#print axioms RH.HandJoin.hand_over_one
#print axioms RH.HandJoin.free_ring_long
#print axioms RH.HandJoin.ring_rests
#print axioms RH.HandJoin.hand_over_approx
