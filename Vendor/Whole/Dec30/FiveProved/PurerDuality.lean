import Vendor.Whole.Dec30.FiveProved.PurerInputs
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Action

/-!
# 't Hooft's duality brought in against `Purer`: the no-go extends, and the witness is an electric–magnetic pair

Tom, 2026-12-30: "Try the duality".

`RH.PurerInputs.known_not_enough_with_vacuum_centre` showed that reflection positivity with the symmetry of the axes, the volume
bound, bond moving, one vacuum at each side and the centre sectors do not bound the fine box defect by the coarse one. Its
docstring named the one structural fact of the real lattice left out, 't Hooft's duality, and `not_spectral_twist` showed its
model fails it. Here the duality is brought in, in two forms, and the answer is that the no-go extends again.

**The duality in the tree.** For Wilson's `SU(2)` on `(ℤ/L)⁴`:
* `RH.CentreFlux.tw_box_eq`: the twisted trace of the box slice (the flip across `x₁ = 0`) is `seamZ`, the partition function
  with the faces of the plane `(0, 1)` multiplied by `−1` along a seam. It is an identity on the cube, nothing more.
* `RH.CentreDuality.duality`, `dualityAll` (Seth's `YMCentre.Twist.Duality`, `DualityAll`, Tom's v2-10 thm:duality): for the
  64 twisted partition functions `Z[n]`, `n ∈ ℤ₂⁶`, every `Z_e[m_s, k] = ∑_{m_t} (−1)^{k·m_t} Z[m_s, m_t]` is `≥ 0`, in every
  slicing; `ze_eq_leaf`: it is `8` times a sector of the transfer kernel whose slices carry the spatial twist `m_s`
  (`RH.TwistedTorus.aKernel`, positive by `aKernel_nonneg`), so a sum of powers of that kernel's eigenvalues.
* `RH.OneBox.Twist3.leaf_eq`: the eight electric sectors of a slice are the transform of the eight twisted traces
  `twAt (κ^m)`, each `> 0` (`twAt_pos`); the inverse transform is the twisted function `T m` below.

**New here.**
* `twSign m e`: the character of the temporal twist `m` (planes `(0, i)` with `m_i = true`) on the electric flux `e`
  (`e_i = true`: none in the direction `i`, as in `VacCentre`). `sum_twSign`: `∑_e χ_m(e)` is `8` at `m = 0` and `0` otherwise.
* `DualSlice z T`: `VacCentre z` with the twisted functions named: `T m n = ∑_i χ_m(flux i) λ_i^n > 0`.
  **`Duality Z T`** (the spectral form): `DualSlice` at every slice, and each `T m` is a sum of powers in every side `j` whose
  plane `(0, j)` is not twisted (read with `j` as time, every twisted plane lies in the slice and `T m` is the trace of the
  twisted kernel: `ze_eq_leaf` summed over `k`, `TwistedTorus.trZ_steps`). For the twist `(0, 1)` of `tw_box_eq` these are the
  sides `b`, `c`. `Duality.vacuumCentre`: it contains `VacuumCentre`; `DualSlice.untwisted`: `T 0 = Z`.
* `mphases k p q = p^V + k q^V`: a vacuum and `k` copies of a second phase (`k = 1` is `phases`). `box_mphases`,
  `extensive_mphases`, `defZ_mphases` (the defect is `kDef k u = 1 − (1 + k u²)/(1 + k u)²`, `u = (q/p)^{L(2L)³}`),
  `kDef_le_iff` (increasing on `[0, 1)`, from
  `(1 + ku²)(1 + kv)² − (1 + kv²)(1 + ku)² = k(v − u)(2 − u − v + k(u(1 − v) + v(1 − u)))`).
* **`duality_eight`**: the vacuum with an octet, `p^V + 8 q^V`, one copy of `q^{abc}` in each of the eight electric flux sectors,
  has `Duality` with `T m = p^V` for every twist `m ≠ 0` (the octet cancels in every twisted function: `sum_twSign`).
* **`not_duality_phases`**: `phases p q` with its flux phase odd in the first direction (the labelling of
  `vacuumCentre_phases`) does not have it: its twisted function is `p^V − q^V` (`not_spectral_twist`). So `Duality` is a real
  constraint.
* **The tree's own form.** `eightSpec P Q n = P + 8Q·[n = 0]` on the 64 twists. **`ze_eightSpec`**:
  `Z_e[m_s, k] = 8(P·[k = 0] + Q·[m_s = 0])`; `duality_eightSpec`, `s4_eightSpec`, **`dualityAll_eightSpec`**: it satisfies
  exactly the predicate `YMCentre.Twist.DualityAll` that `RH.CentreDuality.dualityAll` proves for `SU(2)`. `eightN p q n` is it
  at every box, `eightN_zero` the box, `eightN_temporal` the twisted functions `T m` (`bz m` is the temporal twist).
* **`known_not_enough_with_duality`**: a fine and a coarse theory with everything of `Known`, both with `Duality` and with the
  64-twist duality in every slicing at every box (so with one vacuum and the centre sectors), every twist of the fine one costing
  weight (the flux sectors are occupied: the witness is not the labelling that puts everything in the sector without flux), the
  coarse box pure at every side and the fine box impure at every side: `Purer`'s inequality fails at every box `L₀ ≥ 1`.
* **`not_enough_up_to_eight_ninths`**: at any box and for any `d < 8/9`, such a pair with the fine defect at `2L₀` above `d`
  (`kDef_eight`: `8/9 − kDef 8 u = 8(1 − u)²/(9(1 + 8u)²)`).
* **`purer_mphases_iff`**: inside the family `Purer`'s inequality holds exactly when `p_c q_f¹⁶ ≤ q_c p_f¹⁶`, as for `phases`;
  `purer_of_cold_vacuum_eight`: with no heat on the vacuum (`p_c = p_f¹⁶`), bond moving forces it.
* `defZ_twisted`: every twisted box of the fine theory is pure.

**What it teaches.** The witness is 't Hooft's dual pair. The vacuum `p^V` is the confined phase: it is the same in all 64 twisted
tori (`Z[n] = P`), so magnetic flux is free and it carries no electric flux (`Z_e[m_s, k] = 8P` only at `k = 0`). The octet
`8q^V` is the Higgs (deconfined) phase: one state in each electric flux sector, so electric flux is free, and it is killed by every
twist (`Z[n] = 8Q` only at `n = 0`, `Z_e[m_s, k] = 8Q` only at `m_s = 0`). Duality exchanges the two descriptions and keeps both
positive, in every slicing. The box defect is the weight off the vacuum, here all of it in the octet; the octet is exactly the part
of the spectrum every character annihilates (`∑_e χ_m(e) = 0`), so every twisted box is pure (`defZ_twisted`) and the duality,
a statement about twisted functions, cannot see it. Like every input before it, the duality is a property of one theory; bond
moving is the only input about the step and it is one-sided. What `Purer` needs beyond every structural input is unchanged:
**the step must move at least as much heat per site onto the excited (here Higgs, flux-carrying) sector as onto the vacuum,
`σ_c ≤ 2⁴ σ_f` with `σ = log(p/q)`** (`purer_mphases_iff`); the failure comes only from heat on the vacuum
(`purer_of_cold_vacuum_eight`).

**What it is not.** `mphases` is not a gauge theory. The spectral `Duality` is stronger than what the tree proves for Wilson's
lattice in one respect: `tw_box_eq` is only the identity of the twisted trace with `seamZ`, and the trace form of a twisted
function in a transverse slicing (`ze_eq_leaf`, `trZ_steps`) is proved on the cube `(ℤ/L)⁴`, not as a function of one side with the
others fixed. The 64-twist form `DualityAll` at a box is the tree's predicate exactly. `VacuumCentre` for Wilson's lattice is
not proved here.

**Test for triviality.** `Duality` is not vacuous (`not_duality_phases`). The witness is not the trivial labelling: its flux
sectors are occupied and each twist lowers the weight. The character sums are decided over `ℤ₂³`; the defect is algebra; the
content is the choice of the dual pair and the criterion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PurerDuality

open RH.OneBox RH.WeakCoupling RH.SameTable RH.TwoEnds RH.PurerInputs

/-! ## The characters of the temporal twists -/

/-- The character of the temporal twist `m` (`m_i = true`: the plane `(0, i)` twisted) on the electric flux `e` (`e_i = true`:
no flux in the direction `i`): `−1` for each direction both twisted and carrying flux. -/
def twSign (m e : Bool × Bool × Bool) : ℝ :=
  (if m.1 = true ∧ e.1 = false then -1 else 1) * (if m.2.1 = true ∧ e.2.1 = false then -1 else 1) *
    (if m.2.2 = true ∧ e.2.2 = false then -1 else 1)

/-- `∑_e χ_m(e)`: `8` with no twist, `0` with one. -/
def twMult (m : Bool × Bool × Bool) : ℕ := if m = (false, false, false) then 8 else 0

theorem twSign_noFlux (m : Bool × Bool × Bool) : twSign m (true, true, true) = 1 := by
  simp [twSign]

theorem twSign_noTwist (e : Bool × Bool × Bool) : twSign (false, false, false) e = 1 := by
  simp [twSign]

/-- **The characters are orthogonal**: `∑_e χ_m(e)` is `8` at `m = 0` and `0` for every twist. -/
theorem sum_twSign (m : Bool × Bool × Bool) : ∑ e, twSign m e = (twMult m : ℝ) := by
  obtain ⟨m₁, m₂, m₃⟩ := m
  cases m₁ <;> cases m₂ <;> cases m₃ <;> norm_num [twSign, twMult, Fintype.sum_prod_type, Fintype.sum_bool]

/-! ## One vacuum, the centre sectors and the twisted functions -/

/-- **One vacuum, the centre and the twisted functions on one slice**: the data of `VacCentre`, and `T m n` the twisted
function of the twist `m`, `∑_i χ_m(flux i) λ_i^n`, positive. -/
def DualSlice (z : ℕ → ℝ) (T : Bool × Bool × Bool → ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (lam : ι → ℝ) (flux : ι → Bool × Bool × Bool) (i₀ : ι) (r : ℝ),
    (∀ i, 0 ≤ lam i) ∧ (∀ n, 2 ≤ n → HasSum (fun i => lam i ^ n) (z n)) ∧
    0 < lam i₀ ∧ 0 ≤ r ∧ r < 1 ∧ (∀ i, i ≠ i₀ → lam i ≤ r * lam i₀) ∧ flux i₀ = (true, true, true) ∧
    (∃ zs : Bool × Bool × Bool → ℕ → ℝ, ∀ e n, 2 ≤ n →
      HasSum (fun i => if flux i = e then lam i ^ n else 0) (zs e n) ∧ zs e n ≤ zs (true, true, true) n) ∧
    ∀ m n, 2 ≤ n → HasSum (fun i => twSign m (flux i) * lam i ^ n) (T m n) ∧ 0 < T m n

theorem DualSlice.vacCentre {z : ℕ → ℝ} {T : Bool × Bool × Bool → ℕ → ℝ} (h : DualSlice z T) : VacCentre z := by
  obtain ⟨ι, lam, flux, i₀, r, h0, hs, hp, hr0, hr1, hle, hf, hzs, -⟩ := h
  exact ⟨ι, lam, flux, i₀, r, h0, hs, hp, hr0, hr1, hle, hf, hzs⟩

/-- With no twist the twisted function is the partition function. -/
theorem DualSlice.untwisted {z : ℕ → ℝ} {T : Bool × Bool × Bool → ℕ → ℝ} (h : DualSlice z T) {n : ℕ} (hn : 2 ≤ n) :
    T (false, false, false) n = z n := by
  obtain ⟨ι, lam, flux, i₀, r, h0, hs, -, -, -, -, -, -, ht⟩ := h
  refine (ht _ n hn).1.unique ?_
  simpa only [twSign_noTwist, one_mul] using hs n hn

/-- **'t Hooft's duality, in the spectral form**: one vacuum, the centre sectors and the twisted functions `T m` at every slice,
and each `T m` a sum of powers in every side `j` whose plane `(0, j)` is not twisted (with `j` as time, every twisted plane lies in
the slice). For the twist `(0, 1)` of `RH.CentreFlux.tw_box_eq` these are the sides `b` and `c`. -/
def Duality (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (T : Bool × Bool × Bool → ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → DualSlice (fun n => Z n a b c) (fun m n => T m n a b c)) ∧
  ∀ m t a b c, 2 ≤ t → 1 ≤ a → 1 ≤ b → 1 ≤ c →
    (m.1 = false → Spectral fun x => T m t x b c) ∧ (m.2.1 = false → Spectral fun x => T m t a x c) ∧
      (m.2.2 = false → Spectral fun x => T m t a b x)

/-- The duality contains one vacuum and the centre sectors. -/
theorem Duality.vacuumCentre {Z : ℕ → ℕ → ℕ → ℕ → ℝ} {T : Bool × Bool × Bool → ℕ → ℕ → ℕ → ℕ → ℝ} (h : Duality Z T) :
    VacuumCentre Z := fun a b c ha hb hc => (h.1 a b c ha hb hc).vacCentre

/-! ## A vacuum and `k` copies of a second phase -/

/-- **A vacuum and `k` copies of a second phase**: `p^V + k q^V`, `V = t a b c`. -/
def mphases (k : ℕ) (p q : ℝ) (t a b c : ℕ) : ℝ := p ^ (t * a * b * c) + (k : ℝ) * q ^ (t * a * b * c)

theorem spectral_mult (k : ℕ) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) : Spectral fun x => P ^ x + (k : ℝ) * Q ^ x := by
  refine ⟨Option (Fin k), fun i => i.elim P fun _ => Q, fun i => ?_, fun n _ => ?_⟩
  · cases i
    · exact hP
    · exact hQ
  · convert hasSum_fintype (fun i : Option (Fin k) => (i.elim P fun _ => Q) ^ n) using 1
    rw [Fintype.sum_option]
    simp

theorem spectral_side_t (k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (a b c : ℕ) :
    Spectral fun x => mphases k p q x a b c := by
  have e : (fun x => mphases k p q x a b c) = fun x => (p ^ (a * b * c)) ^ x + (k : ℝ) * (q ^ (a * b * c)) ^ x :=
    funext fun x => by unfold mphases; rw [← pow_mul, ← pow_mul, show a * b * c * x = x * a * b * c by ring]
  rw [e]; exact spectral_mult k (pow_nonneg hp _) (pow_nonneg hq _)

theorem spectral_side_a (k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (t b c : ℕ) :
    Spectral fun x => mphases k p q t x b c := by
  have e : (fun x => mphases k p q t x b c) = fun x => (p ^ (t * b * c)) ^ x + (k : ℝ) * (q ^ (t * b * c)) ^ x :=
    funext fun x => by unfold mphases; rw [← pow_mul, ← pow_mul, show t * b * c * x = t * x * b * c by ring]
  rw [e]; exact spectral_mult k (pow_nonneg hp _) (pow_nonneg hq _)

theorem spectral_side_b (k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (t a c : ℕ) :
    Spectral fun x => mphases k p q t a x c := by
  have e : (fun x => mphases k p q t a x c) = fun x => (p ^ (t * a * c)) ^ x + (k : ℝ) * (q ^ (t * a * c)) ^ x :=
    funext fun x => by unfold mphases; rw [← pow_mul, ← pow_mul, show t * a * c * x = t * a * x * c by ring]
  rw [e]; exact spectral_mult k (pow_nonneg hp _) (pow_nonneg hq _)

theorem spectral_side_c (k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (t a b : ℕ) :
    Spectral fun x => mphases k p q t a b x := by
  have e : (fun x => mphases k p q t a b x) = fun x => (p ^ (t * a * b)) ^ x + (k : ℝ) * (q ^ (t * a * b)) ^ x :=
    funext fun x => by unfold mphases; rw [← pow_mul, ← pow_mul]
  rw [e]; exact spectral_mult k (pow_nonneg hp _) (pow_nonneg hq _)

theorem box_mphases (k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : Box (mphases k p q) where
  pos t a b c := by unfold mphases; positivity
  spec a b c := spectral_side_t k hp.le hq a b c
  swap₁ t a b c := by simp only [mphases, show a * t * b * c = t * a * b * c by ring]
  swap₂ t a b c := by simp only [mphases, show t * b * a * c = t * a * b * c by ring]
  swap₃ t a b c := by simp only [mphases, show t * a * c * b = t * a * b * c by ring]

theorem extensive_mphases (k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : Extensive (mphases k p q) := by
  refine ⟨-Real.log p, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 4 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have h1 : Real.log (p ^ (L * L * L * L)) ≤ Real.log (mphases k p q L L L L) :=
    Real.log_le_log (by positivity) (le_add_of_nonneg_right (by positivity))
  rw [Real.log_pow] at h1
  have e : Real.log p * (L : ℝ) ^ 4 = ((L * L * L * L : ℕ) : ℝ) * Real.log p := by push_cast; ring
  unfold site
  rw [neg_neg, le_div_iff₀ hL0]
  linarith

/-! ## The defect of the family -/

/-- `1 − (1 + k u²)/(1 + k u)²`: the defect of a vacuum and `k` copies in the ratio `u`. -/
def kDef (k u : ℝ) : ℝ := 1 - (1 + k * u ^ 2) / (1 + k * u) ^ 2

/-- **The defect of `p^V + k q^V` is `kDef k u`, `u = (q/p)^{L(2L)³}`.** -/
theorem defZ_mphases (k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (L : ℕ) :
    defZ (mphases k p q) L = kDef k ((q / p) ^ (L * (2 * L) * (2 * L) * (2 * L))) := by
  unfold defZ kDef mphases
  have e2 : 2 * L * (2 * L) * (2 * L) * (2 * L) = (L * (2 * L) * (2 * L) * (2 * L)) * 2 := by ring
  rw [e2, pow_mul p (L * (2 * L) * (2 * L) * (2 * L)) 2, pow_mul q (L * (2 * L) * (2 * L) * (2 * L)) 2, div_pow]
  obtain ⟨P, hPd⟩ : ∃ P, P = p ^ (L * (2 * L) * (2 * L) * (2 * L)) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = q ^ (L * (2 * L) * (2 * L) * (2 * L)) := ⟨_, rfl⟩
  rw [← hPd, ← hQd]
  have hP : 0 < P := hPd ▸ pow_pos hp _
  have hQ : 0 ≤ Q := hQd ▸ pow_nonneg hq _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hS : 0 < P + k * Q := by positivity
  field_simp

/-- `kDef k` is increasing on `[0, 1)`. -/
theorem kDef_le_iff {k u v : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u < 1) (hv1 : v < 1) :
    kDef k u ≤ kDef k v ↔ u ≤ v := by
  unfold kDef
  have hA : 0 < (1 + k * u) ^ 2 := by positivity
  have hB : 0 < (1 + k * v) ^ 2 := by positivity
  rw [sub_le_sub_iff_left, div_le_div_iff₀ hB hA]
  have key : (1 + k * u ^ 2) * (1 + k * v) ^ 2 - (1 + k * v ^ 2) * (1 + k * u) ^ 2 =
      k * (v - u) * (2 - u - v + k * (u * (1 - v) + v * (1 - u))) := by ring
  have hC : 0 < 2 - u - v + k * (u * (1 - v) + v * (1 - u)) := by
    have h1 : 0 ≤ u * (1 - v) := mul_nonneg hu (by linarith)
    have h2 : 0 ≤ v * (1 - u) := mul_nonneg hv (by linarith)
    have h3 : 0 ≤ k * (u * (1 - v) + v * (1 - u)) := mul_nonneg hk.le (add_nonneg h1 h2)
    linarith
  constructor
  · intro h
    by_contra hc
    have hc' : v < u := lt_of_not_ge hc
    have : k * (v - u) * (2 - u - v + k * (u * (1 - v) + v * (1 - u))) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk (by linarith)) hC
    linarith
  · intro h
    have : 0 ≤ k * (v - u) * (2 - u - v + k * (u * (1 - v) + v * (1 - u))) :=
      mul_nonneg (mul_nonneg hk.le (by linarith)) hC.le
    linarith

theorem kDef_pos {k u : ℝ} (hk : 1 ≤ k) (hu : 0 < u) : 0 < kDef k u := by
  unfold kDef
  have hk0 : 0 < k := by linarith
  rw [sub_pos, div_lt_one (by positivity)]
  have h1 : k * u ^ 2 ≤ k ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)
  have h2 : 0 < 2 * k * u := by positivity
  nlinarith

theorem kDef_zero (u : ℝ) : kDef 0 u = 0 := by simp [kDef]

/-- `8/9 − kDef 8 u = 8(1 − u)²/(9(1 + 8u)²)`: the octet's defect tends to `8/9` as the two phases weigh the same. -/
theorem kDef_eight (u : ℝ) (hu : 0 ≤ u) : kDef 8 u = 8 / 9 - 8 * (1 - u) ^ 2 / (9 * (1 + 8 * u) ^ 2) := by
  unfold kDef
  have : (0 : ℝ) < 1 + 8 * u := by linarith
  field_simp
  ring

/-! ## The vacuum with an octet has the duality -/

theorem dualSlice_eight {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hqp : q < p) {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) : DualSlice (fun n => mphases 8 p q n a b c) (fun m n => mphases (twMult m) p q n a b c) := by
  have hk := vol_pos ha hb hc
  have hP : 0 < p ^ (a * b * c) := pow_pos hp _
  have hQ : 0 ≤ q ^ (a * b * c) := pow_nonneg hq _
  have hz : ∀ (k : ℕ) (n : ℕ), mphases k p q n a b c = (p ^ (a * b * c)) ^ n + (k : ℝ) * (q ^ (a * b * c)) ^ n :=
    fun k n => by unfold mphases; rw [← pow_mul, ← pow_mul, show a * b * c * n = n * a * b * c by ring]
  refine ⟨Option (Bool × Bool × Bool), fun i => i.elim (p ^ (a * b * c)) fun _ => q ^ (a * b * c),
    fun i => i.elim (true, true, true) id, none, (q / p) ^ (a * b * c), fun i => ?_, fun n _ => ?_, hP,
    pow_nonneg (div_nonneg hq hp.le) _, pow_lt_one₀ (div_nonneg hq hp.le) ((div_lt_one hp).2 hqp) hk, fun i hi => ?_, rfl,
    ⟨fun e n => ∑ i : Option (Bool × Bool × Bool), if i.elim (true, true, true) id = e then
      (i.elim (p ^ (a * b * c)) fun _ => q ^ (a * b * c)) ^ n else 0, fun e n _ => ⟨hasSum_fintype _, ?_⟩⟩,
    fun m n _ => ⟨?_, ?_⟩⟩
  · cases i
    · exact hP.le
    · exact hQ
  · dsimp only
    rw [hz]
    convert hasSum_fintype (fun i : Option (Bool × Bool × Bool) =>
      (i.elim (p ^ (a * b * c)) fun _ => q ^ (a * b * c)) ^ n) using 1
    rw [Fintype.sum_option]
    simp
  · cases i with
    | none => exact absurd rfl hi
    | some e =>
      show q ^ (a * b * c) ≤ (q / p) ^ (a * b * c) * p ^ (a * b * c)
      rw [div_pow, div_mul_cancel₀ _ hP.ne']
  · have h3 : 0 ≤ (p ^ (a * b * c)) ^ n := pow_nonneg hP.le _
    have h4 : 0 ≤ (q ^ (a * b * c)) ^ n := pow_nonneg hQ _
    obtain ⟨e1, e2, e3⟩ := e
    cases e1 <;> cases e2 <;> cases e3 <;> simp [Fintype.sum_option, Fintype.sum_prod_type] <;> linarith
  · dsimp only
    rw [hz]
    convert hasSum_fintype (fun i : Option (Bool × Bool × Bool) =>
      twSign m (i.elim (true, true, true) id) * (i.elim (p ^ (a * b * c)) fun _ => q ^ (a * b * c)) ^ n) using 1
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, id, twSign_noFlux, one_mul]
    rw [← Finset.sum_mul, sum_twSign]
  · dsimp only
    unfold mphases
    positivity

/-- **The vacuum with an octet has 't Hooft's duality**: every twisted function is `p^V`, a sum of powers in every side. -/
theorem duality_eight {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hqp : q < p) :
    Duality (mphases 8 p q) (fun m => mphases (twMult m) p q) :=
  ⟨fun _ _ _ ha hb hc => dualSlice_eight hp hq hqp ha hb hc, fun _ t a b c _ _ _ _ =>
    ⟨fun _ => spectral_side_a _ hp.le hq t b c, fun _ => spectral_side_b _ hp.le hq t a c,
      fun _ => spectral_side_c _ hp.le hq t a b⟩⟩

/-! ## The phases with their flux phase do not have it -/

/-- The twisted functions of `phases p q` with the flux phase odd in the first direction (as in `vacuumCentre_phases`). -/
def phasesTw (p q : ℝ) (m : Bool × Bool × Bool) (t a b c : ℕ) : ℝ :=
  p ^ (t * a * b * c) + twSign m (false, true, true) * q ^ (t * a * b * c)

/-- **`Duality` is a real constraint**: the phases of `PurerInputs`, with their flux phase in the flux sector, fail it. -/
theorem not_duality_phases {p q : ℝ} (hq : 0 < q) (hqp : q < p) : ¬ Duality (phases p q) (phasesTw p q) := by
  intro h
  have hs := (h.2 (true, false, false) 2 1 1 1 le_rfl le_rfl le_rfl le_rfl).2.1 rfl
  have e : (fun x => phasesTw p q (true, false, false) 2 1 x 1) = fun x => p ^ (2 * x * 1 * 1) - q ^ (2 * x * 1 * 1) :=
    funext fun x => by simp [phasesTw, twSign, sub_eq_add_neg]
  rw [e] at hs
  exact not_spectral_twist hq hqp (by norm_num) le_rfl le_rfl hs

/-! ## The tree's form: the 64 twists, in every slicing -/

/-- The spectrum of the 64 twisted tori of the pair: `P` in every twisted torus, `8Q` only in the untwisted one. -/
def eightSpec (P Q : ℝ) (n : YMCentre.Twist.Tw) : ℝ := P + (if n = 0 then 8 else 0) * Q

theorem charSum : ∀ d e g : ZMod 2, ∑ x : ZMod 2, ∑ y : ZMod 2, ∑ z : ZMod 2,
    (-1 : ℤ) ^ (YMCentre.Twist.dot ![d, e, g] ![x, y, z]).val = if ![d, e, g] = (0 : Fin 3 → ZMod 2) then 8 else 0 := by
  decide +kernel

theorem charSum0 : ∀ a b c d e g : ZMod 2, ∑ x : ZMod 2, ∑ y : ZMod 2, ∑ z : ZMod 2,
    (-1 : ℤ) ^ (YMCentre.Twist.dot ![d, e, g] ![x, y, z]).val *
      (if YMCentre.Twist.tw ![x, y, z] ![a, b, c] = 0 then 1 else 0) =
    if ![a, b, c] = (0 : Fin 3 → ZMod 2) then 1 else 0 := by
  decide +kernel

/-- **The electric sectors of the pair**: `Z_e[m_s, k] = 8(P·[k = 0] + Q·[m_s = 0])`: the vacuum carries no electric flux in any
magnetic sector, the octet every electric flux and no magnetic flux. -/
theorem ze_eightSpec (P Q : ℝ) (ms k : Fin 3 → ZMod 2) :
    YMCentre.Twist.Ze (eightSpec P Q) ms k = 8 * ((if k = 0 then P else 0) + (if ms = 0 then Q else 0)) := by
  revert k; refine YMCentre.Twist.forall3 ?_; intro d e g
  revert ms; refine YMCentre.Twist.forall3 ?_; intro a b c
  have h1 := congrArg (Int.cast : ℤ → ℝ) (charSum d e g)
  have h2 := congrArg (Int.cast : ℤ → ℝ) (charSum0 a b c d e g)
  push_cast at h1 h2
  unfold YMCentre.Twist.Ze eightSpec
  rw [YMCentre.Twist.sum3]
  have hs : ∀ x y z : ZMod 2, (-1 : ℝ) ^ (YMCentre.Twist.dot ![d, e, g] ![x, y, z]).val *
      (P + (if YMCentre.Twist.tw ![x, y, z] ![a, b, c] = 0 then 8 else 0) * Q) =
      P * (-1 : ℝ) ^ (YMCentre.Twist.dot ![d, e, g] ![x, y, z]).val + 8 * Q * ((-1 : ℝ) ^ (YMCentre.Twist.dot ![d, e, g]
        ![x, y, z]).val * (if YMCentre.Twist.tw ![x, y, z] ![a, b, c] = 0 then 1 else 0)) := fun x y z => by
    split_ifs <;> ring
  simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  split_ifs <;> ring

/-- **The pair has Tom's duality (v2-10, thm:duality)** with the time axis `0`. -/
theorem duality_eightSpec {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) : YMCentre.Twist.Duality (eightSpec P Q) := fun ms k => by
  rw [ze_eightSpec]
  split_ifs <;> positivity

theorem act_eq_zero (σ : Equiv.Perm (Fin 4)) (n : YMCentre.Twist.Tw) : YMCentre.Twist.act σ n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have h' := YMCentre.Twist.act_mul σ σ⁻¹ n
    rw [h, mul_inv_cancel, YMCentre.Twist.act_one] at h'
    rw [← h']
    rfl
  · rintro rfl
    rfl

/-- The pair does not see which axis is time. -/
theorem s4_eightSpec (P Q : ℝ) : YMCentre.Twist.S4Symm (eightSpec P Q) := fun σ n => by
  unfold eightSpec
  rcases eq_or_ne n 0 with hn | hn
  · rw [if_pos ((act_eq_zero σ n).2 hn), if_pos hn]
  · rw [if_neg (fun h => hn ((act_eq_zero σ n).1 h)), if_neg hn]

/-- **The pair has the duality in every slicing**: exactly the predicate `RH.CentreDuality.dualityAll` proves for `SU(2)`. -/
theorem dualityAll_eightSpec {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) : YMCentre.Twist.DualityAll (eightSpec P Q) :=
  YMCentre.Twist.dualityAll_of_symm (duality_eightSpec hP hQ) (s4_eightSpec P Q)

/-- The 64 twisted tori of the pair at the box `t × a × b × c`. -/
def eightN (p q : ℝ) (n : YMCentre.Twist.Tw) (t a b c : ℕ) : ℝ := eightSpec (p ^ (t * a * b * c)) (q ^ (t * a * b * c)) n

/-- The temporal twist of a triple of planes `(0, i)`. -/
def bz (m : Bool × Bool × Bool) : Fin 3 → ZMod 2 := ![cond m.1 1 0, cond m.2.1 1 0, cond m.2.2 1 0]

theorem tw_bz : ∀ m : Bool × Bool × Bool, YMCentre.Twist.tw (bz m) 0 = 0 ↔ m = (false, false, false) := by
  decide +kernel

theorem eightN_zero (p q : ℝ) (t a b c : ℕ) : eightN p q 0 t a b c = mphases 8 p q t a b c := by
  simp [eightN, eightSpec, mphases]

/-- The temporal twists of the 64 are the twisted functions `T m` of `duality_eight`. -/
theorem eightN_temporal (p q : ℝ) (m : Bool × Bool × Bool) (t a b c : ℕ) :
    eightN p q (YMCentre.Twist.tw (bz m) 0) t a b c = mphases (twMult m) p q t a b c := by
  unfold eightN eightSpec mphases twMult
  by_cases hm : m = (false, false, false)
  · rw [if_pos ((tw_bz m).2 hm), if_pos hm]
    norm_num
  · rw [if_neg (fun h => hm ((tw_bz m).1 h)), if_neg hm]
    norm_num

/-! ## The no-go with the duality -/

theorem known_eight {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) : Known (mphases 8 (1 / 2) q) (mphases 8 1 0) where
  box := box_mphases 8 (by norm_num) hq
  extensive := extensive_mphases 8 (by norm_num) hq
  coarse_pos := (box_mphases 8 one_pos le_rfl).pos
  moved t a b c ht ha hb hc := by
    have hV : t * a * b * c ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ht ha) hb) hc).ne'
    have hW : 16 ≤ 2 * t * (2 * a) * (2 * b) * (2 * c) := by
      have h1 : 1 ≤ t * a * b * c := Nat.one_le_iff_ne_zero.2 hV
      have e : 2 * t * (2 * a) * (2 * b) * (2 * c) = 16 * (t * a * b * c) := by ring
      rw [e]
      simpa using Nat.mul_le_mul_left 16 h1
    unfold mphases
    rw [one_pow, zero_pow hV, mul_zero, add_zero]
    have h1 : (1 / 2 : ℝ) ^ (2 * t * (2 * a) * (2 * b) * (2 * c)) ≤ (1 / 2) ^ 16 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hW
    have h2 : q ^ (2 * t * (2 * a) * (2 * b) * (2 * c)) ≤ (1 / 2) ^ (2 * t * (2 * a) * (2 * b) * (2 * c)) :=
      pow_le_pow_left₀ hq hq2 _
    have h3 : ((1 / 2 : ℝ)) ^ 16 = 1 / 65536 := by norm_num
    simp only [Nat.cast_ofNat]
    linarith

theorem defZ_eight_trivial {L : ℕ} (hL : 1 ≤ L) : defZ (mphases 8 1 0) L = 0 := by
  rw [defZ_mphases 8 one_pos le_rfl, zero_div, zero_pow (vol4_ne_zero hL)]
  simp [kDef]

/-- **Every twisted box of the octet's theory is pure**: the twisted function `p^V` has no defect. -/
theorem defZ_twisted {m : Bool × Bool × Bool} (hm : m ≠ (false, false, false)) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (L : ℕ) : defZ (mphases (twMult m) p q) L = 0 := by
  rw [defZ_mphases _ hp hq, show twMult m = 0 from if_neg hm, Nat.cast_zero, kDef_zero]

/-- **'t Hooft's duality does not give `Purer` either**: a pair with everything of `Known`, both with the spectral duality and
with the 64-twist duality in every slicing at every box (the predicate `RH.CentreDuality.dualityAll` proves for `SU(2)`), every
twist of the fine theory costing weight, the coarse box pure at every side, the fine box impure at every side; so the fine defect
at `2L₀` exceeds the coarse one at `L₀` for every `L₀ ≥ 1`. -/
theorem known_not_enough_with_duality :
    ∃ (Zf Zc : ℕ → ℕ → ℕ → ℕ → ℝ) (Tf Tc : Bool × Bool × Bool → ℕ → ℕ → ℕ → ℕ → ℝ)
      (Nf Nc : YMCentre.Twist.Tw → ℕ → ℕ → ℕ → ℕ → ℝ),
      Known Zf Zc ∧ Box Zc ∧ Extensive Zc ∧ Duality Zf Tf ∧ Duality Zc Tc ∧
      VacuumCentre Zf ∧ VacuumCentre Zc ∧
      (∀ t a b c, YMCentre.Twist.DualityAll (fun n => Nf n t a b c) ∧ Nf 0 t a b c = Zf t a b c ∧
        ∀ m, Nf (YMCentre.Twist.tw (bz m) 0) t a b c = Tf m t a b c) ∧
      (∀ t a b c, YMCentre.Twist.DualityAll (fun n => Nc n t a b c) ∧ Nc 0 t a b c = Zc t a b c ∧
        ∀ m, Nc (YMCentre.Twist.tw (bz m) 0) t a b c = Tc m t a b c) ∧
      (∀ m t a b c, m ≠ (false, false, false) → Tf m t a b c < Zf t a b c) ∧
      (∀ L, 1 ≤ L → defZ Zc L = 0) ∧ (∀ L, 1 ≤ L → 0 < defZ Zf L) ∧
      ∀ L₀, 1 ≤ L₀ → defZ Zc L₀ < defZ Zf (2 * L₀) := by
  have hf : ∀ L, 1 ≤ L → 0 < defZ (mphases 8 (1 / 2) (1 / 4)) L := fun L _ => by
    rw [defZ_mphases 8 (by norm_num) (by norm_num)]
    exact kDef_pos (by norm_num) (by positivity)
  have hDf := duality_eight (p := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hDc := duality_eight (p := 1) (q := 0) one_pos le_rfl one_pos
  refine ⟨mphases 8 (1 / 2) (1 / 4), mphases 8 1 0, fun m => mphases (twMult m) (1 / 2) (1 / 4),
    fun m => mphases (twMult m) 1 0, eightN (1 / 2) (1 / 4), eightN 1 0, known_eight (by norm_num) (by norm_num),
    box_mphases 8 one_pos le_rfl, extensive_mphases 8 one_pos le_rfl, hDf, hDc, hDf.vacuumCentre, hDc.vacuumCentre,
    fun t a b c => ⟨dualityAll_eightSpec (by positivity) (by positivity), eightN_zero _ _ t a b c,
      fun m => eightN_temporal _ _ m t a b c⟩,
    fun t a b c => ⟨dualityAll_eightSpec (by positivity) (by positivity), eightN_zero _ _ t a b c,
      fun m => eightN_temporal _ _ m t a b c⟩,
    fun m t a b c hm => ?_, fun L hL => defZ_eight_trivial hL, hf, fun L₀ hL₀ => ?_⟩
  · show mphases (twMult m) (1 / 2) (1 / 4) t a b c < mphases 8 (1 / 2) (1 / 4) t a b c
    unfold mphases
    rw [show twMult m = 0 from if_neg hm]
    have : (0 : ℝ) < (1 / 4) ^ (t * a * b * c) := by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat]
    linarith
  · rw [defZ_eight_trivial hL₀]
    exact hf _ (by omega)

/-- **The fine defect is not bounded below `8/9` either**: at any box `L₀ ≥ 1` and for any `d < 8/9`, a pair with all the inputs
and the duality, the coarse box pure, and the fine defect at `2L₀` above `d`. -/
theorem not_enough_up_to_eight_ninths {L₀ : ℕ} (hL : 1 ≤ L₀) {d : ℝ} (hd : d < 8 / 9) :
    ∃ (Zf Zc : ℕ → ℕ → ℕ → ℕ → ℝ) (Tf Tc : Bool × Bool × Bool → ℕ → ℕ → ℕ → ℕ → ℝ), Known Zf Zc ∧ Box Zc ∧
      Extensive Zc ∧ Duality Zf Tf ∧ Duality Zc Tc ∧ (∀ L, 1 ≤ L → defZ Zc L = 0) ∧ d < defZ Zf (2 * L₀) := by
  obtain ⟨d', hd'⟩ : ∃ d' : ℝ, d' = max d 0 := ⟨_, rfl⟩
  have hd0 : 0 ≤ d' := by rw [hd']; exact le_max_right _ _
  have hd1 : d' < 8 / 9 := by rw [hd']; exact max_lt hd (by norm_num)
  have hdd : d ≤ d' := by rw [hd']; exact le_max_left _ _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (8 / 9 - d') (1 / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 8 / 9 - d' := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 - δ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hu1 : u < 1 := by rw [hu]; linarith
  have hg : d' < kDef 8 u := by
    rw [kDef_eight u hu0]
    have hA : (9 : ℝ) ≤ 9 * (1 + 8 * u) ^ 2 := by nlinarith
    have h1 : 8 * (1 - u) ^ 2 / (9 * (1 + 8 * u) ^ 2) ≤ 8 * (1 - u) ^ 2 / 9 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hA
    have h2 : 1 - u = δ := by rw [hu]; ring
    rw [h2] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hδ2 hδ0.le]
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * L₀ * (2 * (2 * L₀)) * (2 * (2 * L₀)) * (2 * (2 * L₀)) := ⟨_, rfl⟩
  have hW0 : W ≠ 0 := by
    rw [hW]
    have : 0 < L₀ := hL
    positivity
  have hWpos : (0 : ℝ) < (W : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hW0))
  obtain ⟨x, hx0, hx1, hxW⟩ : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ x ^ W = u :=
    ⟨u ^ (W : ℝ)⁻¹, Real.rpow_nonneg hu0 _, Real.rpow_lt_one hu0 hu1 hWpos, Real.rpow_inv_natCast_pow hu0 hW0⟩
  refine ⟨mphases 8 (1 / 2) (x / 2), mphases 8 1 0, fun m => mphases (twMult m) (1 / 2) (x / 2),
    fun m => mphases (twMult m) 1 0, known_eight (by linarith) (by linarith), box_mphases 8 one_pos le_rfl,
    extensive_mphases 8 one_pos le_rfl, duality_eight (by norm_num) (by linarith) (by linarith),
    duality_eight one_pos le_rfl one_pos, fun L hL => defZ_eight_trivial hL, ?_⟩
  rw [defZ_mphases 8 (by norm_num) (by linarith), show x / 2 / (1 / 2) = x by ring, ← hW, hxW]
  push_cast
  linarith

/-! ## What the step must do -/

/-- **Inside the family `Purer`'s inequality holds exactly when the step raises the excited sector's weight per site at least
as much as the vacuum's**: `p_c q_f¹⁶ ≤ q_c p_f¹⁶`, for every number `k ≥ 1` of copies; the duality (`k = 8`) does not change it. -/
theorem purer_mphases_iff {k : ℕ} (hk : 0 < k) {pf qf pc qc : ℝ} (hpf : 0 < pf) (hqf : 0 ≤ qf) (hqpf : qf < pf)
    (hpc : 0 < pc) (hqc : 0 ≤ qc) (hqpc : qc < pc) {L₀ : ℕ} (hL : 1 ≤ L₀) :
    defZ (mphases k pf qf) (2 * L₀) ≤ defZ (mphases k pc qc) L₀ ↔ pc * qf ^ 16 ≤ qc * pf ^ 16 := by
  rw [defZ_mphases k hpf hqf, defZ_mphases k hpc hqc]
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
  rw [kDef_le_iff (Nat.cast_pos.2 hk) hu0 hv0 hu1 hv1, pow_le_pow_iff_left₀ hf0 hc0 hV0, div_pow,
    div_le_div_iff₀ (pow_pos hpf 16) hpc, mul_comm (qf ^ 16) pc]

/-- **No heat on the vacuum, no failure**: with the coarse vacuum weighing exactly the moved fine one (`p_c = p_f¹⁶`), bond
moving alone gives `Purer`'s inequality for the vacuum with an octet. -/
theorem purer_of_cold_vacuum_eight {pf qf qc : ℝ} (hpf : 0 < pf) (hqf : 0 ≤ qf) (hqpf : qf < pf) (hqc : 0 ≤ qc)
    (hqpc : qc < pf ^ 16) (hK : Known (mphases 8 pf qf) (mphases 8 (pf ^ 16) qc)) {L₀ : ℕ} (hL : 1 ≤ L₀) :
    defZ (mphases 8 pf qf) (2 * L₀) ≤ defZ (mphases 8 (pf ^ 16) qc) L₀ := by
  have hm := hK.moved 1 1 1 1 le_rfl le_rfl le_rfl le_rfl
  have e1 : mphases 8 pf qf (2 * 1) (2 * 1) (2 * 1) (2 * 1) = pf ^ 16 + 8 * qf ^ 16 := by norm_num [mphases]
  have e2 : mphases 8 (pf ^ 16) qc 1 1 1 1 = pf ^ 16 + 8 * qc := by norm_num [mphases]
  rw [e1, e2] at hm
  rw [purer_mphases_iff (by norm_num) hpf hqf hqpf (pow_pos hpf 16) hqc hqpc hL, mul_comm (pf ^ 16) (qf ^ 16)]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hpf.le 16)

end RH.PurerDuality

end

#print axioms RH.PurerDuality.sum_twSign
#print axioms RH.PurerDuality.DualSlice.vacCentre
#print axioms RH.PurerDuality.DualSlice.untwisted
#print axioms RH.PurerDuality.Duality.vacuumCentre
#print axioms RH.PurerDuality.spectral_mult
#print axioms RH.PurerDuality.box_mphases
#print axioms RH.PurerDuality.extensive_mphases
#print axioms RH.PurerDuality.defZ_mphases
#print axioms RH.PurerDuality.kDef_le_iff
#print axioms RH.PurerDuality.kDef_pos
#print axioms RH.PurerDuality.kDef_eight
#print axioms RH.PurerDuality.dualSlice_eight
#print axioms RH.PurerDuality.duality_eight
#print axioms RH.PurerDuality.not_duality_phases
#print axioms RH.PurerDuality.ze_eightSpec
#print axioms RH.PurerDuality.duality_eightSpec
#print axioms RH.PurerDuality.s4_eightSpec
#print axioms RH.PurerDuality.dualityAll_eightSpec
#print axioms RH.PurerDuality.eightN_zero
#print axioms RH.PurerDuality.eightN_temporal
#print axioms RH.PurerDuality.known_eight
#print axioms RH.PurerDuality.defZ_eight_trivial
#print axioms RH.PurerDuality.defZ_twisted
#print axioms RH.PurerDuality.known_not_enough_with_duality
#print axioms RH.PurerDuality.not_enough_up_to_eight_ninths
#print axioms RH.PurerDuality.purer_mphases_iff
#print axioms RH.PurerDuality.purer_of_cold_vacuum_eight
