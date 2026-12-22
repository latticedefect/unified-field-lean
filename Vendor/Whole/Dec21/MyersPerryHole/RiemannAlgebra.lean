import Vendor.Whole.Dec21.MyersPerryHole.RaiseAlgebra

/-!
# The Riemann tensor of a Kerr–Schild metric at a point, as finite sums

`Jet` holds the values at a point of `ε, k, a = ∂H, B = ∂k, A2 = ∂∂H, C = ∂∂k, H, δ = k·a, dl = ∂δ, lam = k·∂δ`, and
`Jet.Ok` the relations between them that come from `k` being null and geodesic.

* `LL`: the part of the curvature linear in `h = H k k`, `½ (∂_q∂_r h_{ps} + ∂_p∂_s h_{qr} − ∂_p∂_r h_{qs} − ∂_q∂_s h_{pr})`.
* `low_eq`: the lowered Riemann tensor, computed from the Christoffel symbols, is
  `RR = LL − (k_p k_s Z_{qr} + k_q k_r Z_{ps} − k_p k_r Z_{qs} − k_q k_s Z_{pr})`.
* `curv_LL`, `curv_RR`: both have the symmetries of a curvature tensor and the same contraction with `k`.
* `kret_eq`: raising the indices of `RR` with the curved metric or those of `LL` with `diag(ε)` gives the same square.

On the proof path: the pointwise half of `RH.MPHole.kretschmann_eq_flat`.
-/

set_option autoImplicit false

namespace RH.MPHole

variable {ι : Type*} [Fintype ι]

/-- The values at a point of a Kerr–Schild metric's data and their derivatives. -/
structure Jet (ι : Type*) where
  (ε k a dl : ι → ℝ)
  (B A2 : ι → ι → ℝ)
  (C : ι → ι → ι → ℝ)
  (H δ lam : ℝ)

namespace Jet

variable (j : Jet ι)

/-- `Σ ε B_{cl} B_{dl}`. -/
noncomputable def BB (c d : ι) : ℝ := ∑ l, j.ε l * j.B c l * j.B d l
/-- `Σ ε B_{cl} B_{ld}`. -/
noncomputable def BQ (c d : ι) : ℝ := ∑ l, j.ε l * j.B c l * j.B l d
/-- `Σ ε B_{lc} B_{ld}`. -/
noncomputable def BT (c d : ι) : ℝ := ∑ l, j.ε l * j.B l c * j.B l d
/-- `Σ ε B_{cl} a_l`. -/
noncomputable def Ba (c : ι) : ℝ := ∑ l, j.ε l * j.B c l * j.a l
/-- `Σ ε B_{lc} a_l`. -/
noncomputable def Bta (c : ι) : ℝ := ∑ l, j.ε l * j.B l c * j.a l

/-- The relations for a null geodesic `k`. -/
structure Ok : Prop where
  sq : ∀ i, j.ε i * j.ε i = 1
  kk : ∑ l, j.ε l * j.k l * j.k l = 0
  kB : ∀ c, ∑ l, j.ε l * j.k l * j.B l c = 0
  Bk : ∀ c, ∑ l, j.ε l * j.k l * j.B c l = 0
  ka : ∑ l, j.ε l * j.k l * j.a l = j.δ
  kC : ∀ c d, ∑ l, j.ε l * j.k l * j.C c d l = -j.BB c d
  kC' : ∀ c d, ∑ l, j.ε l * j.k l * j.C c l d = -j.BQ c d
  kA : ∀ c, ∑ l, j.ε l * j.k l * j.A2 c l = j.dl c - j.Ba c
  kdl : ∑ l, j.ε l * j.k l * j.dl l = j.lam
  A2s : ∀ c d, j.A2 c d = j.A2 d c
  Cs : ∀ c d l, j.C c d l = j.C d c l

/-- `∂_c ∂_d (H k_p k_q)`. -/
noncomputable def D2 (c d p q : ι) : ℝ :=
  j.A2 c d * (j.k p * j.k q) + j.a c * (j.B d p * j.k q + j.k p * j.B d q) + j.a d * (j.B c p * j.k q + j.k p * j.B c q)
    + j.H * (j.C c d p * j.k q + j.B c p * j.B d q + j.B d p * j.B c q + j.k p * j.C c d q)

/-- The linear part of the lowered Riemann tensor. -/
noncomputable def LL (p q r s : ι) : ℝ := 1 / 2 * (j.D2 q r p s + j.D2 p s q r - j.D2 p r q s - j.D2 q s p r)

/-- `Σ_l ε_l k_l ∂_c ∂_l h_{pq}`. -/
noncomputable def E2 (c p q : ι) : ℝ :=
  (j.dl c - j.Ba c) * (j.k p * j.k q) + j.δ * (j.B c p * j.k q + j.k p * j.B c q)
    - j.H * (j.BQ c p * j.k q + j.k p * j.BQ c q)

/-- The contraction of `LL` with `k`. -/
noncomputable def VV (q r s : ι) : ℝ := 1 / 2 * (-(j.H * j.BB q r * j.k s) + j.E2 s q r - j.E2 r q s + j.H * j.BB q s * j.k r)

/-- The symmetric tensor `Z`. -/
noncomputable def ZZ (q r : ι) : ℝ :=
  1 / 4 * (j.δ * (j.a q * j.k r + j.a r * j.k q + j.H * (j.B q r + j.B r q))
    + j.H ^ 2 * (j.BB q r - j.BQ q r - j.BQ r q + j.BT q r))

/-- The lowered Riemann tensor. -/
noncomputable def RR (p q r s : ι) : ℝ :=
  j.LL p q r s - (j.k p * j.k s * j.ZZ q r + j.k q * j.k r * j.ZZ p s - j.k p * j.k r * j.ZZ q s - j.k q * j.k s * j.ZZ p r)

theorem BB_symm (c d : ι) : j.BB c d = j.BB d c := Finset.sum_congr rfl fun l _ => by ring
theorem BT_symm (c d : ι) : j.BT c d = j.BT d c := Finset.sum_congr rfl fun l _ => by ring
theorem ZZ_symm (q r : ι) : j.ZZ q r = j.ZZ r q := by unfold ZZ; rw [j.BB_symm q r, j.BT_symm q r]; ring

variable {j} (h : j.Ok)
include h

/-! ## Contractions with `k` -/

theorem swap_ct {f : ι → ι → ℝ} (g : ι → ℝ) (hf : ∀ l, ∑ c, j.ε c * j.k c * f c l = 0) :
    ∑ c, j.ε c * j.k c * ∑ l, j.ε l * f c l * g l = 0 := by
  have : ∑ c, j.ε c * j.k c * ∑ l, j.ε l * f c l * g l = ∑ l, j.ε l * g l * ∑ c, j.ε c * j.k c * f c l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  rw [this]; exact Finset.sum_eq_zero fun l _ => by rw [hf, mul_zero]

theorem k_BB (d : ι) : ∑ c, j.ε c * j.k c * j.BB c d = 0 := swap_ct h (fun l => j.B d l) h.kB
theorem k_BB' (c : ι) : ∑ d, j.ε d * j.k d * j.BB c d = 0 := by simp only [j.BB_symm c]; exact k_BB h c
theorem k_BQ (d : ι) : ∑ c, j.ε c * j.k c * j.BQ c d = 0 := swap_ct h (fun l => j.B l d) h.kB
theorem k_BQ' (c : ι) : ∑ d, j.ε d * j.k d * j.BQ c d = 0 := by
  have := swap_ct h (f := fun d l => j.B l d) (fun l => j.B c l) h.Bk
  rw [← this]
  exact Finset.sum_congr rfl fun d _ => by unfold BQ; congr 1; exact Finset.sum_congr rfl fun l _ => by ring
theorem k_BT (d : ι) : ∑ c, j.ε c * j.k c * j.BT c d = 0 :=
  swap_ct h (f := fun c l => j.B l c) (fun l => j.B l d) h.Bk
theorem k_Ba : ∑ c, j.ε c * j.k c * j.Ba c = 0 := swap_ct h j.a h.kB

theorem D2_sw (c d p q : ι) : j.D2 c d p q = j.D2 d c p q := by unfold D2; rw [h.A2s c d, h.Cs c d p, h.Cs c d q]; ring

omit h [Fintype ι] in
theorem D2_sw' (c d p q : ι) : j.D2 c d p q = j.D2 c d q p := by unfold D2; ring

theorem D2_ct3 (c d q : ι) : ∑ l, j.ε l * j.k l * j.D2 c d l q = -(j.H * j.BB c d * j.k q) := by
  have : ∑ l, j.ε l * j.k l * j.D2 c d l q
      = (j.A2 c d * j.k q + j.a c * j.B d q + j.a d * j.B c q + j.H * j.C c d q) * (∑ l, j.ε l * j.k l * j.k l)
        + (j.a c * j.k q + j.H * j.B c q) * (∑ l, j.ε l * j.k l * j.B d l)
        + (j.a d * j.k q + j.H * j.B d q) * (∑ l, j.ε l * j.k l * j.B c l)
        + j.H * j.k q * ∑ l, j.ε l * j.k l * j.C c d l := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by unfold D2; ring
  rw [this, h.kk, h.Bk, h.Bk, h.kC]; ring

theorem D2_ct2 (c p q : ι) : ∑ l, j.ε l * j.k l * j.D2 c l p q = j.E2 c p q := by
  have : ∑ l, j.ε l * j.k l * j.D2 c l p q
      = j.k p * j.k q * (∑ l, j.ε l * j.k l * j.A2 c l)
        + (j.a c * j.k q + j.H * j.B c q) * (∑ l, j.ε l * j.k l * j.B l p)
        + (j.a c * j.k p + j.H * j.B c p) * (∑ l, j.ε l * j.k l * j.B l q)
        + (j.B c p * j.k q + j.k p * j.B c q) * (∑ l, j.ε l * j.k l * j.a l)
        + j.H * j.k q * (∑ l, j.ε l * j.k l * j.C c l p) + j.H * j.k p * ∑ l, j.ε l * j.k l * j.C c l q := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by unfold D2; ring
  rw [this, h.kA, h.kB, h.kB, h.ka, h.kC', h.kC']; unfold E2; ring

theorem LL_ct1 (q r s : ι) : ∑ p, j.ε p * j.k p * j.LL p q r s = j.VV q r s := by
  have : ∑ p, j.ε p * j.k p * j.LL p q r s
      = 1 / 2 * ((∑ p, j.ε p * j.k p * j.D2 q r p s) + (∑ p, j.ε p * j.k p * j.D2 s p q r)
        - (∑ p, j.ε p * j.k p * j.D2 r p q s) - ∑ p, j.ε p * j.k p * j.D2 q s p r) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by unfold LL; rw [D2_sw h p s, D2_sw h p r]; ring
  rw [this, D2_ct3 h, D2_ct2 h, D2_ct2 h, D2_ct3 h]; unfold VV; ring

theorem k_ZZ (r : ι) : ∑ q, j.ε q * j.k q * j.ZZ q r = j.δ ^ 2 / 4 * j.k r := by
  have : ∑ q, j.ε q * j.k q * j.ZZ q r
      = 1 / 4 * (j.δ * j.k r * (∑ q, j.ε q * j.k q * j.a q) + j.δ * j.a r * (∑ q, j.ε q * j.k q * j.k q)
        + j.δ * j.H * (∑ q, j.ε q * j.k q * j.B q r) + j.δ * j.H * (∑ q, j.ε q * j.k q * j.B r q)
        + j.H ^ 2 * (∑ q, j.ε q * j.k q * j.BB q r) - j.H ^ 2 * (∑ q, j.ε q * j.k q * j.BQ q r)
        - j.H ^ 2 * (∑ q, j.ε q * j.k q * j.BQ r q) + j.H ^ 2 * ∑ q, j.ε q * j.k q * j.BT q r) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by unfold ZZ; ring
  rw [this, h.ka, h.kk, h.kB, h.Bk, k_BB h, k_BQ h, k_BQ' h, k_BT h]; ring

theorem VV_ct2 (q s : ι) : ∑ r, j.ε r * j.k r * j.VV q r s = -(j.lam / 2) * (j.k q * j.k s) := by
  have : ∑ r, j.ε r * j.k r * j.VV q r s
      = 1 / 2 * (-(j.H * j.k s * ∑ r, j.ε r * j.k r * j.BB q r)
        + ((j.dl s - j.Ba s) * j.k q + j.δ * j.B s q - j.H * j.BQ s q + j.H * j.BB q s) * (∑ r, j.ε r * j.k r * j.k r)
        + j.δ * j.k q * (∑ r, j.ε r * j.k r * j.B s r) - j.H * j.k q * (∑ r, j.ε r * j.k r * j.BQ s r)
        - j.k q * j.k s * ((∑ r, j.ε r * j.k r * j.dl r) - ∑ r, j.ε r * j.k r * j.Ba r)
        - j.δ * j.k s * (∑ r, j.ε r * j.k r * j.B r q) - j.δ * j.k q * (∑ r, j.ε r * j.k r * j.B r s)
        + j.H * j.k s * (∑ r, j.ε r * j.k r * j.BQ r q) + j.H * j.k q * ∑ r, j.ε r * j.k r * j.BQ r s) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by unfold VV E2; ring
  rw [this, k_BB' h, h.kk, h.Bk, k_BQ' h, h.kdl, k_Ba h, h.kB, h.kB, k_BQ h, k_BQ h]; ring

/-! ## The two curvature tensors -/

theorem curv_LL : Curv j.ε j.k j.lam j.LL j.VV where
  kk := h.kk
  anti p q r s := by unfold LL; ring
  pair p q r s := by
    unfold LL; rw [D2_sw h r q, D2_sw h r p, D2_sw h s p, D2_sw h s q, D2_sw' q r s p, D2_sw' p r s q, D2_sw' q s r p, D2_sw' p s r q]
    ring
  c1 := LL_ct1 h
  v2 := VV_ct2 h

theorem curv_RR : Curv j.ε j.k j.lam j.RR j.VV where
  kk := h.kk
  anti p q r s := by unfold RR; rw [(curv_LL h).anti p q r s]; ring
  pair p q r s := by
    unfold RR; rw [(curv_LL h).pair p q r s, j.ZZ_symm q r, j.ZZ_symm p s, j.ZZ_symm q s, j.ZZ_symm p r]; ring
  c1 q r s := by
    have : ∑ p, j.ε p * j.k p * j.RR p q r s = (∑ p, j.ε p * j.k p * j.LL p q r s)
        - ((j.k s * j.ZZ q r - j.k r * j.ZZ q s) * (∑ p, j.ε p * j.k p * j.k p)
          + j.k q * j.k r * (∑ p, j.ε p * j.k p * j.ZZ p s) - j.k q * j.k s * ∑ p, j.ε p * j.k p * j.ZZ p r) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by unfold RR; ring
    rw [this, LL_ct1 h, h.kk, k_ZZ h, k_ZZ h]; ring
  v2 := VV_ct2 h

theorem VV_sq : ∑ q, ∑ r, ∑ s, j.ε q * j.ε r * j.ε s * j.VV q r s ^ 2 = 0 := by
  have h0 := sumV_zero h.kk (x := fun q r => 1 / 2 * (-(j.H * j.BB q r) - j.δ * j.B r q + j.H * j.BQ r q))
    (y := fun r s => 1 / 2 * ((j.dl s - j.Ba s) * j.k r + j.δ * j.B s r - j.H * j.BQ s r
      - ((j.dl r - j.Ba r) * j.k s + j.δ * j.B r s - j.H * j.BQ r s))) ?_ ?_
  · rw [← h0]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
      unfold VV E2; ring
  · intro r
    have : ∑ q, j.ε q * j.k q * (1 / 2 * (-(j.H * j.BB q r) - j.δ * j.B r q + j.H * j.BQ r q))
        = 1 / 2 * (-(j.H * ∑ q, j.ε q * j.k q * j.BB q r) - j.δ * (∑ q, j.ε q * j.k q * j.B r q)
          + j.H * ∑ q, j.ε q * j.k q * j.BQ r q) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [this, k_BB h, h.Bk, k_BQ' h]; ring
  · intro q
    have : ∑ r, j.ε r * j.k r * (1 / 2 * (-(j.H * j.BB q r) - j.δ * j.B r q + j.H * j.BQ r q))
        = 1 / 2 * (-(j.H * ∑ r, j.ε r * j.k r * j.BB q r) - j.δ * (∑ r, j.ε r * j.k r * j.B r q)
          + j.H * ∑ r, j.ε r * j.k r * j.BQ r q) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [this, k_BB' h, h.kB, k_BQ h]; ring

/-- **The square of the curvature is that of its linear part**: `R_{pqrs} R^{pqrs}`, the indices raised with the curved
metric, equals `Σ ε⁴ LL²`. -/
theorem kret_eq [DecidableEq ι] {G : ι → ι → ℝ}
    (hG : ∀ i i', G i i' = (if i = i' then j.ε i else 0) - j.H * (j.ε i * j.k i) * (j.ε i' * j.k i')) :
    S4 (fun p q r s => j.RR p q r s * raise4 G j.RR p q r s)
      = S4 fun p q r s => j.ε p * j.ε q * j.ε r * j.ε s * (j.LL p q r s * j.LL p q r s) := by
  rw [kret_raise (curv_RR h) hG, VV_sq h, mul_zero, sub_zero]
  have h1 := (curv_RR h).S4_KN_zero (k_ZZ h)
  have h2 := (curv_LL h).S4_KN_zero (k_ZZ h)
  have hs : S4 (fun p q r s => j.ε p * j.ε q * j.ε r * j.ε s * (j.RR p q r s * j.RR p q r s))
      = S4 (fun p q r s => j.ε p * j.ε q * j.ε r * j.ε s * (j.LL p q r s * j.LL p q r s))
        + (-1) * S4 (fun p q r s => j.ε p * j.ε q * j.ε r * j.ε s * (j.LL p q r s *
          (j.k p * j.k s * j.ZZ q r + j.k q * j.k r * j.ZZ p s - j.k p * j.k r * j.ZZ q s - j.k q * j.k s * j.ZZ p r)))
        + (-1) * S4 (fun p q r s => j.ε p * j.ε q * j.ε r * j.ε s * (j.RR p q r s *
          (j.k p * j.k s * j.ZZ q r + j.k q * j.k r * j.ZZ p s - j.k p * j.k r * j.ZZ q s - j.k q * j.k s * j.ZZ p r))) := by
    rw [← S4_smul, ← S4_smul, ← S4_add, ← S4_add]
    exact S4_congr fun p q r s => by unfold RR; ring
  rw [hs, h1, h2]; ring

/-! ## The Riemann tensor from the Christoffel symbols -/

omit h [Fintype ι] in
/-- Twice the Christoffel symbol, first index lowered: `chr` at the point. -/
noncomputable def TT (j : Jet ι) (p r l : ι) : ℝ :=
  (j.a r * (j.k p * j.k l) + j.H * (j.B r p * j.k l + j.k p * j.B r l))
    + (j.a l * (j.k p * j.k r) + j.H * (j.B l p * j.k r + j.k p * j.B l r))
    - (j.a p * (j.k r * j.k l) + j.H * (j.B p r * j.k l + j.k r * j.B p l)) + j.H * j.δ * (j.k p * (j.k r * j.k l))

omit h [Fintype ι] in
/-- The derivative `∂_c` of `TT p r l`. -/
noncomputable def DT (j : Jet ι) (c p r l : ι) : ℝ :=
  j.D2 c r p l + j.D2 c l p r - j.D2 c p r l + ((j.a c * j.δ + j.H * j.dl c) * (j.k p * (j.k r * j.k l))
    + j.H * j.δ * (j.B c p * (j.k r * j.k l) + j.k p * (j.B c r * j.k l + j.k r * j.B c l)))

omit h in
/-- `ε_p R^p_{qrs}`. -/
noncomputable def Rm (j : Jet ι) (p q r s : ι) : ℝ :=
  1 / 2 * (j.DT r p s q - j.DT s p r q)
    + 1 / 4 * ((∑ l, j.ε l * j.TT p r l * j.TT l s q) - ∑ l, j.ε l * j.TT p s l * j.TT l r q)

omit h in
/-- The coefficient of `k_p` in `Σ ε T_{prl} T_{lsq}`. -/
noncomputable def Yq (j : Jet ι) (q r s : ι) : ℝ :=
  -(j.δ * j.k s * j.k q * (j.a r + j.H * j.δ * j.k r))
    + j.k r * (j.δ * (j.a s * j.k q + j.H * j.B s q + j.a q * j.k s + j.H * j.B q s + j.H * j.δ * j.k s * j.k q)
      - (∑ l, j.ε l * j.a l * j.a l) * j.k s * j.k q + j.H * (j.k q * j.Ba s + j.k s * j.Ba q - j.k q * j.Bta s - j.k s * j.Bta q))
    + j.H * (-(j.Ba r * j.k s * j.k q) + j.H * (j.k q * j.BB r s + j.k s * j.BB r q - j.k q * j.BQ r s - j.k s * j.BQ r q))
    + j.H * (-(j.Bta r * j.k s * j.k q) + j.H * (j.k q * j.BQ s r + j.k s * j.BQ q r - j.k q * j.BT r s - j.k s * j.BT r q))

theorem quad_eq (p q r s : ι) : ∑ l, j.ε l * j.TT p r l * j.TT l s q
    = j.k p * j.Yq q r s - j.δ * j.k s * j.k q * (j.H * j.B r p - j.a p * j.k r - j.H * j.B p r)
      + j.H * j.k r * (-(j.Bta p * j.k s * j.k q)
        + j.H * (j.k q * j.BQ s p + j.k s * j.BQ q p - j.k q * j.BT p s - j.k s * j.BT p q))
      - j.H * j.k r * (-(j.Ba p * j.k s * j.k q)
        + j.H * (j.k q * j.BB p s + j.k s * j.BB p q - j.k q * j.BQ p s - j.k s * j.BQ p q)) := by
  set α := j.a r * j.k p + j.H * j.B r p - j.a p * j.k r - j.H * j.B p r + j.H * j.δ * j.k p * j.k r with hα
  set β := j.a s * j.k q + j.H * j.B s q + j.a q * j.k s + j.H * j.B q s + j.H * j.δ * j.k s * j.k q with hβ
  have hs : ∑ l, j.ε l * j.TT p r l * j.TT l s q
      = α * (β * (∑ l, j.ε l * j.k l * j.k l) - j.k s * j.k q * (∑ l, j.ε l * j.k l * j.a l)
          + j.H * j.k q * (∑ l, j.ε l * j.k l * j.B s l) + j.H * j.k s * (∑ l, j.ε l * j.k l * j.B q l)
          - j.H * j.k q * (∑ l, j.ε l * j.k l * j.B l s) - j.H * j.k s * (∑ l, j.ε l * j.k l * j.B l q))
        + β * (j.k p * j.k r * (∑ l, j.ε l * j.k l * j.a l) + j.H * j.k p * (∑ l, j.ε l * j.k l * j.B r l)
          + j.H * j.k p * (∑ l, j.ε l * j.k l * j.B l r) + j.H * j.k r * (∑ l, j.ε l * j.k l * j.B l p)
          - j.H * j.k r * (∑ l, j.ε l * j.k l * j.B p l))
        + j.k p * j.k r * (-(j.k s * j.k q * ∑ l, j.ε l * j.a l * j.a l) + j.H * j.k q * j.Ba s + j.H * j.k s * j.Ba q
          - j.H * j.k q * j.Bta s - j.H * j.k s * j.Bta q)
        + j.H * j.k p * (-(j.k s * j.k q * j.Ba r) + j.H * j.k q * j.BB r s + j.H * j.k s * j.BB r q
          - j.H * j.k q * j.BQ r s - j.H * j.k s * j.BQ r q)
        + j.H * j.k p * (-(j.k s * j.k q * j.Bta r) + j.H * j.k q * j.BQ s r + j.H * j.k s * j.BQ q r
          - j.H * j.k q * j.BT r s - j.H * j.k s * j.BT r q)
        + j.H * j.k r * (-(j.k s * j.k q * j.Bta p) + j.H * j.k q * j.BQ s p + j.H * j.k s * j.BQ q p
          - j.H * j.k q * j.BT p s - j.H * j.k s * j.BT p q)
        - j.H * j.k r * (-(j.k s * j.k q * j.Ba p) + j.H * j.k q * j.BB p s + j.H * j.k s * j.BB p q
          - j.H * j.k q * j.BQ p s - j.H * j.k s * j.BQ p q) := by
    unfold Ba Bta BB BQ BT
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by unfold TT; rw [hα, hβ]; ring
  rw [hs, h.kk, h.ka, h.Bk, h.Bk, h.kB, h.kB, h.Bk, h.kB, h.kB, h.Bk, hα, hβ]
  unfold Yq
  ring

omit h in
/-- The coefficient of `k_p` in `ε_p R^p_{qrs}` beyond the linear part. -/
noncomputable def Ym (j : Jet ι) (q r s : ι) : ℝ :=
  1 / 2 * ((j.a r * j.δ + j.H * j.dl r) * (j.k s * j.k q) + j.H * j.δ * (j.B r s * j.k q + j.k s * j.B r q)
      - ((j.a s * j.δ + j.H * j.dl s) * (j.k r * j.k q) + j.H * j.δ * (j.B s r * j.k q + j.k r * j.B s q)))
    + 1 / 4 * (j.Yq q r s - j.Yq q s r)

omit h in
/-- The part of `Z` killed by `k`. -/
noncomputable def Z1 (j : Jet ι) (p r : ι) : ℝ :=
  1 / 4 * (j.δ * j.H * (j.B p r + j.B r p) + j.H ^ 2 * (j.BB p r - j.BQ p r - j.BQ r p + j.BT p r))

theorem Rm_eq (p q r s : ι) : j.Rm p q r s
    = j.LL p q r s + j.k p * j.Ym q r s + j.k q * (j.k s * j.Z1 p r - j.k r * j.Z1 p s) := by
  unfold Rm
  rw [quad_eq h, quad_eq h]
  unfold DT LL Ym Z1
  rw [D2_sw h r s p q, D2_sw h r q p s, D2_sw h r p s q, D2_sw h s q p r, D2_sw h s p r q, D2_sw' p r s q, D2_sw' p s r q]
  ring

theorem Rm_ct (q r s : ι) : ∑ p, j.ε p * j.k p * j.Rm p q r s = j.VV q r s := by
  have hZ : ∀ r, ∑ p, j.ε p * j.k p * j.Z1 p r = 0 := by
    intro r
    have : ∑ p, j.ε p * j.k p * j.Z1 p r
        = 1 / 4 * (j.δ * j.H * (∑ p, j.ε p * j.k p * j.B p r) + j.δ * j.H * (∑ p, j.ε p * j.k p * j.B r p)
          + j.H ^ 2 * (∑ p, j.ε p * j.k p * j.BB p r) - j.H ^ 2 * (∑ p, j.ε p * j.k p * j.BQ p r)
          - j.H ^ 2 * (∑ p, j.ε p * j.k p * j.BQ r p) + j.H ^ 2 * ∑ p, j.ε p * j.k p * j.BT p r) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by unfold Z1; ring
    rw [this, h.kB, h.Bk, k_BB h, k_BQ h, k_BQ' h, k_BT h]; ring
  have : ∑ p, j.ε p * j.k p * j.Rm p q r s = (∑ p, j.ε p * j.k p * j.LL p q r s)
      + j.Ym q r s * (∑ p, j.ε p * j.k p * j.k p) + j.k q * j.k s * (∑ p, j.ε p * j.k p * j.Z1 p r)
      - j.k q * j.k r * ∑ p, j.ε p * j.k p * j.Z1 p s := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [Rm_eq h]; ring
  rw [this, LL_ct1 h, h.kk, hZ, hZ]; ring

/-- **The lowered Riemann tensor** `Σ_l g_{pl} R^l_{qrs}` is `RR`. -/
theorem low_eq (p q r s : ι) : j.Rm p q r s + j.H * j.k p * j.VV q r s = j.RR p q r s := by
  rw [Rm_eq h]
  unfold RR Ym Yq Z1 ZZ VV E2
  rw [j.BB_symm s r, j.BB_symm r q, j.BB_symm s q, j.BT_symm s r, j.BT_symm r q, j.BT_symm s q]
  ring

end Jet

end RH.MPHole
