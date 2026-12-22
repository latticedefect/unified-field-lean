import Vendor.Whole.Dec21.MyersPerryHole.KerrSchildRicci
import Vendor.Whole.Dec21.MyersPerryHole.RiemannAlgebra

/-!
# The curvature scalar `R_{abcd} R^{abcd}`

* `riemLow g p q r s = Σ_l g_{pl} R^l_{qrs}`: the Riemann tensor with all indices lowered.
* `kretschmann g = R_{pqrs} R^{pqrs}`: the Kretschmann scalar, the indices raised with the inverse metric.
* `kretschmann_eq_flat`: for a vacuum Kerr–Schild metric `diag(ε) + H k k` it equals `Σ ε⁴ LL²`, with `LL` the part of the
  Riemann tensor linear in `H k k` and the indices raised with `diag(ε)`.

On the proof path: the first half of `RH.MPHole.kretschmann_kerrSchild`.
-/

set_option autoImplicit false

namespace RH.MPHole

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Riemann tensor with its first index lowered: `R_{pqrs} = Σ_l g_{pl} R^l_{qrs}`. -/
noncomputable def riemLow (g : (ι → ℝ) → Matrix ι ι ℝ) (p q r s : ι) (x : ι → ℝ) : ℝ :=
  ∑ l, g x p l * riemann g l q r s x

/-- **The Kretschmann scalar** `R_{pqrs} R^{pqrs}`. -/
noncomputable def kretschmann (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  S4 fun p q r s => riemLow g p q r s x * raise4 (fun i j => (g x)⁻¹ i j) (fun p q r s => riemLow g p q r s x) p q r s

variable {ε : ι → ℝ} {U : Set (ι → ℝ)} {H ψ : (ι → ℝ) → ℝ} {k : ι → (ι → ℝ) → ℝ}

/-- `k·∂(k·∂H)`. -/
noncomputable def lam (ε : ι → ℝ) (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ β, ε β * k β x * pd β (along ε H k) x

/-- The jet of the data of a Kerr–Schild metric at `x`. -/
noncomputable def jet (ε : ι → ℝ) (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : Jet ι where
  ε := ε
  k i := k i x
  a i := pd i H x
  dl i := pd i (along ε H k) x
  B α μ := pd α (k μ) x
  A2 α β := pd α (pd β H) x
  C α β μ := pd α (pd β (k μ)) x
  H := H x
  δ := along ε H k x
  lam := lam ε H k x

namespace VacuumData

variable (D : VacuumData ε U H ψ k)
include D

theorem jet_ok {x : ι → ℝ} (hx : x ∈ U) : (jet ε H k x).Ok where
  sq := D.sq
  kk := D.null x hx
  kB := D.geo x hx
  Bk := D.null_deriv hx
  ka := rfl
  kC c d := by
    have h : HasPD (fun y => ∑ l, ε l * (k l y * pd d (k l) y))
        (fun i => ∑ l, ε l * (pd i (k l) x * pd d (k l) x + k l x * pd i (pd d (k l)) x)) x :=
      HasPD.sum fun l _ => ((D.hk l hx).mul (D.hB d l hx)).const_mul (ε l)
    have h2 : (fun y => ∑ l, ε l * (k l y * pd d (k l) y)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      rw [← D.null_deriv hy d]; exact Finset.sum_congr rfl fun l _ => by ring
    have h3 := h.pd c
    rw [pd_congr h2, (hasPD_const 0).pd] at h3
    have h4 : ∑ l, ε l * (pd c (k l) x * pd d (k l) x + k l x * pd c (pd d (k l)) x)
        = (jet ε H k x).BB c d + ∑ l, ε l * k l x * pd c (pd d (k l)) x := by
      unfold Jet.BB; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [jet]; ring
    show ∑ l, ε l * k l x * pd c (pd d (k l)) x = _
    linarith
  kC' c d := by
    have h : HasPD (fun y => ∑ l, ε l * (k l y * pd l (k d) y))
        (fun i => ∑ l, ε l * (pd i (k l) x * pd l (k d) x + k l x * pd i (pd l (k d)) x)) x :=
      HasPD.sum fun l _ => ((D.hk l hx).mul (D.hB l d hx)).const_mul (ε l)
    have h2 : (fun y => ∑ l, ε l * (k l y * pd l (k d) y)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      rw [← D.geo y hy d]; exact Finset.sum_congr rfl fun l _ => by ring
    have h3 := h.pd c
    rw [pd_congr h2, (hasPD_const 0).pd] at h3
    have h4 : ∑ l, ε l * (pd c (k l) x * pd l (k d) x + k l x * pd c (pd l (k d)) x)
        = (jet ε H k x).BQ c d + ∑ l, ε l * k l x * pd c (pd l (k d)) x := by
      unfold Jet.BQ; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [jet]; ring
    show ∑ l, ε l * k l x * pd c (pd l (k d)) x = _
    linarith
  kA c := by
    have h : HasPD (fun y => ∑ l, ε l * (k l y * pd l H y))
        (fun i => ∑ l, ε l * (pd i (k l) x * pd l H x + k l x * pd i (pd l H) x)) x :=
      HasPD.sum fun l _ => ((D.hk l hx).mul (D.ha l hx)).const_mul (ε l)
    have h2 : along ε H k = fun y => ∑ l, ε l * (k l y * pd l H y) :=
      funext fun y => Finset.sum_congr rfl fun l _ => by ring
    have h3 := h.pd c
    rw [← h2] at h3
    have h4 : ∑ l, ε l * (pd c (k l) x * pd l H x + k l x * pd c (pd l H) x)
        = (jet ε H k x).Ba c + ∑ l, ε l * k l x * pd c (pd l H) x := by
      unfold Jet.Ba; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [jet]; ring
    show ∑ l, ε l * k l x * pd c (pd l H) x = pd c (along ε H k) x - _
    linarith
  kdl := rfl
  A2s c d := pd_comm (D.cH x hx) c d
  Cs c d l := pd_comm (D.ck l x hx) c d

theorem pd_dh {x : ι → ℝ} (hx : x ∈ U) (c d p q : ι) : pd c (dh H k d p q) x = (jet ε H k x).D2 c d p q := by
  have h := (((D.ha d hx).mul ((D.hk p hx).mul (D.hk q hx))).add
    ((D.hH hx).mul (((D.hB d p hx).mul (D.hk q hx)).add ((D.hk p hx).mul (D.hB d q hx))))).pd c
  refine Eq.trans h ?_
  simp only [Jet.D2, jet]; ring

omit D in
theorem chr_eq (x : ι → ℝ) (p r l : ι) : chr ε H k p r l x = (jet ε H k x).TT p r l := by
  simp only [chr, dh, Jet.TT, jet]

theorem pd_chr {x : ι → ℝ} (hx : x ∈ U) (c p r l : ι) :
    pd c (christoffel (ks ε H k) p r l) x = 1 / 2 * (ε p * (jet ε H k x).DT c p r l) := by
  rw [D.pd_christoffel hx, D.pd_dh hx, D.pd_dh hx, D.pd_dh hx,
    (((D.hH hx).mul (hasPD_of_differentiableAt (D.hasPD_along hx).differentiableAt)).mul
      ((D.hk p hx).mul ((D.hk r hx).mul (D.hk l hx)))).pd]
  simp only [Jet.DT, jet]

theorem riemann_eq {x : ι → ℝ} (hx : x ∈ U) (p q r s : ι) :
    riemann (ks ε H k) p q r s x = ε p * (jet ε H k x).Rm p q r s := by
  unfold riemann Jet.Rm
  rw [D.pd_chr hx, D.pd_chr hx, Finset.sum_sub_distrib]
  have h : ∀ r s, ∑ l, christoffel (ks ε H k) p r l x * christoffel (ks ε H k) l s q x
      = ε p * (1 / 4 * ∑ l, (jet ε H k x).ε l * (jet ε H k x).TT p r l * (jet ε H k x).TT l s q) := by
    intro r s
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [D.christoffel_ks hx, D.christoffel_ks hx, chr_eq, chr_eq]
    show _ = ε p * (1 / 4 * (ε l * _ * _)); ring
  rw [h, h]; ring

theorem riemLow_eq {x : ι → ℝ} (hx : x ∈ U) (p q r s : ι) :
    riemLow (ks ε H k) p q r s x = (jet ε H k x).RR p q r s := by
  have hj := D.jet_ok hx
  rw [← Jet.low_eq hj, ← Jet.Rm_ct hj]
  unfold riemLow
  have h : ∀ l, ks ε H k x p l * riemann (ks ε H k) l q r s x
      = (if p = l then ε p * ε l * (jet ε H k x).Rm l q r s else 0)
        + H x * k p x * (ε l * k l x * (jet ε H k x).Rm l q r s) := by
    intro l; rw [D.riemann_eq hx, ks_apply]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, D.sq, one_mul]
  rfl

/-- **The Kretschmann scalar of a vacuum Kerr–Schild metric is that of its linear part.** -/
theorem kretschmann_eq_flat {x : ι → ℝ} (hx : x ∈ U) :
    kretschmann (ks ε H k) x = S4 fun p q r s => ε p * ε q * ε r * ε s *
      ((jet ε H k x).LL p q r s * (jet ε H k x).LL p q r s) := by
  refine Eq.trans ?_ (Jet.kret_eq (D.jet_ok hx) (G := fun i j => (ks ε H k x)⁻¹ i j) fun i j => D.ks_inv hx i j)
  unfold kretschmann
  have h : (fun p q r s => riemLow (ks ε H k) p q r s x) = (jet ε H k x).RR :=
    funext fun p => funext fun q => funext fun r => funext fun s => D.riemLow_eq hx p q r s
  rw [h]
  exact S4_congr fun p q r s => by rw [D.riemLow_eq hx]

end VacuumData

end RH.MPHole
