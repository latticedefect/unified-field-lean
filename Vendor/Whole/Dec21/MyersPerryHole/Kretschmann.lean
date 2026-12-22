import Vendor.Whole.Dec21.MyersPerryHole.KretschmannFlat

/-!
# The Kretschmann scalar of a vacuum Kerr–Schild metric in closed form

For smooth data, with `D f = k·∂f`, `θ = ∂·k` and `T f = D f + θ f`:

`R_{abcd} R^{abcd} = T (T (H · D D H))` (`kretschmann_kerrSchild`).

The linear part `LL` of the curvature is divergence-free in its indices (`div_two`, `div_three`), so its square is the double
divergence of `2 Σ ε ε h_{ps} LL_{pqrs} = H (D D H) k_q k_r`.

On the proof path: the blow-up of the curvature in `RH.MPHole.ends_in_singularity`.
-/

set_option autoImplicit false

namespace RH.MPHole

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f` is smooth at every point of `U`. -/
def Sm (U : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) : Prop := ∀ x ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) f x

namespace Sm

variable {U : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ} {x : ι → ℝ}

theorem two (h : Sm U f) (hx : x ∈ U) : ContDiffAt ℝ 2 f x := by
  exact_mod_cast (contDiffAt_infty.1 (h x hx)) 2

theorem hp (h : Sm U f) (hx : x ∈ U) : HasPD f (fun i => pd i f x) x :=
  hasPD_of_differentiableAt ((h.two hx).differentiableAt (by norm_num))

theorem pd (h : Sm U f) (i : ι) : Sm U (RH.MPHole.pd i f) := fun x hx =>
  ((h x hx).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const

theorem mul (h : Sm U f) (h' : Sm U g) : Sm U fun y => f y * g y := fun x hx => (h x hx).mul (h' x hx)
theorem add (h : Sm U f) (h' : Sm U g) : Sm U fun y => f y + g y := fun x hx => (h x hx).add (h' x hx)
theorem sub (h : Sm U f) (h' : Sm U g) : Sm U fun y => f y - g y := fun x hx => (h x hx).sub (h' x hx)
theorem const (c : ℝ) : Sm U fun _ => c := fun _ _ => contDiffAt_const
theorem sum {F : ι → (ι → ℝ) → ℝ} (h : ∀ i, Sm U (F i)) : Sm U fun y => ∑ i, F i y := fun x hx =>
  ContDiffAt.sum fun i _ => h i x hx

theorem comm (h : Sm U f) (hx : x ∈ U) (i j : ι) :
    RH.MPHole.pd i (RH.MPHole.pd j f) x = RH.MPHole.pd j (RH.MPHole.pd i f) x := pd_comm (h.two hx) i j

theorem congr_on (hU : IsOpen U) (hx : x ∈ U) (h : ∀ y ∈ U, f y = g y) (i : ι) :
    RH.MPHole.pd i f x = RH.MPHole.pd i g x := pd_congr (by filter_upwards [hU.mem_nhds hx] with y hy using h y hy) i

end Sm

/-- `D f = k·∂f`. -/
noncomputable def Dk (ε : ι → ℝ) (k : ι → (ι → ℝ) → ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := ∑ β, ε β * k β x * pd β f x

/-- `T f = D f + (∂·k) f`, the divergence of `f k`. -/
noncomputable def Tk (ε : ι → ℝ) (k : ι → (ι → ℝ) → ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := Dk ε k f x + f x * dvg ε k x

variable {ε : ι → ℝ} {U : Set (ι → ℝ)} {H ψ : (ι → ℝ) → ℝ} {k : ι → (ι → ℝ) → ℝ}

/-- Vacuum Kerr–Schild data that are smooth. -/
structure SmoothData (ε : ι → ℝ) (U : Set (ι → ℝ)) (H ψ : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) : Prop
    extends VacuumData ε U H ψ k where
  sH : Sm U H
  sψ : Sm U ψ
  sk : ∀ i, Sm U (k i)

/-- `h_{pq} = H k_p k_q`. -/
def hf (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (p q : ι) (y : ι → ℝ) : ℝ := H y * (k p y * k q y)

/-- The linear part of the curvature, as a function. -/
noncomputable def Lf (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (p q r s : ι) (y : ι → ℝ) : ℝ :=
  1 / 2 * (pd q (pd r (hf H k p s)) y + pd p (pd s (hf H k q r)) y - pd p (pd r (hf H k q s)) y - pd q (pd s (hf H k p r)) y)

namespace SmoothData

variable (S : SmoothData ε U H ψ k)
include S

theorem shf (p q : ι) : Sm U (hf H k p q) := S.sH.mul ((S.sk p).mul (S.sk q))

theorem sLf (p q r s : ι) : Sm U (Lf H k p q r s) :=
  (Sm.const (1 / 2)).mul (((((S.shf p s).pd r).pd q).add (((S.shf q r).pd s).pd p)).sub (((S.shf q s).pd r).pd p) |>.sub
    (((S.shf p r).pd s).pd q))

theorem pd_hf {x : ι → ℝ} (hx : x ∈ U) (d p q : ι) : pd d (hf H k p q) x = dh H k d p q x :=
  (((S.hH hx).mul ((S.hk p hx).mul (S.hk q hx))).pd d).trans (by unfold dh; ring)

theorem F2_eq {x : ι → ℝ} (hx : x ∈ U) (c d p q : ι) : pd c (pd d (hf H k p q)) x = (jet ε H k x).D2 c d p q := by
  rw [Sm.congr_on S.isOpen hx (fun y hy => S.pd_hf hy d p q), S.pd_dh hx]

theorem Lf_eq {x : ι → ℝ} (hx : x ∈ U) (p q r s : ι) : Lf H k p q r s x = (jet ε H k x).LL p q r s := by
  unfold Lf Jet.LL; rw [S.F2_eq hx, S.F2_eq hx, S.F2_eq hx, S.F2_eq hx]

/-- `Σ ε_q ∂_q f_q` commutes with `∂_r`. -/
theorem pull {F : ι → (ι → ℝ) → ℝ} (hF : ∀ q, Sm U (F q)) {x : ι → ℝ} (hx : x ∈ U) (r : ι) :
    ∑ q, ε q * pd r (F q) x = pd r (fun y => ∑ q, ε q * F q y) x :=
  ((HasPD.sum fun q _ => ((hF q).hp hx).const_mul (ε q)).pd r).symm

/-- `Σ ε_q ∂_q ∂_r F_q = ∂_r Σ ε_q ∂_q F_q`. -/
theorem pull1 {F : ι → (ι → ℝ) → ℝ} (hF : ∀ q, Sm U (F q)) {x : ι → ℝ} (hx : x ∈ U) (r : ι) :
    ∑ q, ε q * pd q (pd r (F q)) x = pd r (fun y => ∑ q, ε q * pd q (F q) y) x := by
  rw [← S.pull (fun q => (hF q).pd q) hx r]
  exact Finset.sum_congr rfl fun q _ => by rw [(hF q).comm hx q r]

/-- `□ h_{ps} = ∂_p (ψ k_s) + ∂_s (ψ k_p)`. -/
theorem box_hf {x : ι → ℝ} (hx : x ∈ U) (p s : ι) :
    ∑ q, ε q * pd q (pd q (hf H k p s)) x = pd p (fun y => ψ y * k s y) x + pd s (fun y => ψ y * k p y) x := by
  rw [((S.sψ.hp hx).mul ((S.sk s).hp hx)).pd, ((S.sψ.hp hx).mul ((S.sk p).hp hx)).pd, ← S.box_term hx p s]
  exact Finset.sum_congr rfl fun q _ => by rw [Sm.congr_on S.isOpen hx (fun y hy => S.pd_hf hy q p s)]

theorem div_hf {x : ι → ℝ} (hx : x ∈ U) (r : ι) : ∑ q, ε q * pd q (hf H k q r) x = ψ x * k r x := by
  rw [← S.div_h hx r]; exact Finset.sum_congr rfl fun q _ => by rw [S.pd_hf hx]

theorem sj (r : ι) : Sm U fun y => ψ y * k r y := S.sψ.mul (S.sk r)

/-- **The linear part is divergence-free in its second index.** -/
theorem div_two {x : ι → ℝ} (hx : x ∈ U) (p r s : ι) : ∑ q, ε q * pd q (Lf H k p q r s) x = 0 := by
  -- the four terms
  have t1 : ∀ r p s, ∑ q, ε q * pd q (pd q (pd r (hf H k p s))) x
      = pd r (pd p fun y => ψ y * k s y) x + pd r (pd s fun y => ψ y * k p y) x := by
    intro r p s
    have h1 : ∑ q, ε q * pd q (pd q (pd r (hf H k p s))) x = ∑ q, ε q * pd q (pd r (pd q (hf H k p s))) x :=
      Finset.sum_congr rfl fun q _ => by
        rw [Sm.congr_on S.isOpen hx (fun y hy => (S.shf p s).comm hy q r)]
    rw [h1, S.pull1 (fun q => (S.shf p s).pd q) hx r, Sm.congr_on S.isOpen hx (fun y hy => S.box_hf hy p s),
      ((((S.sj s).pd p).hp hx).add (((S.sj p).pd s).hp hx)).pd]
  have t2 : ∀ a b c, ∑ q, ε q * pd q (pd a (pd b (hf H k q c))) x = pd a (pd b fun y => ψ y * k c y) x := by
    intro a b c
    rw [S.pull1 (fun q => (S.shf q c).pd b) hx a]
    refine Sm.congr_on S.isOpen hx (fun y hy => ?_) a
    rw [S.pull1 (fun q => S.shf q c) hy b]
    exact Sm.congr_on S.isOpen hy (fun z hz => S.div_hf hz c) b
  have hd : ∀ q, pd q (Lf H k p q r s) x = 1 / 2 * (pd q (pd q (pd r (hf H k p s))) x + pd q (pd p (pd s (hf H k q r))) x
      - pd q (pd p (pd r (hf H k q s))) x - pd q (pd q (pd s (hf H k p r))) x) := fun q =>
    (((((((S.shf p s).pd r).pd q).hp hx).add ((((S.shf q r).pd s).pd p).hp hx)).sub
      ((((S.shf q s).pd r).pd p).hp hx)).sub ((((S.shf p r).pd s).pd q).hp hx) |>.const_mul (1 / 2)).pd q
  have hs : ∑ q, ε q * pd q (Lf H k p q r s) x
      = 1 / 2 * ((∑ q, ε q * pd q (pd q (pd r (hf H k p s))) x) + (∑ q, ε q * pd q (pd p (pd s (hf H k q r))) x)
        - (∑ q, ε q * pd q (pd p (pd r (hf H k q s))) x) - ∑ q, ε q * pd q (pd q (pd s (hf H k p r))) x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [hd]; ring
  rw [hs, t1, t1, t2, t2, (S.sj s).comm hx r p, (S.sj p).comm hx r s, (S.sj r).comm hx p s]; ring

/-- **The linear part is divergence-free in its third index.** -/
theorem div_three {x : ι → ℝ} (hx : x ∈ U) (p q s : ι) : ∑ r, ε r * pd r (Lf H k p q r s) x = 0 := by
  have h : ∀ r, pd r (Lf H k p q r s) x = -pd r (Lf H k s r p q) x := by
    intro r
    rw [← ((S.sLf s r p q).hp hx).neg.pd r]
    refine Sm.congr_on S.isOpen hx (fun y hy => ?_) r
    have hc := Jet.curv_LL (S.jet_ok hy)
    rw [S.Lf_eq hy, S.Lf_eq hy, hc.pair p q r s, hc.anti r s p q]
  have h2 : ∑ r, ε r * pd r (Lf H k p q r s) x = -∑ r, ε r * pd r (Lf H k s r p q) x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by rw [h]; ring
  rw [h2, S.div_two hx, neg_zero]

theorem s_along : Sm U (along ε H k) := Sm.sum fun α => ((Sm.const (ε α)).mul (S.sk α)).mul (S.sH.pd α)

theorem s_Dk {f : (ι → ℝ) → ℝ} (hf : Sm U f) : Sm U (Dk ε k f) := Sm.sum fun α => ((Sm.const (ε α)).mul (S.sk α)).mul (hf.pd α)

theorem s_dvg : Sm U (dvg ε k) := Sm.sum fun α => (Sm.const (ε α)).mul ((S.sk α).pd α)

theorem s_Tk {f : (ι → ℝ) → ℝ} (hf : Sm U f) : Sm U (Tk ε k f) := (S.s_Dk hf).add (hf.mul S.s_dvg)

/-- The divergence of `f k_q k` is `(T f) k_q`. -/
theorem div_fkk {f : (ι → ℝ) → ℝ} (hf : Sm U f) {x : ι → ℝ} (hx : x ∈ U) (q : ι) :
    ∑ r, ε r * pd r (fun y => f y * (k q y * k r y)) x = Tk ε k f x * k q x := by
  have h1 : ∀ r, pd r (fun y => f y * (k q y * k r y)) x
      = pd r f x * (k q x * k r x) + f x * (pd r (k q) x * k r x + k q x * pd r (k r) x) := fun r =>
    ((hf.hp hx).mul (((S.sk q).hp hx).mul ((S.sk r).hp hx))).pd r
  have h2 : ∑ r, ε r * pd r (fun y => f y * (k q y * k r y)) x
      = (∑ β, ε β * k β x * pd β f x) * k q x + f x * (∑ α, ε α * k α x * pd α (k q) x)
        + f x * k q x * ∑ α, ε α * pd α (k α) x := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [h1]; ring
  rw [h2, S.geo x hx]; unfold Tk Dk dvg; ring

/-- The divergence of `f k` is `T f`. -/
theorem div_fk {f : (ι → ℝ) → ℝ} (hf : Sm U f) {x : ι → ℝ} (hx : x ∈ U) :
    ∑ q, ε q * pd q (fun y => f y * k q y) x = Tk ε k f x := by
  have h1 : ∀ q, pd q (fun y => f y * k q y) x = pd q f x * k q x + f x * pd q (k q) x := fun q =>
    ((hf.hp hx).mul ((S.sk q).hp hx)).pd q
  unfold Tk Dk dvg
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [h1]; ring

/-- `Σ ε_p ε_s h_{ps} LL_{pqrs} = ½ H (D D H) k_q k_r`. -/
theorem h_LL {x : ι → ℝ} (hx : x ∈ U) (q r : ι) :
    ∑ p, ∑ s, ε p * ε s * (hf H k p s x * Lf H k p q r s x) = 1 / 2 * (H x * lam ε H k x * (k q x * k r x)) := by
  have hc := Jet.curv_LL (S.jet_ok hx)
  have h1 : ∑ p, ∑ s, ε p * ε s * (hf H k p s x * Lf H k p q r s x)
      = H x * ∑ s, ε s * k s x * ∑ p, ε p * k p x * (jet ε H k x).LL p q r s := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => by rw [S.Lf_eq hx]; unfold hf; ring
  rw [h1, Finset.sum_congr rfl fun s _ => by rw [show ∑ p, ε p * k p x * (jet ε H k x).LL p q r s = _ from hc.c1 q r s],
    show ∑ s, ε s * k s x * (jet ε H k x).VV q r s = _ from hc.v3 q r]
  show H x * (lam ε H k x / 2 * (k q x * k r x)) = _
  ring

/-- `G_q = Σ ε ε ε ∂_r h_{ps} LL_{pqrs} = ½ T(H D D H) k_q`. -/
theorem G_eq {x : ι → ℝ} (hx : x ∈ U) (q : ι) :
    ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) x * Lf H k p q r s x)
      = 1 / 2 * (Tk ε k (fun y => H y * lam ε H k y) x * k q x) := by
  have sl : Sm U fun y => H y * lam ε H k y := S.sH.mul (S.s_Dk S.s_along)
  have h1 : ∀ r, pd r (fun y => ∑ p, ∑ s, ε p * ε s * (hf H k p s y * Lf H k p q r s y)) x
      = (∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) x * Lf H k p q r s x))
        + ∑ p, ∑ s, ε p * ε s * (hf H k p s x * pd r (Lf H k p q r s) x) := by
    intro r
    have h := (HasPD.sum (s := Finset.univ) fun p _ => HasPD.sum (s := Finset.univ) fun s _ =>
      ((((S.shf p s).hp hx).mul ((S.sLf p q r s).hp hx)).const_mul (ε p * ε s))).pd r
    rw [h]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (hf H k p s x * pd r (Lf H k p q r s) x) = 0 := by
    have : ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (hf H k p s x * pd r (Lf H k p q r s) x)
        = ∑ p, ∑ s, ε p * ε s * hf H k p s x * ∑ r, ε r * pd r (Lf H k p q r s) x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    rw [this]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => by rw [S.div_three hx, mul_zero]
  have h3 : ∑ r, ε r * pd r (fun y => ∑ p, ∑ s, ε p * ε s * (hf H k p s y * Lf H k p q r s y)) x
      = 1 / 2 * (Tk ε k (fun y => H y * lam ε H k y) x * k q x) := by
    rw [← S.div_fkk sl hx q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Sm.congr_on S.isOpen hx (fun y hy => S.h_LL hy q r),
      (((sl.hp hx).mul (((S.sk q).hp hx).mul ((S.sk r).hp hx))).const_mul (1 / 2)).pd,
      ((sl.hp hx).mul (((S.sk q).hp hx).mul ((S.sk r).hp hx))).pd]
    ring
  rw [← h3, ← sub_eq_zero, ← neg_eq_zero, ← h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ => by rw [h1]; ring

/-- `Σ ε⁴ LL² = 2 Σ ε⁴ ∂_q ∂_r h_{ps} LL_{pqrs}`. -/
theorem sq_eq {x : ι → ℝ} (hx : x ∈ U) :
    S4 (fun p q r s => ε p * ε q * ε r * ε s * (Lf H k p q r s x * Lf H k p q r s x))
      = 2 * S4 fun p q r s => ε p * ε q * ε r * ε s * (pd q (pd r (hf H k p s)) x * Lf H k p q r s x) := by
  have hc := Jet.curv_LL (S.jet_ok hx)
  have ha : ∀ p q r s, Lf H k p q r s x = -Lf H k q p r s x := fun p q r s => by
    rw [S.Lf_eq hx, S.Lf_eq hx]; exact hc.anti p q r s
  have hb : ∀ p q r s, Lf H k p q r s x = -Lf H k p q s r x := fun p q r s => by
    rw [S.Lf_eq hx, S.Lf_eq hx]; exact hc.anti' p q r s
  set F : ι → ι → ι → ι → ℝ := fun p q r s => ε p * ε q * ε r * ε s * (pd q (pd r (hf H k p s)) x * Lf H k p q r s x) with hF
  have h2 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (pd p (pd s (hf H k q r)) x * Lf H k p q r s x)) = S4 F := by
    rw [S4_swap12, S4_swap34]; exact S4_congr fun p q r s => by rw [hF, ha q p s r, hb p q s r]; ring
  have h3 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (pd p (pd r (hf H k q s)) x * Lf H k p q r s x)) = -S4 F := by
    rw [S4_swap12, ← neg_one_mul, ← S4_smul]; exact S4_congr fun p q r s => by rw [hF, ha q p r s]; ring
  have h4 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (pd q (pd s (hf H k p r)) x * Lf H k p q r s x)) = -S4 F := by
    rw [S4_swap34, ← neg_one_mul, ← S4_smul]; exact S4_congr fun p q r s => by rw [hF, hb p q s r]; ring
  have hs : S4 (fun p q r s => ε p * ε q * ε r * ε s * (Lf H k p q r s x * Lf H k p q r s x))
      = 1 / 2 * S4 F
        + 1 / 2 * S4 (fun p q r s => ε p * ε q * ε r * ε s * (pd p (pd s (hf H k q r)) x * Lf H k p q r s x))
        + (-(1 / 2)) * S4 (fun p q r s => ε p * ε q * ε r * ε s * (pd p (pd r (hf H k q s)) x * Lf H k p q r s x))
        + (-(1 / 2)) * S4 (fun p q r s => ε p * ε q * ε r * ε s * (pd q (pd s (hf H k p r)) x * Lf H k p q r s x)) := by
    rw [← S4_smul, ← S4_smul, ← S4_smul, ← S4_smul, ← S4_add, ← S4_add, ← S4_add]
    refine S4_congr fun p q r s => ?_
    have : Lf H k p q r s x * Lf H k p q r s x = 1 / 2 * (pd q (pd r (hf H k p s)) x + pd p (pd s (hf H k q r)) x
      - pd p (pd r (hf H k q s)) x - pd q (pd s (hf H k p r)) x) * Lf H k p q r s x := rfl
    rw [this, hF]; ring
  rw [hs, h2, h3, h4]; ring

/-- **The Kretschmann scalar of a smooth vacuum Kerr–Schild metric**: `R_{abcd} R^{abcd} = T (T (H · D D H))`. -/
theorem kretschmann_kerrSchild {x : ι → ℝ} (hx : x ∈ U) :
    kretschmann (ks ε H k) x = Tk ε k (Tk ε k fun y => H y * lam ε H k y) x := by
  have sl : Sm U fun y => H y * lam ε H k y := S.sH.mul (S.s_Dk S.s_along)
  rw [S.kretschmann_eq_flat hx, S4_congr fun p q r s => by rw [← S.Lf_eq hx p q r s], S.sq_eq hx]
  have h1 : ∀ q, pd q (fun y => ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) y * Lf H k p q r s y)) x
      = (∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd q (pd r (hf H k p s)) x * Lf H k p q r s x))
        + ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) x * pd q (Lf H k p q r s) x) := by
    intro q
    have h := (HasPD.sum (s := Finset.univ) fun r _ => (HasPD.sum (s := Finset.univ) fun p _ =>
      HasPD.sum (s := Finset.univ) fun s _ => ((((S.shf p s).pd r).hp hx).mul ((S.sLf p q r s).hp hx)).const_mul
        (ε p * ε s)).const_mul (ε r)).pd q
    rw [h]
    simp only [← Finset.sum_add_distrib, ← mul_add]
  have h2 : ∑ q, ε q * ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) x * pd q (Lf H k p q r s) x) = 0 := by
    have : ∑ q, ε q * ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) x * pd q (Lf H k p q r s) x)
        = ∑ r, ∑ p, ∑ s, ε r * ε p * ε s * pd r (hf H k p s) x * ∑ q, ε q * pd q (Lf H k p q r s) x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => by ring
    rw [this]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => by
      rw [S.div_two hx, mul_zero]
  have h3 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (pd q (pd r (hf H k p s)) x * Lf H k p q r s x))
      = ∑ q, ε q * ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd q (pd r (hf H k p s)) x * Lf H k p q r s x) := by
    unfold S4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by ring
  have h4 : ∑ q, ε q * pd q (fun y => ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) y * Lf H k p q r s y)) x
      = 1 / 2 * Tk ε k (Tk ε k fun y => H y * lam ε H k y) x := by
    rw [← S.div_fk (S.s_Tk sl) hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Sm.congr_on S.isOpen hx (fun y hy => S.G_eq hy q),
      ((((S.s_Tk sl).hp hx).mul ((S.sk q).hp hx)).const_mul (1 / 2)).pd, (((S.s_Tk sl).hp hx).mul ((S.sk q).hp hx)).pd]
    ring
  have h5 : ∑ q, ε q * pd q (fun y => ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) y * Lf H k p q r s y)) x
      = (∑ q, ε q * ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd q (pd r (hf H k p s)) x * Lf H k p q r s x))
        + ∑ q, ε q * ∑ r, ε r * ∑ p, ∑ s, ε p * ε s * (pd r (hf H k p s) x * pd q (Lf H k p q r s) x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by rw [h1]; ring
  rw [h3]
  rw [h2, add_zero, h4] at h5
  rw [← h5]; ring

end SmoothData

end RH.MPHole
