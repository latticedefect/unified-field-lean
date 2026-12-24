import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRPath
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRRoots
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRFace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMVariance

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def spreadPrice (β : ℝ) (m : ℕ) : ℝ := 32 * Real.pi^2 * |β| / m

def spreadFloor (β : ℝ) (m : ℕ) : ℝ := Real.exp (-(spreadPrice β m))

theorem spread_one (β : ℝ) (S : Finset (Link L)) (x : Ω) (z : LatticeSite L)
    (t m : ℕ) (hm : 4 ≤ m) (hl : m ≤ L) (hs : runLinks z t m ⊆ S)
    (r : SUN 2) (F G : C(Ω, ℝ)) (hg : ∀ u, 0 ≤ G u)
    (he : ∀ g : SUN 2, g^m = r → ∀ u, F (spread z t g m u) = G u) :
    spreadFloor β m * total β S x G ≤ total β S x F := by
  obtain ⟨p,a,g,h,hp,hp',ha,hb,hgh,hg',hh'⟩ := balanced_roots r m hm
  have bound (u : Ω) :
      spreadFloor β m * mass β u ≤
        p * mass β (spread z t g m u) + (1-p) * mass β (spread z t h m u) := by
    have hw := spread_mass β p a hp hp' ha (runLinks z t m) (by omega) (run_free z t m hl)
      (spread z t g m u) (spread z t h m u) u (spread_mix z t m hl u hgh)
      (fun e h₀ => ⟨spread_off z t g m u e h₀, spread_off z t h m u e h₀⟩)
    rw [run_card z t m hl] at hw
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (neg_le_neg ?_)) (Real.exp_pos _).le) hw
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 16 * (m:ℝ) * |β|)).trans_eq ?_
    unfold spreadPrice
    field_simp
    ring
  let T := fun u => splice S x u
  let B := fun b => (F * mass β).comp (spread z t b m)
  have hi (J : C(Ω, ℝ)) : Integrable (fun u => J (T u)) H :=
    (pin S x J).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : ∀ u, spreadFloor β m * (G * mass β : C(Ω, ℝ)) (T u) ≤
      p * B g (T u) + (1-p) * B h (T u) := by
    intro u
    simp only [B, ContinuousMap.comp_apply, ContinuousMap.mul_apply, he g hg', he h hh']
    linarith only [mul_le_mul_of_nonneg_left (bound (T u)) (hg (T u))]
  have hh := integral_mono ((hi (G * mass β)).const_mul (spreadFloor β m))
    (((hi (B g)).const_mul p).add ((hi (B h)).const_mul (1-p))) hJ
  simp only [Pi.add_apply] at hh
  rw [integral_add ((hi (B g)).const_mul p) ((hi (B h)).const_mul (1-p)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hh
  change spreadFloor β m * total β S x G ≤
    p * refresh S (B g) x + (1-p) * refresh S (B h) x at hh
  have hr (b : SUN 2) : refresh S (B b) x = total β S x F :=
    spread_refresh S x z t m hl hs b (F * mass β)
  rw [hr, hr] at hh
  linarith only [hh]

/-- Integration in the target rotation only happens after the pointwise
bound. No measurable choice of roots is needed. -/
theorem spread_average (β : ℝ) (S : Finset (Link L)) (x : Ω) (z : LatticeSite L)
    (t m : ℕ) (hm : 4 ≤ m) (hl : m ≤ L) (hs : runLinks z t m ⊆ S)
    (F J : C(Ω, ℝ)) (G : SUN 2 → C(Ω, ℝ))
    (hc : Continuous (fun p : SUN 2 × Ω => G p.1 p.2)) (hg : ∀ r u, 0 ≤ G r u)
    (he : ∀ r g : SUN 2, g^m = r → ∀ u, F (spread z t g m u) = G r u)
    (hj : ∀ u, (∫ r, G r u ∂(sunHaar 2)) = J u) :
    spreadFloor β m * total β S x J ≤ total β S x F := by
  let f := fun (r : SUN 2) (u : Ω) => G r (splice S x u) * mass β (splice S x u)
  have ht : Continuous (fun u : Ω => splice S x u) :=
    ((exchange_cont S).comp (continuous_const.prodMk continuous_id)).fst
  have hcont : Continuous (Function.uncurry f) :=
    (hc.comp (continuous_fst.prodMk (ht.comp continuous_snd))).mul
      ((mass (L:=L) β).continuous.comp (ht.comp continuous_snd))
  have hi : Integrable (Function.uncurry f) ((sunHaar 2).prod H) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ (r : SUN 2) : spreadFloor β m * (∫ u, f r u ∂H) ≤ total β S x F :=
    spread_one β S x z t m hm hl hs r F (G r) (hg r) (he r)
  have h := integral_mono (hi.integral_prod_left.const_mul (spreadFloor β m))
    (integrable_const (total β S x F)) h₁
  simp only [Function.uncurry] at h
  rw [integral_const_mul, integral_integral_swap (f := f) hi, integral_const,
    probReal_univ, one_smul] at h
  have hj' (u : Ω) : (∫ r, f r u ∂(sunHaar 2)) = J (splice S x u) * mass β (splice S x u) := by
    unfold f
    rw [integral_mul_const, hj]
  simp_rw [hj'] at h
  exact h

def transport (z : LatticeSite L) (t m : ℕ) (R : C(Ω, SUN 2)) : C(Ω, SUN 2) :=
  ⟨fun u => horizontal u z t m * R u, (prefix_cont z t m).mul R.continuous⟩

theorem transport_average (z : LatticeSite L) (t m : ℕ) (hm : 0 < m) (hl : m ≤ L)
    (e : Link L) (he : e ∈ runLinks z t m) (R : C(Ω, SUN 2))
    (hr : ∀ u v : Ω, (∀ b : Link L, b ∉ runLinks z t m → u b.1 b.2 = v b.1 b.2) → R u = R v)
    (f : C(SUN 2, ℝ)) (u : Ω) :
    refresh {e} (f.comp (transport z t m R)) u = ∫ r, f r ∂(sunHaar 2) := by
  let J : C(SUN 2, ℝ) := ⟨fun r => f (r * R u), f.continuous.comp (continuous_id.mul continuous_const)⟩
  have ht := segment_haar z t m hm hl e he J u
  have hv (v : Ω) : R (splice {e} u v) = R u :=
    hr _ _ fun b hb => if_neg (fun h : b ∈ ({e} : Finset (Link L)) => hb ((Finset.mem_singleton.mp h).symm ▸ he))
  refine Eq.trans ?_ (ht.trans (integral_mul_right_eq_self (μ := sunHaar 2) f (R u)))
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change f (horizontal (splice {e} u v) z t m * R (splice {e} u v)) =
    f (horizontal (splice {e} u v) z t m * R u)
  rw [hv]

/-- A straight path can close through any return transport which uses
no link of the selected run. The opposing observable may use all other
links and need only be centered on this same Wilson fiber. -/
theorem run_signed (β : ℝ) (S : Finset (Link L)) (x : Ω) (z : LatticeSite L)
    (t m : ℕ) (hm : 4 ≤ m) (hl : m ≤ L) (hs : runLinks z t m ⊆ S)
    (R : C(Ω, SUN 2))
    (hr : ∀ u v : Ω, (∀ b : Link L, b ∉ runLinks z t m → u b.1 b.2 = v b.1 b.2) → R u = R v)
    (f : C(SUN 2, ℝ)) (Y : C(Ω, ℝ)) (hy : Supports (runLinks z t m)ᶜ Y)
    (hz : conditionalMean β S Y x = 0)
    (c : ℝ) (hc : 0 < c) (hb : spreadPrice β m ≤ c^2) :
    signedPair β S c (f.comp (transport z t m R)) Y x ≤ 0 := by
  let e := edgeAt z t 0
  have he : e ∈ runLinks z t m := edge_in z t (by omega)
  have hy' : Supports ({e} : Finset (Link L))ᶜ Y := by
    intro u v h
    exact hy u v fun b hb => h b (Finset.mem_compl.mpr
      (fun h => Finset.mem_compl.mp hb ((Finset.mem_singleton.mp h).symm ▸ he)))
  have hb' : 1 - spreadFloor β m ≤ c^2 := by
    unfold spreadFloor
    linarith only [Real.add_one_le_exp (-(spreadPrice β m)), hb]
  refine haar_variance β S {e} x _ Y (spreadFloor β m) c _
    (Real.exp_pos _).le hc hb' (transport_average z t m (by omega) hl e he R hr f) hy' hz ?_
  let X := transport z t m R
  let G : SUN 2 → C(Ω, ℝ) := fun r =>
    ⟨fun u => (c * f (r * X u) - Y u)^2,
      ((continuous_const.mul (f.continuous.comp (continuous_const.mul X.continuous))).sub
        Y.continuous).pow 2⟩
  refine spread_average β S x z t m hm hl hs _ _ G ?_ (fun r u => sq_nonneg _) ?_ ?_
  · exact ((continuous_const.mul (f.continuous.comp
      (continuous_fst.mul (X.continuous.comp continuous_snd)))).sub
        (Y.continuous.comp continuous_snd)).pow 2
  · intro r g hg u
    have h₁ := hr (spread z t g m u) u (spread_off z t g m u)
    have h₂ := hy (spread z t g m u) u (fun b h => spread_off z t g m u b (Finset.mem_compl.mp h))
    change (c * f (X (spread z t g m u)) - Y (spread z t g m u)) *
      (c * f (X (spread z t g m u)) - Y (spread z t g m u)) = (c * f (r * X u) - Y u)^2
    have heq : X (spread z t g m u) = r * X u := by
      change horizontal (spread z t g m u) z t m * R (spread z t g m u) =
        r * (horizontal u z t m * R u)
      rw [spread_product z t g m hl, hg, h₁, mul_assoc]
    rw [heq, h₂, sq]
  · intro u
    let J : C(SUN 2, ℝ) :=
      ⟨fun r => (c * f r - Y u)^2, ((continuous_const.mul f.continuous).sub continuous_const).pow 2⟩
    have h := transport_average z t m (by omega) hl e he R hr J u
    refine (integral_mul_right_eq_self (μ := sunHaar 2) J (X u)).trans (h.symm.trans ?_)
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change (c * f (X (splice {e} u v)) - Y u)^2 =
      (c * f (X (splice {e} u v)) - Y (splice {e} u v)) *
        (c * f (X (splice {e} u v)) - Y (splice {e} u v))
    rw [unchanged hy', sq]

end R35.Twist
