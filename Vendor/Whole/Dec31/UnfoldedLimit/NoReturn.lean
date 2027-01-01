import Vendor.Whole.Dec31.UnfoldedLimit.Follow
import Vendor.Whole.Dec30.EinsteinLimit.Limit

/-!
# A universe that no relabelling fixes keeps its packets apart from their copies

Fourth file of Root II on the unfolded lattice. `w(t, θ)` are the shapes of a Gowdy universe, periodic in `θ`. `Moves w a b`: at every time of `[a, b]` every relabelling `g ≠ 1` moves some shape of the universe.

**`no_return`**: then there are `ρ > 0` and `n₀` such that for every `n ≥ n₀`, every time of `[a, b]` and every configuration `q` within `ρ` of the `n + 1` samples of the universe, the ball of radius `ρ` round `q` does not return: no relabelling but `1` carries one of its configurations into it.

The proof is by compactness: a sequence of returns has, along an ultrafilter, one relabelling and one time in the limit, and that relabelling fixes every shape of the universe at that time.

Used by name: `finite_meet`, `continuousOn_wave`, `per_all`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedLimit

open Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice
open RH.GravityLaw.EinsteinLimit hiding packet_ge err_rel ratio_le

open scoped Topology

/-- At every time of `[a, b]` every relabelling but `1` moves some shape of the universe. -/
def Moves (w : ℝ × ℝ → ℍ) (a b : ℝ) : Prop := ∀ t ∈ Icc a b, ∀ g : W, g ≠ 1 → ∃ θ, g • w (t, θ) ≠ w (t, θ)

variable {L T0 a b : ℝ} {w : ℝ × ℝ → ℍ}

theorem continuousAt_shape (hZ : IsWave L T0 fun r => (w r : ℂ)) {r : ℝ × ℝ} (hr : T0 < r.1) : ContinuousAt w r :=
  isOpenEmbedding_coe.toIsInducing.continuousAt_iff.2 (hZ.smooth r hr).continuousAt

/-- The index of the sample next to `θ`. -/
theorem exists_site {n : ℕ} (hL : 0 < L) {θ : ℝ} (hθ : θ ∈ Ico 0 L) : ∃ j : Fin (n + 1), |(j : ℝ) * (L / (n + 1)) - θ| ≤ L / (n + 1) := by
  have h0 : (0 : ℝ) < L / (n + 1) := by positivity
  have h1 : θ / (L / (n + 1)) < n + 1 := by
    rw [div_lt_iff₀ h0]; have : ((n : ℝ) + 1) * (L / (n + 1)) = L := by field_simp
    rw [this]; exact hθ.2
  have h2 : 0 ≤ θ / (L / (n + 1)) := div_nonneg hθ.1 h0.le
  refine ⟨⟨⌊θ / (L / (n + 1))⌋₊, by rw [Nat.floor_lt h2]; push_cast; exact h1⟩, ?_⟩
  have h3 := Nat.floor_le h2
  have h4 := Nat.lt_floor_add_one (θ / (L / (n + 1)))
  rw [le_div_iff₀ h0] at h3
  rw [div_lt_iff₀ h0] at h4
  simp only
  rw [abs_le]
  constructor <;> nlinarith

/-- **The packets of a universe that no relabelling fixes do not meet their copies.** -/
theorem no_return (hL : 0 < L) (hZ : IsWave L T0 fun r => (w r : ℂ)) (ha : T0 < a) (hm : Moves w a b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc a b, ∀ q : Fin (n + 1) → ℂ, (∀ j, ‖q j - w (t, j * (L / (n + 1)))‖ ≤ ρ) → NoReturn (ballH q ρ) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k : ℕ, ∃ (n : ℕ) (t : ℝ) (g : W) (z : Fin (n + 1) → ℍ), k ≤ n ∧ t ∈ Icc a b ∧ g ≠ 1 ∧ (∀ j, ‖(z j : ℂ) - w (t, j * (L / (n + 1)))‖ ≤ 2 / ((k : ℝ) + 1)) ∧
      ∀ j, ‖((g • z j : ℍ) : ℂ) - w (t, j * (L / (n + 1)))‖ ≤ 2 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨n, hn, t, ht, q, hq, hnr⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity) k
    simp only [NoReturn, not_forall] at hnr
    obtain ⟨g, z, hz, hgz, hg⟩ := hnr
    have e : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    have near : ∀ y ∈ ballH q (1 / ((k : ℝ) + 1)), ∀ j, ‖(y j : ℂ) - w (t, j * (L / (n + 1)))‖ ≤ 2 / ((k : ℝ) + 1) := fun y hy j => by
      have hy : dist (cz y) q ≤ 1 / ((k : ℝ) + 1) := hy
      have h1 : ‖(y j : ℂ) - q j‖ ≤ 1 / ((k : ℝ) + 1) := by rw [← dist_eq_norm]; exact (dist_le_pi_dist (cz y) q j).trans hy
      rw [e]
      calc _ = ‖((y j : ℂ) - q j) + (q j - w (t, j * (L / (n + 1))))‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (hq j))
    exact ⟨n, t, g, z, hn, ht, hg, near z hz, near _ hgz⟩
  choose n t g z hn ht hg h1 h2 using key
  set F : Ultrafilter ℕ := hyperfilter ℕ with hF
  have hFtop : (F : Filter ℕ) ≤ atTop := by rw [hF]; exact Nat.hyperfilter_le_atTop
  obtain ⟨s, hs, hts⟩ := isCompact_Icc.ultrafilter_le_nhds (F.map t) (le_principal_iff.2 (show Icc a b ∈ F.map t from Filter.mem_map.2 (Filter.Eventually.of_forall ht)))
  have hts : Tendsto t F (𝓝 s) := hts
  have hsT : T0 < s := ha.trans_le hs.1
  have small : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) F (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simp only [mul_one_div, mul_zero] at this
    exact this.mono_left hFtop
  -- near every place the points of the sequence, and their images, tend to the shape there
  have lim : ∀ θ ∈ Ico (0 : ℝ) L, ∃ j : ∀ k, Fin (n k + 1), Tendsto (fun k => z k (j k)) F (𝓝 (w (s, θ))) ∧ Tendsto (fun k => g k • z k (j k)) F (𝓝 (w (s, θ))) := fun θ hθ => by
    choose j hj using fun k => exists_site (n := n k) hL hθ
    have e1 : Tendsto (fun k => (j k : ℝ) * (L / (n k + 1))) F (𝓝 θ) := by
      have c1 : Tendsto (fun k : ℕ => L / ((k : ℝ) + 1)) F (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
        simp only [mul_one_div, mul_zero] at this
        exact this.mono_left hFtop
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) c1
      rw [Real.dist_eq]
      refine (hj k).trans ?_
      have : (k : ℝ) ≤ n k := by exact_mod_cast hn k
      gcongr
    have e2 : Tendsto (fun k => w (t k, (j k : ℝ) * (L / (n k + 1)))) F (𝓝 (w (s, θ))) := (continuousAt_shape hZ (r := (s, θ)) hsT).tendsto.comp (hts.prodMk_nhds e1)
    have e3 : Tendsto (fun k => ((w (t k, (j k : ℝ) * (L / (n k + 1))) : ℍ) : ℂ)) F (𝓝 (w (s, θ) : ℂ)) := (continuous_coe.tendsto _).comp e2
    have up : ∀ y : ℕ → ℍ, (∀ k, ‖(y k : ℂ) - w (t k, (j k : ℝ) * (L / (n k + 1)))‖ ≤ 2 / ((k : ℝ) + 1)) → Tendsto y F (𝓝 (w (s, θ))) := fun y hy => by
      refine isOpenEmbedding_coe.tendsto_nhds_iff.2 ?_
      have d := (squeeze_zero_norm hy small).add e3
      simp only [sub_add_cancel, zero_add] at d
      exact d
    exact ⟨j, up _ fun k => h1 k (j k), up _ fun k => h2 k (j k)⟩
  -- one relabelling along the ultrafilter
  obtain ⟨j₀, a1, a2⟩ := lim 0 ⟨le_rfl, hL⟩
  obtain ⟨C, hC, hCw⟩ := exists_compact_mem_nhds (w (s, 0))
  have hfin := finite_meet hC hC
  have hev : ∀ᶠ k in (F : Filter ℕ), g k ∈ {g : W | ∃ x ∈ C, g • x ∈ C} := by
    filter_upwards [a1.eventually hCw, a2.eventually hCw] with k b1 b2 using ⟨_, b1, b2⟩
  obtain ⟨g₀, -, hg₀⟩ : ∃ g₀ ∈ {g : W | ∃ x ∈ C, g • x ∈ C}, ∀ᶠ k in (F : Filter ℕ), g k = g₀ := by
    have : ∀ᶠ k in (F : Filter ℕ), ∃ g₀ ∈ {g : W | ∃ x ∈ C, g • x ∈ C}, g k = g₀ := hev.mono fun k hk => ⟨_, hk, rfl⟩
    exact (Ultrafilter.eventually_exists_mem_iff hfin).1 this
  have hne : g₀ ≠ 1 := by
    obtain ⟨k, hk⟩ := hg₀.exists
    exact hk ▸ hg k
  obtain ⟨θ, hθ⟩ := hm s hs g₀ hne
  have fix : ∀ θ ∈ Ico (0 : ℝ) L, g₀ • w (s, θ) = w (s, θ) := fun θ hθ => by
    obtain ⟨j, c1, c2⟩ := lim θ hθ
    have c3 : Tendsto (fun k => g₀ • z k (j k)) F (𝓝 (g₀ • w (s, θ))) := ((continuous_const_smul g₀).tendsto _).comp c1
    have c4 : Tendsto (fun k => g₀ • z k (j k)) F (𝓝 (w (s, θ))) := c2.congr' (hg₀.mono fun k hk => by rw [hk])
    exact tendsto_nhds_unique c3 c4
  obtain ⟨θ', hθ', e⟩ := per_all hL hZ hsT θ
  have e' : w (s, θ) = w (s, θ') := UpperHalfPlane.ext e
  rcases hθ'.2.lt_or_eq with h | rfl
  · exact hθ (by rw [e']; exact fix θ' ⟨hθ'.1, h⟩)
  · have h3 : w (s, θ') = w (s, 0) := UpperHalfPlane.ext (by have := hZ.per s 0 hsT; rwa [zero_add] at this)
    exact hθ (by rw [e', h3]; exact fix 0 ⟨le_rfl, hL⟩)

end RH.GravityLaw.UnfoldedLimit

#print axioms RH.GravityLaw.UnfoldedLimit.no_return
