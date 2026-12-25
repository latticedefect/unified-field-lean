import Vendor.Whole.Dec24.TwoDTransfer.PlaneTorus

/-!
# The amplitude of a wrapped plane of flux

On the periodic lattice `(ℤ/L)⁴` with `SU(2)` links, give every face of the plane through `y` in the directions `q` the flux
`a`, and every other face the flux zero. **`fluxAmp_plane`**: the amplitude `RH.CubeGlue.fluxAmp` of this pattern, the integral
over all links of the product of the characters of the faces, is `1/(a + 1)^{L²}`. In particular it is not zero
(`fluxAmp_plane_ne_zero`).

How the value arises. A row of `L` faces between two slices has `L` time links. Integrating `L − 1` of them glues neighbouring
faces, each with a factor `1/(a + 1)` (`chiK_absorb`, from `RH.CubeGlue.glue_link`), and the last one closes the row by Schur's
junction with one more `1/(a + 1)` (`YMCentre.Toy2D.ring_chain` with no plaquette, that is `schur_junction_native`). So a row
is `χ_a(hol s) χ_a(hol s') / (a + 1)^L` (`charRow`). Over the `L` rows of the torus each slice appears twice, and
`∫ χ_a(hol s)² = 1` (`integral_chiK_holonomy_sq`, from `integral_holonomy` and `char_orthonormal`), so the slices give no further
factor (`charTorus`).

The plane inside the 4D lattice is `RH.TwoDTransfer`'s: `plane_prod_fun` is `plane_prod` without the twist and with any function
in place of the Wilson weight, and `measurePreserving_planeLinks` says the links of the plane are independent Haar links.

Why it is here: it is the torus case of `RH.CubeGlue.fluxAmp_cube`. Both are `(a + 1)^{χ − #faces}`: the cube has `χ = 2` and
six faces, `1/(a + 1)⁴`; the wrapped plane has `χ = 0` and `L²` faces. It also gives a pattern of nonzero amplitude whose wrapped
flux is odd when `a` is odd (`RH.CubeGlue.wrap_plane`), the pattern `RH.ToricCode.fluxZ_eq_oddWrap_area` sums over.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.TwoDTransfer

/-! ## The row of characters -/

/-- **Absorb one link**, for a character in place of the Wilson weight of `YMCentre.Toy2D.absorb`:
`∫ χ_k(p g q) χ_k(Y g⁻¹) dg = χ_k(p Y q)/(k + 1)`. It is `RH.CubeGlue.glue_link` with equal fluxes. -/
theorem chiK_absorb (k : ℕ) (p q Y : SUN 2) :
    ∫ g, chiK k (p * g * q) * chiK k (Y * g⁻¹) ∂sunHaar 2 = chiK k (p * Y * q) / ((k : ℝ) + 1) := by
  have h := RH.CubeGlue.glue_link k k (q * p) Y
  rw [if_pos rfl, ← mul_assoc, chiK_mul_comm k (Y * q) p, ← mul_assoc] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  rw [chiK_mul_comm k g⁻¹ Y, mul_assoc p g q, chiK_mul_comm k p, mul_assoc]

/-- The characters of an open chain of `m` plaquettes with time links `u_0 … u_m`: `YMCentre.Toy2D.chainW` with `χ_k` in place
of the Wilson weight. -/
def charChain (k : ℕ) {m : ℕ} (s s' : Fin m → SUN 2) (u : Fin (m + 1) → SUN 2) : ℝ :=
  ∏ x : Fin m, chiK k (s x * u x.succ * (s' x)⁻¹ * (u x.castSucc)⁻¹)

theorem continuous_charChain (k : ℕ) {m : ℕ} (s s' : Fin m → SUN 2) : Continuous (charChain k s s') := by
  unfold charChain
  exact continuous_finsetProd _ fun x _ => (continuous_chiK k).comp (by fun_prop)

theorem charChain_snoc (k : ℕ) {m : ℕ} (s s' t : Fin (m + 1) → SUN 2) (a : SUN 2) :
    charChain k s s' (Fin.snoc t a) = charChain k (Fin.init s) (Fin.init s') t *
      chiK k (s (Fin.last m) * a * (s' (Fin.last m))⁻¹ * (t (Fin.last m))⁻¹) := by
  unfold charChain
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.init]

/-- **An open chain of `m` characters closed by one more** integrates over its `m + 1` time links to
`χ_k(hol s · B) χ_k(hol s' · T)/(k + 1)^{m+1}`. The induction is that of `YMCentre.Toy2D.ring_chain`, whose case `m = 0`
(Schur's junction) is the base. -/
theorem integral_charChain (k : ℕ) : ∀ (m : ℕ) (s s' : Fin m → SUN 2) (B T : SUN 2),
    ∫ u, charChain k s s' u * chiK k (B * u 0 * T⁻¹ * (u (Fin.last m))⁻¹)
        ∂(Measure.pi fun _ : Fin (m + 1) => sunHaar 2) =
      chiK k (holonomy s * B) * chiK k (holonomy s' * T) / ((k : ℝ) + 1) ^ (m + 1)
  | 0, s, s', B, T => by
    have h := ring_chain 0 k 0 s s' B T
    simp only [chainW, Finset.univ_eq_empty, Finset.prod_empty, pow_zero, one_mul] at h
    simp only [charChain, Finset.univ_eq_empty, Finset.prod_empty, one_mul, zero_add, pow_one]
    exact h
  | m + 1, s, s', B, T => by
    have hc : Continuous fun u : Fin (m + 1 + 1) → SUN 2 =>
        charChain k s s' u * chiK k (B * u 0 * T⁻¹ * (u (Fin.last (m + 1)))⁻¹) :=
      (continuous_charChain k s s').mul ((continuous_chiK k).comp (by fun_prop))
    rw [integral_pi_snoc _ hc]
    have hin : ∀ t : Fin (m + 1) → SUN 2,
        ∫ a, charChain k s s' (Fin.snoc t a) * chiK k (B * (Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) 0 *
          T⁻¹ * ((Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) (Fin.last (m + 1)))⁻¹) ∂(sunHaar 2) =
        1 / ((k : ℝ) + 1) * (charChain k (Fin.init s) (Fin.init s') t *
          chiK k (s (Fin.last m) * B * t 0 * (s' (Fin.last m) * T)⁻¹ * (t (Fin.last m))⁻¹)) := fun t => by
      have h0 : ∀ a : SUN 2, (Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) 0 = t 0 := fun a => by
        have h := Fin.snoc_castSucc (α := fun _ => SUN 2) (p := t) (x := a) (i := 0)
        rwa [Fin.castSucc_zero] at h
      have e : ∀ a : SUN 2, charChain k s s' (Fin.snoc t a) * chiK k (B *
          (Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) 0 * T⁻¹ *
            ((Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) (Fin.last (m + 1)))⁻¹) =
          charChain k (Fin.init s) (Fin.init s') t *
            (chiK k (s (Fin.last m) * a * ((s' (Fin.last m))⁻¹ * (t (Fin.last m))⁻¹)) *
              chiK k (B * t 0 * T⁻¹ * a⁻¹)) := fun a => by
        rw [charChain_snoc, h0, Fin.snoc_last, mul_assoc (s (Fin.last m) * a)]
        ring
      rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, chiK_absorb,
        show s (Fin.last m) * (B * t 0 * T⁻¹) * ((s' (Fin.last m))⁻¹ * (t (Fin.last m))⁻¹) =
          s (Fin.last m) * B * t 0 * (s' (Fin.last m) * T)⁻¹ * (t (Fin.last m))⁻¹ by group]
      ring
    refine (integral_congr_ae (ae_of_all _ hin)).trans ?_
    rw [integral_const_mul, integral_charChain k m, holonomy_castSucc s, holonomy_castSucc s',
      mul_assoc (holonomy (Fin.init s)), mul_assoc (holonomy (Fin.init s')), pow_succ _ (m + 1)]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp

/-- **A periodic row of characters**: the `m + 1` plaquettes between the slices `s` and `s'`, each with the character `χ_k`,
integrate over their time links to `χ_k(hol s) χ_k(hol s')/(k + 1)^{m+1}`. At `m = 0` the row is one plaquette whose two time
links are the same link. -/
theorem charRow (k m : ℕ) (s s' : Slice (m + 1)) :
    ∫ u, ∏ x, chiK k (plaq (m + 1) s (u, s') x) ∂(sliceHaar (m + 1)) =
      chiK k (holonomy s) * chiK k (holonomy s') / ((k : ℝ) + 1) ^ (m + 1) := by
  have e : ∀ u : Slice (m + 1), ∏ x, chiK k (plaq (m + 1) s (u, s') x) = charChain k (Fin.init s) (Fin.init s') u *
      chiK k (s (Fin.last m) * u 0 * (s' (Fin.last m))⁻¹ * (u (Fin.last m))⁻¹) := fun u => by
    rw [Fin.prod_univ_castSucc]
    simp only [plaq, charChain, Fin.init, Fin.coeSucc_eq_succ, Fin.last_add_one]
  rw [integral_congr_ae (ae_of_all _ e), sliceHaar, integral_charChain, ← holonomy_castSucc, ← holonomy_castSucc]

/-! ## The torus of characters -/

/-- **The character of the holonomy of a slice is a unit vector**: `∫ χ_k(hol s)² ds = 1`. -/
theorem integral_chiK_holonomy_sq (k m : ℕ) :
    ∫ s, chiK k (holonomy s) * chiK k (holonomy s) ∂(sliceHaar (m + 1)) = 1 := by
  rw [sliceHaar, integral_holonomy (fun U => chiK k U * chiK k U) ((continuous_chiK k).mul (continuous_chiK k)),
    char_orthonormal openSU2CharacterStatements, if_pos rfl]

/-- **The torus of characters**: the `(m + 1) × (m + 1)` periodic lattice with the character `χ_k` on every plaquette
integrates over its slices `S` and its rows of time links `T` to `1/(k + 1)^{(m+1)²}`. -/
theorem charTorus (k m : ℕ) :
    ∫ S, ∫ T, ∏ τ : Fin (m + 1), ∏ σ, chiK k (plaq (m + 1) (S τ) (T τ, S (τ + 1)) σ)
        ∂(Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)) ∂(Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)) =
      1 / ((k : ℝ) + 1) ^ ((m + 1) ^ 2) := by
  have h : ∀ S : Fin (m + 1) → Slice (m + 1),
      ∫ T, ∏ τ : Fin (m + 1), ∏ σ, chiK k (plaq (m + 1) (S τ) (T τ, S (τ + 1)) σ)
        ∂(Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)) =
      1 / ((k : ℝ) + 1) ^ ((m + 1) ^ 2) * ∏ τ, (chiK k (holonomy (S τ)) * chiK k (holonomy (S τ))) := fun S => by
    have hs : ∏ τ : Fin (m + 1), chiK k (holonomy (S (τ + 1))) = ∏ τ, chiK k (holonomy (S τ)) :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1))) fun τ => chiK k (holonomy (S τ))
    rw [integral_fintype_prod_eq_prod (fun (τ : Fin (m + 1)) (u : Slice (m + 1)) =>
      ∏ σ, chiK k (plaq (m + 1) (S τ) (u, S (τ + 1)) σ))]
    simp only [charRow]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hs, ← Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← sq]
    ring
  simp only [h]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (fun (_ : Fin (m + 1)) (s : Slice (m + 1)) => chiK k (holonomy s) * chiK k (holonomy s))]
  simp only [integral_chiK_holonomy_sq, Finset.prod_const_one, mul_one]

/-! ## The plane in the 4D lattice -/

/-- **The faces of a plane in its own coordinates, for any function of the holonomy**: the product of `F (hol U p)` over the
plane through `y` in the directions `q` is the product over the plaquettes of the 2D torus of its links `planeLinks q y U`. The
proof is that of `RH.TwoDTransfer.plane_prod`, whose untwisted case is `F = plaqWeight β`; its twist depends on the face, so the
twisted case is not an instance. -/
theorem plane_prod_fun {m : ℕ} (F : SUN 2 → ℝ) (U : LatticeConfig 2 (m + 1)) (q : RH.CubeGlue.Pair)
    (y : LatticeSite (m + 1)) :
    ∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face (m + 1) => RH.CubeGlue.planeWord ℤ q y p = 1),
        F (RH.CubeGlue.hol U p) =
      ∏ τ : Fin (m + 1), ∏ σ : Fin (m + 1), F (plaq (m + 1) ((planeLinks q y U).1 τ)
        ((planeLinks q y U).2 τ, (planeLinks q y U).1 (τ + 1)) σ) := by
  have hq : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  rw [← Fintype.prod_prod_type' (fun τ σ : Fin (m + 1) => F (plaq (m + 1) ((planeLinks q y U).1 τ)
        ((planeLinks q y U).2 τ, (planeLinks q y U).1 (τ + 1)) σ))]
  symm
  refine Finset.prod_nbij' (fun a => (site y q.1.1 q.1.2 a.1 a.2, q))
    (fun p => (uncoord y q.1.2 (p.1 q.1.2), uncoord y q.1.1 (p.1 q.1.1))) (fun a _ => ?_) (fun p _ => Finset.mem_univ _)
    (fun a _ => ?_) (fun p hp => ?_) (fun a _ => ?_)
  · rw [Finset.mem_filter, planeWord_eq_one_iff]
    exact ⟨Finset.mem_univ _, rfl, fun i h1 h2 => site_apply_ne y hq _ _ h1 h2⟩
  · simp only [site_apply_one y hq, site_apply_two y hq, uncoord_coord]
  · rw [Finset.mem_filter, planeWord_eq_one_iff] at hp
    obtain ⟨-, h2, hx⟩ := hp
    exact Prod.ext (site_uncoord y hq hx) h2.symm
  · obtain ⟨τ, σ⟩ := a
    show _ = F (plaquetteHolonomy U (site y q.1.1 q.1.2 τ σ) q.1.1 q.1.2)
    rw [plaquetteHolonomy, shift_one y hq, shift_two y hq]
    rfl

/-- The amplitude of the plane pattern is the integral of the characters of the plane's faces only: the character of flux zero
is `1`. -/
theorem fluxAmp_eq_plane {L : ℕ} [NeZero L] (q : RH.CubeGlue.Pair) (y : LatticeSite L) (a : ℕ) :
    RH.CubeGlue.fluxAmp (fun p : RH.CubeGlue.Face L => if RH.CubeGlue.planeWord ℤ q y p = 1 then a else 0) =
      ∫ U, ∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face L => RH.CubeGlue.planeWord ℤ q y p = 1),
        chiK a (RH.CubeGlue.hol U p) ∂latticeHaar 2 L := by
  unfold RH.CubeGlue.fluxAmp
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs
  · rfl
  · exact chiK_zero _

/-- **The amplitude of a wrapped plane.** The flux pattern with flux `a` on every face of the plane through `y` in the
directions `q`, and none elsewhere, has amplitude `1/(a + 1)^{L²}`. -/
theorem fluxAmp_plane {L : ℕ} [NeZero L] (q : RH.CubeGlue.Pair) (y : LatticeSite L) (a : ℕ) :
    RH.CubeGlue.fluxAmp (fun p : RH.CubeGlue.Face L => if RH.CubeGlue.planeWord ℤ q y p = 1 then a else 0)
      = 1 / ((a : ℝ) + 1) ^ (L ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne L)).symm⟩
  let F : (Fin (m + 1) → Slice (m + 1)) × (Fin (m + 1) → Slice (m + 1)) → ℝ := fun p =>
    ∏ τ : Fin (m + 1), ∏ σ, chiK a (plaq (m + 1) (p.1 τ) (p.2 τ, p.1 (τ + 1)) σ)
  have hFc : Continuous F := by
    refine continuous_finsetProd _ fun τ _ => continuous_finsetProd _ fun σ _ => (continuous_chiK a).comp ?_
    unfold plaq
    fun_prop
  have hm := measurePreserving_planeLinks q y
  rw [fluxAmp_eq_plane, integral_congr_ae (ae_of_all _ fun U => plane_prod_fun (chiK a) U q y), ← charTorus a m]
  calc ∫ U, F (planeLinks q y U) ∂latticeHaar 2 (m + 1)
      = ∫ p, F p ∂((Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)).prod
          (Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1))) := by
        rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hFc.aestronglyMeasurable]
    _ = _ := integral_prod _ (integrable_of_continuous_of_compact _ hFc)

/-- In particular it is not zero. -/
theorem fluxAmp_plane_ne_zero {L : ℕ} [NeZero L] (q : RH.CubeGlue.Pair) (y : LatticeSite L) (a : ℕ) :
    RH.CubeGlue.fluxAmp (fun p : RH.CubeGlue.Face L => if RH.CubeGlue.planeWord ℤ q y p = 1 then a else 0) ≠ 0 := by
  rw [fluxAmp_plane]
  positivity

end RH.ToricCode
