import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharComplete

/-!
# Closing a periodic row of plaquettes (`YMCentre/Toy2D/TorusRing.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B4 (draft in `scratch/claude/t10/b4/`). The ring integral used by the torus.

* `absorb`: `∫ w(p a q) χ_k(Y a⁻¹) da = λ_k χ_k(p Y q)`, `λ_k = κ_k Z_β` (Haar translation, then
  `step_eigen`).
* `ring_chain`: an open chain of `m` plaquettes `s_x u_{x+1} s'_x⁻¹ u_x⁻¹` (temporal links
  `u_0 … u_m`) closed by one character insertion `χ_k(B u_0 T⁻¹ u_m⁻¹)` integrates to
  `λ_k^m χ_k(hol s · B) χ_k(hol s' · T)/(k+1)`; induction peels the last link with `Fin.snoc`
  (`integral_pi_snoc`), base case `schur_junction_native`.
* **`ring_insert`**: the closing temporal row of a periodic slice pair `(s, s')` of length `m+1`
  with `m` Wilson plaquettes and one character on the wraparound plaquette `x = last`:
  `∫ ∏_{x<m} w(P_x) χ_k(P_m) du = λ_k^m χ_k(hol s) χ_k(hol s')/(k+1)`.
Gates. K1: the `1/(k+1)` is SU(2)'s irrep dimension (Schur, `schur_junction_native`); for `U(1)`
every irrep has dimension 1. K2: `λ_k = κ_k Z_β = ĉ_k Z_β` (`kappa_eq_cHat`). K3: the
wraparound plaquette `x = last` uses `u_{last+1} = u_0` (`Fin.last_add_one`), valid for every
spatial length `m+1 ≥ 1`, including `m = 0` (one plaquette whose two temporal links coincide).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory

/-- Class function: `χ_k(XY) = χ_k(YX)`. -/
theorem chiK_mul_comm (k : ℕ) (X Y : SUN 2) : chiK k (X * Y) = chiK k (Y * X) := by
  rw [← chiK_conj k Y (X * Y), ← mul_assoc, mul_inv_cancel_right]

theorem chiK_inv (k : ℕ) (U : SUN 2) : chiK k U⁻¹ = chiK k U := by
  rw [chiK, chiK, halfReTr_inv]

/-- **Absorb one link**: `∫ w(p a q) χ_k(Y a⁻¹) da = κ_k Z_β χ_k(p Y q)`. -/
theorem absorb (β : ℝ) (k : ℕ) (p q Y : SUN 2) :
    ∫ a, plaqWeight β (p * a * q) * chiK k (Y * a⁻¹) ∂(sunHaar 2) =
      kappa β k * Zβ β * chiK k (p * Y * q) := by
  have e : ∀ a : SUN 2, plaqWeight β (p * a * q) * chiK k (Y * a⁻¹) =
      plaqWeight β (p * (a * q)) * chiK k (Y * q * (p * (a * q))⁻¹ * p) := fun a => by
    rw [show Y * q * (p * (a * q))⁻¹ * p = Y * a⁻¹ by group, mul_assoc p a q]
  have hchar : ∀ Z : SUN 2, chiK k (Y * q * Z⁻¹ * p) = chiK k (Z * (p * Y * q)⁻¹) := fun Z => by
    rw [chiK_mul_comm k (Y * q * Z⁻¹) p, ← chiK_inv k (Z * (p * Y * q)⁻¹)]
    congr 1
    group
  calc ∫ a, plaqWeight β (p * a * q) * chiK k (Y * a⁻¹) ∂(sunHaar 2)
      = ∫ a, (fun b => plaqWeight β (p * b) * chiK k (Y * q * (p * b)⁻¹ * p)) (a * q)
          ∂(sunHaar 2) := integral_congr_ae (ae_of_all _ e)
    _ = ∫ b, plaqWeight β (p * b) * chiK k (Y * q * (p * b)⁻¹ * p) ∂(sunHaar 2) :=
        integral_mul_right_eq_self (μ := sunHaar 2)
          (fun b => plaqWeight β (p * b) * chiK k (Y * q * (p * b)⁻¹ * p)) q
    _ = ∫ Z, plaqWeight β Z * chiK k (Y * q * Z⁻¹ * p) ∂(sunHaar 2) :=
        integral_mul_left_eq_self (μ := sunHaar 2)
          (fun Z => plaqWeight β Z * chiK k (Y * q * Z⁻¹ * p)) p
    _ = ∫ Z, plaqWeight β Z * chiK k (Z * (p * Y * q)⁻¹) ∂(sunHaar 2) :=
        integral_congr_ae (ae_of_all _ fun Z => congrArg (plaqWeight β Z * ·) (hchar Z))
    _ = kappa β k * Zβ β * chiK k (p * Y * q)⁻¹ := step_eigen openSU2CharacterStatements β k _
    _ = kappa β k * Zβ β * chiK k (p * Y * q) := by rw [chiK_inv]

/-- Peel the last coordinate: `∫ F dpi = ∫∫ F (Fin.snoc t a) da dt`. -/
theorem integral_pi_snoc {m : ℕ} (F : (Fin (m + 1) → SUN 2) → ℝ) (hF : Continuous F) :
    ∫ Z, F Z ∂(Measure.pi fun _ => sunHaar 2) =
      ∫ t : Fin m → SUN 2, ∫ a, F (Fin.snoc t a) ∂(sunHaar 2)
        ∂(Measure.pi fun _ => sunHaar 2) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => sunHaar 2)
    (Fin.last m)).symm
  rw [← e.integral_comp' F]
  have hsymm : ∀ p : SUN 2 × (Fin m → SUN 2),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SUN 2) (Fin.last m)).symm p =
        Fin.snoc p.2 p.1 :=
    fun p => Fin.insertNth_last' p.1 p.2
  simp_rw [hsymm]
  have hc : Continuous fun p : SUN 2 × (Fin m → SUN 2) => F (Fin.snoc p.2 p.1) :=
    hF.comp (Continuous.finSnoc (A := fun _ => SUN 2) continuous_snd continuous_fst)
  exact integral_prod_symm _ (integrable_of_continuous_of_compact _ hc)

theorem holonomy_castSucc {m : ℕ} (s : Fin (m + 1) → SUN 2) :
    holonomy s = holonomy (Fin.init s) * s (Fin.last m) := by
  show (List.ofFn s).prod = (List.ofFn fun i => s i.castSucc).prod * s (Fin.last m)
  rw [List.ofFn_succ', List.prod_concat]

/-- Weights of an open chain of `m` plaquettes with temporal links `u_0 … u_m`. -/
def chainW (β : ℝ) {m : ℕ} (s s' : Fin m → SUN 2) (u : Fin (m + 1) → SUN 2) : ℝ :=
  ∏ x : Fin m, plaqWeight β (s x * u x.succ * (s' x)⁻¹ * (u x.castSucc)⁻¹)

theorem continuous_chainW (β : ℝ) {m : ℕ} (s s' : Fin m → SUN 2) :
    Continuous (chainW β s s') := by
  unfold chainW
  exact continuous_finsetProd _ fun x _ => (continuous_plaqWeight β).comp
    (((continuous_const.mul (continuous_apply x.succ)).mul continuous_const).mul
      (continuous_apply x.castSucc).inv)

theorem chainW_snoc (β : ℝ) {m : ℕ} (s s' : Fin (m + 1) → SUN 2) (t : Fin (m + 1) → SUN 2)
    (a : SUN 2) : chainW β s s' (Fin.snoc t a) = chainW β (Fin.init s) (Fin.init s') t *
      plaqWeight β (s (Fin.last m) * a * (s' (Fin.last m))⁻¹ * (t (Fin.last m))⁻¹) := by
  unfold chainW
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.init]

theorem continuous_ringIntegrand (β : ℝ) (k : ℕ) {m : ℕ} (s s' : Fin m → SUN 2) (B T : SUN 2) :
    Continuous fun u : Fin (m + 1) → SUN 2 =>
      chainW β s s' u * chiK k (B * u 0 * T⁻¹ * (u (Fin.last m))⁻¹) :=
  (continuous_chainW β s s').mul ((continuous_chiK k).comp
    (((continuous_const.mul (continuous_apply (0 : Fin (m + 1)))).mul continuous_const).mul
      (continuous_apply (Fin.last m)).inv))

/-- **Open chain closed by one character**. -/
theorem ring_chain (β : ℝ) (k : ℕ) : ∀ (m : ℕ) (s s' : Fin m → SUN 2) (B T : SUN 2),
    ∫ u, chainW β s s' u * chiK k (B * u 0 * T⁻¹ * (u (Fin.last m))⁻¹)
        ∂(Measure.pi fun _ : Fin (m + 1) => sunHaar 2) =
      (kappa β k * Zβ β) ^ m *
        (chiK k (holonomy s * B) * chiK k (holonomy s' * T) / ((k : ℝ) + 1))
  | 0, s, s', B, T => by
    rw [integral_pi_snoc _ (continuous_ringIntegrand β k s s' B T)]
    have hs : ∀ r : Fin 0 → SUN 2, holonomy r = 1 := fun r => by simp [holonomy]
    have hin : ∀ t : Fin 0 → SUN 2,
        ∫ a, chainW β s s' (Fin.snoc t a) * chiK k (B * (Fin.snoc t a : Fin (0 + 1) → SUN 2) 0 *
          T⁻¹ * ((Fin.snoc t a : Fin (0 + 1) → SUN 2) (Fin.last 0))⁻¹) ∂(sunHaar 2) =
        chiK k (holonomy s * B) * chiK k (holonomy s' * T) / ((k : ℝ) + 1) := fun t => by
      have e : ∀ a : SUN 2, chainW β s s' (Fin.snoc t a) * chiK k (B *
          (Fin.snoc t a : Fin (0 + 1) → SUN 2) 0 * T⁻¹ *
            ((Fin.snoc t a : Fin (0 + 1) → SUN 2) (Fin.last 0))⁻¹) =
          chiK k (a * T⁻¹ * a⁻¹ * B) := fun a => by
        have h0 : (Fin.snoc t a : Fin (0 + 1) → SUN 2) 0 = a :=
          Fin.snoc_last (α := fun _ => SUN 2) (p := t) (x := a)
        simp only [chainW, Fin.prod_univ_zero, one_mul]
        rw [h0, Fin.snoc_last, chiK_mul_comm k (a * T⁻¹ * a⁻¹) B]
        congr 1
        group
      rw [integral_congr_ae (ae_of_all _ e), schur_junction_native, hs, hs, one_mul, one_mul,
        chiK_inv, mul_comm (chiK k T)]
    refine (integral_congr_ae (ae_of_all _ hin)).trans ?_
    rw [integral_const, probReal_univ, one_smul, pow_zero, one_mul]
  | m + 1, s, s', B, T => by
    rw [integral_pi_snoc _ (continuous_ringIntegrand β k s s' B T)]
    have hin : ∀ t : Fin (m + 1) → SUN 2,
        ∫ a, chainW β s s' (Fin.snoc t a) * chiK k (B * (Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) 0 *
          T⁻¹ * ((Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) (Fin.last (m + 1)))⁻¹) ∂(sunHaar 2) =
        kappa β k * Zβ β * (chainW β (Fin.init s) (Fin.init s') t *
          chiK k (s (Fin.last m) * B * t 0 * (s' (Fin.last m) * T)⁻¹ * (t (Fin.last m))⁻¹)) :=
        fun t => by
      have h0 : ∀ a : SUN 2, (Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) 0 = t 0 := fun a => by
        have h := Fin.snoc_castSucc (α := fun _ => SUN 2) (p := t) (x := a) (i := 0)
        rwa [Fin.castSucc_zero] at h
      have e : ∀ a : SUN 2, chainW β s s' (Fin.snoc t a) * chiK k (B *
          (Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) 0 * T⁻¹ *
            ((Fin.snoc t a : Fin (m + 1 + 1) → SUN 2) (Fin.last (m + 1)))⁻¹) =
          chainW β (Fin.init s) (Fin.init s') t *
            (plaqWeight β (s (Fin.last m) * a * ((s' (Fin.last m))⁻¹ * (t (Fin.last m))⁻¹)) *
              chiK k (B * t 0 * T⁻¹ * a⁻¹)) := fun a => by
        rw [chainW_snoc, h0, Fin.snoc_last, mul_assoc (s (Fin.last m) * a)]
        ring
      rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, absorb,
        show s (Fin.last m) * (B * t 0 * T⁻¹) * ((s' (Fin.last m))⁻¹ * (t (Fin.last m))⁻¹) =
          s (Fin.last m) * B * t 0 * (s' (Fin.last m) * T)⁻¹ * (t (Fin.last m))⁻¹ by group]
      ring
    refine (integral_congr_ae (ae_of_all _ hin)).trans ?_
    rw [integral_const_mul, ring_chain β k m, holonomy_castSucc s,
      holonomy_castSucc s', mul_assoc (holonomy (Fin.init s)), mul_assoc (holonomy (Fin.init s')),
      pow_succ]
    ring

/-- **Closing temporal row** of a periodic slice pair, one character on the wraparound plaquette. -/
theorem ring_insert (β : ℝ) (k m : ℕ) (s s' : Slice (m + 1)) :
    ∫ u, (∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)) *
        chiK k (plaq (m + 1) s (u, s') (Fin.last m)) ∂(sliceHaar (m + 1)) =
      (kappa β k * Zβ β) ^ m * (chiK k (holonomy s) * chiK k (holonomy s') / ((k : ℝ) + 1)) := by
  have e : ∀ u : Slice (m + 1), (∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)) *
      chiK k (plaq (m + 1) s (u, s') (Fin.last m)) = chainW β (Fin.init s) (Fin.init s') u *
        chiK k (s (Fin.last m) * u 0 * (s' (Fin.last m))⁻¹ * (u (Fin.last m))⁻¹) := fun u => by
    simp only [plaq, chainW, Fin.init, Fin.coeSucc_eq_succ, Fin.last_add_one]
  rw [integral_congr_ae (ae_of_all _ e), sliceHaar, ring_chain, ← holonomy_castSucc,
    ← holonomy_castSucc]

end YMCentre.Toy2D
