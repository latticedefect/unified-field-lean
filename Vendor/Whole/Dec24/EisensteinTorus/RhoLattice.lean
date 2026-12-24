import Vendor.Whole.Dec22.HartnollAdelic.EisensteinTheta
import Vendor.Whole.Dec22.YangMillsTheta.EisensteinCount

/-!
# The lattice of `ρ = e^{iπ/3}` is the Eisenstein lattice, and its sum is `6 L(η₀)`

* `rho`: the point `ρ = ½ + i√3/2` of the upper half plane.
* `latQ_rho`: the form of `RH.Paths.Scattering.latQ` at `ρ` is `(2/√3)(m² + mn + n²)`.
* `form_rot_iter`: the rotations `rot^[k]` of `RH.EisensteinCount` keep `m² + mn + n²`.
* `sixFold`: `(k, (a, b)) ↦ rot^[k] (a + 1, b)` is a bijection from `Fin 6 × ℕ²` onto `ℤ² ∖ 0`
  (`sixFold_injective`, `sixFold_surj`).
* `hasSum_lattice`: `Σ_{(m,n) ≠ 0} (m² + mn + n²)^{−s} = 6 L(η₀, s)` for `Re s > 1`.

On the proof path: the lattice sum at `ρ` is the Dirichlet series of the Eisenstein series `E*(ρ, s)` of
`RH.Paths.Scattering` (`eisStar_rho`), and the sector sum of `RH.EisensteinCount` is the SU(3) torus's area transform, so
this is the step that puts the SU(3) torus on the Eisenstein series at the CM point `ρ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EisensteinTorus

open RH.Paths.Scattering RH.EisensteinCount UpperHalfPlane

-- an import makes `Classical.decEq` and `Classical.propDecidable` global instances; here the computable ones decide
attribute [-instance] Classical.decEq Classical.propDecidable

/-- `ρ = ½ + i√3/2 = e^{iπ/3}`. -/
def rho : ℍ := ⟨1 / 2 + (Real.sqrt 3 / 2) * Complex.I, by simp⟩

theorem rho_re : rho.re = 1 / 2 := by
  simp [rho, UpperHalfPlane.re]

theorem rho_im : rho.im = Real.sqrt 3 / 2 := by
  simp [rho, UpperHalfPlane.im]

/-- **The form at `ρ`**: `|mρ + n|²/Im ρ = (2/√3)(m² + mn + n²)`. -/
theorem latQ_rho (p : ℤ × ℤ) :
    latQ rho p = 2 / Real.sqrt 3 * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  rw [latQ_eq, rho_re, rho_im]
  push_cast
  field_simp
  linear_combination ((p.1 : ℝ) ^ 2) * h3

/-- The norm form `m² + mn + n²` on `ℤ²`. -/
def eisForm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

theorem form_rot (v : ℤ × ℤ) : eisForm (rot v) = eisForm v := by
  unfold eisForm rot
  ring

/-- **The six rotations keep the form.** -/
theorem form_rot_iter (k : ℕ) (v : ℤ × ℤ) : eisForm (rot^[k] v) = eisForm v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, form_rot]

theorem rot_iter_six (v : ℤ × ℤ) : rot^[6] v = v := by
  obtain ⟨x, y⟩ := v
  rw [show 6 = 3 + 3 from rfl, Function.iterate_add_apply, (rot_iter x y).2.2.1, (rot_iter (-x) (-y)).2.2.1]
  simp

/-- `(k, (a, b)) ↦ rot^[k] (a + 1, b)`: the six rotations of the sector `m ≥ 1, n ≥ 0`. -/
def sixFold (q : Fin 6 × (ℕ × ℕ)) : ℤ × ℤ := rot^[q.1] ((q.2.1 : ℤ) + 1, (q.2.2 : ℤ))

theorem sixFold_injective : Function.Injective sixFold := by
  rintro ⟨k, a, b⟩ ⟨j, c, d⟩ h
  simp only [sixFold] at h
  fin_cases k <;> fin_cases j <;>
    simp [Function.iterate_succ_apply', rot, Prod.ext_iff] at h ⊢ <;> omega

theorem sixFold_surj (p : ℤ × ℤ) (hp : p ≠ 0) : ∃ q, sixFold q = p := by
  obtain ⟨x, y⟩ := p
  have hv : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (by rw [h.1, h.2]; rfl)
  obtain ⟨k, hk, h1, h2⟩ := exists_rot x y hv
  set w := rot^[k] (x, y) with hw
  have hj : ∃ j < 6, j + k = 0 ∨ j + k = 6 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact ⟨0, by norm_num, Or.inl (by omega)⟩
    · exact ⟨6 - k, by omega, Or.inr (by omega)⟩
  obtain ⟨j, hj6, hjk⟩ := hj
  refine ⟨(⟨j, hj6⟩, (w.1 - 1).toNat, w.2.toNat), ?_⟩
  simp only [sixFold]
  have e : ((((w.1 - 1).toNat : ℕ) : ℤ) + 1, ((w.2.toNat : ℕ) : ℤ)) = w := by
    apply Prod.ext <;> simp only <;> omega
  rw [e, hw, ← Function.iterate_add_apply]
  rcases hjk with h | h <;> rw [h]
  · rfl
  · exact rot_iter_six _

theorem sixFold_ne_zero (q : Fin 6 × (ℕ × ℕ)) : sixFold q ≠ 0 := by
  intro h
  have := form_rot_iter q.1 ((q.2.1 : ℤ) + 1, (q.2.2 : ℤ))
  rw [← sixFold, h] at this
  unfold eisForm at this
  simp only [Prod.fst_zero, Prod.snd_zero] at this
  nlinarith [sq_nonneg ((q.2.1 : ℤ) + 1 + q.2.2), sq_nonneg ((q.2.2 : ℤ))]

theorem form_sixFold (q : Fin 6 × (ℕ × ℕ)) :
    eisForm (sixFold q) = ((RH.SU3Torus.eisNorm (q.2.1 + 1) q.2.2 : ℕ) : ℤ) := by
  rw [sixFold, form_rot_iter]
  unfold eisForm RH.SU3Torus.eisNorm
  push_cast
  ring

/-- **The lattice sum at `ρ`**: `Σ_{(m,n) ≠ 0} (m² + mn + n²)^{−s} = 6 L(η₀, s)` for `Re s > 1`, the six units of `ℤ[ω]` times
the sector sum `ζ_{ℚ(ζ₃)}(s)`. -/
theorem hasSum_lattice {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℤ × ℤ => if p = 0 then 0 else (((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℂ)) ^ (-s))
      (6 * RH.PhotonSector.Leta0 s) := by
  have hK := isCyclotomicExtension_three
  have hsec : HasSum (fun q : ℕ × ℕ => ((RH.SU3Torus.eisNorm (q.1 + 1) q.2 : ℕ) : ℂ) ^ (-s))
      (RH.PhotonSector.Leta0 s) := by
    have h := hasSum_sec_dedekindZeta (K := CyclotomicField 3 ℚ) hs
    rwa [dedekindZeta_eq_leta0 (K := CyclotomicField 3 ℚ) hs] at h
  have h6 : HasSum (fun _ : Fin 6 => (1 : ℂ)) 6 := by
    have h := hasSum_fintype (fun _ : Fin 6 => (1 : ℂ))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
  have hnorm : Summable fun q : ℕ × ℕ => ‖((RH.SU3Torus.eisNorm (q.1 + 1) q.2 : ℕ) : ℂ) ^ (-s)‖ :=
    summable_norm_iff.2 hsec.summable
  have h1 : Summable fun _ : Fin 6 => ‖(1 : ℂ)‖ := (hasSum_fintype _).summable
  have hS := summable_mul_of_summable_norm h1 hnorm
  have hprod : HasSum (fun x : Fin 6 × (ℕ × ℕ) => (fun _ : Fin 6 => (1 : ℂ)) x.1 *
      (fun q : ℕ × ℕ => ((RH.SU3Torus.eisNorm (q.1 + 1) q.2 : ℕ) : ℂ) ^ (-s)) x.2) (6 * RH.PhotonSector.Leta0 s) :=
    HasSum.mul (f := fun _ : Fin 6 => (1 : ℂ))
      (g := fun q : ℕ × ℕ => ((RH.SU3Torus.eisNorm (q.1 + 1) q.2 : ℕ) : ℂ) ^ (-s)) h6 hsec hS
  simp only [one_mul] at hprod
  have hterm : ∀ q : Fin 6 × (ℕ × ℕ),
      (fun p : ℤ × ℤ => if p = 0 then 0 else (((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℂ)) ^ (-s)) (sixFold q) =
        ((RH.SU3Torus.eisNorm (q.2.1 + 1) q.2.2 : ℕ) : ℂ) ^ (-s) := by
    intro q
    have e := form_sixFold q
    unfold eisForm at e
    simp only [if_neg (sixFold_ne_zero q)]
    rw [e, Int.cast_natCast]
  rw [← sixFold_injective.hasSum_iff]
  · exact hprod.congr_fun hterm
  · intro p hp
    have h0 : p = 0 := by
      by_contra h
      obtain ⟨q, hq⟩ := sixFold_surj p h
      exact hp ⟨q, hq⟩
    simp only [if_pos h0]

end RH.EisensteinTorus
