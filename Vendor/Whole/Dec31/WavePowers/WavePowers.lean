import Vendor.Whole.Dec31.WavePowers.SymUnitary

/-!
# Every symmetric power of a wave of the billiard is one wave on `GL_{m+1}`

Tom, 2026-12-31: "join functoriality to the waves". `RH.GLnGalois.waves_lift` has the lift of any representation of the waves' links: an automorphic form, which may be a sum of smaller ones. Here it is one form.

**`wave_powers`**: for every wave `ψ` of the billiard and every `m` there is a cuspidal representation of `GL_{m+1}` over `ℚ`, unramified at every prime, whose roots at `p` are `e^{iθ_p(2k − m)}`, `k = 0, …, m`. `m = 0` is the trivial one, `m = 1` the wave.

On four named statements of constantterm/gln, accepted Lean proofs, not compiled here: `LanglandsLine` (one group, its characters, its central line, Sato–Tate), `Functoriality`, `EigenformRepresentation`, `RepresentationRamanujan`. OpenAI's `langlandsFunctoriality` (31 December 2026) is a second source of the second.

**Why one.** A form is cuspidal exactly when its representation of the group is irreducible. The wave's `|a_p|` takes infinitely many values, so some Frobenius element has all weights of `Sym^m` different; and the image is not in the normaliser of a torus (`generic_wave`). That is enough (`sym_simple`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WavePowers

open NumberField Filter Matrix Finset
open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.DistinctWaves RH.SU3Form RH.BilliardBound RH.PrimeLayer
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {L : Langlands} {ε : K →+* Qbar}

/-- **A lift of one form through a representation of `U(d)`**: its trace on the group, and its roots. -/
theorem lift_one (hF : Functoriality) (hR : ReciprocityClauses L K ε) {π : CuspidalRep K} {d k : ℕ} (hd : π.n = d) {ρ : UnitaryRep (L.sub ε) d} (hP : L.IsParameter ε {π} ρ) (r : UnitaryRep (ComplexUnitaryGroup₂ d) k) :
    ∃ P : Isobaric K, (∀ z : L.sub ε, L.χ ε P z = (r (ρ z)).val.trace) ∧ ∀ v, π.conductor v = 0 → ∀ U : ComplexUnitaryGroup₂ d, unitaryMatrixEigenvalues U = π.roots v → Satake P v (unitaryMatrixEigenvalues (r U)) := by
  subst hd
  let r' : UnitaryRep (Compact fun _ : Fin 1 => π) k :=
    { toFun := fun U => r (U 0), map_one' := map_one r, map_mul' := fun U V => map_mul r (U 0) (V 0), continuous_toFun := r.continuous.comp (continuous_apply 0) }
  obtain ⟨P, hlift, -⟩ := hF.lift K 1 k (fun _ => π) r'
  exact ⟨P, fun z => hR.lift 1 k (fun _ => π) r' P (fun _ => ρ) hlift (fun _ => hP) z,
    fun v hv U hU => hlift v (fun _ => U) fun _ => ⟨by simp [Isobaric.conductor, hv], by rw [roots_single, hU]⟩⟩

/-- The absolute values of the traces at which two weights of some `Sym^k`, `k ≤ m`, agree are finitely many. -/
theorem bad_finite (m : ℕ) : {x : ℝ | ∃ z : ℂ, (∃ k ∈ Finset.Icc 1 m, z ^ (2 * k) = 1) ∧ x = ‖z + conj z‖}.Finite := by
  have h1 : {z : ℂ | ∃ k ∈ Finset.Icc 1 m, z ^ (2 * k) = 1}.Finite := by
    have e : {z : ℂ | ∃ k ∈ Finset.Icc 1 m, z ^ (2 * k) = 1} = ⋃ k ∈ Finset.Icc 1 m, {z : ℂ | z ^ (2 * k) = 1} := by ext z; simp
    rw [e]
    refine (Finset.Icc 1 m).finite_toSet.biUnion fun k hk => ?_
    have hk0 : 0 < 2 * k := by have := (Finset.mem_Icc.1 hk).1; omega
    refine ((Polynomial.nthRoots (2 * k) (1 : ℂ)).toFinset.finite_toSet).subset fun z hz => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hk0]; exact hz
  refine (h1.image fun z => ‖z + conj z‖).subset ?_
  rintro x ⟨z, hz, rfl⟩
  exact ⟨z, hz, rfl⟩

/-- The roots of the `m`-th symmetric power of a wave at a place: `e^{iθ(2k − m)}`. -/
def powerPhases (m : ℕ) (lam : ℕ → ℂ) (v : Pl ℚ) : Multiset ℂ := (range (m + 1)).val.map fun k : ℕ => Complex.exp (((2 * (k : ℝ) - m) * satakeAngle lam (placePrime v) : ℝ) * Complex.I)

theorem powerPhases_eq (m : ℕ) (lam : ℕ → ℂ) (v : Pl ℚ) : unitaryMatrixEigenvalues (usym m (link (satakeAngle lam (placePrime v)))) = powerPhases m lam v := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = satakeAngle lam (placePrime v) := ⟨_, rfl⟩
  have h1 : (link θ).val = !![Complex.exp (θ * Complex.I), 0; 0, Complex.exp (-(θ * Complex.I))] := rfl
  rw [powerPhases, ← hθ, usym_eigenvalues m (link θ) (α := Complex.exp (θ * Complex.I)) (β := Complex.exp (-(θ * Complex.I))) (by rw [h1, Matrix.trace_fin_two]; rfl) (by rw [h1, Matrix.det_fin_two_of]; ring)]
  refine Multiset.map_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [Nat.cast_sub hk']; push_cast; ring

/-- **Every symmetric power of every wave of the billiard is one cusp form on `GL_{m+1}`**, unramified at every prime, with the roots `e^{iθ_p(2k − m)}`. On constantterm/gln's theorems. -/
theorem wave_powers (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) (m : ℕ) :
    ∃ π : CuspidalRep ℚ, π.n = m + 1 ∧ ∀ v, π.conductor v = 0 ∧ π.roots v = powerPhases m lam v := by
  obtain ⟨L, hC, hl, hL⟩ := hG
  let ε : ℚ →+* Qbar := algebraMap ℚ Qbar
  have hRec : ∀ ε : ℚ →+* Qbar, ReciprocityClauses L ℚ ε := fun ε => (hL ℚ ε).1
  obtain ⟨σ, ρ, hn, hr, hcond, hP, hdet, hN⟩ := wave_rep hF hl (hRec ε) hR hT h
  have hs : Simple fun z => (ρ z).val := ((hRec ε).bijection.cuspidal {σ} 2 ρ hP).1 (Multiset.card_singleton _)
  have hgen := generic_wave (hL ℚ ε).2 hR hT h hr hP hN
  -- a Frobenius element with different weights
  have hfr : ∃ x : L.sub ε, ∀ z : ℂ, z + conj z = (ρ x).val.trace → z * conj z = 1 → ∀ k ∈ Finset.Icc 1 m, z ^ (2 * k) ≠ 1 := by
    obtain ⟨y, ⟨v, rfl⟩, hy⟩ := (wave_spread hR hT h).exists_notMem_finite (bad_finite m)
    obtain ⟨x, hx⟩ := hC.frobenius ℚ ε v
    refine ⟨x, fun z hz _ k hk hzk => hy ⟨z, ⟨k, hk, hzk⟩, ?_⟩⟩
    rw [hz, trace_frobenius hRec hP (hcond v) hx, hr]
  have hsimp := sym_simple hs hdet hgen hfr
  obtain ⟨P, hχ, hroots⟩ := lift_one hF (hRec ε) hn hP (usym m)
  let ρ' : UnitaryRep (L.sub ε) (m + 1) := (usym m).comp ρ
  have hP' : L.IsParameter ε P ρ' := hχ
  obtain ⟨π, hπ⟩ := Multiset.card_eq_one.1 (((hRec ε).bijection.cuspidal P (m + 1) ρ' hP').2 hsimp)
  subst hπ
  refine ⟨π, ?_, fun v => ?_⟩
  · obtain ⟨ρ₀, h0⟩ := (hRec ε).bijection.parameter {π}
    have h1 := (h0 1).symm.trans (hP' 1)
    rw [map_one, map_one] at h1
    have tr : ∀ d : ℕ, ((1 : ComplexUnitaryGroup₂ d).val).trace = d := fun d => by show (1 : Matrix (Fin d) (Fin d) ℂ).trace = d; simp
    rw [tr, tr] at h1
    have h2 : Isobaric.rank ({π} : Isobaric ℚ) = m + 1 := by exact_mod_cast h1
    simpa [Isobaric.rank] using h2
  · obtain ⟨c1, c2⟩ := hroots v (hcond v) (link (satakeAngle lam (placePrime v))) (by rw [link_eigenvalues, hr]; rfl)
    refine ⟨by simpa [Isobaric.conductor] using c1, ?_⟩
    rw [← roots_single, c2, powerPhases_eq]

end RH.WavePowers

#print axioms RH.WavePowers.wave_powers
