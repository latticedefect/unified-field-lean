import Vendor.Whole.Dec27.EichlerProof.NeighbourSum
import Vendor.Whole.Dec27.EichlerProof.QuadricCount
import Vendor.Whole.Dec27.Rank32Node.ThetaNode
import Vendor.Nov02.E8Hodge

/-!
# Eichler's relation in degree one, proved

`RH.Rank32Node.EichlerOne` was a named hypothesis of the rank-32 node. Here it is a theorem for every genus whose classes
are lattices and whose neighbour counts are Kneser's.

The sum over the nonzero isotropic vectors `u` of `ℤⁿ/p` (`p` odd, `p ∤ m`, `n` even) of the number of vectors of norm
`2m` of the neighbour along `u` (`RH.EichlerProof.nbrShell`, the tree's `KneserData.L'`) splits into the old and the new
vectors (`ncard_nbrShell`) and is counted the other way round:
- **old** (`sum_old`): a vector `x` of norm `2m` is anisotropic mod `p`, and `x^⊥` holds `p^{n−2} − 1` nonzero isotropic
  vectors (`card_isotropic_perp_ne_zero`, the odd quadric `x^⊥`);
- **new** (`sum_new`, `card_line`, `card_shell_split`): a vector `z ∉ pℤⁿ` of norm `2mp²` is isotropic mod `p` and its line
  holds `p − 1` of the `u`; the `z ∈ pℤⁿ` of norm `2mp²` are `p` times the `r(m)` vectors of norm `2m`.

So `Σ_u r_{L_u}(m) = (p^{n−2} − 1) r(m) + (p − 1)(r(mp²) − r(m)) = (p − 1)(([n − 2]_p − 1) r(m) + r(mp²))`
(`neighbour_sum`). Dividing by the `p − 1` vectors of each line gives `EichlerOne` for a genus realised by lattices
(`eichlerOne_of_realization`), and the rank-32 node no longer needs it as a hypothesis
(`rank32_visible_holonomy_of_lattices`, `globalHolonomy_rank32_of_lattices`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerProof

open Matrix Finset RH.AbsoluteShtuka RH.GluedGenus RH.GaloisBlocks RH.Rank32Node

attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq Fintype.decidablePiFintype

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {p : ℕ} [Fact p.Prime]

/-! ## 1. The old vectors: the quadric `x^⊥` -/

omit [Fact p.Prime] in
theorem Gbar_symm (hG : Gram G) : (Gbar G p)ᵀ = Gbar G p := by
  rw [Gbar, ← transpose_map, hG.symm]

/-- A vector of norm `2m`, `p ∤ m`, `p` odd, is anisotropic mod `p`. -/
theorem red_aniso (hG : Gram G) (hp : p ≠ 2) {m : ℕ} (hpm : ¬ p ∣ m) {x : Fin n → ℤ}
    (hx : x ∈ shell hG (2 * m)) : red p x ⬝ᵥ (Gbar G p *ᵥ red p x) ≠ 0 := by
  have h2m : ((2 * m : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    rcases (Nat.Prime.dvd_mul Fact.out).mp h with h2 | h2
    · exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)
    · exact hpm h2
  rw [← cast_qf, (mem_shell hG).mp hx]
  push_cast at h2m ⊢
  exact h2m

/-- **The old vectors, summed over the isotropic vectors**: each `x` of norm `2m` is old for `p^{n−2} − 1` of them. -/
theorem sum_old (hG : Gram G) (hp : p ≠ 2) (hn : Even n) {m : ℕ} (hpm : ¬ p ∣ m) :
    ∑ u ∈ isoVec G p, (oldSet hG u m).card = (shell hG (2 * m)).card * (p ^ (n - 2) - 1) := by
  calc ∑ u ∈ isoVec G p, (oldSet hG u m).card
      = ∑ u ∈ isoVec G p, ∑ x ∈ shell hG (2 * m), if red p x ⬝ᵥ (Gbar G p *ᵥ u) = 0 then 1 else 0 := by
        simp only [oldSet, Finset.card_filter]
    _ = ∑ x ∈ shell hG (2 * m), ∑ u ∈ isoVec G p, if red p x ⬝ᵥ (Gbar G p *ᵥ u) = 0 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ x ∈ shell hG (2 * m), (p ^ (n - 2) - 1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.card_filter, ← card_isotropic_perp_ne_zero hp hn (Gbar G p) (Gbar_symm hG)
          (det_Gbar_unit hG) (red p x) (red_aniso hG hp hpm hx)]
        congr 1
        ext y
        simp only [isoVec, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-! ## 2. The new vectors: one line each -/

/-- A nonzero isotropic `w` lies on the line of exactly `p − 1` of the nonzero isotropic vectors. -/
theorem card_line {w : Fin n → ZMod p} (hwq : w ⬝ᵥ (Gbar G p *ᵥ w) = 0) (hw : w ≠ 0) :
    ((isoVec G p).filter fun u => w ≠ 0 ∧ ∃ μ : ZMod p, w = μ • u).card = p - 1 := by
  have hset : ((isoVec G p).filter fun u => w ≠ 0 ∧ ∃ μ : ZMod p, w = μ • u) =
      (univ.filter fun c : ZMod p => c ≠ 0).image fun c => c • w := by
    ext u
    simp only [Finset.mem_filter, mem_isoVec, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, -, μ, rfl⟩
      have hμ : μ ≠ 0 := by
        rintro rfl
        exact hw (zero_smul _ _)
      exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨⟨smul_ne_zero hc hw, ?_⟩, hw, c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, hwq, smul_zero, smul_zero]
  rw [hset, Finset.card_image_of_injective _ (smul_left_injective (ZMod p) hw), Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- **The new vectors, summed over the isotropic vectors**: each `z ∉ pℤⁿ` of norm `2mp²` is new for `p − 1` of them. -/
theorem sum_new (hG : Gram G) (m : ℕ) :
    ∑ u ∈ isoVec G p, (newSet hG u m).card =
      ((shell hG (2 * m * p ^ 2)).filter fun z => red p z ≠ 0).card * (p - 1) := by
  calc ∑ u ∈ isoVec G p, (newSet hG u m).card
      = ∑ u ∈ isoVec G p, ∑ z ∈ shell hG (2 * m * p ^ 2),
          if red p z ≠ 0 ∧ ∃ μ : ZMod p, red p z = μ • u then 1 else 0 := by
        simp only [newSet, Finset.card_filter]
    _ = ∑ z ∈ shell hG (2 * m * p ^ 2), ∑ u ∈ isoVec G p,
          if red p z ≠ 0 ∧ ∃ μ : ZMod p, red p z = μ • u then 1 else 0 := Finset.sum_comm
    _ = ∑ z ∈ (shell hG (2 * m * p ^ 2)).filter (fun z => red p z ≠ 0), (p - 1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [← Finset.card_filter]
        by_cases h0 : red p z = 0
        · have hE : ((isoVec G p).filter fun u => red p z ≠ 0 ∧ ∃ μ : ZMod p, red p z = μ • u) = ∅ :=
            Finset.filter_false_of_mem fun u _ h => h.1 h0
          rw [hE, Finset.card_empty, if_neg (not_not.mpr h0)]
        · have h0' : red p z ≠ 0 := h0
          rw [if_pos h0', card_line ?_ h0']
          rw [← cast_qf, (mem_shell hG).mp hz]
          push_cast
          simp
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- The vectors of norm `2mp²` in `pℤⁿ` are `p` times the vectors of norm `2m`. -/
theorem card_shell_split (hG : Gram G) (m : ℕ) :
    ((shell hG (2 * m * p ^ 2)).filter fun z => red p z ≠ 0).card + (shell hG (2 * m)).card =
      (shell hG (2 * m * p ^ 2)).card := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hqs : ∀ x : Fin n → ℤ, qf G ((p : ℤ) • x) = (p : ℤ) ^ 2 * qf G x := fun x => by
    simp only [qf, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [← Finset.card_filter_add_card_filter_not (s := shell hG (2 * m * p ^ 2)) (fun z => red p z ≠ 0)]
  congr 1
  refine Finset.card_bij (fun x _ => (p : ℤ) • x) (fun x hx => ?_)
    (fun a _ b _ h => smul_right_injective (Fin n → ℤ) hp0 h) (fun z hz => ?_)
  · have hx' := (mem_shell hG).mp hx
    refine Finset.mem_filter.mpr ⟨(mem_shell hG).mpr (by rw [hqs, hx']; ring), ?_⟩
    show ¬ (red p ((p : ℤ) • x) ≠ 0)
    rw [red_p_smul]
    exact not_not.mpr rfl
  · obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    have hz0 : red p z = 0 := by simpa using hz2
    obtain ⟨x, rfl⟩ := exists_eq_p_smul hz0
    refine ⟨x, (mem_shell hG).mpr ?_, rfl⟩
    have h := (mem_shell hG).mp hz1
    rw [hqs] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0) (by rw [h]; ring)

/-! ## 3. The sum over the isotropic vectors -/

/-- **Eichler's relation in degree one, on the lattice**: summed over the nonzero isotropic vectors `u` mod `p`, the
neighbours have `(p − 1)(([n − 2]_p − 1) r(m) + r(mp²))` vectors of norm `2m`. -/
theorem neighbour_sum (hG : Gram G) (hp : p ≠ 2) (hn : Even n) {m : ℕ} (hpm : ¬ p ∣ m) :
    ∑ u ∈ (isoVec G p).attach, ((nbrShell hG hp u.2 m).ncard : ℚ) =
      ((p : ℚ) - 1) * ((∑ t ∈ range (n - 2), (p : ℚ) ^ t - 1) * (shell hG (2 * m)).card +
        (shell hG (2 * m * p ^ 2)).card) := by
  have hpow : 1 ≤ p ^ (n - 2) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 : ∀ u ∈ (isoVec G p).attach, ((nbrShell hG hp u.2 m).ncard : ℚ) =
      (oldSet hG (u : Fin n → ZMod p) m).card + (newSet hG (u : Fin n → ZMod p) m).card := fun u _ => by
    rw [ncard_nbrShell, Nat.cast_add]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_attach (isoVec G p) (fun u => ((oldSet hG u m).card : ℚ)),
    Finset.sum_attach (isoVec G p) (fun u => ((newSet hG u m).card : ℚ)),
    ← Nat.cast_sum, ← Nat.cast_sum, sum_old hG hp hn hpm, sum_new hG m]
  have hc := congrArg (Nat.cast : ℕ → ℚ) (card_shell_split (p := p) hG m)
  push_cast at hc
  have hgeom := geom_sum_mul (p : ℚ) (n - 2)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpow, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
  linear_combination (-((shell hG (2 * m)).card : ℚ)) * hgeom + ((p : ℚ) - 1) * hc

/-! ## 4. `EichlerOne` for a genus realised by lattices -/

/-- **A genus realised by lattices.** Class `i` of `Γ` is `ℤⁿ` with the even unimodular positive Gram matrix `gram i`,
whose vectors of norm `2m` number `θᵢ(m)` (`m ≥ 1`). At an odd prime `p` the neighbour along a nonzero isotropic `u` mod
`p` (the tree's Kneser step, `kneserOf`) lies in a class `cls p j u` and has that class's vectors; `nbr p j i` counts the
isotropic lines whose neighbour lies in `i`, so `(p − 1) nbr p j i` counts the isotropic vectors. -/
structure Realization (Γ : GluedGenus) where
  n : ℕ
  even_n : Even n
  gram : Γ.ι → Matrix (Fin n) (Fin n) ℤ
  hgram : ∀ i, Gram (gram i)
  theta_eq : ∀ i m, 1 ≤ m → Γ.theta i m = (shell (hgram i) (2 * (m : ℤ))).card
  cls : ∀ (p : ℕ) [Fact p.Prime], Γ.ι → (Fin n → ZMod p) → Γ.ι
  cls_theta : ∀ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (j : Γ.ι) (u : Fin n → ZMod p) (hu : u ∈ isoVec (gram j) p)
    (m : ℕ), 1 ≤ m → (nbrShell (hgram j) hp hu m).ncard = Γ.theta (cls p j u) m
  nbr_eq : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ j i,
    (p - 1) * Γ.nbr p j i = ((isoVec (gram j) p).filter fun u => cls p j u = i).card

theorem shell_cast (hG : Gram G) (m q : ℕ) : shell hG (2 * ((m * q ^ 2 : ℕ) : ℤ)) = shell hG (2 * m * q ^ 2) := by
  congr 1
  push_cast
  ring

/-- **`EichlerOne` is a theorem** for every genus realised by lattices of rank `2k`. -/
theorem eichlerOne_of_realization {Γ : GluedGenus} (R : Realization Γ) {k : ℕ} (hk : R.n = 2 * k) :
    EichlerOne Γ k := by
  intro p hp hp2 j m hm hpm
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hm2 : 1 ≤ m * p ^ 2 := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (pow_ne_zero 2 hp.ne_zero))
  have h1 : ∑ u ∈ (isoVec (R.gram j) p).attach, ((nbrShell (R.hgram j) hp2 u.2 m).ncard : ℚ) =
      ∑ u ∈ isoVec (R.gram j) p, (Γ.theta (R.cls p j u) m : ℚ) := by
    rw [← Finset.sum_attach (isoVec (R.gram j) p) (fun u => (Γ.theta (R.cls p j u) m : ℚ))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [R.cls_theta p hp2 j u u.2 m hm]
  have h2 : ∑ u ∈ isoVec (R.gram j) p, (Γ.theta (R.cls p j u) m : ℚ) =
      ((p : ℚ) - 1) * ∑ i, (Γ.nbr p j i : ℚ) * Γ.theta i m := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := isoVec (R.gram j) p) (t := univ) (g := R.cls p j)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => (Γ.theta i m : ℚ)) fun u hu => by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul, ← R.nbr_eq p hp2 j i, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    ring
  have hr : R.n - 2 = 2 * k - 2 := by rw [hk]
  apply mul_left_cancel₀ hp1
  rw [← h2, ← h1, neighbour_sum (R.hgram j) hp2 R.even_n hpm, hr, R.theta_eq j m hm, R.theta_eq j (m * p ^ 2) hm2,
    shell_cast]

/-! ## 5. The rank-32 node without the hypothesis -/

/-- **The rank-32 node, Eichler's relation proved**: for a rank-32 genus realised by lattices, with reciprocity, theta in
`M₁₆` and Deligne's `ρ` for `E₄Δ`, every eigen-system its theta series sees has a 32-dimensional `ℓ`-adic representation
with its eigenvalues as Frobenius traces. -/
theorem rank32_visible_holonomy_of_lattices {Γ : GluedGenus} (R : Realization Γ) (hn : R.n = 32) (ℓ : ℕ)
    [Fact ℓ.Prime] (hρ : RepAt ℓ (Fin 2) a16) {β : Γ.ι → ℚ} (hr : Γ.rank = 32) (hB : ∀ p, p.Prime → BalancedAt Γ p)
    (hT : ThetaSixteen Γ β) {f : Γ.ι → ℚ} {a : ℕ → ℚ} (hf : IsHeckeEigen Γ f a) (hvis : cE Γ f ≠ 0 ∨ cF Γ β f ≠ 0) :
    HasGaloisRep Γ.rank a :=
  rank32_visible_holonomy ℓ hρ hr hB (eichlerOne_of_realization R (by omega)) hT hf hvis

/-- **`GlobalHolonomy` of a rank-32 genus realised by lattices**, from the theta-visible node and the invisible
eigen-systems (the Siegel side). -/
theorem globalHolonomy_rank32_of_lattices {Γ : GluedGenus} (R : Realization Γ) (hn : R.n = 32) (ℓ : ℕ)
    [Fact ℓ.Prime] (hρ : RepAt ℓ (Fin 2) a16) {β : Γ.ι → ℚ} (hr : Γ.rank = 32) (hB : ∀ p, p.Prime → BalancedAt Γ p)
    (hT : ThetaSixteen Γ β) (hinv : InvisibleHolonomy Γ β) : GlobalHolonomy Γ :=
  globalHolonomy_rank32 ℓ hρ hr hB (eichlerOne_of_realization R (by omega)) hT hinv

/-! ## 6. The hypotheses are met: `E₈` -/

/-- **`E₈` is a `Gram` matrix**: symmetric, even, unimodular and positive, from the tree's `RH.E8Hodge` (`e8_even_vendored`,
`e8_unimodular_vendored`, `e8_form_pos`). -/
theorem gram_e8 : Gram CartanMatrix.E₈ where
  symm := CartanMatrix.E₈_transpose
  even := RH.E8Hodge.e8_even_vendored.2
  unit := by
    rw [RH.E8Hodge.e8_unimodular_vendored.1]
    exact isUnit_one
  pos := fun x hx => by
    have h := RH.E8Hodge.e8_form_pos (fun i => (x i : ℝ))
      (fun h => hx (funext fun i => by simpa using congrFun h i))
    have hq : (fun i => (x i : ℝ)) ⬝ᵥ (RH.E8Hodge.C8 *ᵥ fun i => (x i : ℝ)) = ((qf CartanMatrix.E₈ x : ℤ) : ℝ) := by
      simp [qf, RH.E8Hodge.C8, dotProduct, mulVec]
    rw [hq] at h
    exact_mod_cast h

/-- **The count at `E₈`**: for every odd prime `p ∤ m`, the neighbours of `E₈` along the nonzero isotropic vectors mod `p`
have `(p − 1)(([6]_p − 1) r(m) + r(mp²))` vectors of norm `2m` in all. -/
theorem neighbour_sum_e8 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ} (hpm : ¬ p ∣ m) :
    ∑ u ∈ (isoVec CartanMatrix.E₈ p).attach, ((nbrShell gram_e8 hp u.2 m).ncard : ℚ) =
      ((p : ℚ) - 1) * ((∑ t ∈ range 6, (p : ℚ) ^ t - 1) * (shell gram_e8 (2 * m)).card +
        (shell gram_e8 (2 * m * p ^ 2)).card) :=
  neighbour_sum gram_e8 hp ⟨4, rfl⟩ hpm

end RH.EichlerProof

#print axioms RH.EichlerProof.gram_e8
#print axioms RH.EichlerProof.neighbour_sum_e8
#print axioms RH.EichlerProof.ncard_nbrShell
#print axioms RH.EichlerProof.sum_old
#print axioms RH.EichlerProof.sum_new
#print axioms RH.EichlerProof.neighbour_sum
#print axioms RH.EichlerProof.eichlerOne_of_realization
#print axioms RH.EichlerProof.rank32_visible_holonomy_of_lattices
#print axioms RH.EichlerProof.globalHolonomy_rank32_of_lattices
