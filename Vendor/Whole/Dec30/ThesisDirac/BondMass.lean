import Vendor.Whole.Dec30.ThesisDirac.EvenWaves

/-!
# The mass as bond alternation: the golden plane is a chain of four cells, and its mass is the middle bond less the outer ones

Tom, 2026-12-30: "Why colours differ: I look in the thesis and tree for what could weigh red, green and blue differently"; "so fucking prove it and figure it out". Ninth file of the folder; the tenth, `CurvatureMass.lean`, has a source of the weights.

**Where it was.** Thesis §5: Frobenius at 167 moves four cells, "forming a path `a – b – b′ – a′` whose middle edge joins a cell to its own conjugate", and "without that edge the eigenvalues are `±1`". In Lean that is `RH.ClosedLine.Surgery.golden_is_the_edge`, with `pinched_gold1`, `pinched_gold2`: `middle_gone` below for `a = 1`. Thesis §7.7.1b has a second colouring besides
Appendix E's: 4, 7 red, 6, 8 blue, and the three that meet them green; and "no proper colouring of the core is invariant under the flip". The golden plane is `GoldenDirac.lean`, shares and even waves `ColourMass.lean`, `EvenWaves.lean`.

* **`mass_of_bonds`**: put any weight `w` on every bond of the network. The golden plane sees the three bonds of the chain `4 – 8 – 7 – 6`, and the part along `γ⁰` is the weight of the middle one less the mean of the outer two, over `√5`.
* `chain a c`: the plane's step with `a` on the outer bonds and `c` on the middle one. **`chain_energies`**: with the motion beside it `(E + c/2)² = (p − (4a + c)/(2√5))² + (c − a)²/5`.
* **`kept_plane`**, **`kept_mass`**, **`kept_motion`**: if the weights do not mind the direction and go with Frobenius, the 15 cells with the motion on the golden plane keep that plane, and there they are `−pZ` and the chain. **`kept_no_crossing`**: nothing that goes with Frobenius has a step to the even waves.
* **`mass_is_angle`**: the weighted step is a constant and `r(cos ϑ Z + sin ϑ X)`, and the mass is `r sin ϑ`. **`own_hands`**, **`same_hands_iff`**: for hands of its own it has no mass, and those are the old hands only if the bonds are equal. **`symm_commutator`**: for any symmetric matrix on the hands the part along `γ⁰` is what keeps it from commuting with the step at 2, up to `√5`.
* **`middle_gone`**: without the middle bond the plane's step is `a(2γ⁵ − γ⁰)/√5`, and the mass in it is `a/√5`.
* **`core_share`**, **`core_mass`**: with the colours of §7.7.1b the plane sees no mass for any weights of the three (the pattern of `colouring_no_mass`). By the even waves, for weights near 1, there is `−(16637/4809476)(x − z)²/√5` where the hands meet, about a ninth of what Appendix E's colours have (`mass_from_even`). `no_kept_colouring`.

**What it teaches.** The weights that matter are on the bonds; a colour enters only by what it does to three of them. There are two kinds of weight. Those that go with Frobenius weigh the middle bond against the outer ones; they give a mass on the plane and leave the thesis's place, the even waves, empty. Only a weight that tells a cell from its
conjugate gets there. Every proper colouring can, since 7 and 8 have different colours, if the two colours weigh differently.
And a mass here is a turn. What commutes with the step at 2 is `a + bZ` on this plane (`hecke_plane`); by thesis §5 that is so for the steps at 3, 5, 7, 11, 13, of which those at 5 and 11 give both hands the same number. So no step without weights has other hands than `Z`. Weights on the step at 2 turn its hands by `ϑ`, and the mass is `r sin ϑ`.

**Triviality check.** `mass_of_bonds` is a 2 by 2 block, read in the frame of the hands. `chain_energies` is `energies_of_parts`. That everything Frobenius keeps leaves the plane closed is that the plane is its eigenspace for `−1`. `own_hands` holds for every symmetric 2 by 2 matrix.
**Put in here:** that the motion keeps the hands `Z`. If it took over the hands of the weighted step there would be no mass at all (`own_hands`). `HandsStay.lean`: no weights on the bonds of the motion can turn its hands; what stays put in is that `γ⁵` is not matched again after the flow.
**A reading:** that the golden pair is the electron's hands. The gap is at a momentum, `±(4a + c)/(2√5)` for the two spins, and at rest the two energies are apart already with equal bonds; so this is not the energy of an electron at rest.
**A likeness:** a chain of four with equal bonds is Hückel's butadiene, with the energies `±φ`, `±1/φ`, and the golden plane has its second and its fourth orbital, the two that change sign under the mirror. That bonds which alternate open a gap is known for long chains (Peierls; Su, Schrieffer and Heeger 1979). There the electron moves along the chain, and here the chain is inside it. Butadiene's own gap is between its second and third orbital, so it is not this one.

What is not here: that the network has no other symmetry than Frobenius's swap (thesis §4.6.7; checked outside Lean), so that all that is made from the network alone goes with it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden RH.DiracTwistor RH.SpinSlip

/-! ## A weight on every bond -/

/-- The step at 2 with a weight on every bond. -/
def bond (w : Fin 15 → Fin 15 → ℝ) : Matrix (Fin 15) (Fin 15) ℝ := Matrix.of fun i j => (brandt167 i j : ℝ) * w i j

/-- What the plane sees of it: the bonds of the chain `4 – 8 – 7 – 6`. -/
theorem seen_bond (w : Fin 15 → Fin 15 → ℝ) : seen (bond w) = !![0, -((w 4 8 + w 6 7) / 2); -((w 8 4 + w 7 6) / 2), -((w 7 8 + w 8 7) / 2)] := by
  have b : brandt167 4 4 = 0 ∧ brandt167 4 6 = 0 ∧ brandt167 4 7 = 0 ∧ brandt167 4 8 = 1 ∧ brandt167 6 4 = 0 ∧ brandt167 6 6 = 0 ∧ brandt167 6 7 = 1 ∧ brandt167 6 8 = 0 ∧
      brandt167 7 4 = 0 ∧ brandt167 7 6 = 1 ∧ brandt167 7 7 = 0 ∧ brandt167 7 8 = 1 ∧ brandt167 8 4 = 1 ∧ brandt167 8 6 = 0 ∧ brandt167 8 7 = 1 ∧ brandt167 8 8 = 0 := by decide
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := b
  have p : ∀ (v : Fin 15 → ℝ) (k : Fin 2), ∑ i, v i * plane i k = if k = 0 then v 4 - v 6 else v 7 - v 8 := fun v k => by
    fin_cases k <;> simp [Fin.sum_univ_succ, plane, goldenR, gold1, gold2] <;> ring
  ext a c
  have h : (planeᵀ * bond w * plane) a c = ∑ i, (∑ j, bond w i j * plane j c) * plane i a := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  rw [seen, Matrix.smul_apply, h, p]
  simp only [p]
  fin_cases a <;> fin_cases c <;> simp [bond, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] <;> ring

/-- **The mass is the middle bond less the outer ones**, over `√5`. -/
theorem mass_of_bonds (w : Fin 15 → Fin 15 → ℝ) : massShare (bond w) = ((w 7 8 + w 8 7) / 2 - (w 4 8 + w 8 4 + w 6 7 + w 7 6) / 4) / Real.sqrt 5 := by
  rw [massShare, seen_bond, gX_eq, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring

/-- The golden plane's step with the weight `a` on the two outer bonds and `c` on the middle one. -/
def chain (a c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -a; -a, -c]

theorem chain_split (a c : ℝ) : chain a c = (-(c / 2)) • 1 + ((4 * a + c) / 2 * (Real.sqrt 5)⁻¹) • gZ + ((c - a) * (Real.sqrt 5)⁻¹) • gX := by
  have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [chain, gZ_eq, gX_eq, smul_smul, smul_smul, mul_assoc, mul_assoc, s5]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The energies of the electron on the chain.** -/
theorem chain_energies (a c p E : ℝ) : (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-p • gZ + chain a c)).det =
    (E + c / 2) ^ 2 - (p - (4 * a + c) / 2 * (Real.sqrt 5)⁻¹) ^ 2 - ((c - a) * (Real.sqrt 5)⁻¹) ^ 2 := by
  rw [chain_split, energies_of_parts]; ring

/-- The part along `γ⁰` is what keeps the weighted step from commuting with the step without weights. -/
theorem chain_commutator (a c : ℝ) : chain a c * gAr - gAr * chain a c = (c - a) • J := by
  rw [chain, gAr_lit]; ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- For every symmetric matrix on the hands. -/
theorem symm_commutator {C : Matrix (Fin 2) (Fin 2) ℝ} (h : C 1 0 = C 0 1) : C * gAr - gAr * C = (Real.sqrt 5 * ((gX * C).trace / 2)) • J := by
  have hs : Real.sqrt 5 * (Real.sqrt 5)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have e : Real.sqrt 5 * ((gX * C).trace / 2) = C 0 0 + C 0 1 - C 1 1 := by
    rw [gX_eq, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_fin_two, smul_eq_mul, mul_div_assoc, ← mul_assoc, hs]
    simp [Matrix.mul_apply, Fin.sum_univ_two, h]; ring
  rw [e, gAr_lit]; ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [J, h] <;> ring

/-! ## Weights that Frobenius keeps -/

/-- **What Frobenius keeps has no steps to the even waves.** -/
theorem kept_no_crossing {T : Matrix (Fin 15) (Fin 15) ℝ} (h : T * frobR = frobR * T) : crossing T = 0 := by
  have e : frobR * (T * plane) = -(T * plane) := by rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, frob_plane, Matrix.mul_neg]
  rw [crossing, evenPart, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, e, add_neg_cancel, smul_zero]

/-- What `evenPart` kills lies in the golden plane. -/
theorem odd_in_plane {V : Matrix (Fin 15) (Fin 2) ℝ} (h : evenPart * V = 0) : V = plane * ((1 / 2 : ℝ) • (planeᵀ * V)) := by
  have hf : ∀ i j, frobR i j = if frob167 i = j then 1 else 0 := fun i j => by
    simp only [frobR, frobZ, Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
    split_ifs <;> simp
  have hv : ∀ i k, V i k + V (frob167 i) k = 0 := fun i k => by
    have := congrFun (congrFun h i) k
    rw [evenPart, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply] at this
    simp only [hf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.zero_apply, smul_eq_mul] at this
    linarith
  have hp : ∀ (k : Fin 2) (c : Fin 2), (planeᵀ * V) c k = if c = 0 then V 4 k - V 6 k else V 7 k - V 8 k := fun k c => by
    rw [Matrix.mul_apply]
    fin_cases c <;> simp [Fin.sum_univ_succ, plane, goldenR, gold1, gold2] <;> ring
  have e4 : frob167 4 = 6 := by decide
  have e7 : frob167 7 = 8 := by decide
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.smul_apply, hp, hp]
  have h4 := hv 4 k; have h7 := hv 7 k
  rw [e4] at h4; rw [e7] at h7
  have q : ∀ i : Fin 15, (i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ frob167 i = i) ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide
  rcases q i with ⟨a, b, c, d, e⟩ | rfl | rfl | rfl | rfl
  · have h0 := hv i k; rw [e] at h0
    have z : V i k = 0 := by linarith
    have hz : ∀ k, plane i k = 0 := fun k => by
      fin_cases i <;> first
        | exact absurd rfl a
        | exact absurd rfl b
        | exact absurd rfl c
        | exact absurd rfl d
        | (fin_cases k <;> simp [plane, goldenR, gold1, gold2])
    rw [z, hz, hz]; ring
  all_goals simp [plane, goldenR, gold1, gold2]; linarith

/-- A weight on the bonds that does not mind the direction, nor Frobenius. -/
structure Kept (w : Fin 15 → Fin 15 → ℝ) : Prop where
  symm : ∀ i j, w i j = w j i
  frob : ∀ i j, w (frob167 i) (frob167 j) = w i j

theorem kept_frob {w : Fin 15 → Fin 15 → ℝ} (h : Kept w) : bond w * frobR = frobR * bond w := by
  have hf : ∀ i j, frobR i j = if frob167 i = j then 1 else 0 := fun i j => by
    simp only [frobR, frobZ, Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
    split_ifs <;> simp
  have hinv : ∀ i, frob167 (frob167 i) = i := by decide
  have hM : brandt167.submatrix frob167 frob167 = brandt167 := by decide +kernel
  have hB : ∀ i j, brandt167 (frob167 i) (frob167 j) = brandt167 i j := fun i j => congrFun (congrFun hM i) j
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (frob167 j)]
  · rw [hinv, if_pos rfl, mul_one, bond, Matrix.of_apply, Matrix.of_apply, ← hB i, ← h.frob i, hinv]
  · intro k _ hk
    rw [if_neg, mul_zero]
    intro e; exact hk (by rw [← e, hinv])
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **For such a weight the golden plane is closed**, and its step is the chain's. So `chain_energies` is exact on the 15 cells. -/
theorem kept_plane {w : Fin 15 → Fin 15 → ℝ} (h : Kept w) : crossing (bond w) = 0 ∧ bond w * plane = plane * chain (w 4 8) (w 7 8) := by
  have hc := kept_no_crossing (kept_frob h)
  refine ⟨hc, ?_⟩
  have e4 : frob167 4 = 6 := by decide
  have e8 : frob167 8 = 7 := by decide
  have h1 : w 6 7 = w 4 8 := by rw [← h.frob 4 8, e4, e8]
  have hs := seen_bond w
  rw [h.symm 8 4, h.symm 7 6, h.symm 8 7, h1] at hs
  have h2 := odd_in_plane hc
  rw [h2, ← Matrix.mul_assoc planeᵀ, show (1 / 2 : ℝ) • (planeᵀ * bond w * plane) = seen (bond w) from rfl, hs, chain]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem kept_mass {w : Fin 15 → Fin 15 → ℝ} (h : Kept w) : massShare (bond w) = (w 7 8 - w 4 8) / Real.sqrt 5 := by
  have e4 : frob167 4 = 6 := by decide
  have e8 : frob167 8 = 7 := by decide
  have h1 : w 6 7 = w 4 8 := by rw [← h.frob 4 8, e4, e8]
  rw [mass_of_bonds, h.symm 8 4, h.symm 7 6, h.symm 8 7, h1]; congr 1; ring

/-- **With the motion on the 15 cells.** The motion with the momentum `p` acts on the golden plane; the weighted step and it together keep the plane, and there they are `−pZ` and the chain. So `chain_energies` are energies on the 15 cells. -/
theorem kept_motion {w : Fin 15 → Fin 15 → ℝ} (h : Kept w) (p : ℝ) :
    (bond w - (p / 2) • (plane * gZ * planeᵀ)) * plane = plane * (-p • gZ + chain (w 4 8) (w 7 8)) := by
  rw [Matrix.sub_mul, (kept_plane h).2, Matrix.smul_mul, Matrix.mul_assoc (plane * gZ), plane_gram, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.mul_add, Matrix.mul_smul, div_mul_cancel₀ _ (two_ne_zero), neg_smul]
  abel

/-- **The weighted step has hands of its own**, and for them there is no mass: without its constant it squares to a number, for every `a` and `c`. The mass is the angle between these hands and those of the motion. -/
theorem own_hands (a c : ℝ) : (chain a c + (c / 2) • 1) * (chain a c + (c / 2) • 1) = (a ^ 2 + (c / 2) ^ 2) • 1 := by
  rw [chain]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **The mass as an angle.** Without its constant the weighted step is `r(cos ϑ Z + sin ϑ X)`, `r = √(a² + c²/4)`: `ϑ` is the angle from the hands `Z` to its own (twice the angle by which the waves turn, `clock_turns_Z`), and the part along `γ⁰` is `r sin ϑ`. -/
theorem mass_is_angle (a c : ℝ) : ∃ ϑ : ℝ, chain a c = (-(c / 2)) • 1 + Real.sqrt (a ^ 2 + (c / 2) ^ 2) • (Real.cos ϑ • gZ + Real.sin ϑ • gX) ∧
    (c - a) / Real.sqrt 5 = Real.sqrt (a ^ 2 + (c / 2) ^ 2) * Real.sin ϑ := by
  have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  set z : ℂ := ⟨(4 * a + c) / 2 * (Real.sqrt 5)⁻¹, (c - a) * (Real.sqrt 5)⁻¹⟩ with hz
  have hn : ‖z‖ = Real.sqrt (a ^ 2 + (c / 2) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1
    show ((4 * a + c) / 2 * (Real.sqrt 5)⁻¹) ^ 2 + ((c - a) * (Real.sqrt 5)⁻¹) ^ 2 = _
    linear_combination (5 * a ^ 2 + 5 / 4 * c ^ 2) * s5
  have h1 : Real.sqrt (a ^ 2 + (c / 2) ^ 2) * Real.cos z.arg = (4 * a + c) / 2 * (Real.sqrt 5)⁻¹ := by rw [← hn, Complex.norm_mul_cos_arg]
  have h2 : Real.sqrt (a ^ 2 + (c / 2) ^ 2) * Real.sin z.arg = (c - a) * (Real.sqrt 5)⁻¹ := by rw [← hn, Complex.norm_mul_sin_arg]
  refine ⟨z.arg, ?_, by rw [h2, div_eq_mul_inv]⟩
  rw [chain_split, smul_add, smul_smul, smul_smul, h1, h2, add_assoc]

/-- What commutes with the step at 2 is `a + bZ` on the plane (`hecke_plane`); the weighted step is of that form only if the bonds are equal. -/
theorem same_hands_iff (a c : ℝ) : chain a c * gZ = gZ * chain a c ↔ a = c := by
  have h5 : (Real.sqrt 5)⁻¹ ≠ 0 := by positivity
  have e : chain a c * gZ - gZ * chain a c = (2 * (c - a) * (Real.sqrt 5)⁻¹) • J := by
    rw [chain, gZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [← sub_eq_zero, e]
  constructor
  · intro h
    have := congrFun (congrFun h 1) 0
    simp [J, h5] at this; linarith
  · rintro rfl; simp

/-- **When the middle bond is gone** the step of the golden plane is `a(2γ⁵ − γ⁰)/√5`. Its square is `a²`, and the mass in it is `a/√5`. -/
theorem middle_gone (a : ℝ) : chain a 0 = (a * (Real.sqrt 5)⁻¹) • ((2 : ℝ) • gZ - gX) ∧ chain a 0 * chain a 0 = a ^ 2 • 1 := by
  constructor
  · rw [chain_split]; module
  · rw [chain]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ## The colours of chapter 7 -/

/-- A field that has the value `x` on the cells 4, 7 and `z` on 6, 8, as the thesis's §7.7.1b has red and blue there: Frobenius exchanges the two. The plane sees nothing of it, whatever the weights. -/
theorem core_share {u : Fin 15 → ℝ} {x z : ℝ} (h4 : u 4 = x) (h6 : u 6 = z) (h7 : u 7 = x) (h8 : u 8 = z) : massShare (meanHop u) = 0 := by
  rw [share_mean, mass_of_field, h4, h6, h7, h8, sub_self, zero_div]

def coreZ : Matrix (Fin 15) (Fin 2) ℤ := pairStep + pairZ * goldBlock

theorem core_crossing {u : Fin 15 → ℝ} {x z : ℝ} (h4 : u 4 = x) (h6 : u 6 = z) (h7 : u 7 = x) (h8 : u 8 = z) : crossing (meanHop u) = ((x - z) / 4) • coreZ.map (Int.castRingHom ℝ) := by
  have he : evenPair = pairZ.map (Int.castRingHom ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [evenPair, pairZ]
  have hb : brandt167 * pairZ = pairStep := by decide +kernel
  have hd : diagonal ![(x - z) / 2, (x - z) / 2] = ((x - z) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hm : coreZ.map (Int.castRingHom ℝ) = pairStep.map (Int.castRingHom ℝ) + pairZ.map (Int.castRingHom ℝ) * gAr := by
    rw [coreZ, gAr, ← Matrix.map_mul]; ext i j; simp
  rw [crossing_mean, crossing_landing, crossing_leaving, h4, h6, h7, h8, hd, he, flipR, ← Matrix.map_mul, hb, hm, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, Matrix.smul_mul,
    smul_smul, smul_smul, smul_add]
  congr 2 <;> ring

/-- **There all of the mass comes by the even waves**: for weights near 1 it is `−(16637/4809476)(x − z)²/√5` where the hands meet, with the even waves stepping by `B₂`. -/
theorem core_mass {u : Fin 15 → ℝ} {x z : ℝ} (h4 : u 4 = x) (h6 : u 6 = z) (h7 : u 7 = x) (h8 : u 8 = z) :
    (gX * detour u meetR).trace / 2 = -(16637 / 4809476 * (x - z) ^ 2 / Real.sqrt 5) := by
  have hq : coreZᵀ * meetZ * coreZ = !![-2881400, -5930080; -5930080, -9144220] := by decide +kernel
  have h : detour u meetR = (-((x - z) ^ 2 / 96189520)) • !![-2881400, -5930080; -5930080, -9144220] := by
    rw [detour, core_crossing h4 h6 h7 h8, meetR, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hq]
    simp only [smul_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [h, gX_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp; field_simp; ring

/-- No colouring of the network in which neighbours differ is kept by Frobenius: 7 and 8 are neighbours (thesis §7.7.1b). -/
theorem no_kept_colouring {κ : Type*} {col : Fin 15 → κ} (h : ∀ i j, i ≠ j → brandt167 i j ≠ 0 → col i ≠ col j) : col (frob167 7) ≠ col 7 := by
  have e : frob167 7 = 8 := by decide
  rw [e]; exact h 8 7 (by decide) (by decide)

end RH.ThesisDirac
