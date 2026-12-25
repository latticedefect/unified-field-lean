import Vendor.Whole.Dec24.EisensteinTorus.RhoLattice
import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots
import Vendor.Whole.Nov18.JitterbugStates
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8ThetaModular
import Theorems.Thm_Thermo47_mem_A2shell

/-!
# `m² + mn + n²` in the packing, the colour and the torus: the hexagonal shells split by quark colour, and `E₄` from them

The form is defined three times, and no file named the packing's with either of the others:
* `Thermo47.Nhex` (`Definitions/Def_RH_Lattice_ThermoPacking.lean`): the hexagonal packing; its shells `A2shell n`, counted by
  the kernel for `n ≤ 13`.
* `RH.ColourGlue.quad` (`Vendor/Whole/Dec23/CubeGlue/TetracodeRoots.lean`): the norm of an `SU(3)` weight; the states of the
  quark and the antiquark are its vectors of norm `1`.
* `RH.EisensteinTorus.eisForm` (`Vendor/Whole/Dec24/EisensteinTorus/RhoLattice.lean`): the form of the torus at `ρ = e^{iπ/3}`.

**The same object**: `nhex_eq_quad`, `eisForm_eq_quad`, `chi3_eq` (all by `rfl`; `RH.ColourLattice.quad_eq_norm` already has the
norm of `ℤ[ω]` for the colour form). `A2shell_one_eq_states`: the six contacts of the hexagonal packing are the three quark and the
three antiquark states.

**Carried across**: `hex_card`: every shell has `6 Σ_{d ∣ n} χ₋₃(d)` points (`RH.JitterbugStates.Hex.r_eq`, read on `quad`); the
packing side had `n ≤ 13`.

**New, from both.**
* `quad_mod_three`: the norm modulo `3` is the square of the colour. So `shell_zero`, **`shell_quark`**: a shell with `3 ∣ n` has no
  colour, a shell with `n ≡ 1 (mod 3)` is half quark, half antiquark, `3 Σ_{d ∣ n} χ₋₃(d)` each; the quark's three states are `n = 1`.
* **`e8_colour_series`**: with `Θ₀`, `Θ₁` the counting series of the uncoloured and of the quark weights by norm, the vectors of `E₈`
  are counted by `Θ₀⁴ + 8 Θ₀ Θ₁³`: four copies of `A₂` glued by the nine words of the tetracode, now for every shell and not only for
  the 240 roots (`240 = 4 · 6 + 8 · 27`, `RH.ColourGlue`).
* **`sigma_three_colour`**: `240 σ₃(m)` is the coefficient of `q^{3m}` in `Θ₀⁴ + 8 Θ₀ Θ₁³`, whose own coefficients are divisor sums of
  `χ₋₃`: `E₄` written by the hexagonal lattice (the cubic theta identity of the Borweins, here from `E₈ = A₂⁴` glued).

**Used by name**: `pairing`, `pairing_spec`, `pairing_slot`, `norm_pairing`, `e8_glue`, `slots_mem`, `tetracode_weight`,
`card_tetracode`; `RH.E8Modular.e8Count_eq` (`#E₈` shell `= 240 σ₃`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

open Finset RH.ColourGlue RH.GluedGenus

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## The same object -/

theorem nhex_eq_quad : Thermo47.Nhex = quad := rfl

theorem eisForm_eq_quad : RH.EisensteinTorus.eisForm = quad := rfl

theorem chi3_eq : Thermo47.chi3 = RH.JitterbugStates.Hex.chi3 := rfl

/-- **The six contacts of the hexagonal packing are the quark and the antiquark states.** -/
theorem A2shell_one_eq_states : Thermo47.A2shell 1 = states 1 ∪ states 2 := by decide +kernel

/-! ## The shells by colour -/

/-- The colour of a weight. -/
def colour (z : ℤ × ℤ) : ZMod 3 := ((z.1 - z.2 : ℤ) : ZMod 3)

/-- **The norm modulo three is the square of the colour.** -/
theorem quad_mod_three (z : ℤ × ℤ) : ((quad z : ℤ) : ZMod 3) = colour z ^ 2 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  unfold quad colour
  push_cast
  linear_combination ((z.1 : ZMod 3) * z.2) * h3

theorem quad_bound {z : ℤ × ℤ} {n : ℕ} (h : quad z = n) : (-(2 * n : ℤ) ≤ z.1 ∧ z.1 ≤ 2 * n) ∧ (-(2 * n : ℤ) ≤ z.2 ∧ z.2 ≤ 2 * n) := by
  obtain ⟨a, b⟩ := z
  unfold quad at h
  simp only at h ⊢
  have ha : a ^ 2 ≤ (2 * n) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · push_cast at h ⊢; nlinarith [sq_nonneg (a + 2 * b), sq_nonneg a]
    · have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg (a + 2 * b), sq_nonneg a]
  have hb : b ^ 2 ≤ (2 * n) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · push_cast at h ⊢; nlinarith [sq_nonneg (b + 2 * a), sq_nonneg b]
    · have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg (b + 2 * a), sq_nonneg b]
  exact ⟨abs_le.1 (abs_le_of_sq_le_sq ha (by positivity)), abs_le.1 (abs_le_of_sq_le_sq hb (by positivity))⟩

/-- The weights of norm `n` and colour `a`. -/
def shell (a : ZMod 3) (n : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(2 * n : ℤ)) (2 * n) ×ˢ Icc (-(2 * n : ℤ)) (2 * n)).filter fun z => quad z = n ∧ colour z = a

theorem mem_shell {a : ZMod 3} {n : ℕ} {z : ℤ × ℤ} : z ∈ shell a n ↔ quad z = n ∧ colour z = a := by
  unfold shell
  rw [mem_filter, mem_product, mem_Icc, mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨quad_bound h.1, h⟩⟩

/-- The whole shell: the hexagonal lattice points of norm `n`. -/
def hex (n : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(2 * n : ℤ)) (2 * n) ×ˢ Icc (-(2 * n : ℤ)) (2 * n)).filter fun z => quad z = n

theorem mem_hex {n : ℕ} {z : ℤ × ℤ} : z ∈ hex n ↔ quad z = n := by
  unfold hex
  rw [mem_filter, mem_product, mem_Icc, mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨quad_bound h, h⟩⟩

/-- **Every hexagonal shell has `6 Σ_{d ∣ n} χ₋₃(d)` points.** -/
theorem hex_card {n : ℕ} (hn : 0 < n) : ((hex n).card : ℤ) = 6 * ∑ d ∈ n.divisors, Thermo47.chi3 d := by
  have h : (hex n).card = RH.JitterbugStates.Hex.r n := by
    unfold RH.JitterbugStates.Hex.r
    refine card_bij (fun z _ => (⟨z.1, -z.2⟩ : RH.JitterbugStates.Hex.EZ)) (fun z hz => ?_) (fun z _ w _ e => ?_) fun w hw => ?_
    · rw [RH.JitterbugStates.Hex.mem_S, RH.JitterbugStates.Hex.EZ.norm_mk, ← mem_hex.1 hz, quad]; ring
    · have e1 := congrArg RH.JitterbugStates.Hex.EZ.re e
      have e2 := congrArg RH.JitterbugStates.Hex.EZ.im e
      simp only at e1 e2
      exact Prod.ext e1 (by linarith)
    · refine ⟨(w.re, -w.im), mem_hex.2 ?_, by ext <;> simp⟩
      have := RH.JitterbugStates.Hex.mem_S.1 hw
      rw [← this, quad, RH.JitterbugStates.Hex.EZ.norm]; ring
  rw [h, RH.JitterbugStates.Hex.r_eq n hn, chi3_eq]

/-- For `n ≤ 13` these are the packing's shells. -/
theorem A2shell_eq_hex {n : ℕ} (hn : n ≤ 13) : Thermo47.A2shell n = hex n := by
  ext z
  rw [Thermo47.mem_A2shell n (by exact_mod_cast hn), mem_hex, nhex_eq_quad]

theorem shell_eq_empty {a : ZMod 3} {n : ℕ} (h : (n : ZMod 3) ≠ a ^ 2) : shell a n = ∅ :=
  eq_empty_of_forall_notMem fun z hz => h <| by
    obtain ⟨h1, h2⟩ := mem_shell.1 hz
    have := quad_mod_three z
    rw [h1, h2] at this
    exact_mod_cast this

/-- **A shell of norm divisible by three has no colour.** -/
theorem shell_zero {n : ℕ} (h3 : 3 ∣ n) : shell 0 n = hex n := by
  ext z
  rw [mem_shell, mem_hex]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have h1 := quad_mod_three z
  rw [h, Int.cast_natCast, (ZMod.natCast_eq_zero_iff n 3).2 h3] at h1
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h1.symm

theorem quad_neg (z : ℤ × ℤ) : quad (-z) = quad z := by simp only [quad, Prod.fst_neg, Prod.snd_neg]; ring

theorem colour_neg (z : ℤ × ℤ) : colour (-z) = -colour z := by
  simp only [colour, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

/-- **Quarks and antiquarks have the same shells**, by `z ↦ −z`. -/
theorem shell_neg (a : ZMod 3) (n : ℕ) : (shell (-a) n).card = (shell a n).card := by
  refine card_bij (fun z _ => -z) (fun z hz => ?_) (fun z _ w _ e => neg_injective e) fun w hw => ⟨-w, ?_, neg_neg w⟩
  · obtain ⟨h1, h2⟩ := mem_shell.1 hz
    exact mem_shell.2 ⟨by rw [quad_neg, h1], by rw [colour_neg, h2, neg_neg]⟩
  · obtain ⟨h1, h2⟩ := mem_shell.1 hw
    exact mem_shell.2 ⟨by rw [quad_neg, h1], by rw [colour_neg, h2]⟩

/-- **A shell of norm `n ≡ 1 (mod 3)` is half quark, half antiquark**: `3 Σ_{d ∣ n} χ₋₃(d)` weights of each. -/
theorem shell_quark {n : ℕ} (h : n % 3 = 1) :
    ((shell 1 n).card : ℤ) = 3 * ∑ d ∈ n.divisors, Thermo47.chi3 d ∧
      ((shell 2 n).card : ℤ) = 3 * ∑ d ∈ n.divisors, Thermo47.chi3 d := by
  have h12 : (shell 2 n).card = (shell 1 n).card := shell_neg 1 n
  have hu : hex n = shell 1 n ∪ shell 2 n := by
    ext z
    rw [mem_union, mem_shell, mem_shell, mem_hex]
    refine ⟨fun hz => ?_, fun hz => hz.elim (·.1) (·.1)⟩
    have h1 := quad_mod_three z
    have hn : (n : ZMod 3) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' n 1 3).2 (by omega)
      simpa using this
    rw [hz, Int.cast_natCast, hn] at h1
    have key : ∀ c : ZMod 3, 1 = c ^ 2 → c = 1 ∨ c = 2 := by decide
    exact (key _ h1).imp (⟨hz, ·⟩) (⟨hz, ·⟩)
  have hd : Disjoint (shell 1 n) (shell 2 n) := disjoint_left.2 fun z h1 h2 => by
    have := (mem_shell.1 h1).2.symm.trans (mem_shell.1 h2).2
    exact absurd this (by decide)
  have hc := hex_card (n := n) (by omega)
  rw [hu, card_union_of_disjoint hd, h12] at hc
  push_cast at hc
  rw [h12]
  constructor <;> linarith

/-- The quark's three states are the shell `n = 1`. -/
theorem shell_one_eq_states : shell 1 1 = states 1 ∧ shell 2 1 = states 2 := by decide +kernel

/-! ## `E₈` from four hexagonal lattices -/

/-- The counting series of the weights of colour `a`, by norm. -/
def Th (a : ZMod 3) : PowerSeries ℤ := PowerSeries.mk fun n => ((shell a n).card : ℤ)

theorem Th_two : Th 2 = Th 1 := by
  ext n; simp only [Th, PowerSeries.coeff_mk]; exact_mod_cast shell_neg 1 n

/-- The nine words of the tetracode. -/
def words : Finset (Fin 4 → ZMod 3) := univ.filter fun w => w ∈ tetracode

/-- Four weights whose colours are a word of the tetracode, of total norm `n`. -/
def glued (n : ℕ) : Finset (Fin 4 → ℤ × ℤ) :=
  words.biUnion fun w => (finsuppAntidiag univ n).biUnion fun l => Fintype.piFinset fun i => shell (w i) (l i)

theorem mem_glued {n : ℕ} {d : Fin 4 → ℤ × ℤ} :
    d ∈ glued n ↔ (fun i => colour (d i)) ∈ tetracode ∧ ∑ i, quad (d i) = n := by
  simp only [glued, words, mem_biUnion, mem_filter, mem_univ, true_and, mem_finsuppAntidiag, Fintype.mem_piFinset, mem_shell]
  constructor
  · rintro ⟨w, hw, l, ⟨hl, -⟩, hd⟩
    refine ⟨by rwa [funext fun i => (hd i).2], ?_⟩
    rw [sum_congr rfl fun i _ => (hd i).1, ← Nat.cast_sum]
    exact_mod_cast hl
  · rintro ⟨hw, hs⟩
    have hq : ∀ i, ((quad (d i)).toNat : ℤ) = quad (d i) := fun i => Int.toNat_of_nonneg (quad_nonneg _)
    refine ⟨_, hw, Finsupp.equivFunOnFinite.symm fun i => (quad (d i)).toNat, ⟨?_, subset_univ _⟩, fun i => ⟨?_, rfl⟩⟩
    · have : ((∑ i, (quad (d i)).toNat : ℕ) : ℤ) = n := by push_cast; rw [sum_congr rfl fun i _ => hq i, hs]
      simpa using (by exact_mod_cast this : ∑ i, (quad (d i)).toNat = n)
    · simp [hq i]

theorem card_glued (n : ℕ) : ((glued n).card : ℤ) = PowerSeries.coeff n (∑ w ∈ words, ∏ i, Th (w i)) := by
  rw [glued, card_biUnion, map_sum]
  · push_cast
    refine sum_congr rfl fun w _ => ?_
    rw [PowerSeries.coeff_prod, card_biUnion]
    · push_cast
      refine sum_congr rfl fun l _ => ?_
      rw [Fintype.card_piFinset]
      push_cast
      exact prod_congr rfl fun i _ => by rw [Th, PowerSeries.coeff_mk]
    · intro l _ l' _ hne
      refine disjoint_left.2 fun d h1 h2 => hne (Finsupp.ext fun i => ?_)
      have e1 := (mem_shell.1 (Fintype.mem_piFinset.1 h1 i)).1
      have e2 := (mem_shell.1 (Fintype.mem_piFinset.1 h2 i)).1
      exact_mod_cast e1.symm.trans e2
  · intro w _ w' _ hne
    refine disjoint_left.2 fun d h1 h2 => hne (funext fun i => ?_)
    obtain ⟨l, -, h1⟩ := mem_biUnion.1 h1
    obtain ⟨l', -, h2⟩ := mem_biUnion.1 h2
    exact (mem_shell.1 (Fintype.mem_piFinset.1 h1 i)).2.symm.trans (mem_shell.1 (Fintype.mem_piFinset.1 h2 i)).2

/-- The nine words give `Θ₀⁴ + 8 Θ₀ Θ₁³`. -/
theorem sum_words : ∑ w ∈ words, ∏ i, Th (w i) = Th 0 ^ 4 + 8 * Th 0 * Th 1 ^ 3 := by
  have h0 : (0 : Fin 4 → ZMod 3) ∈ words := mem_filter.2 ⟨mem_univ _, tetracode.zero_mem⟩
  have hT : (words.erase 0).card = 8 := by rw [card_erase_of_mem h0, show words.card = 9 from card_tetracode]
  have hw : ∀ w ∈ words.erase 0, ∏ i, Th (w i) = Th 0 * Th 1 ^ 3 := by
    intro w hw
    have hne := ne_of_mem_erase hw
    have hc := tetracode_weight (mem_filter.1 (mem_of_mem_erase hw)).2 hne
    have key : ∀ a : ZMod 3, Th a = if a ≠ 0 then Th 1 else Th 0 := by
      intro a
      have : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases this a with rfl | rfl | rfl
      · simp
      · rw [if_pos (by decide)]
      · rw [if_pos (by decide), Th_two]
    have hc' : (univ.filter fun i => ¬ w i ≠ 0).card = 1 := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (fun i => w i ≠ 0)
      rw [hc, card_univ, Fintype.card_fin] at this; omega
    rw [prod_congr rfl fun i _ => key (w i), prod_ite, prod_const, prod_const, hc, hc', pow_one, mul_comm]
  rw [← add_sum_erase _ _ h0, sum_congr rfl hw, sum_const, hT]
  simp only [Pi.zero_apply, prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- `pairing` is one to one on `E₈` (from the proof of `RH.ColourGlue.roots_states`). -/
theorem pairing_inj {x y : Fin 8 → ℤ} (hE : InE8Dbl x) (hE' : InE8Dbl y) (hxy : pairing x = pairing y) : x = y := by
  have hp : ∀ i a, ∑ k, x k * colourRoot i a k = ∑ k, y k * colourRoot i a k := fun i a => by
    have e1 := pairing_spec hE i
    have e2 := pairing_spec hE' i
    rw [congrFun hxy i] at e1
    fin_cases a
    · exact e1.1.trans e2.1.symm
    · exact e1.2.trans e2.2.symm
  have e00 := hp 0 0; have e01 := hp 0 1; have e10 := hp 1 0; have e11 := hp 1 1
  have e20 := hp 2 0; have e21 := hp 2 1; have e30 := hp 3 0; have e31 := hp 3 1
  simp [colourRoot, Fin.sum_univ_eight] at e00 e01 e10 e11 e20 e21 e30 e31
  funext k
  fin_cases k <;> simp <;> omega

/-- **`E₈` is four hexagonal lattices glued by the tetracode**: `pairing` is a bijection from `E₈` onto the quadruples of weights
whose colours are a word. -/
theorem exists_pairing {d : Fin 4 → ℤ × ℤ} (hw : (fun i => colour (d i)) ∈ tetracode) : ∃ x, InE8Dbl x ∧ pairing x = d := by
  let y : Fin 8 → ℚ := fun k => ∑ i, ((2 * (d i).1 + (d i).2 : ℚ) / 3 * colourRoot i 0 k + ((d i).1 + 2 * (d i).2 : ℚ) / 3 * colourRoot i 1 k)
  have hy : ∀ i a, ∑ k, y k * colourRoot i a k = 4 * (((![(d i).1, (d i).2] : Fin 2 → ℤ) a : ℤ) : ℚ) := fun i a => by
    simp only [y, Fin.sum_univ_eight, Fin.sum_univ_four]
    fin_cases i <;> fin_cases a <;> simp [colourRoot] <;> ring
  obtain ⟨x, hE, hx⟩ := (e8_glue y).2 ⟨fun i => ![(d i).1, (d i).2], hy, hw⟩
  refine ⟨x, hE, funext fun i => ?_⟩
  have h1 := pairing_spec hE i
  have h2 := hy i 0
  have h4 := hy i 1
  simp only [← hx] at h2 h4
  have h5 : ∑ k, x k * colourRoot i 0 k = 4 * (d i).1 := by exact_mod_cast h2
  have h6 : ∑ k, x k * colourRoot i 1 k = 4 * (d i).2 := by exact_mod_cast h4
  exact Prod.ext (by linarith [h1.1]) (by linarith [h1.2])

/-- **The vectors of `E₈` of norm `2m` are the glued quadruples of total norm `3m`.** -/
theorem e8Count_eq_glued (m : ℕ) : RH.Thesis.PackingE8.e8Count m = (glued (3 * m)).card := by
  rw [RH.Thesis.PackingE8.e8Count, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun x _ => pairing x) (fun x hx => ?_) (fun x y hx hy e => pairing_inj hx.1 hy.1 e) fun d hd => ?_
  · obtain ⟨hE, hn⟩ := hx
    refine mem_coe.2 (mem_glued.2 ⟨?_, ?_⟩)
    · have : (fun i => colour (pairing x i)) = fun i => slot i x := funext fun i => pairing_slot hE i
      rw [this]; exact slots_mem x
    · have h := norm_pairing hE
      rw [hn] at h
      push_cast; linarith
  · obtain ⟨h1, h2⟩ := mem_glued.1 (mem_coe.1 hd)
    obtain ⟨x, hE, hx⟩ := exists_pairing h1
    refine ⟨x, ⟨hE, ?_⟩, hx⟩
    have h := norm_pairing hE
    rw [hx, h2] at h
    push_cast at h; linarith

theorem word_sq : ∀ w ∈ words, ∑ i, w i ^ 2 = 0 := by decide +kernel

/-- **The theta series of `E₈` in the colour series**: `Θ₀⁴ + 8 Θ₀ Θ₁³` counts the vectors of `E₈` of norm `2m` at `q^{3m}`, and has
no other term. -/
theorem e8_colour_series :
    Th 0 ^ 4 + 8 * Th 0 * Th 1 ^ 3 =
      PowerSeries.mk fun n => if 3 ∣ n then (RH.Thesis.PackingE8.e8Count (n / 3) : ℤ) else 0 := by
  ext n
  rw [← sum_words, ← card_glued, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [e8Count_eq_glued, Nat.mul_div_cancel' h]
  · rw [Nat.cast_eq_zero, card_eq_zero]
    refine eq_empty_of_forall_notMem fun d hd => h ?_
    obtain ⟨h1, h2⟩ := mem_glued.1 hd
    have h3 := word_sq _ (mem_filter.2 ⟨mem_univ _, h1⟩)
    simp only [← quad_mod_three] at h3
    rw [← Int.cast_sum, h2, Int.cast_natCast] at h3
    exact (ZMod.natCast_eq_zero_iff n 3).1 h3

/-- **`240 σ₃(m)` by colour**: for `m ≥ 1` it is the coefficient of `q^{3m}` in `Θ₀⁴ + 8 Θ₀ Θ₁³`. -/
theorem sigma_three_colour {m : ℕ} (hm : m ≠ 0) :
    (240 * ArithmeticFunction.sigma 3 m : ℤ) = PowerSeries.coeff (3 * m) (Th 0 ^ 4 + 8 * Th 0 * Th 1 ^ 3) := by
  rw [e8_colour_series, PowerSeries.coeff_mk, if_pos (dvd_mul_right 3 m), Nat.mul_div_cancel_left m (by norm_num),
    RH.E8Modular.e8Count_eq m hm]
  push_cast; ring

/-- **The coefficients of the two colour series**: divisor sums of `χ₋₃`, at the norms their colour allows. -/
theorem Th_coeff {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (Th 0) = (if n % 3 = 0 then 6 * ∑ d ∈ n.divisors, Thermo47.chi3 d else 0) ∧
      PowerSeries.coeff n (Th 1) = (if n % 3 = 1 then 3 * ∑ d ∈ n.divisors, Thermo47.chi3 d else 0) := by
  have hmod : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by rw [ZMod.natCast_mod]
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  simp only [Th, PowerSeries.coeff_mk]
  constructor
  · split_ifs with h
    · rw [shell_zero (Nat.dvd_of_mod_eq_zero h), hex_card hn]
    · rw [shell_eq_empty, card_empty, Nat.cast_zero]
      rcases h3 with e | e | e
      · exact absurd e h
      all_goals rw [hmod, e]; decide
  · split_ifs with h
    · exact (shell_quark h).1
    · rw [shell_eq_empty, card_empty, Nat.cast_zero]
      rcases h3 with e | e | e
      · rw [hmod, e]; decide
      · exact absurd e h
      · rw [hmod, e]; decide

end RH.TwinObjects

#print axioms RH.TwinObjects.nhex_eq_quad
#print axioms RH.TwinObjects.A2shell_one_eq_states
#print axioms RH.TwinObjects.hex_card
#print axioms RH.TwinObjects.A2shell_eq_hex
#print axioms RH.TwinObjects.shell_quark
#print axioms RH.TwinObjects.e8Count_eq_glued
#print axioms RH.TwinObjects.e8_colour_series
#print axioms RH.TwinObjects.sigma_three_colour
#print axioms RH.TwinObjects.Th_coeff
