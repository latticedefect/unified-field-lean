import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.General

/-!
# Dirac's operator in any metric

Tom, 2026-12-26: "Set up Dirac's equation in curved Kerr and separate it using Z".

A frame is four vector fields `E A` with constant inner products `η` in the metric, real or complex (a null frame has two complex vectors). `spinOmega g E A B C = g(∇_{E_A} E_B, E_C)`, with the
tree's Christoffel symbols, is the turning of the frame. For constant matrices `γ` with Clifford's relations, the derivative of a spinor along `E A` is
`E_A Ψ − ¼ ∑ ω_{A B C} γ^B γ^C Ψ` (`spinDer`), and Dirac's operator is `∑ γ^A` times it (`dirac`).

**`gamma_parallel`**: this is the derivative for which the gamma matrices stand still: `[Γ_A, γ_B] = ∑ ω_{A B C} γ^C`. It fixes the sign and the factor `¼`, so `dirac` is Dirac's operator and not a definition of ours.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix RH.GravityLaw RH.GravityLaw.KerrGeodesic

/-- A frame: four vector fields with complex components. -/
abbrev Frame := Fin 4 → Coord 4 → Fin 4 → ℂ

/-- The inner product of two complex vectors in the metric. -/
def ip (g : MetricField 4) (p : Coord 4) (v w : Fin 4 → ℂ) : ℂ := ∑ k, ∑ l, v k * (g p k l : ℂ) * w l

/-- The covariant derivative of the vector field `W` along `v`. -/
def covVec (g : MetricField 4) (W : Coord 4 → Fin 4 → ℂ) (v : Fin 4 → ℂ) (p : Coord 4) (k : Fin 4) : ℂ :=
  ∑ m, v m * (coordPartial m (fun q => W q k) p + ∑ j, (christoffel g k m j p : ℂ) * W p j)

/-- The turning of the frame: `ω_{A B C} = g(∇_{E_A} E_B, E_C)`. -/
def spinOmega (g : MetricField 4) (E : Frame) (A B C : Fin 4) (p : Coord 4) : ℂ := ip g p (covVec g (E B) (E A p) p) (E C p)

/-- The matrix of the spin connection along `E A`: `−¼ ∑ ω_{A B C} γ^B γ^C`. -/
def spinConn (g : MetricField 4) (E : Frame) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (A : Fin 4) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-(1 / 4) : ℂ) • ∑ B, ∑ C, spinOmega g E A B C p • (γ B * γ C)

/-- The derivative of a spinor along `E A`. -/
def spinDer (g : MetricField 4) (E : Frame) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (Ψ : Coord 4 → Fin 4 → ℂ) (A : Fin 4) (p : Coord 4) : Fin 4 → ℂ :=
  (fun s => ∑ m, E A p m * coordPartial m (fun q => Ψ q s) p) + spinConn g E γ A p *ᵥ Ψ p

/-- **Dirac's operator** of the metric `g`, in the frame `E`, `γ A` the gamma matrices with the index up. -/
def dirac (g : MetricField 4) (E : Frame) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (Ψ : Coord 4 → Fin 4 → ℂ) (p : Coord 4) : Fin 4 → ℂ :=
  ∑ A, γ A *ᵥ spinDer g E γ Ψ A p

/-- **The gamma matrices stand still.** With `γ^A γ_B + γ_B γ^A = 2 δ` and `ω` antisymmetric in the last two places, the commutator of the spin connection with `γ_B` is the turning of the frame. -/
theorem gamma_parallel {γ γl : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ A B, γ A * γl B + γl B * γ A = if A = B then 2 else 0) {ω : Fin 4 → Fin 4 → ℂ}
    (hω : ∀ B C, ω B C = -ω C B) (B : Fin 4) :
    ((-(1 / 4) : ℂ) • ∑ C, ∑ D, ω C D • (γ C * γ D)) * γl B - γl B * ((-(1 / 4) : ℂ) • ∑ C, ∑ D, ω C D • (γ C * γ D)) = ∑ C, ω B C • γ C := by
  have key : ∀ C D, γ C * γ D * γl B - γl B * (γ C * γ D) = (if D = B then (2 : ℂ) else 0) • γ C - (if C = B then (2 : ℂ) else 0) • γ D := fun C D => by
    have h1 := h D B
    have h2 := h C B
    have e : γ C * γ D * γl B - γl B * (γ C * γ D) = γ C * (γ D * γl B + γl B * γ D) - (γ C * γl B + γl B * γ C) * γ D := by noncomm_ring
    rw [e, h1, h2]
    split_ifs <;> simp [mul_two, two_mul, two_smul]
  have e1 : (∑ C, ∑ D, ω C D • (γ C * γ D)) * γl B - γl B * (∑ C, ∑ D, ω C D • (γ C * γ D)) =
      ∑ C, ∑ D, ω C D • (γ C * γ D * γl B - γl B * (γ C * γ D)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  have e2 : ∑ C, ∑ D, ω C D • (γ C * γ D * γl B - γl B * (γ C * γ D)) = (-4 : ℂ) • ∑ C, ω B C • γ C := by
    simp only [key, smul_sub, smul_smul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e3 : ∑ C, ∑ D, (if C = B then (ω C D * 2) • γ D else 0) = ∑ D, (ω B D * 2) • γ D := by
      rw [Finset.sum_comm]; simp
    rw [e3, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hω C B, ← sub_smul, smul_smul]
    congr 1; ring
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, e1, e2, smul_smul]
  norm_num

/-- Lowering the index: the turning of the frame from the partials of the metric, without the inverse metric. -/
theorem spinOmega_eq {g : MetricField 4} {E : Frame} {p : Coord 4} (hg : RegularAt g p) (A B C : Fin 4) : spinOmega g E A B C p =
    ∑ m, E A p m * (∑ k, ∑ l, coordPartial m (fun q => E B q k) p * (g p k l : ℂ) * E C p l + ∑ j, ∑ l,
      (((1 / 2 : ℝ) * (coordPartial m (fun q => g q j l) p + coordPartial j (fun q => g q m l) p - coordPartial l (fun q => g q m j) p) : ℝ) : ℂ) * E B p j * E C p l) := by
  have h1 : ∀ m j l, ∑ k, (christoffel g k m j p : ℂ) * (g p k l : ℂ) =
      (((1 / 2 : ℝ) * (coordPartial m (fun q => g q j l) p + coordPartial j (fun q => g q m l) p - coordPartial l (fun q => g q m j) p) : ℝ) : ℂ) := fun m j l => by
    rw [← lower_christoffel hg.det l m j, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hg.symm p).apply l k, Complex.ofReal_mul]; ring
  simp only [← h1, spinOmega, ip, covVec, Fin.sum_univ_four]
  ring

/-! ## The turning of a frame from the partials of the lowered frame (Koszul) -/

/-- A vector field with its index lowered. -/
def lowerV (g : MetricField 4) (W : Coord 4 → Fin 4 → ℂ) (q : Coord 4) (l : Fin 4) : ℂ := ∑ k, W q k * (g q k l : ℂ)

theorem hasFDerivAt_ofReal {f : Coord 4 → ℝ} {p : Coord 4} (hf : DifferentiableAt ℝ f p) (m : Fin 4) :
    DifferentiableAt ℝ (fun q => ((f q : ℝ) : ℂ)) p ∧ coordPartial m (fun q => ((f q : ℝ) : ℂ)) p = ((coordPartial m f p : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := f p)).comp p hf.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  unfold coordPartial
  rw [show (fun q => ((f q : ℝ) : ℂ)) = Complex.ofRealCLM ∘ f from rfl, h.fderiv]
  rfl

theorem coordPartial_mulC' {f h : Coord 4 → ℂ} {p : Coord 4} (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) (i : Fin 4) :
    coordPartial i (fun q => f q * h q) p = coordPartial i f p * h p + f p * coordPartial i h p := by
  simp [coordPartial, fderiv_fun_mul hf hh]
  ring

theorem coordPartial_sumC {f : Fin 4 → Coord 4 → ℂ} {p : Coord 4} (hf : ∀ k, DifferentiableAt ℝ (f k) p) (i : Fin 4) :
    coordPartial i (fun q => ∑ k, f k q) p = ∑ k, coordPartial i (f k) p := by
  unfold coordPartial
  rw [fderiv_fun_sum fun k _ => hf k]
  simp

/-- `∑ X^m ∂_m (Y♭)_l Z^l`. -/
def dw (g : MetricField 4) (E : Frame) (X Y Z : Fin 4) (p : Coord 4) : ℂ :=
  ∑ m, E X p m * ∑ l, coordPartial m (fun q => lowerV g (E Y) q l) p * E Z p l

/-- **Koszul's formula for a frame with constant inner products.** -/
theorem spinOmega_koszul {g : MetricField 4} {E : Frame} {p : Coord 4} (hg : RegularAt g p) (hE : ∀ A k, DifferentiableAt ℝ (fun q => E A q k) p)
    {η : Fin 4 → Fin 4 → ℂ} (hη : ∀ A B, ∀ᶠ q in nhds p, ∑ l, lowerV g (E A) q l * E B q l = η A B) (A B C : Fin 4) :
    spinOmega g E A B C p = 1 / 2 * (dw g E A B C p - dw g E A C B p + dw g E B A C p + dw g E B C A p - dw g E C A B p - dw g E C B A p) := by
  set G : Fin 4 → Fin 4 → Fin 4 → ℂ := fun m j l => ((coordPartial m (fun q => g q j l) p : ℝ) : ℂ) with hG
  have hGs : ∀ m j l, G m j l = G m l j := fun m j l => by
    simp only [hG]; congr 2; funext q; exact (hg.symm q).apply l j
  have hgs : ∀ j l, (g p j l : ℂ) = g p l j := fun j l => by rw [(hg.symm p).apply l j]
  -- the partials of a lowered vector
  have hw : ∀ Y m l, coordPartial m (fun q => lowerV g (E Y) q l) p = ∑ k, (coordPartial m (fun q => E Y q k) p * (g p k l : ℂ) + E Y p k * G m k l) := fun Y m l => by
    unfold lowerV
    rw [coordPartial_sumC fun k => (hE Y k).fun_mul (hasFDerivAt_ofReal (hg.diff k l) m).1]
    exact Finset.sum_congr rfl fun k _ => by rw [coordPartial_mulC' (hE Y k) (hasFDerivAt_ofReal (hg.diff k l) m).1, (hasFDerivAt_ofReal (hg.diff k l) m).2]
  have hwd : ∀ Y l, DifferentiableAt ℝ (fun q => lowerV g (E Y) q l) p := fun Y l => by
    unfold lowerV
    exact DifferentiableAt.fun_sum fun k _ => (hE Y k).fun_mul (hasFDerivAt_ofReal (hg.diff k l) 0).1
  let a : Fin 4 → Fin 4 → Fin 4 → ℂ := fun m Y Z => ∑ l, coordPartial m (fun q => lowerV g (E Y) q l) p * E Z p l
  let b : Fin 4 → Fin 4 → Fin 4 → ℂ := fun m Y Z => ∑ k, ∑ l, coordPartial m (fun q => E Y q k) p * (g p k l : ℂ) * E Z p l
  let c : Fin 4 → Fin 4 → Fin 4 → ℂ := fun m Y Z => ∑ j, ∑ l, G m j l * E Y p j * E Z p l
  have h1 : ∀ m Y Z, a m Y Z = b m Y Z + c m Y Z := fun m Y Z => by
    simp only [a, b, c, hw, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have h2 : ∀ m Y Z, a m Y Z + b m Z Y = 0 := fun m Y Z => by
    have e : coordPartial m (fun q => ∑ l, lowerV g (E Y) q l * E Z q l) p = 0 := by
      unfold coordPartial
      rw [Filter.EventuallyEq.fderiv_eq (hη Y Z)]; simp
    rw [coordPartial_sumC fun l => (hwd Y l).fun_mul (hE Z l)] at e
    rw [← e]
    simp only [coordPartial_mulC' (hwd Y _) (hE Z _), Finset.sum_add_distrib, a, b]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lowerV, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hgs l k]; ring
  have h3 : ∀ m Y Z, c m Y Z = c m Z Y := fun m Y Z => by
    simp only [c]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [hGs]; ring
  have h4 : ∀ m Y Z, c m Y Z = a m Y Z + a m Z Y := fun m Y Z => by linear_combination h3 m Y Z - h1 m Z Y - h2 m Y Z
  have h5 : spinOmega g E A B C p = ∑ m, E A p m * b m B C + 1 / 2 * (∑ m, E A p m * c m B C + ∑ m, E B p m * c m A C - ∑ m, E C p m * c m A B) := by
    rw [spinOmega_eq hg]
    have e1 : ∑ m, E B p m * c m A C = ∑ m, ∑ j, ∑ l, G j m l * E A p m * E B p j * E C p l := by
      simp only [c, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∑ m, E C p m * c m A B = ∑ m, ∑ j, ∑ l, G l m j * E A p m * E B p j * E C p l := by
      simp only [c, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2]
    simp only [b, c, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_add]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hG]
    push_cast
    ring
  have h6 : ∀ X Y Z, ∑ m, E X p m * c m Y Z = dw g E X Y Z p + dw g E X Z Y p := fun X Y Z => by
    simp only [h4, mul_add, Finset.sum_add_distrib]; rfl
  have h7 : ∑ m, E A p m * b m B C = -dw g E A C B p := by
    rw [dw, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      have := h2 m C B
      show E A p m * b m B C = -(E A p m * a m C B)
      linear_combination E A p m * this
  rw [h5, h6, h6, h6, h7]
  ring

end RH.DiracTwistor
