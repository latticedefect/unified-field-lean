import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonCube.CubeOrbit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardResidual

set_option autoImplicit false

open StatementsV3 R35.Ward R35.Spokes

noncomputable section
namespace R35.Cube

variable {L n : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

def project (g : Ω) (F : C(Ω, ℝ)) : C(Ω, ℝ) := ⟨P β g F, P_cont β g F.continuous⟩

def solve (g : Ω) (F : C(Ω, ℝ)) : C(Ω, ℝ) := ⟨phi β g F, phi_cont β g F.continuous⟩

theorem split (g : Ω) (F : C(Ω, ℝ)) (hg : g ^ 3 = 1) :
    E β (fun U => F U ^ 2) =
      E β (fun U => K β g (solve β g F) U ^ 2) + E β (fun U => project β g F U ^ 2) := by
  let p := project β g F
  let k := K β g (solve β g F)
  have hk : Continuous k := K_cont β g (solve β g F).continuous
  have hx : Continuous (fun U => p U * k U) := p.continuous.mul hk
  have hz : E β (fun U => p U * k U) = 0 :=
    ward_zero β g p.continuous (solve β g F).continuous (P_invariant β g F hg)
  have he (U : Ω) : F U ^ 2 =
      (k U ^ 2 + p U ^ 2) + (p U * k U + p U * k U) := by
    have h : k U = F U - p U := orbit_K β g F hg U
    rw [h]
    ring
  have h1 : Continuous (fun U => k U ^ 2) := hk.pow 2
  have h2 : Continuous (fun U => p U ^ 2) := p.continuous.pow 2
  have h3 : Continuous (fun U => k U ^ 2 + p U ^ 2) := h1.add h2
  have h4 : Continuous (fun U => p U * k U + p U * k U) := hx.add hx
  rw [funext he, expect_add β h3 h4, expect_add β h1 h2, expect_add β hx hx, hz,
    add_zero, add_zero]

/-- Each rotation acts on the preceding residual. The rotations may
overlap and the order matters. -/
def residual : {m : ℕ} → (Fin m → Ω) → C(Ω, ℝ) → C(Ω, ℝ)
  | 0, _, F => F
  | _ + 1, g, F => residual (fun i => g i.succ) (project β (g 0) F)

def trials : {m : ℕ} → (Fin m → Ω) → C(Ω, ℝ) → Fin m → C(Ω, ℝ)
  | 0, _, _ => Fin.elim0
  | _ + 1, g, F => Fin.cons (solve β (g 0) F)
      (trials (fun i => g i.succ) (project β (g 0) F))

theorem current_residual (g : Fin n → Ω) (F : C(Ω, ℝ)) (hg : ∀ i, g i ^ 3 = 1) (U : Ω) :
    F U - current β g (trials β g F) U = residual β g F U := by
  induction n generalizing F with
  | zero => simp [current, residual]
  | succ n ih =>
    have ht := ih (fun i => g i.succ) (project β (g 0) F) (fun i => hg i.succ)
    rw [residual, ← ht]
    unfold current
    rw [Fin.sum_univ_succ]
    simp only [trials, Fin.cons_zero, Fin.cons_succ]
    have he : K β (g 0) (solve β (g 0) F) U = F U - project β (g 0) F U :=
      orbit_K β (g 0) F (hg 0) U
    rw [he]
    ring

/-- Sum of squared components removed from successive residuals. -/
def paid (g : Fin n → Ω) (F : C(Ω, ℝ)) : ℝ :=
  ∑ i, E β (fun U => K β (g i) (trials β g F i) U ^ 2)

theorem telescope (g : Fin n → Ω) (F : C(Ω, ℝ)) (hg : ∀ i, g i ^ 3 = 1) :
    E β (fun U => F U ^ 2) = paid β g F + E β (fun U => residual β g F U ^ 2) := by
  induction n generalizing F with
  | zero => simp [residual, paid]
  | succ n ih =>
    have ht := ih (fun i => g i.succ) (project β (g 0) F) (fun i => hg i.succ)
    rw [split β (g 0) F (hg 0), ht, residual]
    unfold paid
    rw [Fin.sum_univ_succ (n := n)]
    simp only [trials, Fin.cons_zero, Fin.cons_succ, add_assoc]

/-- The full signed Gram gain agrees with the sum of stepwise energies,
without any claim of pairwise orthogonality between different steps. -/
theorem gain_paid (g : Fin n → Ω) (F : C(Ω, ℝ)) (hg : ∀ i, g i ^ 3 = 1) :
    gain β g (trials β g F) F = paid β g F := by
  rw [gain_residual β g _ F.continuous, telescope β g F hg]
  simp only [current_residual β g F hg, add_sub_cancel_right]

end R35.Cube
