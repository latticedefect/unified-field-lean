module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M21443.lean`, readable `P/Framework/PrimePowerFiltrations/GoodRuleTowers/PrimePowerFiltrationSystem.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M91256  -- PORT: their `P.M91256`
public import AlpogeP05.P.M94873  -- PORT: their `P.M94873`
import AlpogeP05.P.M37308  -- PORT: their `P.M37308`
public import AlpogeZeros.PortShim  -- PORT: names of their pin missing at ours (Ports/AlpogeZeros/AlpogeZeros/PortShim.lean, imported, not copied)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)
open scoped NNReal
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

structure w911996 (D : v873289 W) where
  Z : (ℝ → ℝ≥0) → ∀ j, w583508 W j
  w868376 : 7 ≤ p
  zero : ∀ γ E, w727035 p γ → w369767 E → Z γ 0 E = 0
  w228972 : ∀ γ j, w727035 p γ → w762319 (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, w727035 p γ → w369767 E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), w727035 p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    w695525.w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  w305471 : ∀ γ j E, w727035 p γ → w369767 E → w623087 (w532075 W j E) (Z γ j E) (w901719 D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, w727035 p γ → w727035 p γ' → j ≤ n → j' ≤ n → w369767 E →
    w530770 ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * w025060 p γ γ'
  mass : ∀ γ j E, w727035 p γ → w369767 E → w530770 (w851296 W E) (Z γ j E) = j * w254600 p γ
  link : ∀ η l, w080701.w478944 p η l → w247121 η l ⊆ v383305 p → ∀ (L : w057328 D η l) j E, w369767 E → Z (w609296 η l) j E = L.G j E

abbrev w911996.G {D : v873289 W} (S : w911996 D) (γ : ℝ → ℝ≥0) (n j : ℕ) : w583508 W n := (S.Z γ j).up n

variable [W.IsDense] {D : v873289 W}

theorem w187355 (D : v873289 W) (hp : 7 ≤ p) : Nonempty (w911996 D) := by
  classical
  let A := fun γ (h : w727035 p γ) => (w558297.w996550 D hp h).some
  let Z : (ℝ → ℝ≥0) → ∀ j, w583508 W j := fun γ => if h : w727035 p γ then (A γ h).Z else fun _ _ => 0
  have eq : ∀ {γ} (h : w727035 p γ), Z γ = (A γ h).Z := fun h => dite_eq_left h
  exact ⟨{
    Z := Z
    w868376 := hp
    zero γ E h hE := eq h ▸ (A γ h).v665726 hE
    w228972 γ j h := eq h ▸ (A γ h).w228972 j
    unit γ j β E h hE := eq h ▸ (A γ h).v791575 β hE
    sh γ n j j' i h := eq h ▸ (A γ h).v156606 i
    w305471 γ j E h hE := eq h ▸ (A γ h).w305471 hE
    gram γ γ' n j j' E h h' hj hj' hE := by
      rw [eq h, eq h']
      exact (A γ h).v376252 (A γ' h') hj hj' hE
    mass γ j E h hE := eq h ▸ (A γ h).v296260 hE
    link η l h hI L j E hE := eq (w516697 hI) ▸ (A _ (w516697 hI)).w900137 (w558297.w458795 h hI L) hE }⟩

end w357961.w560388

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
