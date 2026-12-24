import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleRoot

set_option autoImplicit false

open StatementsV3

namespace R35.Cross

abbrev Axis := Fin 3
abbrev V := Axis × Bool
abbrev E := V × V

def left (e : E) : V := e.1
def right (e : E) : V := e.2

def index (v : V) : ℕ := 2*v.1.val + v.2.toNat
def v0 : V := (0,false)
def v1 : V := (0,true)
def v2 : V := (1,false)
def v3 : V := (1,true)
def v4 : V := (2,false)
def v5 : V := (2,true)

/-- Exactly OCT_EDGES, ordered from lower axis to higher axis. -/
def oct : Finset E :=
  {(v0,v2),(v0,v3),(v0,v4),(v0,v5),(v1,v2),(v1,v3),
   (v1,v4),(v1,v5),(v2,v4),(v2,v5),(v3,v4),(v3,v5)}

def tri (m : Fin 4) (a : Axis) : V := (a, decide (a.val < m.val))
def side (m : Fin 4) (v : V) : Bool := !v.2 && decide (v.1.val < m.val)
def kept (m : Fin 4) (v : V) : Bool := !v.2 || decide (v.1.val < m.val)
def induced (m : Fin 4) : Finset E :=
  oct.filter (fun e => kept m (left e) && kept m (right e))

/-- m is the number of extra vertices. Only the first m entries of tau are read. -/
structure Pattern where
  m : Fin 4
  perm : Equiv.Perm (Fin 4)
  neg : Fin 4 → Bool
  tau : Axis → Fin 3

def neutralFive : Pattern := ⟨2, Equiv.refl _, (fun a => decide (a = 0)), fun _ => 0⟩

def crossing (m : Fin 4) (b : Axis → Bool) : Finset E :=
  (induced m).filter (fun e => side m (left e) && side m (right e) &&
    (b (left e).1 != b (right e).1))

namespace Pattern

variable (P : Pattern)

def chord : E := (tri P.m 0, tri P.m 1)
def root : V := tri P.m 2
def edges : Finset E := induced P.m

/-- Root on the third axis. The missing vertices have dummy Haar coordinates. -/
noncomputable def vertices (x y u v w : SUN 2) (a : V) : SUN 2 :=
  if a = tri P.m a.1 then
    if a.1 = 0 then x else if a.1 = 1 then y else 1
  else if a.1 = 0 then u else if a.1 = 1 then v else w

def wt (a : Fin 4) : ℤ := (if P.neg a then -1 else 1) * 2 ^ (P.perm a).val

/-- The side vertices in the canonical placement all have even index. -/
def dt (a : Axis) : ℤ :=
  if P.tau a = 0 then 2*P.wt a.castSucc
  else if P.tau a = 1 then P.wt a.castSucc + P.wt 3 else P.wt a.castSucc - P.wt 3

def incoming (a : Axis) : Bool := decide (P.dt a < 0)
def io : Finset E := crossing P.m P.incoming
def ordinary : Finset E := P.edges \ P.io
def masks : Finset (Finset E) := P.io.powerset
def active (S : Finset E) : Finset E := P.ordinary ∪ S

/-- If w is on the distinguished spatial axis, its bit agrees with neg
exactly at wp. The sign is positive at (out,wp) and (in,wm). -/
def tilted (f w : V) : Bool := side P.m f && decide (P.perm w.1.castSucc = 3)

def tiltSign (f w : V) : ℤ :=
  if P.incoming f.1 = (w.2 != P.neg w.1.castSucc) then 1 else -1

/-- The single-extra-vertex branch in eval_1cyc_full always uses neutral factors. -/
def labels (e : E) : ℤ :=
  if P.m.val < 2 then 0 else
  if P.tilted (right e) (left e) then P.tiltSign (right e) (left e) else
  if P.tilted (left e) (right e) then P.tiltSign (left e) (right e) else 0

theorem labels_range (e : E) : P.labels e = -1 ∨ P.labels e = 0 ∨ P.labels e = 1 := by
  unfold labels tiltSign
  split_ifs <;> simp

theorem edges_le : P.edges.card ≤ 12 :=
  (Finset.card_le_card (Finset.filter_subset _ oct)).trans (by decide : oct.card ≤ 12)

theorem io_sub : P.io ⊆ P.edges := Finset.filter_subset _ _

/-- Every bipartition of the three possible side vertices has at most two cross edges. -/
theorem io_le : P.io.card ≤ 2 := by
  have h : ∀ (m : Fin 4) (a b c : Bool), (crossing m ![a,b,c]).card ≤ 2 := by decide
  have he : P.incoming = ![P.incoming 0,P.incoming 1,P.incoming 2] := by
    funext a
    fin_cases a <;> rfl
  rw [io, he]
  exact h _ _ _ _

theorem card_mask_le {S : Finset E} (h : S ∈ P.masks) : S.card ≤ 2 :=
  (Finset.card_le_card (Finset.mem_powerset.mp h)).trans P.io_le

theorem ordinary_le : P.ordinary.card ≤ 12 :=
  (Finset.card_le_card Finset.sdiff_subset).trans P.edges_le

theorem active_sub {S : Finset E} (h : S ∈ P.masks) : P.active S ⊆ P.edges :=
  Finset.union_subset Finset.sdiff_subset (Finset.Subset.trans (Finset.mem_powerset.mp h) P.io_sub)

theorem ordinary_disjoint {S : Finset E} (h : S ∈ P.masks) : Disjoint P.ordinary S :=
  Finset.disjoint_left.mpr fun _ he hs => (Finset.mem_sdiff.mp he).2 (Finset.mem_powerset.mp h hs)

theorem chord_mem : P.chord ∈ P.ordinary := by
  have h : ∀ m : Fin 4, (tri m 0,tri m 1) ∈ induced m ∧ side m (tri m 0) = false := by decide
  refine Finset.mem_sdiff.mpr ⟨(h P.m).1, ?_⟩
  simp [io, crossing, chord, left, (h P.m).2]

theorem chord_label : P.labels P.chord = 0 := by
  have h : ∀ (m : Fin 4) (a : Axis), side m (tri m a) = false := by decide
  simp [labels, chord, tilted, right, left, h]

end Pattern

end R35.Cross
