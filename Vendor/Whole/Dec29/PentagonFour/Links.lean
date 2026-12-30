import Mathlib.Analysis.Convex.PathConnected
import Vendor.Whole.Dec29.PentagonFour.Certificate
import Vendor.Whole.Dec29.PentagonFour.Data

/-!
# One part in one piece: the contact check, and the full check put together from parts

**What the tree had**, used by name: dtq1997's exact checker (`Pentagon.checkBsp`, `checkCellValid`, `checkFullDissection`) and its
soundness (`checkInCellFan_sound`), in this folder.

* `Link`, `checkConnected`: a list of convex pieces, each after the first with an earlier piece and a point that lies in both.
* **`isPathConnected_of_links`**: a list that passes has a path-connected union.
* `keepL`, `keepR`, `checkBsp_split`, `checkFull_of`: the full check follows from the checks of subtrees, so that the kernel can do them
  one file at a time.

**Triviality check.** `isPathConnected_of_links` is induction with `IsPathConnected.union`; the content is in the certificate. The contacts are
points: the parts are connected as closed sets, not through their interiors.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PentagonFour

open Set Pentagon

/-- An earlier piece (counted back from the last one placed), a point, and the fan triangles of the new and of the earlier piece that hold it. -/
structure Link where
  back : Nat
  at_ : QPoint
  fanNew : Nat
  fanOld : Nat

/-- Each new piece shares its point with the earlier piece named. -/
def checkLinks : List (List QPoint) → List (List QPoint) → List Link → Bool
  | _, [], [] => true
  | done, c :: cs, l :: ls =>
    (match nthOpt done l.back with
      | some p => checkInCellFan l.at_ c l.fanNew && checkInCellFan l.at_ p l.fanOld
      | none => false) && checkLinks (c :: done) cs ls
  | _, _, _ => false

/-- The check of a whole list. -/
def checkConnected : List (List QPoint) → List Link → Bool
  | c :: cs, ls => (!c.isEmpty) && checkLinks [c] cs ls
  | [], _ => false

/-- The union of the pieces of a list. -/
def unionOf (cells : List (List QPoint)) : Set Plane := ⋃ c ∈ cells, closedPolygon (evalPoly c)

theorem unionOf_cons (c : List QPoint) (cs : List (List QPoint)) : unionOf (c :: cs) = closedPolygon (evalPoly c) ∪ unionOf cs := by
  simp [unionOf, iUnion_or, iUnion_union_distrib]

theorem isPathConnected_piece {c : List QPoint} {x : Plane} (hx : x ∈ closedPolygon (evalPoly c)) :
    IsPathConnected (closedPolygon (evalPoly c)) :=
  (convex_convexHull ℝ _).isPathConnected ⟨x, hx⟩

theorem isPathConnected_links : ∀ (cs done : List (List QPoint)) (ls : List Link), IsPathConnected (unionOf done) →
    checkLinks done cs ls = true → IsPathConnected (unionOf (cs.reverse ++ done))
  | [], done, _, h, _ => by simpa using h
  | c :: cs, done, [], _, hk => by simp [checkLinks] at hk
  | c :: cs, done, l :: ls, h, hk => by
    rw [checkLinks, Bool.and_eq_true] at hk
    obtain ⟨h1, h2⟩ := hk
    cases hn : nthOpt done l.back with
    | none => simp [hn] at h1
    | some p =>
      simp only [hn, Bool.and_eq_true] at h1
      have hc : evalPoint l.at_ ∈ closedPolygon (evalPoly c) := checkInCellFan_sound h1.1
      have hp : evalPoint l.at_ ∈ closedPolygon (evalPoly p) := checkInCellFan_sound h1.2
      have hpd : p ∈ done := nthOpt_mem _ _ hn
      have hd : evalPoint l.at_ ∈ unionOf done := mem_iUnion₂.2 ⟨p, hpd, hp⟩
      have hnew : IsPathConnected (unionOf (c :: done)) := by
        rw [unionOf_cons]
        exact (isPathConnected_piece hc).union h ⟨_, hc, hd⟩
      have := isPathConnected_links cs (c :: done) ls hnew h2
      simpa using this

/-- **A list of pieces that passes the contact check has a path-connected union.** -/
theorem isPathConnected_of_links {cells : List (List QPoint)} {ls : List Link} (h : checkConnected cells ls = true) :
    IsPathConnected (unionOf cells) := by
  cases cells with
  | nil => simp [checkConnected] at h
  | cons c cs =>
    rw [checkConnected, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases c with
    | nil => simp at h1
    | cons w ws =>
      have hw : evalPoint w ∈ closedPolygon (evalPoly (w :: ws)) := subset_convexHull ℝ _ (by simp [evalPoly])
      have h0 : IsPathConnected (unionOf [w :: ws]) := by
        rw [unionOf_cons]; simpa [unionOf] using isPathConnected_piece hw
      have h3 := isPathConnected_links cs [w :: ws] ls h0 h2
      have e : unionOf (cs.reverse ++ [w :: ws]) = unionOf ((w :: ws) :: cs) := by
        ext x; simp [unionOf, or_comm]
      exact e ▸ h3

/-- The pieces not wholly right of the line. -/
def keepL (a b : QPoint) (s : List (Nat × List QPoint)) : List (Nat × List QPoint) := s.filter fun p => !dropLeft a b p.2

/-- The pieces not wholly left of the line. -/
def keepR (a b : QPoint) (s : List (Nat × List QPoint)) : List (Nat × List QPoint) := s.filter fun p => !dropRight a b p.2

theorem checkBsp_split {ctx : List (QPoint × QPoint)} {s : List (Nat × List QPoint)} {a b : QPoint} {l r : BspTree}
    (h : (!qpointEq a b) = true) (hl : checkBsp ((a, b) :: ctx) (keepL a b s) l = true) (hr : checkBsp ((b, a) :: ctx) (keepR a b s) r = true) :
    checkBsp ctx s (.split a b l r) = true := by
  rw [checkBsp, Bool.and_eq_true]
  refine ⟨h, ?_⟩
  rw [Bool.and_eq_true]; exact ⟨hl, hr⟩

theorem checkFull_of {atoms : List (List QPoint)} {t : BspTree} (hn : Nat.ble 1 atoms.length = true)
    (h0 : (atoms.map (transformAtom 0)).all checkCellValid = true) (h1 : (atoms.map (transformAtom 1)).all checkCellValid = true)
    (h2 : (atoms.map (transformAtom 2)).all checkCellValid = true) (h3 : (atoms.map (transformAtom 3)).all checkCellValid = true)
    (ht : checkBsp initPentagonCtx (enumerateFrom 0 (allCells atoms)) t = true) : checkFullDissection atoms t = true := by
  have hv : (allCells atoms).all checkCellValid = true := by
    rw [allCells, List.all_append, List.all_append, List.all_append, h0, h1, h2, h3]; rfl
  rw [checkFullDissection, hn, Bool.true_and]
  exact Bool.and_eq_true_iff.2 ⟨hv, ht⟩

end RH.PentagonFour

end
