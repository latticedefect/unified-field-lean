import Mathlib

/-!
# Glue words: uniqueness of a glue code from a checked certificate

Tom, 2026-12-25 (the Niemeier job, item 4, step 3). The discriminant group of `A_n`, `D_n`, `E₆`, `E₇`, `E₈` is represented
by labels `0, …, size − 1`, each the class of `0` or of a minuscule fundamental weight; `GT.add` is the group law and
`GT.ip a b / GT.den` the product of the two weights. A glue word is a list of labels, one per component; `ipW L cs u v / L` is
the product of the two representatives.

`Good L cs G` is what the glue code `G` of an even unimodular lattice satisfies (proved for lattices in `GlueFrame.lean`):
closed under addition, norms even and not `2` (no new root), and self-duality in two forms: `dual` (a word with integral
product with all of `G` is in `G`) and `surj` (if `G` has no nonzero word supported on a set of components, every value on
those components is taken by a word of `G`).

`Forced gens ws`: every such code containing `ws` contains `gens` after diagram automorphisms (`acts`: a list of component
automorphisms and swaps of neighbouring equal components).

* `step`, `dualStep`, `close`: the three moves of a certificate, each a kernel check.
* `final_sub`: a code containing the words `gens` is determined, by elimination on a list of components.
* **`uniq_of`**: a certificate gives `Uniq L cs`: any two codes agree after diagram automorphisms.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses.Glue

/-- The types of component. -/
inductive GT
  | A (n : ℕ) | D (n : ℕ) | E6 | E7 | E8
  deriving DecidableEq

namespace GT

/-- The order of the discriminant group. -/
def size : GT → ℕ
  | A n => n + 1 | D _ => 4 | E6 => 3 | E7 => 2 | E8 => 1

theorem size_pos : ∀ t : GT, 0 < t.size
  | A n => Nat.succ_pos n | D _ => Nat.succ_pos 3 | E6 => Nat.succ_pos 2 | E7 => Nat.succ_pos 1 | E8 => Nat.succ_pos 0

/-- `D_n` with `n` even: the group is `(ℤ/2)²`. -/
def xr : GT → Bool
  | D n => n % 2 == 0 | _ => false

/-- The group law on labels. -/
def add (t : GT) (a b : ℕ) : ℕ := if t.xr then a ^^^ b else (a + b) % t.size

/-- The label of the vector class of `D_n`. -/
def isV (n a : ℕ) : Bool := a == (if n % 2 == 0 then 3 else 2)

/-- `size` times the product of the two weights. -/
def ip : GT → ℕ → ℕ → ℕ
  | A n, a, b => min a b * (n + 1 - max a b)
  | D n, a, b => if a == 0 || b == 0 then 0 else
      if a == b then (if isV n a then 4 else n) else if isV n a || isV n b then 2 else n - 2
  | E6, a, b => if a == 0 || b == 0 then 0 else if a == b then 4 else 2
  | E7, a, b => if a == 0 || b == 0 then 0 else 3
  | E8, _, _ => 0

/-- The diagram automorphisms on labels: `k = 0` negation (`A_n`, `D_n` with `n` odd, `E₆`) or the swap of the spinors
(`D_n` with `n` even); `k = 1` the swap of a spinor and the vector for `D₄`. -/
def aut (t : GT) (k a : ℕ) : ℕ :=
  if a < t.size then
    if k = 0 then
      match t with
      | A _ | E6 => (t.size - a) % t.size
      | D _ => if t.xr then (if a = 1 then 2 else if a = 2 then 1 else a) else (4 - a) % 4
      | _ => a
    else if k = 1 then
      if t = D 4 then (if a = 1 then 3 else if a = 3 then 1 else a) else a
    else a
  else a

theorem add_lt {t : GT} {a b : ℕ} (ha : a < t.size) (hb : b < t.size) : t.add a b < t.size := by
  unfold add
  split_ifs with h
  · cases t with
    | D n => exact Nat.xor_lt_two_pow (n := 2) ha hb
    | _ => simp [xr] at h
  · exact Nat.mod_lt _ t.size_pos

theorem add_assoc (t : GT) (a b c : ℕ) : t.add (t.add a b) c = t.add a (t.add b c) := by
  unfold add
  split_ifs
  · exact Nat.xor_assoc a b c
  · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_zero {t : GT} {a : ℕ} (ha : a < t.size) : t.add a 0 = a := by
  unfold add
  split_ifs
  · exact Nat.xor_zero a
  · rw [Nat.add_zero, Nat.mod_eq_of_lt ha]

theorem zero_add_zero (t : GT) : t.add 0 0 = 0 := add_zero t.size_pos

end GT

/-! ## Words -/

/-- A word: one label per component. -/
def Valid : List GT → List ℕ → Prop
  | [], w => w = []
  | c :: cs, a :: w => a < c.size ∧ Valid cs w
  | _ :: _, [] => False

def validW : List GT → List ℕ → Bool
  | [], w => w.isEmpty
  | c :: cs, a :: w => decide (a < c.size) && validW cs w
  | _ :: _, [] => false

theorem valid_of : ∀ {cs : List GT} {w : List ℕ}, validW cs w = true → Valid cs w
  | [], w, h => by
    show w = []
    simpa [validW] using h
  | c :: cs, a :: w, h => by
    simp only [validW, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, valid_of h.2⟩
  | _ :: _, [], h => by simp [validW] at h

def zeroW (cs : List GT) : List ℕ := cs.map fun _ => 0

theorem valid_zero : ∀ cs : List GT, Valid cs (zeroW cs)
  | [] => rfl
  | c :: cs => ⟨c.size_pos, valid_zero cs⟩

def addW : List GT → List ℕ → List ℕ → List ℕ
  | c :: cs, a :: u, b :: v => c.add a b :: addW cs u v
  | _, _, _ => []

theorem valid_add : ∀ {cs : List GT} {u v : List ℕ}, Valid cs u → Valid cs v → Valid cs (addW cs u v)
  | [], _, _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, hu, hv => ⟨GT.add_lt hu.1 hv.1, valid_add hu.2 hv.2⟩
  | _ :: _, [], _, hu, _ => hu.elim
  | _ :: _, _ :: _, [], _, hv => hv.elim

theorem addW_assoc : ∀ {cs : List GT} {u v w : List ℕ}, Valid cs u → Valid cs v → Valid cs w →
    addW cs (addW cs u v) w = addW cs u (addW cs v w)
  | [], _, _, _, _, _, _ => rfl
  | c :: _, a :: _, b :: _, d :: _, hu, hv, hw => by
    simp only [addW, GT.add_assoc, addW_assoc hu.2 hv.2 hw.2]
  | _ :: _, [], _, _, hu, _, _ => hu.elim
  | _ :: _, _ :: _, [], _, _, hv, _ => hv.elim
  | _ :: _, _ :: _, _ :: _, [], _, _, hw => hw.elim

theorem addW_zero : ∀ {cs : List GT} {u : List ℕ}, Valid cs u → addW cs u (zeroW cs) = u
  | [], _, hu => by rw [show _ = [] from hu]; rfl
  | c :: cs, a :: u, hu => by
    show c.add a 0 :: addW cs u (zeroW cs) = a :: u
    rw [GT.add_zero hu.1, addW_zero hu.2]
  | _ :: _, [], hu => hu.elim

/-- `L` times the product of the representatives. -/
def ipW (L : ℕ) : List GT → List ℕ → List ℕ → ℕ
  | c :: cs, a :: u, b :: v => c.ip a b * (L / c.size) + ipW L cs u v
  | _, _, _ => 0

/-- The norm is even and not `2`. -/
def okW (L : ℕ) (cs : List GT) (w : List ℕ) : Bool :=
  let q := ipW L cs w w
  q % (2 * L) == 0 && !(q == 2 * L)

/-- `w` agrees with `v` on the components marked in `S`. -/
def Match : List GT → List Bool → List ℕ → List ℕ → Prop
  | [], _, _, w => w = []
  | c :: cs, s :: S, x :: v, a :: w => a < c.size ∧ (s = true → a = x) ∧ Match cs S v w
  | _, _, _, _ => False

/-- A check on all words agreeing with `v` on `S`. -/
def allW : List GT → List Bool → List ℕ → (List ℕ → Bool) → Bool
  | [], _, _, f => f []
  | c :: cs, s :: S, x :: v, f =>
    if s then allW cs S v (fun w => f (x :: w))
    else (List.range c.size).all fun a => allW cs S v (fun w => f (a :: w))
  | _, _, _, _ => true

theorem allW_spec : ∀ {cs : List GT} {S : List Bool} {v : List ℕ} {f : List ℕ → Bool}, allW cs S v f = true →
    ∀ {w : List ℕ}, Match cs S v w → f w = true
  | [], _, _, _, h, w, hw => by rw [show w = [] from hw]; exact h
  | c :: cs, s :: S, x :: v, f, h, a :: w, hw => by
    unfold allW at h
    split_ifs at h with hs
    · obtain rfl := hw.2.1 hs
      exact allW_spec (f := fun w => f (a :: w)) h hw.2.2
    · exact allW_spec (f := fun w => f (a :: w)) (List.all_eq_true.1 h a (List.mem_range.2 hw.1)) hw.2.2
  | _ :: _, [], _, _, _, _, hw => by simp [Match] at hw
  | _ :: _, _ :: _, [], _, _, _, hw => by simp [Match] at hw
  | _ :: _, _ :: _, _ :: _, _, _, [], hw => by simp [Match] at hw

theorem Match.valid : ∀ {cs : List GT} {S : List Bool} {v w : List ℕ}, Match cs S v w → Valid cs w
  | [], _, _, _, h => h
  | _ :: _, _ :: _, _ :: _, _ :: _, h => ⟨h.1, h.2.2.valid⟩
  | _ :: _, [], _, _, h => by simp [Match] at h
  | _ :: _, _ :: _, [], _, h => by simp [Match] at h
  | _ :: _, _ :: _, _ :: _, [], h => by simp [Match] at h

/-- No component marked: every word. -/
def noneS (cs : List GT) : List Bool := cs.map fun _ => false

theorem match_none : ∀ {cs : List GT} {w : List ℕ}, Valid cs w → Match cs (noneS cs) (zeroW cs) w
  | [], _, h => h
  | _ :: _, _ :: _, h => ⟨h.1, by simp, match_none h.2⟩
  | _ :: _, [], h => h.elim

/-! ## Codes -/

/-- **The glue code of an even unimodular lattice.** -/
structure Good (L : ℕ) (cs : List GT) (G : List ℕ → Prop) : Prop where
  valid : ∀ w, G w → Valid cs w
  zero : G (zeroW cs)
  add : ∀ u v, G u → G v → G (addW cs u v)
  ok : ∀ w, G w → okW L cs w = true
  surj : ∀ (S : List Bool) (v : List ℕ), S.length = cs.length → Valid cs v →
    (∀ w, Match cs (S.map not) (zeroW cs) w → G w → w = zeroW cs) → ∃ w, Match cs S v w ∧ G w
  dual : ∀ t, Valid cs t → (∀ w, G w → L ∣ ipW L cs w t) → G t

/-- One diagram automorphism: `k = 0, 1` on component `j`; `k = 2` swaps components `j`, `j + 1` when they are equal. -/
def opAct : List GT → ℕ → ℕ → List ℕ → List ℕ
  | c :: cs, 0, k, a :: w =>
    if k = 2 then
      match cs, w with
      | c' :: _, b :: w' => if c = c' then b :: a :: w' else a :: b :: w'
      | _, _ => a :: w
    else c.aut k a :: w
  | _ :: cs, j + 1, k, a :: w => a :: opAct cs j k w
  | _, _, _, w => w

/-- A list of automorphisms, the last first; `3 j + k` codes `(j, k)`. -/
def acts (cs : List GT) : List ℕ → List ℕ → List ℕ
  | [], w => w
  | o :: os, w => opAct cs (o / 3) (o % 3) (acts cs os w)

/-- A class of codes closed under the diagram automorphisms. -/
structure Closed (L : ℕ) (cs : List GT) (K : (List ℕ → Prop) → Prop) : Prop where
  good : ∀ G, K G → Good L cs G
  op : ∀ G j k, K G → K (fun w => Valid cs w ∧ G (opAct cs j k w))
  valid_op : ∀ j k w, Valid cs w → Valid cs (opAct cs j k w)

/-- **Any two codes agree after diagram automorphisms.** -/
def Uniq (L : ℕ) (cs : List GT) : Prop := ∀ K, Closed L cs K → ∀ G₁ G₂, K G₁ → K G₂ →
  ∃ o₁ o₂ : List ℕ, ∀ w, Valid cs w → (G₁ (acts cs o₁ w) ↔ G₂ (acts cs o₂ w))

section Moves

variable {L : ℕ} {cs : List GT} {K : (List ℕ → Prop) → Prop} (hK : Closed L cs K)
include hK

theorem valid_acts : ∀ (os : List ℕ) {w : List ℕ}, Valid cs w → Valid cs (acts cs os w)
  | [], _, h => h
  | _ :: os, _, h => hK.valid_op _ _ _ (valid_acts os h)

theorem closed_acts : ∀ (os : List ℕ) {G : List ℕ → Prop}, K G → K (fun w => Valid cs w ∧ G (acts cs os w))
  | [], G, h => by
    have : (fun w => Valid cs w ∧ G (acts cs [] w)) = G :=
      funext fun w => propext ⟨fun h' => h'.2, fun h' => ⟨(hK.good G h).valid w h', h'⟩⟩
    rwa [this]
  | o :: os, G, h => by
    have h1 := closed_acts os (hK.op G (o / 3) (o % 3) h)
    have : (fun w => Valid cs w ∧ Valid cs (acts cs os w) ∧ G (opAct cs (o / 3) (o % 3) (acts cs os w))) =
        fun w => Valid cs w ∧ G (acts cs (o :: os) w) :=
      funext fun w => propext ⟨fun h' => ⟨h'.1, h'.2.2⟩, fun h' => ⟨h'.1, valid_acts hK os h'.1, h'.2⟩⟩
    rwa [this] at h1

end Moves

theorem acts_append (cs : List GT) : ∀ (os os' : List ℕ) (w : List ℕ), acts cs (os ++ os') w = acts cs os (acts cs os' w)
  | [], _, _ => rfl
  | o :: os, os', w => by simp only [List.cons_append, acts, acts_append cs os os' w]

/-- Every code of the class containing `ws` contains `gens` after diagram automorphisms. -/
def Forced (cs : List GT) (K : (List ℕ → Prop) → Prop) (gens ws : List (List ℕ)) : Prop :=
  ∀ G, K G → (∀ w ∈ ws, G w) → ∃ os, ∀ g ∈ gens, G (acts cs os g)

/-! ## Certificates -/

def smulW (cs : List GT) (w : List ℕ) : ℕ → List ℕ
  | 0 => zeroW cs
  | k + 1 => addW cs (smulW cs w k) w

/-- An integer combination of words. -/
def comb (cs : List GT) : List ℕ → List (List ℕ) → List ℕ
  | k :: cf, w :: ws => if k = 0 then comb cs cf ws else addW cs (comb cs cf ws) (smulW cs w k)
  | _, _ => zeroW cs

/-- Automorphisms, the number of a target, and the target's words as combinations of the known ones. -/
abbrev Cert := List ℕ × ℕ × List (List ℕ)

/-- Certificates sorted by the key of a word. -/
inductive CT
  | nil : CT
  | node (k : ℕ) (c : Cert) (l r : CT) : CT

def CT.get : CT → ℕ → Cert
  | .nil, _ => ([], 0, [])
  | .node k c l r, x => if x == k then c else if Nat.blt x k then l.get x else r.get x

def key (w : List ℕ) : ℕ := w.foldl (fun x a => 32 * x + a) 0

def goT (cs : List GT) (os : List ℕ) (ws : List (List ℕ)) : List (List ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | t :: T, cf :: cfs => validW cs t && (acts cs os t == comb cs cf ws) && goT cs os ws T cfs
  | _ :: _, [] => false

def certOK (cs : List GT) (ws : List (List ℕ)) (Ts : List (List (List ℕ))) (c : Cert) : Bool :=
  match Ts[c.2.1]? with
  | none => false
  | some T => goT cs c.1 ws T c.2.2

/-- `w` can be in a code containing `ws`. -/
def adm (L : ℕ) (cs : List GT) (ws : List (List ℕ)) (w : List ℕ) : Bool :=
  okW L cs w && ws.all fun s => okW L cs (addW cs s w)

section Sound

variable {L : ℕ} {cs : List GT} {G : List ℕ → Prop}

theorem Good.smul (hG : Good L cs G) {w : List ℕ} (hw : G w) : ∀ k, G (smulW cs w k)
  | 0 => hG.zero
  | k + 1 => hG.add _ _ (hG.smul hw k) hw

theorem Good.comb (hG : Good L cs G) : ∀ (cf : List ℕ) (ws : List (List ℕ)), (∀ w ∈ ws, G w) → G (comb cs cf ws)
  | k :: cf, w :: ws, h => by
    have h1 := hG.comb cf ws fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold Glue.comb
    split_ifs
    · exact h1
    · exact hG.add _ _ h1 (hG.smul (h w List.mem_cons_self) k)
  | [], _, _ => hG.zero
  | _ :: _, [], _ => hG.zero

theorem Good.adm (hG : Good L cs G) {ws : List (List ℕ)} (hws : ∀ w ∈ ws, G w) {w : List ℕ} (hw : G w) :
    adm L cs ws w = true := by
  simp only [Glue.adm, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hG.ok w hw, fun s hs => hG.ok _ (hG.add _ _ (hws s hs) hw)⟩

theorem goT_spec (hG : Good L cs G) {os : List ℕ} {ws : List (List ℕ)} (hws : ∀ w ∈ ws, G w) :
    ∀ {T cfs : List (List ℕ)}, goT cs os ws T cfs = true → ∀ t ∈ T, Valid cs t ∧ G (acts cs os t)
  | [], _, _ => by simp
  | t :: T, cf :: cfs, h => by
    simp only [goT, Bool.and_eq_true, beq_iff_eq] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨valid_of h.1.1, by rw [h.1.2]; exact hG.comb cf ws hws⟩
    · exact goT_spec hG hws h.2 x hx
  | _ :: _, [], h => by simp [goT] at h

variable {K : (List ℕ → Prop) → Prop} (hK : Closed L cs K) {gens : List (List ℕ)}
include hK

theorem forced_cert {Ts : List (List (List ℕ))} (hT : ∀ T ∈ Ts, Forced cs K gens T) (hG : K G)
    {ws : List (List ℕ)} (hws : ∀ w ∈ ws, G w) {c : Cert} (hc : certOK cs ws Ts c = true) : ∃ os, ∀ g ∈ gens, G (acts cs os g) := by
  unfold certOK at hc
  split at hc
  · simp at hc
  · rename_i T hT'
    have h1 := goT_spec (hK.good G hG) hws hc
    obtain ⟨os, hos⟩ := hT T (List.mem_of_getElem? hT') _ (closed_acts hK c.1 hG) h1
    exact ⟨c.1 ++ os, fun g hg => by rw [acts_append]; exact (hos g hg).2⟩

/-- The check of a move by values on the components `S`. -/
def stepChk (L : ℕ) (cs : List GT) (ws : List (List ℕ)) (S : List Bool) (v : List ℕ) (ct : CT)
    (Ts : List (List (List ℕ))) : Bool :=
  (S.length == cs.length) && validW cs v &&
  allW cs (S.map not) (zeroW cs) (fun w => !(adm L cs ws w) || w == zeroW cs) &&
  allW cs S v (fun w => !(adm L cs ws w) || certOK cs (w :: ws) Ts (ct.get (key w)))

/-- **The move by values**: no nonzero word is supported on `S`, so some word takes the values `v` there; each candidate
leads to a target. -/
theorem step {ws : List (List ℕ)} (S : List Bool) (v : List ℕ) (ct : CT) (Ts : List (List (List ℕ)))
    (h : stepChk L cs ws S v ct Ts = true)
    (hT : ∀ T ∈ Ts, Forced cs K gens T) : Forced cs K gens ws := by
  intro G hG hws
  simp only [stepChk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hg := hK.good G hG
  obtain ⟨w, hw, hwG⟩ := hg.surj S v h1 (valid_of h2) fun w hw hwG => by
    simpa [hg.adm hws hwG] using allW_spec h3 hw
  have h5 : certOK cs (w :: ws) Ts (ct.get (key w)) = true := by
    simpa [hg.adm hws hwG] using allW_spec h4 hw
  exact forced_cert hK hT hG (fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hwG
    · exact hws x hx) h5

/-- The check of a move by duality with `t`. -/
def dualChk (L : ℕ) (cs : List GT) (ws : List (List ℕ)) (t : List ℕ) (ct : CT) (Ts : List (List (List ℕ))) : Bool :=
  validW cs t && certOK cs (t :: ws) Ts (ct.get (key t)) &&
  allW cs (noneS cs) (zeroW cs) (fun w => !(adm L cs ws w) || ipW L cs w t % L == 0 ||
    certOK cs (w :: ws) Ts (ct.get (key w)))

/-- **The move by duality**: `t` is in the code, or some word has a product with `t` off `ℤ`. -/
theorem dualStep {ws : List (List ℕ)} (t : List ℕ) (ct : CT) (Ts : List (List (List ℕ)))
    (h : dualChk L cs ws t ct Ts = true)
    (hT : ∀ T ∈ Ts, Forced cs K gens T) : Forced cs K gens ws := by
  intro G hG hws
  simp only [dualChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hg := hK.good G hG
  have hcons : ∀ w, G w → ∀ x ∈ w :: ws, G x := fun w hw x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hw
    · exact hws x hx
  by_cases hd : ∀ w, G w → L ∣ ipW L cs w t
  · exact forced_cert hK hT hG (hcons t (hg.dual t (valid_of h1) hd)) h2
  · push Not at hd
    obtain ⟨w, hwG, hw⟩ := hd
    have h5 := allW_spec h3 (match_none (hg.valid w hwG))
    have h6 : ¬ ipW L cs w t % L = 0 := fun h' => hw (Nat.dvd_of_mod_eq_zero h')
    exact forced_cert hK hT hG (hcons w hwG) (by simpa [hg.adm hws hwG, h6] using h5)

/-- **The last move**: `gens` are combinations of `ws` after automorphisms. -/
theorem close {ws : List (List ℕ)} (os : List ℕ) (cfs : List (List ℕ)) (h : goT cs os ws gens cfs = true) :
    Forced cs K gens ws := fun G hG hws =>
  ⟨os, fun g hg => (goT_spec (hK.good G hG) hws h g hg).2⟩

omit hK in
/-- `w` is zero on the components marked in `S`. -/
def zeroOn : List Bool → List ℕ → Bool
  | s :: S, a :: w => (!s || a == 0) && zeroOn S w
  | _, _ => true

omit hK in
theorem match_zeroOn : ∀ {cs : List GT} {S : List Bool} {w : List ℕ}, S.length = cs.length → Valid cs w →
    zeroOn S w = true → Match cs S (zeroW cs) w
  | [], _, _, _, h, _ => h
  | _ :: _, s :: S, a :: w, hl, h, hz => by
    simp only [zeroOn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
    refine ⟨h.1, fun hs => ?_, match_zeroOn (by simpa using hl) h.2 hz.2⟩
    rcases hz.1 with h' | h'
    · simp [hs] at h'
    · exact h'
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, h, _ => h.elim

omit hK in
theorem zeroOn_add : ∀ {cs : List GT} {S : List Bool} {u v : List ℕ}, zeroOn S u = true → zeroOn S v = true →
    Valid cs u → Valid cs v → zeroOn S (addW cs u v) = true
  | [], S, _, _, _, _, _, _ => by cases S <;> simp [addW, zeroOn]
  | c :: cs, s :: S, a :: u, b :: v, hu, hv, h1, h2 => by
    simp only [zeroOn, addW, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hu hv ⊢
    refine ⟨?_, zeroOn_add hu.2 hv.2 h1.2 h2.2⟩
    rcases hu.1 with h | h
    · exact Or.inl h
    · rcases hv.1 with h' | h'
      · exact Or.inl h'
      · right; rw [h, h', GT.zero_add_zero]
  | _ :: _, [], _, _, _, _, _, _ => by simp [zeroOn]
  | _ :: _, _ :: _, [], _, _, _, h, _ => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h => h.elim

omit hK in
theorem zeroOn_set : ∀ {S : List Bool} {w : List ℕ} (j : ℕ), zeroOn S w = true → w.getD j 0 = 0 →
    zeroOn (S.set j true) w = true
  | [], _, _, _, _ => by simp [zeroOn]
  | _ :: _, [], j, _, _ => by cases j <;> simp [zeroOn]
  | s :: S, a :: w, 0, h, h0 => by
    simp only [zeroOn, Bool.and_eq_true] at h
    simp only [List.getD_cons_zero] at h0
    simp [zeroOn, h.2, h0]
  | s :: S, a :: w, j + 1, h, h0 => by
    simp only [zeroOn, Bool.and_eq_true] at h
    simp only [List.set_cons_succ, zeroOn, Bool.and_eq_true]
    exact ⟨h.1, zeroOn_set j h.2 (by simpa using h0)⟩

omit hK in
theorem valid_getD : ∀ {cs : List GT} {w : List ℕ} (j : ℕ), Valid cs w → w.getD j 0 < (cs.getD j .E8).size
  | [], _, j, h => by rw [show _ = [] from h]; simp [GT.size]
  | _ :: _, _ :: _, 0, h => h.1
  | _ :: _, _ :: _, j + 1, h => by simpa using valid_getD j h.2
  | _ :: _, [], _, h => h.elim

omit hK in
theorem getD_add : ∀ {cs : List GT} {u v : List ℕ} (j : ℕ), Valid cs u → Valid cs v →
    (addW cs u v).getD j 0 = (cs.getD j .E8).add (u.getD j 0) (v.getD j 0)
  | [], u, v, j, h, h' => by
    rw [show u = [] from h, show v = [] from h']; simp [addW, GT.zero_add_zero]
  | _ :: _, _ :: _, _ :: _, 0, _, _ => by simp [addW]
  | _ :: _, _ :: _, _ :: _, j + 1, h, h' => by simpa [addW] using getD_add j h.2 h'.2
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h => h.elim

omit hK in
/-- Elimination on the components `js`, then a check of the words that are zero there. -/
def elimChk (L : ℕ) (cs : List GT) (gens : List (List ℕ)) : List ℕ → List Bool → Bool
  | [], S => (S.length == cs.length) &&
      allW cs S (zeroW cs) (fun w => !(adm L cs gens w) || w == zeroW cs || gens.contains w)
  | j :: js, S => ((List.range (cs.getD j .E8).size).all fun a => a == 0 || gens.any fun r =>
      zeroOn S r && (cs.getD j .E8).add a (r.getD j 0) == 0) && elimChk L cs gens js (S.set j true)

omit hK in
/-- The check that `gens` determines the code. -/
def finalChk (L : ℕ) (cs : List GT) (gens : List (List ℕ)) (js : List ℕ) : Bool :=
  gens.all (validW cs) && gens.all (fun r => gens.any fun r' => addW cs r r' == zeroW cs) &&
    elimChk L cs gens js (noneS cs)

omit hK in
theorem elim_sub {G₁ G₂ : List ℕ → Prop} (h₁ : Good L cs G₁) (h₂ : Good L cs G₂) (hg₁ : ∀ g ∈ gens, G₁ g)
    (hg₂ : ∀ g ∈ gens, G₂ g) (hinv : ∀ r ∈ gens, ∃ r' ∈ gens, addW cs r r' = zeroW cs) :
    ∀ (js : List ℕ) (S : List Bool), elimChk L cs gens js S = true → ∀ w, G₁ w → zeroOn S w = true → G₂ w
  | [], S, h, w, hw, hz => by
    simp only [elimChk, Bool.and_eq_true, beq_iff_eq] at h
    have h3 := allW_spec h.2 (match_zeroOn h.1 (h₁.valid w hw) hz)
    simp only [h₁.adm hg₁ hw, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem] at h3
    rcases h3 with rfl | h3
    · exact h₂.zero
    · exact hg₂ w h3
  | j :: js, S, h, w, hw, hz => by
    simp only [elimChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true] at h
    have hv := h₁.valid w hw
    rcases h.1 _ (valid_getD j hv) with h0 | ⟨r, hr, hrS, hr0⟩
    · exact elim_sub h₁ h₂ hg₁ hg₂ hinv js _ h.2 w hw (zeroOn_set j hz h0)
    · have hrv := h₁.valid r (hg₁ r hr)
      have h4 := elim_sub h₁ h₂ hg₁ hg₂ hinv js _ h.2 (addW cs w r) (h₁.add _ _ hw (hg₁ r hr))
        (zeroOn_set j (zeroOn_add hz hrS hv hrv) (by rw [getD_add j hv hrv, hr0]))
      obtain ⟨r', hr', hrr⟩ := hinv r hr
      have h5 := h₂.add _ _ h4 (hg₂ r' hr')
      rwa [addW_assoc hv hrv (h₁.valid r' (hg₁ r' hr')), hrr, addW_zero hv] at h5

omit hK in
theorem zeroOn_none : ∀ {cs : List GT} {w : List ℕ}, zeroOn (noneS cs) w = true
  | [], _ => by simp [noneS, zeroOn]
  | _ :: _, [] => by simp [noneS, zeroOn]
  | _ :: cs, _ :: w => zeroOn_none (cs := cs) (w := w)

omit hK in
/-- **`gens` determines the code.** -/
theorem final_sub {js : List ℕ} (h : finalChk L cs gens js = true) {G₁ G₂ : List ℕ → Prop} (h₁ : Good L cs G₁)
    (h₂ : Good L cs G₂) (hg₁ : ∀ g ∈ gens, G₁ g) (hg₂ : ∀ g ∈ gens, G₂ g) (w : List ℕ) (hw : G₁ w) : G₂ w := by
  simp only [finalChk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact elim_sub h₁ h₂ hg₁ hg₂ h.1.2 js _ h.2 w hw zeroOn_none

end Sound

/-- **A certificate gives uniqueness.** -/
theorem uniq_of {L : ℕ} {cs : List GT} {gens : List (List ℕ)} {js : List ℕ} (hf : finalChk L cs gens js = true)
    (h : ∀ K, Closed L cs K → Forced cs K gens []) : Uniq L cs := by
  intro K hK G₁ G₂ h₁ h₂
  have hv : ∀ g ∈ gens, Valid cs g := by
    have := hf
    simp only [finalChk, Bool.and_eq_true, List.all_eq_true] at this
    exact fun g hg => valid_of (this.1.1 g hg)
  obtain ⟨o₁, ho₁⟩ := h K hK G₁ h₁ (by simp)
  obtain ⟨o₂, ho₂⟩ := h K hK G₂ h₂ (by simp)
  have g₁ := hK.good _ (closed_acts hK o₁ h₁)
  have g₂ := hK.good _ (closed_acts hK o₂ h₂)
  have a₁ : ∀ g ∈ gens, Valid cs g ∧ G₁ (acts cs o₁ g) := fun g hg => ⟨hv g hg, ho₁ g hg⟩
  have a₂ : ∀ g ∈ gens, Valid cs g ∧ G₂ (acts cs o₂ g) := fun g hg => ⟨hv g hg, ho₂ g hg⟩
  exact ⟨o₁, o₂, fun w hw => ⟨fun h' => (final_sub hf g₁ g₂ a₁ a₂ w ⟨hw, h'⟩).2,
    fun h' => (final_sub hf g₂ g₁ a₂ a₁ w ⟨hw, h'⟩).2⟩⟩

end RH.NiemeierClasses.Glue

#print axioms RH.NiemeierClasses.Glue.step
#print axioms RH.NiemeierClasses.Glue.dualStep
#print axioms RH.NiemeierClasses.Glue.close
#print axioms RH.NiemeierClasses.Glue.final_sub
#print axioms RH.NiemeierClasses.Glue.uniq_of
