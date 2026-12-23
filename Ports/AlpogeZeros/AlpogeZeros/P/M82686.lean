module

public import AlpogeZeros.P.M26886
public import AlpogeZeros.P.M64247
public import AlpogeZeros.P.M13905
public import AlpogeZeros.P.M29584
public import AlpogeZeros.P.M87874
public import AlpogeZeros.P.M60539

@[expose] public section

noncomputable section
namespace w883580
open w357961 w919496

theorem w117733 {L L' : Type} [w694147 L] [w694147 L'] {x : w560912 L} {y : w560912 L'}
    (h : ∀ a, val (x.step a) = val (y.step a)) : x.v008408 = y.v008408 :=
  w560912.w587381 (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => h a

end w883580
