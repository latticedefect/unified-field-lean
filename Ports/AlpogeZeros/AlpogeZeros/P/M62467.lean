module
public import AlpogeZeros.P.M18687
public import AlpogeZeros.P.M52190
public import AlpogeZeros.P.M17333
public import AlpogeZeros.P.M23454
public import AlpogeZeros.P.M36162
public import AlpogeZeros.P.M73526
public import AlpogeZeros.P.M17673
public import AlpogeZeros.P.M79876
public import AlpogeZeros.P.M59124
public import AlpogeZeros.P.M90409
public import AlpogeZeros.P.M96766
public import AlpogeZeros.P.M74540
public import AlpogeZeros.P.M10965
public import AlpogeZeros.P.M47327
public import AlpogeZeros.P.M78917

@[expose] public section

noncomputable section
namespace w883580

theorem w027381 (w878374 : w903334) (hI : w771794) : RiemannHypothesis := by
  have w829054 : w127755 := w420295 w878374
  have w643445 : w222413 := w661193 w829054
  have w644620 : w416668 := w694777 (w020674 w643445)
  have w838066 : w796216 := w099663 w643445 (w107639 w829054) w829054
  refine w971558 fun δ _ hδ => w866482 (by linarith) ?_
  exact w525077 (w029978 hI) w644620 w838066 (w617316 w644620) (w147195 w644620) δ hδ

theorem w849415 (hI : w771794) : RiemannHypothesis :=
  w027381 w331626 hI

end w883580
