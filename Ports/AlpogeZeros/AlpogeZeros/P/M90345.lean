module
public import AlpogeZeros.P.M69642
public import AlpogeZeros.P.M45441
public import AlpogeZeros.P.M54562
public import AlpogeZeros.P.M28359
public import AlpogeZeros.P.M03955
import AlpogeZeros.P.M41166
import AlpogeZeros.P.M01621
import AlpogeZeros.P.M51952
import AlpogeZeros.P.M62650
import AlpogeZeros.P.M02258

@[expose] public section

open Filter
namespace w357961.v622112
variable {A : v746865} (d : v622112 A)

theorem w988221 : ∃ C, d.w339979 C := by
  have h : ∀ᶠ C in atTop, d.w339979 C := by
    filter_upwards [eventually_ge_atTop 0, d.w878571, d.w631431, d.w510894,
      d.w280056, d.w638768, d.w493448, d.w835270, d.w935337,
      d.w102617] with C h0 hp hb w111155 hfh htf hgr hn hc ha
    exact ⟨h0, hp, hb, w111155, hfh, htf, hgr, hn, hc, ha⟩
  exact h.exists

end w357961.v622112
