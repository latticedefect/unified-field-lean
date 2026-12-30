# The regular pentagon in four connected congruent parts: the search (2026-12-29)

`arr.py` moves the pentagon's five sides and its mirror about by the two motions of the cut (the 144° turn about a point `1/(4φ)` from the centre, and the
reflection). `solve3.py 9 1500 g 1` finds a cut whose part hangs together: cells of the arrangement as Boolean variables, one part over each point, and for
each stray component the rule that a chosen cell must have a chosen neighbour outside it (cadical, about two minutes). `shrink3.py` lowers the boundary by small
exchanges, `compress.py` joins cells into 493 convex pieces with exact corners in `ℤ[φ]/8`. `own_cut.json` is the result, `check.py` an exact check of it
that shares no code with the Lean. `bsp.py` and `emit.py` write the splitting tree and the contacts as Lean (`Vendor/Whole/Dec29/PentagonFour/Own*.lean`).

`golden.sage`, `golden_levels.txt`: prime levels from 11 to 1000 whose `T₂` has `x² + x − 1` or `x² − x − 1` as a factor: `p`, `p mod 4`, `p mod 3`, `p mod 5`, and the
two multiplicities.
