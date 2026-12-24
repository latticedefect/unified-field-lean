def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
M=['Colour','ColourCube','ColourSum','CubeFlux','FluxSum']
def vend(s):
    mine=[f'import Vendor.Whole.Dec23.CubeGlue.{m}' for m in M]
    L=[l for l in s.split('\n') if l not in mine]; i=next(k for k,l in enumerate(L) if l.startswith('import Vendor.Whole.Dec23.') and l>mine[-1]); L[i:i]=mine
    assert L[i-1]<mine[0]; return '\n'.join(L)
def after(s,start,new):
    L=s.split('\n'); i=[k for k,l in enumerate(L) if start(l)]; assert len(i)==1,i; L[i[0]+1:i[0]+1]=new; return '\n'.join(L)
D='Vendor/Whole/Dec23/CubeGlue/'
EDITS={
'Vendor.lean':vend,
'scripts/viewer.py':lambda s:rep(s,[("    'RH.CubeGlue': 4,\n","    'RH.CubeGlue': 4,\n    'RH.ColourGlue': 4,\n")]),
'scripts/intake_modules.tsv':lambda s:after(s,lambda l:l.startswith('Vendor.Whole.Dec23.CubeGlue.FluxSum\t'),[f'Vendor.Whole.Dec23.CubeGlue.{m}\t{D}{m}.lean\t\t.\t\t\t' for m in M[:3]]),
'dag/backlog.tsv':lambda s:after(s,lambda l:l.endswith('\t'+D+'FluxSum.lean'),[
 'UNFILED(feeds RH.ColourGlue.cube_colour (Tom: "push this to be in colour charge  gauge"): irreducible fluxes of SU(N), Schur orthogonality with sunHaar N (glue_same, glue_apart), the charge under the centre (exists_nality, neutral), the fluxes 1, 3, 3bar of SU(3) (colours_apart), and their combinations to nothing (meson, no_diquark, baryon))\t37\t0\t'+D+'Colour.lean',
 'UNFILED(no door: the cube gluing of the 4D SU(N) lattice with oriented faces: one colour flux on the six faces with weight 1/dim^4 (cube_colour; colour_cube for 1, 3, 3bar of SU(3)), four cubes at a face (four_cubes), three cubes of one colour each ending on a face that carries nothing (three_cubes_baryon); joins, not a route)\t18\t0\t'+D+'ColourCube.lean',
 'UNFILED(no door: StatementsV3.wilsonPartitionFunction N L beta is an absolutely convergent sum over lines of colour and anticolour through the faces (colour_sum), and colour is conserved modulo N at every link (colour_conserved); lines, not irreducible fluxes; joins, not a route)\t14\t0\t'+D+'ColourSum.lean']),
'dag/STATE.md':lambda s:rep(s,[
 ('`Vendor.Whole.Dec23.CubeGlue.{CubeFlux, FluxSum}`, `RH.CubeGlue`, 56 theorems,','`Vendor.Whole.Dec23.CubeGlue.{CubeFlux, FluxSum, Colour, ColourCube, ColourSum}`, `RH.CubeGlue`, `RH.ColourGlue`, 125 theorems,'),
 ('how the flux through the cubes of the 4D `SU(2)` lattice is tied (Tom: "Build the cube gluing in 4D"),','how the flux through the cubes of the 4D lattice is tied, for `SU(2)` and for the colour group (Tom: "Build the cube gluing in 4D", "push this to be in colour charge  gauge"). `SU(2)`,'),
 ('here it is one for each face. No door (joins). For a general assignment the amplitude is an integral (the 6j symbols are not here),','here it is one for each face. **Colour** (`RH.ColourGlue`, `SU(N)` with `sunHaar N`): a flux is an irreducible representation and has a direction, the opposite one being its anticolour (`char_bar`). By Schur\'s orthogonality (`glue_same`, `glue_apart`) the six faces of a cube, read outwards, carry one flux with weight `1/(dim)⁴` (`cube_colour`): for `SU(3)` `1/81` for `3` or `3̄` all round and zero when a face disagrees (`colour_cube`). At a face `3` and `3̄` combine to nothing, `3` and `3` do not, and three `3`s do (`meson`, `no_diquark`, `baryon`: `∫ (tr U)³ dU = 1`), so three cubes of one colour each can end on a common face (`three_cubes_baryon`). The partition function of `wilsonAction N L β` is an absolutely convergent sum over lines of colour and anticolour through the faces, for every `β` and `L` (`colour_sum`), and colour is conserved modulo `N` at every link (`colour_conserved`). No door (joins). The octet is not proved irreducible and the expansion in all irreducible fluxes of `SU(N)` is not here. For a general assignment the amplitude is an integral (the 6j symbols are not here),')]),
'dag/YM_MAP.md':lambda s:after(s,lambda l:l.startswith('| 4D torus, SU(2), every `β > 0` | the partition function as a sum over fluxes'),['| 4D torus, SU(N), every `β` | the partition function as a sum over lines of colour and anticolour; colour conserved modulo `N` at every link; for SU(3) one colour round each cube, three equal colours meeting at a face. No gap | **in this tree**: `RH.ColourGlue.colour_sum`, `colour_conserved`, `colour_cube`, `baryon` |']),
}
