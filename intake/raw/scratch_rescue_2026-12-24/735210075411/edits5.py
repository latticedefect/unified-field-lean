def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
def ins(s,line,prev):
    L=[l for l in s.split('\n') if l!=line]; i=[k for k,l in enumerate(L) if l==prev or l.startswith(prev+'\t')]; assert len(i)==1,(prev,i); L.insert(i[0]+1,line); return '\n'.join(L)
def after(s,start,new):
    L=s.split('\n'); i=[k for k,l in enumerate(L) if start(l)]; assert len(i)==1,i; L[i[0]+1:i[0]+1]=new; return '\n'.join(L)
D='Vendor/Whole/Dec23/CubeGlue/'; M='Vendor.Whole.Dec23.CubeGlue.'
EDITS={
'Vendor.lean':lambda s:ins(s,'import '+M+'LatticeCode','import '+M+'FluxSum'),
'scripts/intake_modules.tsv':lambda s:ins(s,f'{M}LatticeCode\t{D}LatticeCode.lean\t\t.\t\t\t',M+'ColourSum'),
'dag/backlog.tsv':lambda s:after(s,lambda l:l.endswith('\t'+D+'ColourSum.lean'),['UNFILED(no door: the flux patterns that contribute to the 4D partition function are a code (Tom: "Build the lattice code"): over Z/N for the colour of SU(N) and Z/2 for the fluxes of SU(2) (colour_codeword, flux_codeword); cubes are words of weight six (cubeWord_mem, cubeWord_weight); every codeword is cubes plus six wrapped fluxes times six planes, over any commutative ring and any L (codeword_decomp, faceCode_eq, planes_free, colour_pattern); joins, not a route)\t54\t0\t'+D+'LatticeCode.lean']),
'dag/STATE.md':lambda s:rep(s,[
 ('CubeGlue.{CubeFlux, FluxSum, Colour, ColourCube, ColourSum}`, `RH.CubeGlue`, `RH.ColourGlue`, 125 theorems,','CubeGlue.{CubeFlux, FluxSum, Colour, ColourCube, ColourSum, LatticeCode}`, `RH.CubeGlue`, `RH.ColourGlue`, 179 theorems,'),
 ('"push this to be in colour charge  gauge"). `SU(2)`,','"push this to be in colour charge  gauge", "Build the lattice code"). `SU(2)`,'),
 ('and colour is conserved modulo `N` at every link (`colour_conserved`). No door (joins).','and colour is conserved modulo `N` at every link (`colour_conserved`). **The code** (`LatticeCode`): the patterns that obey the rule at every link are a code on the faces (`faceCode`), over `ℤ/N` for colour and `ℤ/2` for `SU(2)`, and every pattern that contributes is a codeword (`colour_codeword`, `flux_codeword`); a cube is a word of weight six, and every codeword is cubes plus its six wrapped (\'t Hooft) fluxes times six planes, which no cubes make (`codeword_decomp`, `faceCode_eq`, `planes_free`), over any commutative ring and every `L`. No door (joins).')]),
}
