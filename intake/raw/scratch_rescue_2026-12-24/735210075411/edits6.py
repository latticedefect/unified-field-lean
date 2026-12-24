def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
def ins(s,lines,prev):
    L=[l for l in s.split('\n') if l not in lines]; i=[k for k,l in enumerate(L) if l==prev or l.startswith(prev+'\t')]; assert len(i)==1,(prev,i); L[i[0]+1:i[0]+1]=lines; return '\n'.join(L)
def after(s,start,new):
    L=s.split('\n'); i=[k for k,l in enumerate(L) if start(l)]; assert len(i)==1,i; L[i[0]+1:i[0]+1]=new; return '\n'.join(L)
D='Vendor/Whole/Dec23/CubeGlue/'; M='Vendor.Whole.Dec23.CubeGlue.'
EDITS={
'Vendor.lean':lambda s:ins(s,['import '+M+'Tetracode','import '+M+'TetracodeRoots'],'import '+M+'LatticeCode'),
'scripts/intake_modules.tsv':lambda s:ins(s,[f'{M}{m}\t{D}{m}.lean\t\t.\t\t\t' for m in('Tetracode','TetracodeRoots')],M+'LatticeCode'),
'dag/backlog.tsv':lambda s:after(s,lambda l:l.endswith('\t'+D+'LatticeCode.lean'),[
 'UNFILED(no door: the tetracode glues four copies of the colour lattice A2 into the record\'s E8 (Tom: "Build the tetracode"): the code is its own dual (tetracode_dual); a vector is in RH.GluedGenus.InE8Dbl exactly when it pairs to integers with the four copies and its four charges are a word (e8_glue); the central elements of SU(3)^4 that act trivially on the colour fluxes of the words are the words (centre_invisible); the first copy is that of RH.WallFlux (slot_zero); joins, not a route)\t18\t0\t'+D+'Tetracode.lean',
 'UNFILED(no door: the roots of E8 with a given word of charges are the choices of one state of the colour flux in each slot (roots_states): 27 for each of the eight words other than zero (card_rootsOf, roots_dim) and 24 for zero (card_rootsOf_zero), on RH.Thesis.PackingE8.e8RootsDbl; joins, not a route)\t17\t0\t'+D+'TetracodeRoots.lean']),
'dag/STATE.md':lambda s:rep(s,[
 ('ColourSum, LatticeCode}`, `RH.CubeGlue`, `RH.ColourGlue`, 179 theorems,','ColourSum, LatticeCode, Tetracode, TetracodeRoots}`, `RH.CubeGlue`, `RH.ColourGlue`, 214 theorems,'),
 ('gauge", "Build the lattice code"). `SU(2)`,','gauge", "Build the lattice code", "Build the tetracode"). `SU(2)`,'),
 ('(`codeword_decomp`, `faceCode_eq`, `planes_free`), over any commutative ring and every `L`. No door (joins).','(`codeword_decomp`, `faceCode_eq`, `planes_free`), over any commutative ring and every `L`. **The tetracode** (`Tetracode`, `TetracodeRoots`): the record\'s `E₈` (`RH.GluedGenus.InE8Dbl`) is four orthogonal copies of the colour lattice `A₂` glued by the self-dual words `(a, b, a + b, a + 2b)` over `ℤ/3` (`e8_glue`, `tetracode_dual`), the first copy that of `RH.WallFlux`; the roots with charges `w ≠ 0` are the choices of one state of the colour flux `1, 3, 3̄` in each slot (`roots_states`), so `240 = 24 + 8 · 27` (`card_rootsOf_zero`, `card_rootsOf`); and the central elements of `SU(3)⁴` that act trivially on the fluxes of the words are the words themselves (`centre_invisible`). No door (joins).')]),
}
