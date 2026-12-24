# Wheeler-DeWitt wavefunctions for 5d BKL dynamics, automorphic _L_ -functions and complex primon gases 

Marine De Clerck, Sean A. Hartnoll and Ming Yang 

_Department of Applied Mathematics and Theoretical Physics, University of Cambridge, Cambridge CB3 0WA, UK_ 

## **Abstract** 

The near-singularity BKL dynamics of five dimensional gravity and supergravity (and also an extended four-dimensional supergravity) is known to be given by the billiard problem of a particle within a fundamental domain of the Bianchi groups _PSL_ (2 _, O_ ) _⊂ PSL_ (2 _,_ C), acting on H3. Here _O_ are the Gaussian or Eisenstein integers, which define a square or triangular lattice in C. The Wheeler-DeWitt wavefunctions near the singularity are, correspondingly, automorphic Maaß forms of _PSL_ (2 _, O_ ). We show how these wavefunctions are associated to certain _L_ -functions evaluated along their critical axis. Each of these _L_ -functions admits an Euler product representation over the complex primes _PO ⊂O_ . From this fact we write the _L_ -function as the trace over an auxiliary Hilbert space of charged harmonic oscillators, labeled by the complex primes _PO_ . In this way we have constructed a ‘dual’ primon gas partition function for the wavefunction of the universe close to a five dimensional cosmological singularity. 

1 

## **Contents** 

|**1**|**Introduction**|**2**|
|---|---|---|
||1.1<br>Primon gases for four-dimensional gravity . . . . . . . . . . . . . . . . . . . . . .|2|
||1.2<br>Cosmological billiards above four dimensions . . . . . . . . . . . . . . . . . . . . .|4|
|**2**|**Cosmological billiards in** H3|**5**|
||2.1<br>5_d_ gravity and Eisenstein integers . . . . . . . . . . . . . . . . . . . . . . . . . . .|5|
||2.2<br>5_d_ Einstein-Maxwell and Eisenstein integers . . . . . . . . . . . . . . . . . . . . .|7|
||2.3<br>4_d_ Einstein-Maxwell-axion-dilaton and Gaussian integers . . . . . . . . . . . . . .|8|
|**3**|**Automorphic forms on** H3|**9**|
||3.1<br>Wave equation and mode expansions . . . . . . . . . . . . . . . . . . . . . . . . .|9|
||3.2<br>The Gaussian domain<br>. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|10|
||3.3<br>The Eisenstein domain . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|11|
||3.4<br>Bianchi groups for the billiard domains . . . . . . . . . . . . . . . . . . . . . . . .|13|
|**4**|**Dilatations, Rotations and** _L_**-functions**|**16**|
||4.1<br>Symmetry algebra<br>. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|16|
||4.2<br>Fourier and Mellin decompositions<br>. . . . . . . . . . . . . . . . . . . . . . . . . .|17|
|**5**|**Complex primon gases**|**18**|
||5.1<br>Hecke relations . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|19|
||5.2<br>Euler product and automorphic primon gas partition function . . . . . . . . . . .|22|
||5.3<br>The simplest complex primon gas . . . . . . . . . . . . . . . . . . . . . . . . . . .|24|
||5.4<br>Numerical study of Hecke coefcients . . . . . . . . . . . . . . . . . . . . . . . . .|25|
||5.5<br>Averaged complex primon gas . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|26|
|**6**|**Discussion**|**28**|
|**A **|**Adelic perspective**|**30**|
|**B **|**Hecke operators**|**33**|
|**C **|**Hejhal’s algorithm**|**34**|



## **1 Introduction** 

## **1.1 Primon gases for four-dimensional gravity** 

It was argued by Belinsky-Khalatnikov-Lifshitz (BKL) that close to a spacelike singularity the equations of general relativity simplify dramatically [1]. Spatial points decouple from one another and evolve separately following a conservative chaotic dynamics, later called the cosmological billiard [2]. It is remarkable that, for four-dimensional gravity, the billiard domain is half of the fundamental domain of _PSL_ (2 _,_ Z) _⊂ PSL_ (2 _,_ R) acting on the hyperbolic plane H2 [3]. This fact connects the gravitational evolution to deep and well-studied mathematics. 

2 

The quantisation of the billiard problem gives a semiclassical Wheeler-DeWitt (WDW) quantisation of gravity close to a singularity [4]. There is no minisuperspace approximation in the BKL limit, as each point in space has decoupled and can be treated separately. Throughout, we will be considering the quantum dynamics of the metric at a fixed spatial point. The quantum eigenmodes _ψ_ WDW( _x, y_ ) of the billiard problem are precisely the odd automorphic forms of _PSL_ (2 _,_ Z), known as Maaß waveforms. These are central objects in the field of arithmetic quantum chaos [5–7]. Early work connecting quantum cosmology to arithmetic chaos, mostly in the context of minisuperspace models, is reviewed in [8]. 

We have recently established that every automorphic Wheeler-DeWitt eigenform has a corresponding primon gas partition function, given by an _L_ -function [9]: 

**==> picture [329 x 14] intentionally omitted <==**

Here the trace is over an auxiliary Hilbert space of non-interacting, charged oscillators labeled by prime numbers: 

**==> picture [258 x 26] intentionally omitted <==**

The operators _H_ and _θ · Q_ act diagonally with respect to the decomposition (2). The original primon gas established an analogous Hilbert space interpretation of the Riemann zeta function [10, 11]. The key mathematical input is the Euler product formula that transforms the partition function sum over integers into a product over primes. The connection in (1) is that the chemical potentials _{θp}_ determine the Fourier coefficients of the corresponding Maaß waveform. 

A direct relationship to the _L_ -function arises by taking a Mellin transform of the eigenform along the radial direction. Setting the H2 coordinates _x_ + _iy_ = _ρe[iθ]_ [12, 13]: 

**==> picture [345 x 26] intentionally omitted <==**

It is explained in [9] that this Mellin transform is equivalent to expressing the wavefunction in a basis of hyperbolic dilatation eigenstates. Whereas the primon gas partition function in (1) involves _L_ ( _s_ ) along the real axis, the _L_ -function in (3) is evaluated along the critical axis. According to the (generalised) Riemann hypothesis, this axis contains the nontrivial zeros _{tn}_ of the _L_ -function. The _L_ -function can be written as a Hadamard product over these zeros. The nontrivial zeros obey Wigner-Dyson statistics [14, 15], suggestive of an interpretation as the spectrum of an auxiliary complicated Hamiltonian. This Hamiltonian is distinct from the primon gas Hamiltonian and will not play a role in our discussion. 

In each of (1) and (3) above the data in the wavefunction of the universe is packaged into a collection of numbers, _{θp}_ or _{tn}_ . This data, we have noted, is associated to auxiliary Hilbert spaces. The association of a partition function to a quantum state, in particular, has had powerful consequences for gapped states with topological order [16] and is also at the heart of the dS/CFT correspondence [17, 18]. Our hope is that primon gases are the foundation of a dual formulation that could similarly illuminate the fate of spacetime at the singularity. 

3 

## **1.2 Cosmological billiards above four dimensions** 

The classical description of gravity will ultimately break down as the singularity is approached. To capture this emergence of microscopic physics, the dual primon gas partition functions (and/or Hamiltonians for the nontrivial zeros) will presumably need to be enhanced to incorporate stringy degrees of freedom and quantum gravitational effects. To understand how this works, it is natural to consider the cosmological billiards of a gravitational theory with a known UV completion. This approach has been taken in a series of works that have grappled with the quantum cosmological billiards of eleven dimensional supergravity [19–21].[1] Again remarkably, in this case the billiard dynamics unfolds within the fundamental domain in H9 of a modular group over the integral octonians, called octavians. 

Our eventual objective is to develop a primon gas description of the Maaß waveforms for eleven dimensional supergravity. The theory of modular invariance over the octonians O remains to be fully developed. However, there is a natural path from the H2 cosmological billiard of four-dimensional gravity to the H9 cosmological billiard of eleven dimensional supergravity. It has been shown that there is a close connection between the integers of normed division algebras (R _,_ C _,_ H _,_ O) and generalised modular groups [24, 25]. The corresponding fundamental domains are within H2 _,_ H3 _,_ H5 and H9 and all arise as the cosmological billiard of simple gravitational theories [26, 27, 24]. In this paper we take the first step along this path and derive the dual primon gas description of H3 cosmological billiards. The billiard will be the fundamental domain of certain modular subgroups of _PSL_ (2 _,_ C), arising from simple gravitational theories. 

We will consider three gravitational theories. These are (i) pure gravity in five dimensions, (ii) Einstein-Maxwell theory in five dimensions and (iii) Einstein-Maxwell-axion-dilaton (EMAD) theory in four dimensions. The latter two cases also arise as supergravity theories, as we describe below. In §2 we review the cosmological billiard for these theories, obtained in [2, 27]. Using coordinates ( _x_ 1 _, x_ 2 _, y_ ) for H3, the billiard domains involve triangular subregions of the complex plane _x_ 1 + _ix_ 2 that are associated to the Eisenstein and Gaussian integers, Z[ _ω_ ] and Z[ _i_ ]. These are sets of complex integers, corresponding to the simplest triangular and square lattices in C. A crucial fact for us will be that these integers admit prime factorisation over a set of complex prime numbers. We will denote the integers by _O_ and the corresponding primes by _PO_ . 

With the billiard domains in hand, in §3 we review the construction of the WDW wavefunctions _ψ_ WDW( _x_ 1 _, x_ 2 _, y_ ) for the cosmological billiards (e.g. [28, 29]). Similarly to the case of four dimensional gravity, these are odd Maaß waveforms, now invariant under _PSL_ (2 _, O_ ). 

In §4 we express the wavefunctions in terms of _L_ -functions, generalising (3) to our higher dimensional setting. Because _SL_ (2 _,_ C) includes commuting rotation and dilatation generators, each wavefunction leads to family of _L_ -functions labeled by an angular momentum eigenvalue _n_ in addition to a dilatation eigenvalue _t_ . Introducing polar coordinates ( _ρ, ϑ, φ_ ) on H3, 

**==> picture [420 x 28] intentionally omitted <==**

The _L_ -functions are again evaluated along their critical axis, which is expected to contain the nontrivial zeroes of the function. 

> 1Within pure gravity, BKL chaos persists up to ten spacetime dimensions [22, 23]. 

4 

In §5 we review the Euler product formula for our _PSL_ (2 _, O_ ) automorphic waveforms, via Hecke relations for the Fourier coefficients (e.g. [28]). This allows us to associate the WDW wavefunction to a primon gas partition function 

**==> picture [378 x 12] intentionally omitted <==**

This relationship is the result that our paper build up to. The partition function in (5) generalises the primon gas (1) to a gas of oscillators labelled by complex primes, so that the Hilbert space: 

**==> picture [261 x 26] intentionally omitted <==**

As in the previous §1.1, the operators _H, θ · Q_ and _L_ are diagonal with respect to the decomposition (6). The partition function in (5) is therefore a product of partitions functions _z_ p for the individual primes. 

In the remainder of §5 we make a few observations about the complex primon gas. We show that the oscillator partition function for a single complex prime can be written in the suggestive ¯ form _z_ p = tr (1 _/_ p) _[A] s_[p] + _n_ (1 _/_ p) _[A] s_[p] _−n_ , for operators _A_[p] _s±n_[that][have][some][resemblance][to][Virasoro] � � charges _{L_ 0 _, L_ 0 _}_ . We also perform numerical computations of the prime Fourier coefficients for a fixed wavefunction and verify that the associated ‘Hecke eigenvalues’ follow a Sato-Tate semicircle distribution. Finally, we use the known Kesten-McKay distribution of prime Fourier coefficients among different automorphic _L_ -functions to average the primon gases over different WDW energy levels. As in [9], the averaged primon gas has a fermionc character and the averaged oscillators acquire a degeneracy that grows with _|_ p _|_ . We end with a few comments in §6. 

## **2 Cosmological billiards in** H3 

In this section we will review the cosmological billiards of three gravitational theories, quoting results from [2, 24, 27]. These theories have in common that the billiard domain is within hyperbolic upper half-space, 

**==> picture [305 x 15] intentionally omitted <==**

This space is equipped with the metric 

**==> picture [285 x 27] intentionally omitted <==**

## **2.1** 5 _d_ **gravity and Eisenstein integers** 

Pure five-dimensional gravity has the action 

**==> picture [272 x 25] intentionally omitted <==**

The corresponding cosmological billiard is obtained from the Hamiltonian constraint. To write down this constraint, the four-metric on a spatial slice can be written using an Iwasawa decom- 

5 

position as [2] 

**==> picture [286 x 33] intentionally omitted <==**

Here the _βi_ ( _x_ ) are functions on the spatial slice and the _θi_ ( _x_ ) =[�] _j[θ][ij]_[(] _[x]_[)] _[dx][j]_[are][one-forms] such that _θij_ is an upper-diagonal matrix with unit entries along the diagonal. In particular, this means that the local volume of the spatial slice is _e[−]_[�] _i[β][i]_[(] _[x]_[)] . Towards the singularity the volume goes to zero. To leading order in this limit it is found that the _θi_ ( _x_ ) freeze while the _βi_ ( _x_ ) undergo free motion that is bounded by ‘walls’ [2]. For any given fixed spatial point _x_ , let _πi_ be the momentum conjugate to _βi_ . The free motion is determined by the Hamiltonian constraint, which takes the form (for each spatial point independently) 

**==> picture [291 x 37] intentionally omitted <==**

At the walls, the motion undergoes an instantaneous bounce. 

In pure five-dimensional gravity there are ‘curvature’ and ‘symmetry’ walls. Taken together, the set of dominant walls is 

**==> picture [317 x 12] intentionally omitted <==**

These restrict the scale factors to a region in superspace. This region is made more transparent by the following change of variables, 

**==> picture [409 x 61] intentionally omitted <==**

This transformation is similar to going to Milne coordinates, and has two consequences. Firstly, the Hamiltonian constraint (11) becomes 

**==> picture [287 x 15] intentionally omitted <==**

Secondly, the walls (12) become 

**==> picture [396 x 23] intentionally omitted <==**

The expression (14) says that evolution in _τ_ is given by free motion on three dimensional hyperbolic space, H3, defined in (7) and (8). The walls in (15) are all independent of _τ_ . The final three walls in (15) define an equilateral triangle in the ( _x_ 1 _, x_ 2) plane, illustrated in Fig. 1. Superspace evolution must be within this triangle. We will return to the first wall in (15) later. 

It will be crucial later that the equilateral triangle is closely related to the Eisenstein integers 

**==> picture [304 x 14] intentionally omitted <==**

6 

**==> picture [448 x 135] intentionally omitted <==**

**----- Start of picture text -----**<br>
0.6 0.6 0.6<br>0.4 0.4 0.4<br>0.2 0.2 0.2<br>x 2 x 2 x 2<br>0.0 0.0 0.0<br>-0.2 -0.2 -0.2<br>-0.4 -0.4 -0.4<br>0.0 0.2 0.4 0.6 0.8 0.0 0.2 0.4 0.6 0.8 0.0 0.2 0.4 0.6 0.8<br>x 1 x 1 x 1<br>**----- End of picture text -----**<br>


Figure 1: Triangular domains in the ( _x_ 1 _, x_ 2) plane for the cosmological billiards of the three theories discussed. From left to right: 5d gravity (equilateral), 5d Einstein-Maxwell (hemi-equilateral) and 4d Einstein-Maxwell-axion-dilaton (isosceles right-angled). The first two domains relate to Eisenstein integers while the final one relates to Gaussian integers. 

These integers form a triangular lattice in C, related to the root system of the Lie algebra _A_ 2. In §3.3 we will see that the interior of the equilateral triangle in Fig. 1 is the fundamental domain of the symmetry group of this lattice acting on C. This symmetry group is generated by translations by Eisenstein integers and rotations by _±ω_ . Upon incorporating the _y_ direction, the full billiard (15) will be seen to be the fundamental domain of a modular group over Z[ _ω_ ], now acting on H3. 

## **2.2** 5 _d_ **Einstein-Maxwell and Eisenstein integers** 

A Maxwell field can be added to the theory we have just considered, 

**==> picture [309 x 27] intentionally omitted <==**

A five-dimensional Chern-Simons term can further be added to the Einstein-Maxwell theory (17), giving the bosonic sector of minimal 5 _d_ supergravity. The Chern-Simons term does not alter the dominant walls below and hence our considerations also apply to the supergravity theory [27]. 

The Maxwell field leads to additional ‘electric’ walls, while itself freezing towards the singularity. Thus, the cosmological billiard dynamics involves only the four scale factors considered above. The dominant walls are now found to be 

**==> picture [284 x 12] intentionally omitted <==**

As previously, the change of variables (13) maps the Hamiltonian constraint to the hyperbolic form (14). The walls (18) become 

**==> picture [376 x 24] intentionally omitted <==**

The allowed triangular domain in the ( _x_ 1 _, x_ 2) plane is shown in Fig. 1. It is a hemi-equilateral triangle, half of the equilateral domain we found previously for pure five-dimensional gravity. This smaller triangle is also closely related to the Eisenstein integers, as we will explain in §3.3, and to the root system of the Lie algebra _G_ 2. Upon extending to include the _y_ direction, the full billiard (19) will again be the fundamental domain of a modular group over Z[ _ω_ ], acting on H3. 

7 

## **2.3** 4 _d_ **Einstein-Maxwell-axion-dilaton and Gaussian integers** 

Consider now four-dimensional gravity coupled to a Maxwell field, an axion and a dilaton [27] 

**==> picture [383 x 33] intentionally omitted <==**

This Lagrangian is equivalent, in the billiard regime where the axion _χ_ becomes constant, to pure four dimensional _N_ = 4 supergravity truncated to a single graviphoton [30], after performing an _SL_ (2 _,_ R) transformation [31]. 

In (20), the axion and Maxwell field freeze near the singularity, while the dilaton undergoes free motion together with the three scale factors. The Hamiltonian constraint is now [2] 

**==> picture [303 x 36] intentionally omitted <==**

Here _πϕ_ is the momentum conjugate to the dilaton. The dominant restrictions on the motion come from the symmetry walls, the ‘electric’ wall for the axion and the ‘magnetic’ wall for the Maxwell field, such that [27] 

**==> picture [287 x 26] intentionally omitted <==**

The dominant walls in (22) are similar to (18) previously, but the Hamiltonian constraint (21) is not the same as (11). Therefore, a different change of variables is needed to map the problem onto motion in H3. We may set 

**==> picture [407 x 29] intentionally omitted <==**

This maps the Hamiltonian constraint (21) into the hyperbolic form (14). The walls become 

**==> picture [369 x 23] intentionally omitted <==**

The allowed domain in the ( _x_ 1 _, x_ 2) plane is an isosceles right-angled triangle, shown in Fig. 1. The right-angled triangular domain in Fig. 1 is now closely related to the Gaussian integers 

**==> picture [262 x 12] intentionally omitted <==**

These integers form a square lattice in C, related to the root system of the Lie algebra _C_ 2. The symmetry group of this lattice is generated by translations by Gaussian integers and rotations by _i_ . In §3.2 below we explain that the interior of the right-angled triangle in Fig. 1 is the fundamental domain of this symmetry group, enhanced by a further reflection. Upon incorporating the _y_ direction, the full billiard (24) will be seen to be the fundamental domain of a modular group over Z[ _i_ ], acting on H3. 

8 

## **3 Automorphic forms on** H3 

## **3.1 Wave equation and mode expansions** 

Wheeler-DeWitt quantisation near the singularity means a canonical quantisation of the Hamiltonian constraint (14). This suffers from an ordering ambiguity and also an ambiguity in the conformal factor of the DeWitt metric, that is not fixed classically. These issues are subleading in the semiclassical regime that can be reliably discussed. A simple procedure is to quantise the constraint as written in e.g. (11), with a flat DeWitt metric. One can then transform the quantum wave equation to hyperbolic coordinates. This is equivalent to writing down a covariant wave equation using the DeWitt metric. Following this procedure, the general solution is 

**==> picture [333 x 25] intentionally omitted <==**

where the _ck_ are coefficients and each mode obeys 

**==> picture [367 x 21] intentionally omitted <==**

See [32] for further discussion of (26), including the exponentially decaying term and the choice of sign of the oscillating term. Our focus in the remainder is on the eigenmodes (27). 

The wave equation (27) is the quantum analogue of the free motion Hamiltonian constraint (14). The analogue of the bounces is that the wavefunction must vanish at the walls, 

**==> picture [258 x 22] intentionally omitted <==**

With these boundary conditions there will be a discrete spectrum of allowed _εk_ . We will see in §3.4 that these are Maaß cusp forms. A potential continuous spectrum from non-holomorphic Eisenstein series is absent as these are not compatible with the boundary conditions. 

We have seen in (15), (19) and (24) that only one of the constraints involves the _y_ coordinate, and the remaining three define a triangle in the ( _x_ 1 _, x_ 2) plane. This fact enables a further mode expansion, wherein each _ψk_ is decomposed in terms of modes that are supported in the allowed triangles, as we now explain. We will drop the _k_ label in the remainder, it is understood that we are considering a single ‘energy level’ at a time. Then, let us write 

**==> picture [324 x 26] intentionally omitted <==**

where _Kiε_ ( _λy_ ) is a modified Bessel function that vanishes towards large _y_ and the modes obey 

**==> picture [322 x 14] intentionally omitted <==**

The allowed values of _λ_ will be determined below, by imposing that these modes vanish on the boundary of the appropriate ( _x_ 1 _, x_ 2) plane triangle. Finally, the coefficients _aλ_ are determined by imposing vanishing at the remaining wall, 

**==> picture [344 x 13] intentionally omitted <==**

9 

As is familiar from the conventional Schrödinger equation, the coefficients _ck_ in the energy level expansion (26) will be determined by initial conditions, while the ‘Fourier’ coefficients _aλ_ of the individual levels (29) are fixed by boundary conditions. 

The three triangles of Fig. 1 have the nontrivial property that the Dirichlet eigenmodes (30) are given by a finite superposition of trigonometric functions, see e.g. [33]. This is ultimately due to their close relation to the three two dimensional algebras _C_ 2, _G_ 2 and _A_ 2. We can consider the Gaussian and Eisenstein cases separately. 

## **3.2 The Gaussian domain** 

We will discuss the isosceles right-angled triangle in Fig. 1 first, as this is the simplest case. The ( _x_ 1 _, x_ 2) plane modes are clearly 

**==> picture [364 x 12] intentionally omitted <==**

with _λ_[2] = (2 _π_ )[2] ( _m_[2] + _n_[2] ) for positive integers _m, n_ and _m_ = _n_ . We obtain (32) by solving the problem on the [0 _,_ 2[1][]] _[ ×]_[ [0] _[,]_[1] 2[]][square][and][then][imposing][vanishing][along][the][diagonal] _[x]_[1][=] _[ x]_[2][.] The modes in (32) have the following symmetries 

**==> picture [335 x 12] intentionally omitted <==**

The first three of these transformations generate the symmetry group of the Gaussian integer lattice, given by translations and 90 degree rotations, as noted below (25). These can be used to extend any function from the [0 _,_[1] 2[]] _[ ×]_[ [0] _[,]_[1] 2[]][square][to][the][entire][plane.][The][final][transformation] in (33) imposes vanishing along the lower boundary of this square. Combining this reflection with the generators of the symmetry group not only imposes vanishing on all boundaries of the ¯ square, but also along the diagonal _x_ 1 = _x_ 2. This last fact follows from _f_ ( _z_ ) = _−f_ ( _iz_ ). We therefore see that the right-angle triangle in Fig. 1 is the natural domain for a Dirichlet problem associated to the Gaussian integers. 

It will be convenient to write (32) in the form 

**==> picture [291 x 27] intentionally omitted <==**

where _z_ = _x_ 1 + _ix_ 2 (the function is not holomorphic in _z_ ) and the sum is over a finite set of complex numbers _µ_ = _µ_ 1 + _iµ_ 2 that have a fixed modulus. The bracket is defined as 

**==> picture [300 x 12] intentionally omitted <==**

The minus sign in this bracket will be convenient for writing the Hecke operators later. The factor of _i_ in the bracket in (34) will allow a unified discussion of the Gaussian and Eisenstein cases. As rotation by _i_ is a symmetry in (33), this factor is innocuous. We may now see how the symmetry conditions (33) fully determine the modes, up to normalisation. The translational symmetries require _µ_ 1 and _µ_ 2 to be integer. At a fixed _λ_ this allows for eight independent coefficients in (34), which we can enumerate as follows. Letting _µ_ 0 = _m_ + _in_ , the possible labels 

10 

¯ are _µ_ = _i[j] µ_ 0 and _µ_ = _i[j] µ_ 0, with _j_ = 0 _,_ 1 _,_ 2 _,_ 3. The other symmetries then imply that 

**==> picture [358 x 12] intentionally omitted <==**

These seven relations fix all eight coefficients in terms of, for example, _bµ_ 0. The expression (34) then reproduces (32), up to an overall normalisation. 

Assembling the different modes into the full waveform we may therefore write 

**==> picture [324 x 27] intentionally omitted <==**

Here _ψ_ ( _z, y_ ) must obey (33). Equivalently, the _bµ_ coefficients must obey (36). The sum in (37) is over all Gaussian integers _m_ + _in_ . Cases with _m_ = _n_ or with one of _m_ or _n_ equal to zero vanish due to the symmetries. The unfixed _bm_ + _in_ coefficients must be determined by the remaining Dirichlet condition (31). We will see shortly that this is equivalent to demanding modular invariance of _ψ_ ( _z, y_ ) over Z[ _i_ ]. 

## **3.3 The Eisenstein domain** 

We noted below (16) that the equilateral triangle in Fig. 1 is closely related to the Eisenstein integers. For these integers, the analogous symmetries to (33) are 

**==> picture [348 x 12] intentionally omitted <==**

The first three of these transformations are symmetries of the Eisenstein lattice (these symmetries also include the transformation _z �→−z_ , discussed in §3.4 below). The two translational symmetries can be used to map all points in the plane into the hexagon shown in Fig. 2. The rotational symmetry can then be used to further map the points into a rhombus, also shown in 

**==> picture [181 x 175] intentionally omitted <==**

**----- Start of picture text -----**<br>
0.6<br>0.4<br>0.2<br>x 2 0.0<br>-0.2<br>-0.4<br>-0.6<br>-0.6 -0.4 -0.2 0.0 0.2 0.4 0.6<br>x 1<br>**----- End of picture text -----**<br>


Figure 2: A function defined in the shaded equilateral triangle and vanishing on the boundaries of the triangle can be extended to the entire plane using the transformations (38). A reflection extends the function to the rhombus shown, Eisenstein rotations extend it to the hexagon shown, and Eisenstein translations will then extend it to the entire plane. The function vanishes along the dashed lines shown. 

11 

the figure. Conversely, the first three transformations can be used to extend any function from the rhombus to the entire plane. The final transformation in (38) is a reflection that imposes vanishing of the function along the boundary of the rhombus at _x_ 1 =[1] 2[.][Combining][this][re-] ¯ flection with a translation gives _f_ ( _z_ ) = _−f_ ( _−z_ ), and hence the function must also vanish along _x_ 1 = 0. Rotations by _ω_ therefore imply that the function furthermore vanishes along the lines arg _z_ = _±[π]_ 6[.][A][function][obeying][(][38][)][therefore][vanishes][on][the][three][boundaries][of][the][equilat-] eral triangle in Fig. 1, which is thus seen to be the natural domain for the Dirichlet problem associated to the Eisenstein integers. 

As in the Gaussian case, we may look for a trigonometric solution to the constraints in (38) in a form analogous to (34). The translational invariance conditions in (38) imply that the ‘momenta’ must live in the dual lattice 

**==> picture [267 x 25] intentionally omitted <==**

Writing a general element of _Z_ [ _ω_ ] as _m_ + _ωn_ and then taking the norm of the the dual lattice elements in (39), the eigenvalues in (30) are seen to be 

**==> picture [296 x 25] intentionally omitted <==**

Combining all of these modes together as in (37) we now obtain 

**==> picture [327 x 30] intentionally omitted <==**

Here the bracket is as defined previously in (35) and the _i_ in the bracket is natural given (39). At a fixed eigenvalue _λ_[2] there are now twelve independent coefficients. These are labeled by ¯ _µ_ = ( _−ω_ ) _[j] µ_ 0 and _µ_ = ( _−ω_ ) _[j] µ_ 0, with _j_ = 0 _,_ 1 _,_ 2 _,_ 3 _,_ 4 _,_ 5 and where now _µ_ 0 = _m_ + _ωn_ . The remaining symmetries in (38) imply that[2] 

**==> picture [325 x 14] intentionally omitted <==**

These five relations reduce the twelve independent coefficients down to two, for example _bµ_ 0 and _b−µ_ ¯0. In contrast to the Gaussian case, then, the symmetries do not fully fix the mode. 

The remaining modes can be classified by their sign under a further reflection 

**==> picture [307 x 12] intentionally omitted <==**

The choice of a definite sign here fully fixes the mode, up to normalisation. The explicit modes, written in terms of trigonometric functions, are given in [33]. For the hemi-equilateral triangle in Fig. 1 we must choose the odd mode in order to impose Dirichlet boundary conditions along the real axis. For the equilaterial triangle in Fig. 1, however, all required Dirichlet boundary conditions are already in place from (38). Therefore we may keep both modes in (43) and the eigenvalue associated to a given _µ_ 0 is doubly degenerate. The symmetric wavefunction vanishes if and only if at least one of _m, n_ or _m − n_ is zero. The antisymmetric wavefunction vanishes if 

> 2 2 It may be useful to recall at this point that the Eisenstein integers have six units _{±_ 1 _, ±ω, ±ω }_ . 

12 

and only if at least one of _m, n_ or _m − n_ is zero, or if _m_ = 2 _n, n_ = 2 _m_ or _m_ + _n_ = 0. 

## **3.4 Bianchi groups for the billiard domains** 

To understand the symmetries in (33) and (38) in terms of a modular group, we should describe the action of _PSL_ (2 _,_ C) on the upper half space model of H3. It is convenient to package the ( _z, y_ ) coordinates into a hermitian matrix as 

**==> picture [291 x 34] intentionally omitted <==**

The hyperbolic metric (8) can then be written as 

**==> picture [303 x 23] intentionally omitted <==**

This expression is clearly invariant under 

**==> picture [259 x 14] intentionally omitted <==**

for any _γ ∈ GL_ (2 _,_ C). This action preserves the hermiticity of _M_ . However, in order to preserve the determinant of _M_ we require in addition that det _γ_ = 1, so that 

**==> picture [307 x 34] intentionally omitted <==**

Thus (46) defines an action of _PSL_ (2 _,_ C) on H3. We may write this very explicitly as 

**==> picture [359 x 28] intentionally omitted <==**

At the conformal boundary _y_ = 0, the map (48) becomes a Möbius transformation 

**==> picture [257 x 24] intentionally omitted <==**

Using (48), the translational symmetries in (33) and (38) can be recognised as the _PSL_ (2 _,_ C) transformations 

**==> picture [331 x 34] intentionally omitted <==**

where _X_ = 1 _, i_ in (33) and _X_ = 1 _, ω_ in (38). The rotational symmetry in (38) can be obtained as the _PSL_ (2 _,_ C) transformation 

**==> picture [324 x 34] intentionally omitted <==**

while _twice_ the rotational symmetry in (33), i.e. a rotation by 180 rather than 90 degrees, is 

13 

obtained from the _PSL_ (2 _,_ C) transformation 

**==> picture [323 x 34] intentionally omitted <==**

We will return to this point shortly. 

The most important step we will take in this section is to incorporate inversions, which we have not discussed yet. The inversion transformation _S ∈ PSL_ (2 _,_ C) is, using (48), 

**==> picture [359 x 34] intentionally omitted <==**

This transformation sends 

**==> picture [280 x 26] intentionally omitted <==**

and therefore leaves the locus _|z|_[2] + _y_[2] = 1 invariant. We recall from (31) that the wavefunction must vanish on this locus. More immediately, however, we can use (54) to map any point in H3 into a point with _|z|_[2] + _y_[2] _≥_ 1, which can then be inside the billiard domain. 

The elements of _PSL_ (2 _,_ C) just discussed generate the modular groups (see e.g. [34, 28]) 

**==> picture [384 x 12] intentionally omitted <==**

The generators listed above obey relations following from their matrix definitions. These modular groups are both Euclidean Bianchi groups because Z[ _i_ ] and Z[ _ω_ ] are the rings of integers in Q( _[√] −_ 1) and Q( _[√] −_ 3), respectively. These integers admit a Euclidean algorithm, a fact we will make use of in later sections. The group _PSL_ (2 _,_ Z[ _i_ ]) is also called the Picard group. 

The fundamental domains of the modular groups we have just described are plotted in e.g. [28]. We can consider the two cases in turn. The fundamental domain of _PSL_ (2 _,_ Z[ _ω_ ]) is made up of all points in the rhombus in Fig. 2, extended in the _y_ direction but with _y_ constrained to be above the ‘dome’ _|z|_[2] + _y_[2] = 1. The billiard domains (15) and (19) are a little smaller than this fundamental domain. However, we have understood how this works out in the previous §3.3. To impose that the wavefunction vanish on all sides of the equilateral triangle ¯ we require oddness under the reflection _z →−z_ . It follows that wavefunctions in the equilateral Eisenstein billiard domain are equivalent to Z[ _ω_ ]-automorphic functions on H3 that are odd under this reflection symmetry. That is, we have established that the WDW quantum billiard wavefunctions for the pure gravity theory in §2.1 can be characterised as: 

**==> picture [376 x 34] intentionally omitted <==**

Furthermore, the wavefunctions (41) decay towards the cusp at _y →∞_ , and therefore define odd Maaß cusp forms. 

We also saw in §3.3 that to impose vanishing on all sides of the hemi-equilateral triangle we ¯ furthermore require oddness under _z → z_ . We could directly impose a further reflection symmetry, but a nicer way to reduce the domain was given in [24]. The modular group _PSL_ (2 _,_ Z[ _ω_ ]) 

14 

admits an index two extension by the _PSL_ (2 _,_ C) transformation 

**==> picture [336 x 34] intentionally omitted <==**

which is not in _PSL_ (2 _,_ Z[ _ω_ ]). It is shown in [24] that the extended group is the semi-direct product _PSL_ (2 _,_ Z[ _ω_ ]) ⋊ 2 (our _A_ = _SS_ 2, in the notation of [24]). Combining (57) with a ¯ rotation by _ω_ gives the symmetry transformation _z →−z_ . Oddness under the reflection _z →−z_ then implies oddness under _z → z_ ¯, as desired. It follows that the WDW quantum billiard wavefunctions for the Einstein-Maxwell theory in §2.2 are given by the odd Maaß forms: 

**==> picture [410 x 33] intentionally omitted <==**

The fundamental domain of _PSL_ (2 _,_ Z[ _i_ ]) is made up of the rectangle [0 _,_ 2[1][]] _[ ×]_[ [] _[−]_[1] 2 _[,]_[1] 2[]][in][the] _z_ plane, extended in the _y_ direction above the ‘dome’ _|z|_[2] + _y_[2] = 1. This is, again, larger than the Gaussian billiard domain (19). Imposing oddness under the reflection _z → z_ ¯, as in (33), will reduce the domain down to [0 _,_[1] 2[]] _[ ×]_[ [0] _[,]_[1] 2[]][.][However,][a][further][reduction][is][needed][in][order] to obtain the isosceles right-angled triangle in Fig. 1. The issue is that in (33) we furthermore imposed invariance under rotations by _i_ , but (52) shows that only rotations by twice that amount are in _PSL_ (2 _,_ Z[ _i_ ]). The rotation that we need is instead the _PSL_ (2 _,_ C) transformation 

**==> picture [336 x 34] intentionally omitted <==**

which is not in _PSL_ (2 _,_ Z[ _i_ ]). However, it is shown in [24] that _B_ can be added to the modular group, giving an index two extension of the group to _PSL_ (2 _,_ Z[ _i_ ]) ⋊ 2. Therefore, the WDW quantum billiard wavefunctions for the EMAD theory in §2.3 are odd Maaß forms obeying 

**==> picture [383 x 34] intentionally omitted <==**

Because _ψ_ ( _z, y_ ) = _ψ_ ( _−z, y_ ) from the first line of (60), we could have equivalently imposed ¯ _ψ_ ( _z, y_ ) = _−ψ_ ( _−z, y_ ) in the second line of (60). That choice of reflection would emphasise the similarity with the previous cases (56) and (58). 

We end this section with two brief comments. Firstly, as we mentioned already, the extensions of the modular groups discussed above can equivalently be thought of as an additional choice of even- or odd-ness within the usual modular group. This is the perspective taken in [28]. Secondly, in addition to the Maaß forms there is the non-holomorphic Eisenstein series which has a continuous spectrum. However, the Eisenstein series is even under _z �→−z_ ¯ and therefore does not satisfy our Dirichlet boundary conditions. 

15 

## **4 Dilatations, Rotations and** _L_ **-functions** 

In this section we will Mellin transform the automorphic WDW wavefunctions of §3 into a sequence of _L_ -functions. This is the result advertised in (4) above. There is an extra step compared to the case of four-dimensional gravity [9] because of the larger symmetry group of H3 compared to H2: In addition to a Mellin transform in the radial direction, we must Fourier decompose in an angular direction. This produces an _L_ -function for each angular momentum mode. In §5 we will construct the primon gas partition functions for these _L_ -functions. 

## **4.1 Symmetry algebra** 

The Lie algebra of infinitesimal isometries of H3 is so(3 _,_ 1) = _[∼]_ sl(2 _,_ C). This is a six dimensional algebra generated by two translations 

**==> picture [285 x 12] intentionally omitted <==**

a rotation and a dilatation 

**==> picture [348 x 13] intentionally omitted <==**

and two generators of special conformal transformations 

**==> picture [337 x 34] intentionally omitted <==**

It is immediately noted that 

**==> picture [255 x 12] intentionally omitted <==**

so that states can have simultaneous angular momentum and dilatation eigenvalues. 

The Casimir of this algebra is precisely the Laplacian (27) on H3: 

**==> picture [386 x 15] intentionally omitted <==**

It follows that the automorphic state _ψ_ is in a representation of sl(2 _,_ C) with _C_ 2 = _−_ (1+ _ε_[2] ). The representation can be identified precisely by constructing the two commuting copies of sl(2 _,_ R) inside sl(2 _,_ C): _K±_ = _K_ 1 _± iK_ 2, _T±_ = _T_ 1 _∓ iT_ 2, _D±_ = _D ∓ iR_ . The sl(2 _,_ R) generators define Casimirs _C_ 2 _±_ . One finds that _C_ 2 = _C_ 2+ = _C_ 2 _−_ . The equality of the sl(2 _,_ R) Casimirs combined with _C_ 2 = _−_ (1 + _ε_[2] ) corresponds to a particular principal series representation of sl(2 _,_ C) where a certain discrete label vanishes and a certain continuous label _s_ = _ε_ , see e.g. [35]. As in [9], the boundary scaling dimension associated to this (unitary) representation will be complex. That is, as _y →_ 0 solutions to the Laplace equation behave as _y_[1] _[±][iε]_ . 

It will be helpful to introduce spherical coordinates ( _ρ, ϑ, φ_ ) on H3, defined as 

**==> picture [330 x 12] intentionally omitted <==**

16 

In these coordinates the rotation and dilatation operators simplify to 

**==> picture [283 x 12] intentionally omitted <==**

## **4.2 Fourier and Mellin decompositions** 

In this subsection we are going to express the Maaß waveforms 

**==> picture [316 x 26] intentionally omitted <==**

obtained in (37) and (41), as a sum over rotation and dilatation eigenstates. The value of _α_ in (69) depends on the integer lattice _O_ : For Gaussian integers, _α_ = 2 _π_ , while for Eisenstein integers, _α_ =[4] _[π]_[Finally,][recall][that] _[z]_[=] _[ x]_[1][ +] _[ ix]_[2][.] ~~_√_~~ 3[.] 

The Jacobi–Anger expansion expresses the phase in (69) in terms of Bessel functions, 

**==> picture [351 x 31] intentionally omitted <==**

Here we used the polar coordinates (67) and defined the argument by 

**==> picture [280 x 15] intentionally omitted <==**

From (70) we obtain the Fourier modes in _φ_ of the Maaß waveform (69) as 

**==> picture [405 x 58] intentionally omitted <==**

From (68), this is equivalent to expressing the waveform in a basis of rotation eigenstates. The periodicity of the Maaß form depends on the symmetry of the underlying triangle. Accounting for the reflection symmetries across the edges of the triangle, waveforms corresponding to the three triangles in Fig. 1 have angular periodicity[2] 3 _[π][,][π]_ 3[and] _[π]_ 2[.][The][corresponding] _[ψ][n]_[s][are][therefore] only nonzero for _n_ divisible by 3 _,_ 6 and 4, respectively. 

We may now furthermore perform a Mellin transform on the Fourier modes (72), thereby expressing the wavefunction in a simultaneous basis of rotation and dilatation eigenstates. From (68), the delta function normalisable dilatation eigenstates are _ρ[−][it]_ . Therefore we define 

**==> picture [301 x 44] intentionally omitted <==**

where we define the _L_ -function (the label _−_ will be useful later) 

**==> picture [291 x 33] intentionally omitted <==**

17 

and the angular part is given in terms of a hypergeometric function, note that _Fn_ = _F−n_ , 

**==> picture [439 x 72] intentionally omitted <==**

Here _ρ_ ¯ is a rescaling of _ρ_ such that in the second line of (73) we have been able to separate out the sum over _µ_ from the integral. 

Under the inversion map (54) followed by the reflection _z →−z_ ¯, that imposes oddness of the Maaß forms, we have 

**==> picture [294 x 28] intentionally omitted <==**

If we use this transformation in (73), we deduce that _Mn_ ( _t, ϑ_ ) = _−Mn_ ( _−t, ϑ_ ).[3] This fact then gives a reflection formula for the _L_ -function, which is most elegantly stated as 

**==> picture [277 x 12] intentionally omitted <==**

where the xi function 

**==> picture [365 x 15] intentionally omitted <==**

In Appendix A we explain how the xi function (79) and its reflection formula (78) are naturally interpreted in an adelic framework. Such reflection formulae are a defining feature of _L_ -functions. 

The result (73) is the relation advertised in (4). We have shown that the WDW wavefunctions in a basis of dilatation and rotation eigenstates are proportional to certain _L_ -functions (74) along the fixed line Re( _s_ ) = 1 of the reflection (78). This line is where the nontrivial zeros of the function are expected to lie, according to the generalised Riemann hypothesis. This structure is very similar to the case of _SL_ (2 _,_ Z) Maaß forms [9]. The differences are firstly that the Dirichlet coefficients in the _L_ -function (74) are labeled by nontrivial integer rings _O_ and secondly that an _n_ -dependent phase multiplies the Dirichlet coefficients in (74). 

## **5 Complex primon gases** 

The logic so far has been as follows. In §2 we reviewed the billiard domains arising from the nearsingularity dynamics of certain gravity theories. In §3 we reviewed how WDW eigenfunctions in these domains are given by automorphic Maaß forms on H3. We have just seen in §4 that when expressed in a dilatation and angular momentum basis the eigenfunctions are _L_ -functions evaluated along their critical axes. 

In this section we will relate the _L_ -function (74) to a trace over an auxiliary Hilbert space 

**==> picture [442 x 41] intentionally omitted <==**

> Given that _ψn_ ( _ρ, ϑ_ ) _∼ e[−][α][|][µ][|]_[ cos] _[ ϑρ]_ at large _ρ_ , this integral is absolutely convergent for all complex _t_ . 

18 

of oscillators. This is the dual primon gas. The key step here is an Euler product formula. To be able to write this formula we will need to review prime factorisation in our rings of integers _O_ , and also the Hecke relations that allow all Dirichlet coefficients to be expressed in terms of prime coefficients, i.e. those with _µ ∈PO_ . Our discussion here will closely follow [28]. 

## **5.1 Hecke relations** 

In this subsection we will explain how the _bµ_ coefficients in (69) can be expressed in terms of the prime coefficients. There will be a complication with imposing oddness under the reflection ¯ _z �→−z_ . Therefore, to start with, we consider 

**==> picture [315 x 26] intentionally omitted <==**

¯ which are invariant under _PSL_ (2 _, O_ ) only, without any parity requirement under _z �→−z_ .[4] To highlight this weaker invariance, we have denoted the coefficients by _cµ_ rather than _bµ_ . 

In Appendix B we recall the existence of Hecke operators. These operators are self-adjoint on _PSL_ (2 _, O_ )-invariant functions, commuting amongst themselves and also with the Laplacian on H3. Therefore, there exists a complete set of joint eigenfunctions for the Laplacian and Hecke operators. Taking (80) to be an eigenfunction of the Hecke operators one finds that the _cµ_ coefficients are the Hecke eigenvalues and must therefore be real. Furthermore, for any _µ, ν ∈O_ , and in a convention where _c_ 1 = 1, one obtains the Hecke relations: 

**==> picture [269 x 29] intentionally omitted <==**

The sum here is over all common divisors of _µ_ and _ν_ , modulo units (this is what the _×_ indicates). 

The relations (81) can be used to construct all coefficients out of the prime and unit coefficients. This is possible because both of our rings _O_ are unique factorisation domains: non-zero and non-unit elements of these rings can be written uniquely as a product of primes in _PO_ , up to ordering and multiplication by units. That is, for all _µ ∈O_ one can write 

**==> picture [351 x 27] intentionally omitted <==**

where _u_ is a unit, the p _i_ are complex primes and there are _nu_ = _|O[×] |_ units in total. Here _×_ denotes the units in a ring. The units allow the argument of the primes to be constrained to the range shown in (82). Recall that the units for the Gaussian integers are Z[ _i_ ] _[×]_ = _{±_ 1 _, ±i}_ and units for the Eisenstein integers are Z[ _ω_ ] _[×]_ = _{±_ 1 _, ±ω, ±ω_[2] _}_ . Thus _nu_ = 4 and 6, respectively. We will characterise the primes for both rings shortly. Thus from (81) we have 

**==> picture [356 x 13] intentionally omitted <==**

**==> picture [364 x 13] intentionally omitted <==**

> 4We will see below that the index two extensions of the modular groups, discussed in §3.4, are enforced by the Hecke relations together with choices for the unit coefficients. 

19 

Here ( _µ, ν_ ) is the greatest common divisor. The first of these relations allows a coefficient to be broken up, multiplicatively, into prime power and unit factors. The second relation allows the prime power coefficients to be expressed, recursively, in terms of prime coefficients. To give explicit examples we must describe the Gausssian and Eisenstein primes. 

The prime Eisenstein and Gaussian integers can both be understood from the fate of the ordinary (‘rational’) primes in Z when embedded into these rings. The ordinary primes are either inert, ramify or split. That is, they either remain prime, can be written as the square of a prime or can be written as a product of two primes. This leads to different classes of primes in _O_ , as we now briefly review. We can restrict to primes in the domain (82). Gaussian primes are of the form either _(a) m_ + _in_ with _m, n ̸_ = 0 and _m_[2] + _n_[2] a prime, which will be in 4N + 1 or equal to 2, or _(b)_ a prime _p ∈_ 4N + 3. Case _(b)_ comes from inert rational primes while case _(a)_ comes from rational primes that split (those in 4N + 1) or ramify (the case of 2 = _−i_ (1 + _i_ )[2] ). Thus, for example, in the Gaussian integer case we have 

**==> picture [377 x 15] intentionally omitted <==**

All Gaussian primes p with _|_ p _| <_ 500 are shown in Fig. 3. On the other hand, the Eisenstein 

**==> picture [394 x 243] intentionally omitted <==**

**----- Start of picture text -----**<br>
300 300<br>200 200<br>100 100<br>0 0<br>-100 -100<br>-200 -200<br>-300 -300<br>0 100 200 300 400 500 0 100 200 300 400 500<br>Re( p ) Re( p )<br>Im)( p Im)( p<br>**----- End of picture text -----**<br>


Figure 3: Gaussian (left) and Eisenstein (right) primes with _|_ p _| <_ 500. 

primes are elements of the form either _(a) m_ + _nω_ where _m_[2] + _n_[2] _− mn_ is a prime in 3N + 1 or _(b)_ a prime _p_ in 3N + 2 or _(c)_ 1 _− ω_ . These cases respectively correspond to rational primes that split, are inert or ramify (because 3 = _−ω_[2] (1 _− ω_ )[2] ). Thus, for example, in the Eisenstein integer case we have 

**==> picture [387 x 14] intentionally omitted <==**

All Eisenstein primes p with _|_ p _| <_ 500 are shown in Fig. 3. 

The first Hecke relation (83) applies, in particular, when one of _µ_ or _ν_ is a unit, as we saw 

20 

in (85) and (86). There is some freedom in choosing the Hecke coefficients for the units. For the Gaussian case, invariance under rotation by _i_ forces us to take _cµ_ = 1 for all units. For the Eisenstein case the choice _cµ_ = 1 for all units is again consistent with the symmetries and corresponds to the smaller triangle in Fig. 1. The associated Hecke eigenfunctions are then invariant under multiplication by any unit. The other choice allowed by the symmetries in (42) is 1 = _c_ 1 = _cω_ = _cω_ 2 = _−c−_ 1 = _−c−ω_ = _−c−ω_ 2. This choice with minus signs corresponds to the even sector of the equilateral triangle. The choice with all plus signs is the odd sector of the equilateral triangle in Fig. 1. The need to fix the unit Hecke coefficients gives a further perspective on the extension of the modular groups by (57) and (59). The smaller triangle has a bigger symmetry group. We see, again, that the extension of the groups is equivalent to choosing a certain evenness property of the automorphic forms. See Fig. 3 in [28]. 

The reflection _z �→−z_ ¯ is more problematic than the rotations we have just discussed. Unlike the case of _PSL_ (2 _,_ Z) Maaß forms [9], this reflection does not commute with the Hecke operators [28]. In particular, odd Maaß forms cannot be eigenfunctions of the Hecke operators. This can be seen from the fact that either (36) or (42), for the Gaussian and Eisenstein cases respectively, imply that _b_ 1 = _−b_ 1 = 0. In contrast, the first Hecke eigenvalue _c_ 1 = 0 (see Appendix B). However, we can construct odd and even Maaß forms by taking a linear superposition of the Hecke eigenforms (80) 

**==> picture [307 x 15] intentionally omitted <==**

The two Maaß forms constructed in this way have the same _ε_ eigenvalue, although in cases where the Hecke eigenform is even then there is no corresponding odd Maaß form [29]. In terms of the coefficients, (87) is equivalent to taking 

**==> picture [262 x 23] intentionally omitted <==**

Recall that we have set _c_ 1 = 1. Our interest is in odd waveforms defined by the _b[−] µ_[.][In Appendix] C we see that (88) is invertible, and hence all odd waveforms come from antisymmetrising a Hecke eigenform. It will be the Hecke eigenforms that connect most directly to a primon gas. 

Given a Hecke eigenform (80) we can construct the _L_ -functions 

**==> picture [290 x 34] intentionally omitted <==**

The phase term here is an instance of a Hecke character [36] for the Gaussian and Eisenstein integers. From (88), this _L_ -function is related to _L_ -functions built from the _b[±] µ_[by] 

**==> picture [296 x 14] intentionally omitted <==**

We encountered _L[−] n_[(] _[s]_[)][previously][in][(][74][).][Recalling][that][the] _[c][µ]_[are][real,][for][real] _[s]_[we][have] _L[−] n_[(] _[s]_[)][=][Im] _[ L][n]_[(] _[s]_[)][.] As we saw in §4.2, however, we are also interested in complex _s_ . Our comment about invertibility, below (88), implies that every _L[−] n_[(] _[s]_[)][comes][from][a][pair] _[L][±][n]_[(] _[s]_[)] according to (90). In the following §5.2 it will be the _Ln_ ( _s_ ) that have a direct interpretation as a primon gas partition function. To write down the reflection law for the _Ln_ ( _s_ ) we can define a 

21 

xi function _ξn_ ( _s_ ) exactly as in (79), just with _L[−] n_[(] _[s]_[)] _[ →][L][n]_[(] _[s]_[)][.][Then][we][have][that] 

**==> picture [278 x 12] intentionally omitted <==**

Note that _ξ±n_ are exchanged under this reflection. 

The _L_ -functions (89) are not independent, in the sense that all of the _cµ_ can be extracted from any one of them. Due to the Hecke relations, it is sufficient to extract the prime coefficients. A Mellin transform (called a Perron transform in this context) can be used to extract all of the terms in (89) with a given magnitude _|µ|_ , i.e. to obtain[�] _|ν|_ = _|µ|[c][ν][e][−][in]_[ arg(] _[ν]_[)][.][When] _[µ]_[=][p][is][a] prime, the only possible _ν_ with the same magnitude are p or p multiplied by units. The unit factors can be turned into an overall constant using Hecke relations (cf. (94) below). This leaves at most a sum of two terms: _c_ p _e[−][in]_[ arg(][p][)] + ~~_c_~~ p _[e][in]_[ arg(][p][)][.][Because][the][Hecke][eigenvalues][are][real,] we can then determine _c_ p and ~~_c_~~ p[uniquely][from][the][value][of][this][sum.] 

## **5.2 Euler product and automorphic primon gas partition function** 

The _Ln_ ( _s_ ) functions (89) associated with Hecke eigenforms admit an Euler product representation 

**==> picture [364 x 68] intentionally omitted <==**

The first and second steps here follow from the two Hecke relations (83) and (84), respectively. The prefactor due to the units is 

**==> picture [336 x 32] intentionally omitted <==**

Here _u_ 0 is a generator for the units, e.g. _u_ 0 = _i_ for the Gaussians and _u_ 0 = _−ω_ for Eisenstein integers. We have used _cuj_ 0[=] _[ c] u[j]_ 0[, from (][83][).][Recall that the number of units] _[ n] u_[is 4 for Gaussian] and 6 for Eisenstein. We can evaluate the sum in (94) in the three cases of interest. As discussed above, for the Gaussian case all _cu_ = 1 while for the Eisenstein case either again all _cu_ = 1 or _cu_ = _−c−u_ = 1, now with _u_ = 1 _, ω, ω_[2] . Thus we obtain that the only nonzero coeffients are, respectively, 

**==> picture [340 x 17] intentionally omitted <==**

The nonzero values of _n_ are the same as noted previously for the Maaß forms below (72). 

The Ramanujan conjecture that _|c_ p _| ≤_ 2 is corroborated numerically [28, 29]. With this assumption it is convenient to introduce angles _θp_ such that 

**==> picture [259 x 13] intentionally omitted <==**

22 

In terms of these angles we can write (93) as 

**==> picture [380 x 31] intentionally omitted <==**

As in [9], we can recognise the factors in (97) as partition functions of charged bosonic oscillators. This fact allows (97) to be interpreted as a trace over the Fock space of these oscillators, as we now explain. 

For each prime p _∈PO_ , consider a pair of oscillators with creation operators _b[†]_ p[and] _[c][†]_ p[.][Let] the Hamiltonian, charge and ‘angular momentum’ of these oscillators be 

**==> picture [292 x 20] intentionally omitted <==**

**==> picture [292 x 40] intentionally omitted <==**

Then we have the complex primon gas partition function: 

**==> picture [349 x 40] intentionally omitted <==**

We see that _s_ plays the role of a temperature, _iθ_ p is an imaginary chemical potential and _in_ is an imaginary ‘angular velocity’. With (101) we have obtained our advertised result (5), extending the correspondence between Wheeler-DeWitt eigenforms and primon gas partition functions [9] to cases where the cosmological billiards unfolds in a modular domain of H3. 

We may re-write the partition function (101) in a suggestive way as follows. The partition function is a product of the individual partition functions _z_ p for each complex prime p. From (101), these may be written as 

**==> picture [302 x 21] intentionally omitted <==**

Here we have set 

**==> picture [318 x 15] intentionally omitted <==**

and where 

**==> picture [257 x 26] intentionally omitted <==**

¯ Here we see that (102) has a certain resemblance to a torus CFT partition function _∝_ tr _q[L]_[0] _q[L]_[¯][0] , � � with _q_ given by the complex prime 1 _/_ p. Furthermore, from our discussion above we have that _s ± n_ are eigenvalues of _−D ± iR_ , which are proportional to _L_ 0 and _L_ 0 in the sl(2 _,_ C) algebra. This may suggest that (102) can be realised as a sector of a modular invariant theory on a torus. The _t_ p coefficients in (104) appear naturally in the adelic discussion of Appendix A. 

23 

## **5.3 The simplest complex primon gas** 

The expression (101) involves terms for every complex prime. We have not used the fact that the primes can be classified as inert, split and ramified. It is not clear to us that this structure will be useful in (101) as we do not have enough control over arg(p) and _θ_ p. For completeness we will now briefly describe the simplest complex primon gases, which are the Dedekind zeta functions (see e.g. [36], ch.7 §5). We will see that the structure of the complex primes is useful in this case. For the Gaussian and Eisenstein integers, the Dedekind zeta function is 

**==> picture [318 x 31] intentionally omitted <==**

Recall that _nu_ is the number of units. Here _|µ|_ is the usual magnitude of a complex number. We have written (105) in a way that brings out the similarities to (97), although this is not the most conventional normalisation. Like (97), it is clear that (105) is the partition function of a gas of oscillators labeled by complex primes. The oscillators are now neutral. 

Consider the ratio of the Dedekind zeta function to the Riemann zeta function. We may use the correspondence between complex primes and ordinary primes, described above, to write 

**==> picture [370 x 131] intentionally omitted <==**

This is a well-known relation [36]. In these expressions _p_ is an ordinary (‘rational’) prime. We defined the different types of prime above and below (85). The contribution from primes that split is squared in _ζO_ , these are contributions from a complex prime and its complex conjugate. In the final expression _L_ ( _s, χO_ ) is the Dirichlet _L_ -function associated to the Dirichlet characters 

**==> picture [423 x 47] intentionally omitted <==**

These are totally multiplicative functions, which is why the Euler product formula in (108) holds. These two characters are often denoted _χ−_ 4 and _χ−_ 3, respectively. The results above show that the Dedekind zeta function is a standard primon gas partition function multiplied by an ‘index’ that weights the oscillators according (110). See [37, 38] for other weighted primon gases. 

The Dirichlet characters can be written as 

**==> picture [339 x 26] intentionally omitted <==**

24 

Using these expressions, the Dirichlet _L_ -functions can be written in terms of polylogarithms as 

**==> picture [388 x 26] intentionally omitted <==**

These are rather featureless functions at positive _s_ , without zeros or poles. Both the Dirichlet _L_ -functions and Dedekind zeta function obey a reflection formula [36]. 

## **5.4 Numerical study of Hecke coefficients** 

A large number of eigenvalues and eigenfunctions of the hyperbolic Laplacian in our modular domains have been computed in [29] based on Hejhal’s algorithm [39], and improvements thereof [40]. The arithmetic properties of the domains and the corresponding existence of Hecke operators suggest that the spectral statistics should be Poisson, as is indeed verified numerically [28]. 

While the spectral statistics look integrable, the individual wavefunctions appear random. The in-wavefunction randomness is manifested in the distribution of Hecke eigenvalues _cµ_ . For a fixed energy level _ε_ the Sato-Tate conjecture asserts that prime Hecke coefficients should follow a Wigner semicircle distribution. Using Hejhal’s algorithm, as described in [40] and summarised in Appendix C, we computed prime Hecke eigenvalues associated to a fixed energy eigenfunction for both the Gaussian and Eisenstein billiards. A normalised histogram of these coefficients is shown in Fig. 4. The distribution is indeed consistent with a Wigner semicircle 

**==> picture [450 x 192] intentionally omitted <==**

**----- Start of picture text -----**<br>
nW  ( x ) = [1] 1  − [x] [2] (113)<br>π � 4 [.]<br>0.35 0.35<br>0.30 0.30<br>0.25 0.25<br>0.20 0.20<br>0.15 0.15<br>0.10 0.10<br>0.05 0.05<br>0.00 0.00<br>-2 -1 0 1 2 -2 -1 0 1 2<br>x x<br>)(nx )(nx<br>**----- End of picture text -----**<br>


Figure 4: Left: Distribution of the first 650 prime Hecke eigenvalues _c_ p associated to the Gaussian waveform at _ε ≈_ 25 _._ 7239. Right: Distribution of the first 1000 _c_ p associated to the Eisenstein waveform at _ε ≈_ 24 _._ 5033. In both cases the solid curve shows the Wigner semicircle _nW_ ( _x_ ). 

The Fourier coefficients _b[−]_ p[of][the][Maaß][waveform][are][obtained][as][differences][of][Hecke][eigen-] values _c_ p _− c_ ¯p, according to (88). If _c_ p and _c_ ¯p are statistically independent, then _b[−]_ p[will][be] distributed as the convolution of two semicircle distributions. Fig. 5 shows that, indeed, the prime Fourier coefficients are distributed according to this convolution. 

25 

**==> picture [446 x 142] intentionally omitted <==**

**----- Start of picture text -----**<br>
0.6<br>0.5<br>0.5<br>0.4 0.4<br>0.3 0.3<br>0.2 0.2<br>0.1 0.1<br>0.0 0.0<br>-2 -1 0 1 2 -2 -1 0 1 2<br>x x<br>)(nx )(nx<br>**----- End of picture text -----**<br>


Figure 5: Distribution of the first 1300 prime Fourier coefficients _b[−]_ p[for][the][two][odd][Maaß] waveforms corresponding to Hecke eigenvalues shown in Fig. 4. The solid curves shows the convolution of two Wigner semicircle distributions. 

## **5.5 Averaged complex primon gas** 

The primon gases (101) exist for each energy level _εk_ , with different sets of coefficients _{θ_ p _[k][}]_[.] Consider a fixed prime p and vary the energy level. In this section we restore the label _k_ . The coefficients are known to follow the Kesten-McKay distribution 

**==> picture [346 x 36] intentionally omitted <==**

This is the result in [41], with _p →|_ p _|_[2] in the complex case as _|_ p _|_[2] is the number of equivalence classes modulo the complex prime p. Recall that _−_ 2 _≤ c[k]_ p _[≤]_[2][by][the][Ramanujan][conjecture.] We have verified (114) numerically, see appendix C. 

Following [9] we may use (114) to average the logarithm of the primon gas partition functions (101) over the energy levels: 

**==> picture [415 x 69] intentionally omitted <==**

Similarly to the case considered in [9], the averaged expression (115) looks like the logarithm of the Witten index of a fermionic primon gas — the overall minus sign has disappeared — with an oscillator degeneracy that grows with the prime magnitude _|_ p _|_ . 

The unaveraged partition function (89) is a sum that only converges absolutely for Re _s >_ 2. This is the regime in which the Euler product expression (97) is valid, and indeed the logarithm of (97) gives a sum over primes that converges absolutely for Re _s >_ 2. The averaged result (115) is obtained in this regime of absolute convergence. However, the averaged logarithm is given in (115) by a sum that converges absolutely for Re _s >_ 1. The improved convergence of the averaged logarithm means that it is possible to produce plots of the averaged quantity down to lower values of _s_ directly using the sum over primes and without analytic continuation. We will do this shortly. However, as noted in [9] and again below, the extension of the averaged logarithm 

26 

to lower _s_ can have different analytic properties (divergences) than the analytic continuation of the unaveraged partition functions. 

Potential divergences arise from the large prime contribution to the sum (115). These can be extracted using known facts about the asymptotic distribution of rational prime numbers. We may first separate the sum into inert and split rational primes (the single ramified prime is irrelevant for the asymptotic behaviour, and so we ignore it here) 

**==> picture [449 x 33] intentionally omitted <==**

Here we have used the fact that the inert primes are real and that the split primes produce a complex conjugate pair of complex primes. In a slight abuse of notation we use _±_ arg( _p_ ) to denote the argument of the complex primes associated to the split rational prime _p_ . We see in (116) that the averaged logarithm is real at real _s_ even while the individual _L_ -functions are not real. This occurs because the distribution (114) does not distinguish between a complex prime and its complex conjugate. 

It is known that the rational primes are equally divided between the split and inert primes. This is closely related to Dirichlet’s theorem on arithmetic progressions. It follows that both of _x_ these sets have prime counting functions _π_ ( _x_ ) _∼_[1] 2 log _x_[.][Furthermore,][the][Hecke][equidistribution] theorem says that the angles of split primes are equidistributed on the unit circle as the magnitude of the prime tends to infinity. Thus the asymptotic contribution to (116) is 

**==> picture [395 x 63] intentionally omitted <==**

The second term in the second line here follows from the fact that, recalling the discussion around (95) above, the nonzero _n_ ’s are either multiples of _nu_ or _[n]_ 2 _[u]_[.][In both cases the final integral in the] first line vanishes unless _n_ = 0. The series with _n ̸_ = 0 are thus seen to have better convergence properties due to phase cancellations, and can be extended below _s_ = 1. 

The expression (118) suggests that the averaged logarithm of the partition function has divergences at _s_ = 1 and _s_ =[1] 2[.][In][fact,][we][will][now][see][that][numerical][results][show][that][while] there is a divergence at _s_ = 1 when _n_ = 0, there is no divergence for _n ̸_ = 0. We believe that this occurs due to subleading corrections to the second term in (117) canceling the divergence in the first term. One way to get a handle on the subleading corrections is to expand the logarithm in (115), to obtain a sum over Hecke _L_ -functions — these have known analytic properties, but one still needs to grapple with the sum. The numerical results are shown in Fig. 6 

In Fig. 6 we plot the exponential of the averaged logarithm. This is a proxy for an averaged _L_ -function. Divergences such as (118) in the logarithm lead to zeros in this plot. The _n_ = 0 plots in the figure are indeed seen to head towards zero at _s_ = 1, as suggested by (118). The vanishing is smoothed out due to the truncation of the numerical sum over primes (this sum converges rather slowly). Furthermore, the Eisenstein and Gaussian _n_ = 0 plots become the same towards _s_ = 1, consistent with the universal behaviour of the divergence in (118). The plots with _n ̸_ = 0 

27 

**==> picture [318 x 199] intentionally omitted <==**

**----- Start of picture text -----**<br>
1.2<br>1.0<br>0.8<br>0.6<br>0.4<br>0.2<br>0.0<br>0.0 0.5 1.0 1.5 2.0 2.5 3.0<br>s<br><br>)( s An<br>Ln<br>log e<br>**----- End of picture text -----**<br>


Figure 6: Exponential of the averaged primon gas partition functions (115). The sums have been performed using all complex primes with _|_ p _| <_ 1000. Solid curves are from Eisenstein primes and dashed curves are from Gaussian primes. The bottom two curves are for _n_ = 0 while the top two curves are for _n_ = 3 (Eisenstein) and _n_ = 4 (Gaussian). 

in Fig. 6, in contrast, vanish at neither _s_ = 1 nor _s_ = 2[1][.] 

Let us discuss further the vanishing of the _n_ = 0 curves in Fig. 6. The unaveraged _L_ - functions are not expected to have zeros at _s_ = 1. This is because (recall §5.1) the _L_ -functions are built from Hecke eigenforms rather than the Maaß forms directly. The Hecke eigenforms do not have definite parity and therefore are not forced to vanish anywhere. The exception to this last statement are the _L_ -functions with _n_ = 0 that are even under _s ↔_ 2 _− s_ , from (91). The evenness of the _L_ -function in this case entails that the _n_ = 0 Fourier mode of odd Maaß forms vanishes identically, but does not require the Hecke eigenform _L_ -function to vanish at _s_ = 1. The vanishing of the averaged _n_ = 0 _L_ -function in Fig. 6 is similar to a phenomenon seen in [9], where it was noted that even and odd _L_ -functions have the same average. That paper also made illustrative plots of individual _L_ -functions. We have not been able to make reliable plots here as the individual _L_ -functions must be calculated using the full Dirichlet series and these converge slowly for _s ∼_ 1. 

## **6 Discussion** 

As explained in the introduction, this work can be viewed as a step towards obtaining a dual partition function for the quantum cosmological dynamics of ten or eleven dimensional supergravity. One point that we have understood in going from four to five spacetime dimensions is the need to express the WDW wavefunctions in a basis of both dilatation and rotation eigenstates. The next step in this endeavour will be to consider the quaternionic modular symmetry associated to seven dimensional cosmological billiards. A clear challenge here, in relation to prime factorisation, will be the noncommuting nature of quaternions. 

Within the H3 quantum billiards that we have considered in this paper, the suggestive similarity in (102) of the fixed prime partition function with a CFT parition function may deserve 

28 

further consideration. 

More broadly, there are several important open questions regarding a WDW approach to cosmological billiards. We will briefly mention a few of these now. Some of these (and others) were discussed in [9]. 

From a gravitational point of view, the decoupling of spatial points deserves greater scrutiny. Away from the strict BKL limit the curvature term in the Hamiltonian constraint equation will couple different points. This term becomes most important close to bounces off of a curvature wall. It should be possible to incorporate these couplings as a perturbation about the decoupled BKL dynamics. It would be very instructive, at both a classical and quantum level, to study the interacting many-body billiards problem that emerges. 

A not-entirely-satisfactory aspect of our discussion is that the primon gas partition function is most naturally defined in the regime where the Euler product representation makes sense, Re _s >_ 2, while the WDW wavefunction is defined on the critical line Re _s_ = 1. In [9] we obtained an integral transform giving the primon gas partition function directly in terms of the wavefunction. It would be nice to obtain an inverse expression for the wavefunction directly in terms of primon gas quantities, without any need for analytic continuation. This would be analogous to how the bulk wavefunctions of topologically ordered states, such as quantum Hall wavefunctions, are written explicitly in terms of boundary partition function data [16]. In [9] we reviewed how the ‘approximate functional equation’ can evaluate the _L_ -function on the critical axis in terms of the Dirichlet coefficients. It may be possible to get the primon gas data _{θ_ p _}_ on the critical axis using ‘symmetrised Euler products’ instead of the approximate functional equation, e.g. [42, 43]. 

The fact that each WDW eigenfunction potentially connects to two distinct auxiliary quantum systems — the primon gas and the putative Hamiltonian whose spectrum gives the nontrivial zeros — appears to be an embarrassment of riches. In [9] we recalled how the ‘explicit formula’ connects the spectrum of zeros to the prime Dirichlet coefficients, which are the data that defines the primon gas. It may be possible to use the explicit formula to obtain a direct connection between physical quantities in these two systems. 

Many considerations of black hole evaporation assume a Schwarzschild interior, in which the Einstein-Rosen bridge grows all the way to the singularity. This has the consequence that the spacelike singularity extends far away from the ‘corner’ that causally connects to the exterior in the final moments of evaporation. See e.g. Fig. 13 in [44] for the causal structure. In contrast, with BKL dynamics the interior volume collapses to zero, while the expanding direction alternates chaotically between the three spatial directions. See [32] for a recent discussion. Therefore, on average, the extent of all three dimensions must individually go to zero. This seems likely to result in all of the singularity being within a Planck length of the ‘corner’ when the black hole becomes Planck sized. This, in turn, may make it easier for the full interior evolution to reconnect back to the exterior. For example, from an exterior point of view the black hole can transition to an excited string state once it evaporates to the string scale [45–47]. An interior description should be consistent with this phenomenon. Matching the interior and exterior processes will likely be easier if all of the interior ends up accessible to the exterior. This perspective also strongly motivates the inclusion of stringy effects in BKL dynamics. It would be fascinating to investigate these questions in more detail. 

29 

Finally, we have recalled in §5.5 that the prime Fourier coefficients are distributed among different WDW eigenfunctions according to the Kesten-McKay law (114). This distribution encodes combinatorial information on closed walks in large random graphs where each node has degree _|_ p _|_[2] . This fact may suggest that there is a graph-theoretic interpretation of a typical near-singularity quantum state, possibly leading to an emergent geometrical description. The Sato-Tate semi-circle distribution also suggests, of course, an intriguing link to random matrices and emergent geometry. 

## **Acknowledgements** 

It is a pleasure to acknowledge helpful discussions with Tom Hartman, Jon Keating, Axel Kleinschmidt and Adam Levine. This work has been partially supported by STFC consolidated grant ST/T000694/1. SAH is partially supported by Simons Investigator award #620869. MY is supported by a Gates Scholarship (#OPP1144). MDC is supported by a Leverhulme Early Career Fellowship. 

## **A Adelic perspective** 

In this Appendix we show that the reflection formula (91) admits an adelic interpretation, as is to be expected for _L_ -functions. Our discussion will follow closely that in [9] for _SL_ (2 _,_ Z) automorphic primon gases. The additional step is to account for the complex nature of the primes. In an adelic analysis one first defines ‘local’ Γ factors for every finite place p and for the Archimedean place _∞_ . These factors are Fourier transforms of suitable multiplicative characters, parametrised by ( _θ_ p _, n_ ) and the complex variable _s_ . The reflection formula is then shown to be equivalent to the ‘global’ statement that the adelic product of these factors equals 1. 

In what follows we briefly review the required completions of _K ≡_ Q[ _i_ ], construct the associated additive characters and use the adelic formalism to re-express the reflection formula. For definiteness we focus on Gaussian primes; the Eisenstein case is completely analogous. References for this formalism include [48, 36]. 

**Archimedean place:** The Archimedean completion of _K_ is C. Given _z ∈_ C, the additive character is defined to be 

**==> picture [288 x 14] intentionally omitted <==**

¯ **Split primes:** When a rational prime _p_ factors as _p_ = pp, every _z ∈ K_ admits the p-adic expansion, for some ordp( _z_ ) _≡ N_ , 

**==> picture [328 x 27] intentionally omitted <==**

because there are _p_ = _|_ p _|_[2] residue classes modulo p. The definition of _N_ is that _a−N_ is the first nonzero coefficient. The p-adic numbers _K_ p are produced by Cauchy completion with respect to 

30 

the metric _|z|_ p = _|_ p _|_[ord][p][(] _[z]_[)] . The map 

**==> picture [344 x 29] intentionally omitted <==**

identifies _K_ p = _[∼]_ Q _p_ , where Q _p_ are the ordinary _p_ -adics. For _z ∈ K_ p we therefore set 

**==> picture [291 x 15] intentionally omitted <==**

where _{·}p_ denotes the _p_ -adic fractional part. The fractional part is made up of the negative _j_ powers in (120) and defines a real number in the exponent of (122). It is necessary to take the fractional part because the infinite series of positive powers does not define a real number. 

**Inert primes:** If _p_ remains inert, write 

**==> picture [345 x 26] intentionally omitted <==**

Passing to the Cauchy completion yields _Kp_ = _[∼]_ Q _p_ [ _i_ ]. Decomposing _z ∈ Kp_ into real and imaginary parts defines the additive character 

**==> picture [289 x 14] intentionally omitted <==**

**Ramified prime:** For Gaussian integers the ramified prime is _p_ = 2 = _−i_ (1+ _i_ )[2] = _−i_ p[2] . The p-adic expansion and completion work in the same way as the split prime case. That is, for all _z ∈ K_ we have 

**==> picture [304 x 27] intentionally omitted <==**

The additive character, however, must be defined slightly differently. We again use (122) to define _e_ p( _z_ ) but now the map _f_ p : _K_ p _−→_ Q _p_ is taken to be 

**==> picture [313 x 28] intentionally omitted <==**

This map is no longer surjective [36], but is still well-defined because p _[j]_ + ¯p _[j]_ is always a power of 2 and hence the map produces a term in Q2. 

**Adelic product:** With the additive characters at hand, we may note that for all _z ∈ K_ , 

**==> picture [271 x 27] intentionally omitted <==**

The split primes appear in the combination _e_ p( _z_ ) _e_ ¯p( _z_ ) = exp(4 _πi{_ Re _z}p_ ), using the fact that _f_ ¯p( _z_ ) = _f_ p(¯ _z_ ). From the construction above, the ramified prime also appears as exp(4 _πi{_ Re _z}_ 2). Thus (127) follows from the fundamental (and simple) result in _p_ -adic analysis that 

**==> picture [283 x 26] intentionally omitted <==**

31 

**Multiplicative characters:** For a finite place p and _n ∈_ Z let 

**==> picture [312 x 16] intentionally omitted <==**

where again _|z|_ p _≡|_ p _|_[ord][p][(] _[z]_[)] and ordp( _z_ ) was defined above (120), it is the negative of the number of factors of p in the prime decomposition of _z_ . For the Archimedean place we define 

**==> picture [299 x 28] intentionally omitted <==**

These multiplicative characters also obey an adelic relation, for all _z ∈ K_ , 

**==> picture [281 x 27] intentionally omitted <==**

This follows from considering the prime factorisation of _z_ , the same way that the classic adelic formula[�] _α[|][x][|][α]_[= 1][is][established.] 

**Local** Γ **factors:** For all _α ∈{∞,_ p _}_ the local Γ factor is the Fourier transform 

**==> picture [316 x 28] intentionally omitted <==**

Here the Archimedean measure is _dµ_ ( _x_ ) = 2 _d_[2] _z_ and the measure of the integer _p_ -adics _µ_ (Zp) = 1. Thus we have, for the Archimedean place (cf. [48], pg. 319), 

**==> picture [327 x 43] intentionally omitted <==**

The _p_ -adic integrals may be performed, for non-ramified places (cf. [48], pg. 322), 

**==> picture [424 x 64] intentionally omitted <==**

In the first line we are summing over the contribution from _z_ with fixed ordp( _z_ ) = _m_ . The factor of �1 _/|_ p _|_[2] _[m] −_ 1 _/|_ p _|_[2(] _[m]_[+1)][�] is the volume of this contribution. The final term in the first line is the contribution with ordp( _z_ ) = _−_ 1. The contributions from ordp( _z_ ) _< −_ 1 vanish. See e.g. [49, 50] for more details on these kinds of integrals. 

For the ramified prime p = 1+ _i_ , extra care must be taken in calculating the Fourier transform, which has additional contributions. For the Gaussian integers, there is a contribution from all ordp( _z_ ) _≥−_ 3.[5] Furthermore, the failure of the map in (126) to be surjective requires a factor in the measure to compensate for the fact that Qp is a bigger set than Q2. In general, the required factor is 1 _/_ � _|dK|_ [36,48], here _dK_ is the discriminant of the field ( _dK_ = _−_ 4 for Gaussian integers and _dK_ = _−_ 3 for Eisenstein integers). The measure must be such that the Fourier transform _F_ 

> 5For the ramified prime in the Eisenstein integers there is a contribution from all ordp( _z_ ) _≥−_ 2. 

32 

obeys _F_ [ _F_ [ _f_ ]]( _x_ ) = _f_ ( _−x_ ) [48]. This ensures that the transformation is an isometry and that Poisson resummation holds. 

We thus have (again, cf. [48], pg. 322) 

**==> picture [404 x 105] intentionally omitted <==**

In the first line the _m_ = _{−_ 1 _, −_ 2 _}_ contributions arise because p _[m]_ +¯p _[m]_ in (126) has no fractional part in these cases and hence these terms contribute to the integral without cancellations from the additive character (just like the _m ≥_ 0 contributions for the non-ramified primes). For _m_ = _−_ 3, in the second line, the fractional part using (126) in (122) is _−_ 1 _/_ 2 and hence this term has an overall minus sign (just like the the _m_ = _−_ 1 contribution for non-ramified primes). In the final line we put _dK_ = _−_ 4. 

**Global reflection formula:** The reflection formula (91) can be written in the adelic form 

**==> picture [302 x 27] intentionally omitted <==**

where we set 

**==> picture [287 x 26] intentionally omitted <==**

Note that in (79) the parameter 

**==> picture [258 x 28] intentionally omitted <==**

This _α_ is of course distinct from the place label _α_ we have been using in this Appendix. 

## **B Hecke operators** 

In this Appendix we will briefly recall the derivation of the Hecke relations (81). We firstly define the Hecke operators acting on functions on H3. These operators are labeled by _ν ∈O_ , 

**==> picture [324 x 40] intentionally omitted <==**

In this sum _a, b, d ∈O_ and, as in (81), _d_ is taken modulo units. The sum over _b_ is modulo ( _d_ ) = _d · O_ , the principal ideal generated by the element _d_ . The coordinate transformation in (141) generalises (48), with _c_ = 0, to allow for elements of _GL_ (2 _, O_ ) with determinant _ν_ . 

The Hecke operators have several important properties. They are self-adjoint on _PSL_ (2 _, O_ )- invariant functions and hence their eigenvalues are real. In addition, they mutually commute and commute with the Laplacian on H3. Therefore, there exists a complete set of joint eigenfunctions 

33 

for the Laplacian and Hecke operators. The Hecke operators are not all independent, but rather satisfy multiplicative relations that we will now establish [28]. 

Using the Fourier representation (80) for _f_ ( _z, y_ ) we obtain 

**==> picture [392 x 30] intentionally omitted <==**

The final sum over _b_ will add up to zero unless _d_ divides _µ_ , i.e. unless _µ/d ∈O_ . With this condition, _iα[µ] d_[is][in][the][dual][lattice][and][hence][each][term][in][the][final][sum][is] _[e][iα][⟨][i] d[µ][,b][⟩]_ = 1. This sum is then equal to _|d|_[2] , which is the number of nonequivalent Gaussian or Eisenstein integers modulo ( _d_ ). Thus we obtain 

**==> picture [348 x 31] intentionally omitted <==**

Now define _µ[′]_ = _[a] d[µ]_[.][It][follows][that] _[a]_[is][a][common][divisor][of] _[µ][′]_[and] _[ν]_[,][and][we][may][write] 

**==> picture [350 x 29] intentionally omitted <==**

We now require that _f_ ( _z, y_ ) be an eigenfunction of _Tν_ with eigenvalue _tν_ . From (144), and recalling the original Fourier expansion (80), this imposes the relation 

**==> picture [269 x 29] intentionally omitted <==**

Considering the case _µ_ = 1 together with the convention that _c_ 1 = 1 gives the Hecke eigenvalues _tν_ = _cν_ . Plugging this result back into (145) we obtain the Hecke relations 

**==> picture [269 x 29] intentionally omitted <==**

for any two _µ, ν ∈O_ . Thus we have obtained (81) in the main text. In the main text we have let _a → d_ , to denote a common divisor. 

## **C Hejhal’s algorithm** 

## **Algorithm for the modes** 

In this Appendix we review Hejhal’s algorithm for the waveforms over Z[ _i_ ]. The algorithm is similar for Z[ _ω_ ] and is detailed in [29]. The starting point is the expansion (29) which we now write as 

**==> picture [337 x 27] intentionally omitted <==**

Here _fµ_ are given by (32) and the _aµ_ obey the symmetries in (36), so that the wavefunction satisfies the required boundary conditions on the ( _x_ 1 _, x_ 2) plane. In (147), the symbol _O_[+] means that we sum exclusively over Gaussian integers in the octant 0 _≤_ arg( _µ_ ) _≤[π]_ 4[.][Numerically][we] 

34 

will have to truncate this sum and consider all _µ_ with absolute value less than some integer _M_ . 

The strategy is to obtain a set of linear equations for the Fourier coefficients _aµ_ . To do this we will first invert (147) using a Discrete Fourier Transform (DFT) and then use the modular invariance of _ψ_ . The DFT gives 

**==> picture [395 x 36] intentionally omitted <==**

Given (147) with a cutoff _M_ on _|µ|_ , this is an exact expression for any _Q > M_ . 

We have already imposed the symmetries (36) on the Fourier coefficients. The full modular invariance of _ψ_ furthermore requires that (148) remain valid if we substitute _ψ_ ( _z, y_ ) _→ ψ_ ( _γ_ ( _z, y_ )) for any modular transformation _γ ∈ PSL_ (2 _,_ Z[ _i_ ]), including inversions. We may then Fourier expand the transformed wavefunction _ψ_ ( _γ_ ( _z, y_ )) using (147). Furthermore, we may do a different transformation _γlk_ for every point (˜ _xl,_ ˜ _xk_ ) in the sum. Thus we set ( _x[∗] l[, x][∗] k[, y] lk[∗]_[)] _[≡][γ][lk]_[(˜] _[x][l][,]_[ ˜] _[x][k][, y]_[)] and obtain from (148) that 

**==> picture [395 x 36] intentionally omitted <==**

This is a linear system of equations for the Fourier coefficients _aµ_ , and it should hold for all _y_ whenever _ε_ corresponds to an eigenvalue of the Laplacian. 

We are free to scale the overall waveform, and we use this freedom to set _a_ 2+ _i_ = 1, recalling that _a_ 1 = 0 from the symmetries (36). The linear system of equations (149) is then uniquely solved for the remaining Fourier coefficients. 

To run the algorithm, we must choose values of _y_ and _M_ . Firstly, recall that the modified 1 Bessel function decays exponentially at large arguments, _Kiε_ ( _x_ ) _∼ x_ 2 exp( _−x_ ). Furthermore, recall that points in the fundamental domain have _y ≥ y_ 0 = 1[These][two][facts][motivate][the] ~~_√_~~ 2[.] following. Start with some initial _yi < y_ 0 and find, for each point (˜ _z, yi_ ) in (148), the unique _PSL_ (2 _,_ Z[ _i_ ]) transformation that maps this point into the fundamental domain. Under this transformation, the _y_ coordinate of all of the images will be larger than the initial _yi_ . From the decrease of the Bessel function it follows that the error due to truncating the sum at _M_ can only be improved through the use of these modular transformations. Note that the required transformations can easily be found by requiring the transformed _y_ coordinate to be maximal, using (48). In conclusion, we take _yi < y_ 0. 

Finally, we require _My_ 0 to be large enough that the truncated sums are a good approximation, but not so large that the matrix appearing in the linear problem becomes ill-conditioned. We may recall that the maximum of _Kiε_ ( _x_ ) occurs at _x ∼ ε_ and has magnitude _∼ e[−][επ]_ 2 . We therefore pick a small number _ϵ ≪_ 1 and choose _M_ and _yi_ such that 

**==> picture [335 x 21] intentionally omitted <==**

If the solution to the linear system of equations is independent of the choice of _yi_ , to a prescribed precision, then _ε_ is an eigenvalue of the Laplacian and the algorithm provides the associated Fourier coefficients _aµ_ . We may note that this algorithm determines all of the coefficients inde- 

35 

pendently. After obtaining the coefficients _cµ_ of the Hecke eigenforms from the mode coefficients _aµ_ , as described below, we may then further check the accuracy of the results by verifying the Hecke relations (81) between the _cµ_ . 

## **Relating the modes and Hecke eigenforms** 

The previous section described how to compute, numerically, the Fourier coefficients of a reflectionodd wavefunction. Recall that we focused on the case of _PSL_ (2 _,_ Z[ _i_ ]) and set _a_ 2+ _i_ = 1. In this section we describe how to obtain the corresponding Hecke eigenvalues _cµ_ . This amounts to an inversion of the relation (88). It is convenient to relax this relation slightly, to allow for a uniform rescaling of the coefficients. Thus we are looking for _cµ_ such that 

**==> picture [268 x 13] intentionally omitted <==**

for some constant _A_ such that _c_ 1 = 1 and _a_ 2+ _i_ = 1. 

Using (151) repeatedly together with the Hecke relations (81) we may write 

**==> picture [387 x 33] intentionally omitted <==**

The terms such as _cµ/_ (2+ _i_ ) are defined to be zero if 2 + _i_ does not divide _µ_ . Using the fact that _aµ_ ¯ = _−aµ_ , we also have that 

**==> picture [309 x 13] intentionally omitted <==**

Adding (153) and (154) gives 

**==> picture [342 x 13] intentionally omitted <==**

Then using (151) one last time to eliminate _cµ_ ¯ we obtain 

**==> picture [354 x 15] intentionally omitted <==**

which holds for any integer _µ_ . With (156) we have achieved our objective of a formula for _cµ_ in terms of the _aµ_ . 

The constant _A_ can now be determined using any of the Hecke relations. For example, 

**==> picture [396 x 15] intentionally omitted <==**

where we used (156) twice and used _aµ_ ¯ = _−aµ_ . This yields a quadratic equation for _A_ . Recalling that _a_ 2+ _i_ = 1 we obtain 

**==> picture [300 x 21] intentionally omitted <==**

36 

## **Verifying the Kesten-McKay distribution** 

The plots in Fig. 7 are a check on the Kesten-McKay distribution (114), and also on our numerics. It is numerically intensive to make these plots because the Hecke eigenvalues must be found for many different energy levels. While the histograms show significant fluctuations, they are consistent with the magnitude and trend of the distribution as _|_ p _|_ is varied. The fact that the Kesten-McKay distribution only depends on the magnitude _|_ p _|_ means that split primes and their complex conjugates, p and p, must be combined into the same plot. 

**==> picture [446 x 288] intentionally omitted <==**

**----- Start of picture text -----**<br>
0.35<br>0.30<br>0.30<br>0.25<br>0.25<br>0.20<br>0.20<br>0.15<br>0.15<br>0.10<br>0.10<br>0.05 0.05<br>0.00 0.00<br>-2 -1 0 1 2 -2 -1 0 1 2<br>x x<br>0.4<br>0.30<br>0.25<br>0.3<br>0.20<br>0.2 0.15<br>0.10<br>0.1<br>0.05<br>0.0 0.00<br>-2 -1 0 1 2 -2 -1 0 1 2<br>x x<br>)(nx )(nx<br>)(nx )(nx<br>**----- End of picture text -----**<br>


Figure 7: Distribution of fixed p Hecke eigenvalues _c[k]_ p[across][995][different][energy][levels][for][the] Gaussian billiard. Starting at the top left the primes plotted are p = 1 + _i,_ 2 _± i,_ 3 _,_ 3 _±_ 2 _i_ . The solid curve is the corresponding Kesten-McKay distribution (114). As noted in the text, the split primes must be considered together with their complex conjugate. 

## **References** 

- [1] V. A. Belinsky, I. M. Khalatnikov and E. M. Lifshitz, Oscillatory approach to a singular point in the relativistic cosmology, Adv. Phys. **19** , 525–573, 1970. 

- [2] T. Damour, M. Henneaux and H. Nicolai, Cosmological billiards, Class. Quant. Grav. **20** , R145–R200, 2003, [arXiv:hep-th/0212256]. 

- [3] V. Belinski and M. Henneaux, _The Cosmological Singularity_ . Cambridge Monographs on Mathematical Physics. CUP, 2017, 10.1017/9781107239333. 

- [4] B. S. DeWitt, Quantum Theory of Gravity. 1. The Canonical Theory, Phys. Rev. **160** , 1113–1148, 1967. 

37 

- [5] E. B. Bogomolny, B. Georgeot, M. J. Giannoni and C. Schmit, Arithmetical chaos, Phys. Rept. **291** , 219–324, 1997. 

- [6] P. Sarnak, Arithmetic quantum chaos, Blythe Lectures, `https://publications.ias.edu/node/527` , 1993. 

- [7] D. A. Hejhal and B. N. Rackner, On the topography of Maass waveforms for PSL(2 _,_ **Z** ), Experimental Mathematics **1** , 275 – 305, 1992. 

- [8] R. Graham, Chaos and quantum chaos in cosmological models, Chaos, Solitons & Fractals **5** , 1103–1122, 1995. 

- [9] S. A. Hartnoll and M. Yang, The Conformal Primon Gas at the End of Time, 2025, [arXiv:2502.02661 [hep-th]]. 

- [10] G. W. Mackey, _Unitary group representations in physics, probability, and number theory_ . Reading, 1978. 

- [11] B. Julia, Statistical theory of numbers, in _Number Theory and Physics: Proceedings of the Winter School, Les Houches, France, March 7–16, 1989_ , pp. 276–293. Springer, 1990. 

- [12] C. Epstein, J. L. Hafner and P. Sarnak, Zeros of _L_ -functions attached to Maass forms, Mathematische Zeitschrift **190** , 113–128, 1985. 

- [13] J. L. Hafner, Some remarks on odd maass wave forms (and a correction to [1]), Mathematische Zeitschrift **196** , 129–132, 1987. 

- [14] Z. Rudnick and P. Sarnak, Zeros of principal _L_ -functions and random matrix theory, `http://dml.mathdoc.fr/item/1077245671` , Duke Math. J. **85** , 269–322, 1996. 

- [15] Z. Rudnick, Zeta functions in arithmetic and their spectral statistics, Lectures at DMV Summer School, `http://www.math.tau.ac.il/~rudnick/papers/ihp.ps` , 2000. 

- [16] T. H. Hansson, M. Hermanns, S. H. Simon and S. F. Viefers, Quantum Hall physics: Hierarchies and conformal field theory techniques, Rev. Mod. Phys. **89** , 025005, 2017. 

- [17] A. Strominger, The dS/CFT correspondence, JHEP **10** , 034, 2001, [arXiv:hep-th/0106113]. 

- [18] J. M. Maldacena, Non-Gaussian features of primordial fluctuations in single field inflationary models, JHEP **05** , 013, 2003, [arXiv:astro-ph/0210603]. 

- [19] A. Kleinschmidt and H. Nicolai, Cosmological quantum billiards, in _Foundations of Space and Time: Reflections on Quantum Gravity_ , pp. 106–124, 2009. [arXiv:0912.0854 [gr-qc]]. 

- [20] A. Kleinschmidt, M. Koehn and H. Nicolai, Supersymmetric quantum cosmological billiards, Phys. Rev. D **80** , 061701, 2009, [arXiv:0907.3048 [gr-qc]]. 

- [21] A. Kleinschmidt and H. Nicolai, The E10 Wheeler-DeWitt operator at low levels, JHEP **04** , 092, 2022, [arXiv:2202.12676 [hep-th]]. 

38 

- [22] Y. Elskens and M. Henneaux, Chaos in Kaluza-Klein Models, Class. Quant. Grav. **4** , L161–L167, 1987. 

- [23] Y. Elskens and M. Henneaux, Ergodic Theory of the Mixmaster Model in Higher Space-time Dimensions, Nucl. Phys. B **290** , 111–136, 1987. 

- [24] A. J. Feingold, A. Kleinschmidt and H. Nicolai, Hyperbolic Weyl groups and the four normed division algebras, J. Algebra **322** , 1295–1339, 2009, [arXiv:0805.3018 [math.RT]]. [Erratum: J.Algebra 489, 586–587 (2017)]. 

- [25] A. Kleinschmidt, H. Nicolai and J. Palmkvist, Modular realizations of hyperbolic Weyl groups, Adv. Theor. Math. Phys. **16** , 97–148, 2012, [arXiv:1010.2212 [math.NT]]. 

- [26] E. Cremmer, B. Julia, H. Lu and C. N. Pope, Higher dimensional origin of D = 3 coset symmetries, 1999, [arXiv:hep-th/9909099]. 

- [27] T. Damour, S. de Buyl, M. Henneaux and C. Schomblond, Einstein billiards and overextensions of finite dimensional simple Lie algebras, JHEP **08** , 030, 2002, [arXiv:hep-th/0206125]. 

- [28] G. Steil, Eigenvalues of the laplacian for bianchi groups, in _Emerging Applications of Number Theory_ , pp. 617–641. Springer, 1996. DOI. 

- [29] R. Aurich, F. Steiner and H. Then, Numerical computation of maass waveforms and an application to cosmology, 2004, [arXiv:gr-qc/0404020]. 

- [30] G. W. Gibbons, Antigravitating Black Hole Solitons with Scalar Hair in N=4 Supergravity, Nucl. Phys. B **207** , 337–349, 1982. 

- [31] R. Kallosh, D. Kastor, T. Ortin and T. Torma, Supersymmetry and stationary solutions in dilaton-axion gravity, Physical Review D **50** , 6374–6384, 1994, [arXiv:hep-th/9406059 [hep-th]]. 

- [32] M. De Clerck, S. A. Hartnoll and J. E. Santos, Mixmaster chaos in an AdS black hole interior, JHEP **07** , 202, 2024, [arXiv:2312.11622 [hep-th]]. 

- [33] B. J. McCartin, Eigenstructure of the Equilateral Triangle, Part I: The Dirichlet Problem, SIAM Review **45** , 267–287, 2003. 

- [34] B. Fine, _Algebraic theory of the Bianchi groups_ , vol. 129 of _Pure Appl. Math., Marcel Dekker_ . New York etc.: Marcel Dekker, Inc., 1989. 

- [35] M. E. Taylor, _Noncommutative harmonic analysis_ . No. 22. American Mathematical Soc., 1986. 

- [36] J. Neukirch, _Algebraic Number Theory_ , vol. 322 of _Grundlehren der mathematischen Wissenschaften_ . Springer-Verlag, 1999. 

- [37] I. Bakas and M. J. Bowick, Curiosities of arithmetic gases, J. Math. Phys. **32** , 1881–1884, 1991. 

39 

- [38] D. Spector, Supersymmetry and the Möbius inversion function, Commun. Math. Phys. **127** , 239–252, 1990. 

- [39] D. A. Hejhal, On eigenfunctions of the Laplacian for Hecke triangle groups, in _Emerging applications of number theory_ , pp. 291–315. Springer, 1999. 

- [40] H. Then, Maass cusp forms for large eigenvalues, Math. comput. **74** , 363–381, 2005. 

- [41] P. Sarnak, Statistical properties of eigenvalues of the hecke operators, in _Analytic Number Theory and Diophantine Problems: Proceedings of a Conference at Oklahoma State University, 1984_ (A. C. Adolphson, J. B. Conrey, A. Ghosh and R. I. Yager, eds.), ( `https://doi.org/10.1007/978-1-4612-4816-3_19` ), pp. 321–331, Birkhäuser Boston, 1987. 

- [42] J. Keating, The Riemann zeta-function and quantum chaology, in _Quantum chaos_ , pp. 145–185. Elsevier, 1993. 

- [43] S. Gonek, Finite Euler products and the Riemann hypothesis, Transactions of the American Mathematical Society **364** , 2157–2191, 2012. 

- [44] D. Harlow, Jerusalem Lectures on Black Holes and Quantum Information, Rev. Mod. Phys. **88** , 015002, 2016, [arXiv:1409.1231 [hep-th]]. 

- [45] L. Susskind, Some speculations about black hole entropy in string theory, 1993, [arXiv:hep-th/9309145]. 

- [46] G. T. Horowitz and J. Polchinski, A Correspondence principle for black holes and strings, Phys. Rev. D **55** , 6189–6197, 1997, [arXiv:hep-th/9612146]. 

- [47] N. Čeplak, R. Emparan, A. Puhm and M. Tomašević, The correspondence between rotating black holes and fundamental strings, JHEP **11** , 226, 2023, [arXiv:2307.03573 [hep-th]]. 

- [48] J. Tate, PhD Thesis, ch. 15 in _Algebraic Number Theory_ , ed. J.W.S. Cassels and A. Fröhlich, Academic Press, 1967. 

- [49] S. S. Gubser, J. Knaute, S. Parikh, A. Samberg and P. Witaszczyk, _p_ -adic AdS/CFT, Commun. Math. Phys. **352** , 1019–1059, 2017, [arXiv:1605.01061 [hep-th]]. 

- [50] L. Brekke and P. G. Freund, p-adic numbers in physics, Physics Reports **233** , 1–66, 1993. 

40 

