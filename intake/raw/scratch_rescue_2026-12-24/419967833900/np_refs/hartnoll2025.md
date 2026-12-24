# The Conformal Primon Gas at the End of Time 

Sean A. Hartnoll and Ming Yang 

_Department of Applied Mathematics and Theoretical Physics, University of Cambridge, Cambridge CB3 0WA, UK_ 

## **Abstract** 

The Belinksy-Khalatnikov-Lifshitz dynamics of gravity close to a spacelike singularity can be mapped, at each point in space separately, onto the motion of a particle bouncing within half the fundamental domain of the modular group. We show that the semiclassical quantisation of this motion is a conformal quantum mechanics where the states are constrained to be modular invariant. Each such state defines an odd automorphic _L_ -function. In particular, in a basis of dilatation eigenstates the wavefunction is proportional to the _L_ -function along the critical axis and hence vanishes at the nontrivial zeros. We show that the _L_ -function along the positive real axis is equal to the partition function of a gas of non-interacting charged oscillators labeled by prime numbers. This generalises Julia’s notion of a primon gas. Each state therefore has a corresponding, dual, primon gas with a distinct nontrivial set of chemical potentials that ensure modular invariance. We extract universal features of these theories by averaging the logarithm of the partition function over the chemical potentials. The averaging produces the Witten index of a fermionic primon gas. 

1 

## **Contents** 

|**1**|**Introduction**|**Introduction**||||**3**|
|---|---|---|---|---|---|---|
|**2**|**Automorphic waveforms from BKL dynamics**|||||**5**|
||2.1|The Hamiltonian constraint for BKL dynamics||.|. . . . . . . . . . . . . . . . . .|5|
||2.2|Automorphic waveforms . . . . . . . . . . . .|.|.|. . . . . . . . . . . . . . . . . .|7|
|**3**|**Automorphic** _L_**-functions**|||||**8**|
|**4**|**Conformal quantum mechanics**|||||**10**|
||4.1|_SL_(2_,_R) properties of the waveform<br>. . . . .|.|.|. . . . . . . . . . . . . . . . . .|10|
||4.2|Conformal quantum mechanics in the principal|series . . . . . . . . . . . . . . . .|||12|
||4.3|The wavefunction in the dilatation basis . . .|.|.|. . . . . . . . . . . . . . . . . .|14|
||4.4|Interpretation as a boundary state<br>. . . . . .|.|.|. . . . . . . . . . . . . . . . . .|15|
||4.5|The _L_-function on the real axis as an overlap|.|.|. . . . . . . . . . . . . . . . . .|16|
|**5**|**Relations between zeros and Fourier coefcients**|||||**17**|
||5.1|Approximate functional equation . . . . . . .|.|.|. . . . . . . . . . . . . . . . . .|17|
||5.2|Formula for the Fourier coefcients . . . . . .|.|.|. . . . . . . . . . . . . . . . . .|19|
|**6**|**The **|**conformal primon gas**||||**20**|
||6.1|Primon gas of charged bosons . . . . . . . . .|.|.|. . . . . . . . . . . . . . . . . .|20|
||6.2|Averaging over Dirichlet coefcients . . . . . .|.|.|. . . . . . . . . . . . . . . . . .|22|
||6.3|Primon gas of charged fermions . . . . . . . .|.|.|. . . . . . . . . . . . . . . . . .|25|
||6.4|Averaged chemical potentials and the explicit formula<br>. . . . . . . . . . . . . . .||||26|
|**7**|**Future directions**|||||**28**|
||7.1|Adelic perspective and _p_-adic holography . . .|.|.|. . . . . . . . . . . . . . . . . .|28|
||7.2|Period function . . . . . . . . . . . . . . . . .|.|.|. . . . . . . . . . . . . . . . . .|29|
||7.3|Superimposing waveforms and many-body CQM|||. . . . . . . . . . . . . . . . . .|30|
||7.4|Superspace holography and conformal feld theory|||. . . . . . . . . . . . . . . . . .|30|



2 

## **1 Introduction** 

At a spacetime singularity the effective geometrical description of gravity breaks down and the microscopic degrees of freedom of our universe are expected to be revealed. Dramatic singularities demarcating the ‘end of time’ are likely present at the big bang and in the interior of black holes. Over 50 years ago, a remarkable paper by Belinksy, Khalatnikov and Lifshitz (BKL) argued that the classical dynamics of gravity would greatly simplify as such singularities are approached, even as the validity of the classical description breaks down [1]. It is tempting to ask whether this simplification is a harbinger of the emerging microscopic description [2–6]. 

In the 90’s it was understood that the mathematical framework underpinning the BKL dynamics of four dimensional Einstein gravity is arithmetic quantum chaos [7]. This is because the BKL evolution of the spatial metric at each point in space, independently, can be mapped onto the dynamics of hyperbolic billiards in half of the fundamental domain of _SL_ (2 _,_ Z) [5]. This particular billiard problem is characterised by the existence of conserved Hecke operators that impart a number-theoretic character to the phase space [8, 9]. In particular, the semiclassical wavefunctions of these billiard systems are automorphic forms that connect directly to deep mathematical conjectures including the Sato-Tate conjecture and Riemann hypothesis for automorphic _L_ -functions — see e.g. [10–12] and below. The step from cosmology to automorphic forms is illustrated in Fig. 1. 

**==> picture [159 x 299] intentionally omitted <==**

**==> picture [159 x 303] intentionally omitted <==**

Figure 1: Left: schematic evolution of a local volume element in the BKL regime. The shape of the element, parametrised by ( _x, y_ ), evolves chaotically as the volume goes to zero at the singularity. The volume collapse is parameterised by _τ_ . Right: the semiclassical eigenfunctions of _∂τ_ are odd automorphic forms of _SL_ (2 _,_ Z). The eigenfunction shown has _ε ≈_ 44 _._ 78, plotted with data from `https://www.lmfdb.org/` . See §2 for a more precise description. 

3 

Our first observation will be that BKL waveforms of the kind illustrated in Fig. 1 can be interpreted as states in a conformal quantum mechanics (CQM). This description is in the spirit of an AdS2/CQM correspondence, see e.g. [13], but with a few wrinkles. The Euclidean signature AdS2 bulk is just the hyperbolic plane discussed above. This hyperbolic plane is not part of the BKL spacetime itself but rather a spatial slice of the superspace in which (the metric at each point of) the BKL spacetime evolves. The BKL superspace has an emergent time-translation invariance generated by _∂τ_ , emphasised in [14]. There is a discrete set of eigenstates of this superspace time evolution operator, labeled by ‘energies’ _ε_ . These states have a complex conformal weight ∆=[1][and][hence][transform][in][a][principal][series][representation][of][the][conformal][algebra.] 2[+] _[ iε]_ We go on to show that these states exhibits nontrivial mathematical and physical properties. 

The key mathematical object that underpins both the bulk automorphic waveforms and the boundary CQM state is an automorphic _L_ -function. The function _L_ ( _s_ ) shares many properties with the Riemann zeta function, discussed in §3 and illustrated in Fig. 2 below. For Re( _s_ ) _>_ 1 the _L_ -function can be represented as an Euler product over prime numbers. Upon analytic continuation to smaller _s_ , the _L_ -function is conjectured to have nontrivial zeros along a line _s_ =[1][We will show in §][4][ that if the CQM state is written in a basis of dilatation eigenstates] 2[+] _[it]_[.] _|t⟩_ , its wavefunction _ϕ_ ( _t_ ) is essentially the _L_ -function along the critical line _ϕ_ ( _t_ ) _∝ L_ ( 2[1][+] _[ it]_[)][.] This fact has some similarities to ideas proposed by Connes, Berry-Keating and Okazaki for the zeros of the Riemann zeta function, as we now explain. 

The zeros of the Riemann zeta function have been associated to the eigenvalues of self-adjoint operators since comments made by Hilbert and Pólya over a hundred years ago. This connection has been reinforced by strong analogies between number theoretic and quantum mechanical phenomena including the Selberg trace formula, Montgomery’s pair correlation conjecture and Berry’s analysis of semi-classical quantum chaos. These are reviewed in [15]. Three observations will be especially relevant for us. Firstly, as pointed out by Connes [16], a minus sign in the asymptotic formula for the density of zeros suggests that the zeros should be interpreted as an absorption spectrum. Secondly, as noted by Berry and Keating [17], the dilatation operator _xp_ has the same asymptotic spectral density as the Riemann zeros. Thirdly, as noted by Okazaki in this context [18], the natural setting for a dilatation operator is a conformal quantum mechanics. We have shown that the CQM state corresponding to an automorphic form vanishes, in a basis of dilatation eigenstates, at the nontrivial zeros of an _L_ -function. 

Our second observation is that the function _L_ ( _s_ ), now along the real axis rather than the critical line, can also be extracted from the CQM state. This is done by taking overlaps of the state with a certain non-orthogonal collection of states _|ψs⟩_ . The Euler product representation implies that _L_ ( _s_ ) can be interpreted as the partition function at inverse temperature _s_ of a noninteracting collection of bosonic oscillators, each labeled by a prime number _p_ . For the Riemann zeta function this partition function is known as the primon gas [19]. In §6 we generalise the primon gas construction to automorphic _L_ -functions. The new ingredient is that the oscillators are charged and each have an imaginary chemical potential. The chemical potentials associate a phase _θp_ to each oscillator. These phases are fixed for a given eigenstate (i.e. a given _ε_ ), and are subtly correlated due to _SL_ (2 _,_ Z) invariance. The Sato-Tate conjecture states that, on average, the phases are distributed with a sin[2] _θ_ density for _θ ∈_ [0 _, π_ ]. We call this system the conformal primon gas as it can be thought of as a partition function dual to the CQM state. A 

4 

state/partition function correspondence is familiar from gapped states with topological order [20] or dS/CFT-type dualities [21,22]. In an AdS/CFT context a boundary partition function can also define a state in a black hole interior [23], or possibly more generally through _T_[2] deformation [24]. In a similar vein, it is tempting to think of the conformal primon gas as a partition function living on the black hole singularity. 

To get a handle on the conformal primon gas partition function we average the logarithm of the partition function over the parameter _ε_ . This average is possible because, for each _p_ , the phase _θp_ follows a Kesten-McKay distribution over the set of conformal primon gases [10]. The procedure here is somewhat analogous to averaging over CFT2 data [25–27] which, like the _{θp}_ , is constrained by modular invariance. Remarkably, the averaged logarithm of the partition function is equal to the Witten index of a fermionic primon gas. The averaged partition function can be used to exhibit a divergence as _s →_ 2[1][,][controlled][by][the][asymptotic][distribution][of][prime] numbers. The divergence is due to the zero of odd automorphic _L_ -functions at _s_ =[1] 2[.][Averaging] over an ensemble of partition functions also smooths out various strongly fluctuating sums that arise in so-called explicit formulae for _L_ -functions, as we show in §6.4. 

A central theme throughout is that the data specifying an _L_ -function can be encoded in either the collection of zeros _{tn}_ or the collection of phases _{θp}_ (equivalently, the corresponding Dirichlet/Fourier coefficients _cp ≡_ 2 cos _θp_ ). As elaborated in §5, these distinct presentations of the function correspond to expressing the CQM state in different bases. Understanding the holographic dual of the singularity amounts to understanding how this data, that organises the semiclassical quantisation of gravity in the near-singularity regime, arises from a more complete quantum state incorporating microscopic degrees of freedom such as strings or matrices. This would be analogous to how the boundary gravitational Hamiltonian is uplifted to that of _N_ = 4 SYM theory in the AdS/CFT correspondence [28]. The singularity is deep in the interior of spacetime, and not easily accessible to a boundary. The gravitational Hamiltonian is therefore defined relationally, in essence evolving the local shape of a spatial slice as a function of its volume. Our hope is that the emergent automorphic and conformal symmetries of the gravitational states may guide the search for a complete holographic description of the end of time. 

## **2 Automorphic waveforms from BKL dynamics** 

## **2.1 The Hamiltonian constraint for BKL dynamics** 

In this section we will review how automorphic waveforms emerge as Wheeler-DeWitt wavefunctions for BKL dynamics. In general relativity, the local Hamiltonian vanishes. BKL argued that the form of this ‘Hamiltonian constraint’ simplifies close to spacelike singularities in two ways [1]. Firstly, the dynamics of each spatial point decouples. Secondly, the scale factors for the spatial metric follow a free motion punctuated by sudden bounces. This dynamics, for each point in space separately, can be mapped onto a hyperbolic billiard problem, as we now describe following the notation in [2, 5]. We will simply list the pertinent facts.[1] 

> 1The regime of validity of BKL-like decoupling of spatial points within the fully nonlinear and inhomogeneous evolution of Einstein’s equation is yet to be established. For some positive results that incorporate a degree of inhomogeneity, see e.g. [29] for numerics and [30–32] for rigorous results. 

5 

The three-metric at a given point on a spatial slice is written in the Iwasawa decomposition 

**==> picture [312 x 14] intentionally omitted <==**

where _θ_ 1 = _dx_ 1 + _n_ 1 _dx_ 2 + _n_ 2 _dx_ 3, _θ_ 2 = _dx_ 2 + _n_ 3 _dx_ 3 and _θ_ 3 = _dx_ 3. The spatial coordinates are _{x_ 1 _, x_ 2 _, x_ 3 _}_ . Close to a singularity, it is found that the _na_ freeze to constants and the nontrivial dynamics is given by the _βa_ . Let _πa_ be the momentum conjugate to _βa_ , at a given point in space. To leading order close to a spacelike singularity, the Hamiltonian constraint is found to be 

**==> picture [414 x 23] intentionally omitted <==**

Here Θ( _x_ ) is an infinite step function that vanishes for _x <_ 0 and is infinite for _x >_ 0. These ‘walls’, that bound the configuration space, arise as the small volume (large[�] _a[β][a]_[)][limit][of] exponential potentials. Note that while different points in space decouple, spatial gradients are important to obtain all of the walls. 

We now perform the change of variables, with _y >_ 0, 

**==> picture [373 x 28] intentionally omitted <==**

This transformation maps the Minkowski superspace metric in (2) to the Milne model metric. In terms of _{τ, x, y}_ and their conjugate momenta, the Hamiltonian constraint (2) becomes 

**==> picture [377 x 23] intentionally omitted <==**

Here we see that _πτ_[2][is][the][Hamiltonian][for][a][particle][moving][on][the][upper][half][plane][repre-] sentation of hyperbolic space. The _SL_ (2 _,_ R) symmetry of the hyperbolic space is the _SO_ (1 _,_ 2) Minkowski symmetry in (2). In (4) we see that the particle is constrained to lie within precisely half of the fundamental domain of _SL_ (2 _,_ Z), shown in Fig. 1 above. In the hyperbolic description (4) the superspace time _τ_ generated by _πτ_ does not appear explicitly. This is only true in the near-singularity limit, where the walls are infinitely steep, and entails the conservation of _πτ_ . As _τ →∞_ the local volume element (1) collapses, doubly exponentially, towards the singularity. 

In a Wheeler-DeWitt (WDW) quantisation of the Hamiltonian constraint, the momenta are promoted to differential operators acting on a wavefunction Ψ( _τ, x, y_ ) in the canonical way [33]. There is an ordering ambiguity in this process, the most natural ordering is one where the Hamiltonian constraint becomes a Laplace operator with respect to the inverse DeWitt metric (see e.g. [14] for further discussion). The time-independence of (4) means that one can decompose the solution into modes labelled by ‘energies’ _εk_ [34]. With the appropriate ordering, these obey 

**==> picture [347 x 28] intentionally omitted <==**

and must vanish at _x_ = 0, _x_ = 2[1][and][on] _[x]_[2][ +] _[ y]_[2][= 1][.][The][full][wavefunction][is][found][to][be] 

**==> picture [317 x 25] intentionally omitted <==**

6 

Here the _αk_ are free coefficients. These solutions have conserved and positive DeWitt norm — see [14] for further discussion of this point. We will furthermore endow them with a representationtheoretic norm in §4. The remainder of our work is concerned with the solutions to (5). 

## **2.2 Automorphic waveforms** 

Equation (5) lands us squarely in the field of arithmetic quantum chaos [8, 9]. For an overview of early work on WDW quantisation of cosmological billiards and arithmetic chaos, see [7]. That discussion is mostly focused on the mixmaster minisuperspace [35], which leads to a larger domain in the upper half plane. The smaller domain that we will be interested in corresponds to a certain subsector of the minisuperspace case, and hence many results can be carried over directly. We can emphasise here that we are concerned with the full inhomogeneous BKL dynamics, there is no minisuperspace approximation. The modes (5) exist independently at each point of the spatial slice. Separating variables, the general solution to (5) is the Maaß cusp form 

**==> picture [330 x 31] intentionally omitted <==**

Here _K_ is a modified Bessel function. The solutions (7) vanish as required on _x_ = 0 _,_ 2[1][.][Imposing] vanishing on _x_[2] + _y_[2] = 1 determines the discrete spectrum of _εk_ and the corresponding coefficients _c[k] n_[can be computed numerically [][36][–][39][,][11][].][Fig.][ 1][ shows an illustrative waveform.][More intricate] examples can be found in [40]. While (5) also admits a continuum spectrum, given by the Eisenstein series [9], this does not obey the Dirichlet boundary condition at _x_ = 0. 

The set of functions obtained after imposing Dirichlet boundary conditions, as described above, are in correspondence with the odd automorphic forms of _SL_ (2 _,_ Z). Firstly, vanishing at _x_ = 0 allows the waveforms to be extended to the full fundamental domain via 

**==> picture [280 x 12] intentionally omitted <==**

Secondly, we can use transformations _γ ∈ SL_ (2 _,_ Z) to extend the waveform from the fundamental domain to the full upper half plane as 

**==> picture [279 x 11] intentionally omitted <==**

Vanishing at _x_ = 0 together with automorphicity can be seen to imply vanishing on the other boundaries of the half-fundamental domain. Thus every solution to the Dirichlet problem defines an odd automorphic form and vice-versa. It will often be useful for us to consider the ‘unfolded’ waveforms, extended in this way to the whole upper half plane. 

The automorphic forms are eigenfunctions of Hecke operators [8, 9]. We will say more about Hecke operators in §4.1. The fact that the Hecke operators commute with _SL_ (2 _,_ Z) implies the Hecke relations, in which the coefficients _c[k] n_[are][expressed][in][terms][of][the][prime][coefficients] _[c][k] p_[,] _p ∈_ P. In a normalisation where _c[k]_ 1[= 1][,][the][coefficients][can][be][simplified][as][follows:] 

**==> picture [368 x 36] intentionally omitted <==**

7 

The first relation reduces the coefficient to a product of prime power coefficients, and the second relation further reduces these to prime coefficients. For example, _c[k]_ 18[=] _[ c][k]_ 9 _[c]_ 2 _[k]_[= ((] _[c][k]_ 3[)][2] _[ −]_[1)] _[c]_ 2 _[k]_[.] The second relation (11) can be solved explicitly. It is convenient to parameterise 

**==> picture [260 x 15] intentionally omitted <==**

where we assume the Ramanujan conjecture stating that 0 _≤ θp[k][≤][π]_[is real, so that] _[ |][c][k] p[| ≤]_[2][ [][10][],] and then 

**==> picture [279 x 31] intentionally omitted <==**

In this way, the semiclassical wavefunctions of a BKL universe are parameterised by a collection of angles _{θp[k][}]_[,][labeled][by][prime][numbers.] 

The angles _θp[k]_[obey][highly][nontrivial][constraints][due][to][the][automorphicity][condition][(][9][).] These angles are believed to be essentially random and, according to the Sato-Tate conjecture, distributed with a sin[2] _θ_ density for _θ ∈_ [0 _, π_ ] for a given _k_ [10,11]. This corresponds to a Wigner semi-circle distribution for the _c[k]_[Given that hyperbolic billiards are classically ergodic systems,] _p_[.] it is not entirely surprising that the Fourier coefficients in the wavefunction are random (cf. [41]). The Hecke relations for arithmetic domains such as our one, however, imply that it is only the prime coefficients that are random. 

To pre-empt possible confusions with similar functions arising in other contexts, let us emphasise two facts. Firstly, the waveforms are automorphic but are not holomorphic functions of _x_ + _iy_ . Secondly, the _c[k] p_[are][not][(generically)][integer][or][rational][numbers.] 

## **3 Automorphic** _L_ **-functions** 

A key fact for the remainder of our discussion is that the Hecke recursion relations allow the _c[k] n_[coefficients][to][be][assembled,][as][a][Dirichlet][series,][into][an] _[L]_[-function.][There][is][a][separate] _[L]_[-] function for each energy level _εk_ , defined with the corresponding coefficients. The Dirichlet series converges absolutely for Re( _s_ ) _>_ 1 and, in that range, admits an Euler product representation 

**==> picture [355 x 33] intentionally omitted <==**

**==> picture [280 x 31] intentionally omitted <==**

The first step uses (10) and the second step uses (13). The final expression defines the local _L_ -functions _L_[(] _k[p]_[)][(] _[s]_[)][.][We][may][note][the][‘chirality’][factorisation] 

**==> picture [360 x 30] intentionally omitted <==**

For real _s_ , _Lk_ +( _s_ ) = _Lk−_ ( _s_ ) _[∗]_ . 

We will now enumerate some remarkable properties of the _L_ -functions defined in (14). We restrict attention to _L_ -functions associated to the odd parity waveforms in (7), as these are the 

8 

ones that arise from BKL dynamics. It is useful to introduce the xi function defined as [42, 43] 

**==> picture [353 x 27] intentionally omitted <==**

The xi function can be shown to have the reflection symmetry 

**==> picture [275 x 12] intentionally omitted <==**

which allows analytic continuation to the complex plane. The xi function is entire and, analogously to the Riemann hypothesis, is believed only to have zeros along the critical line at 

**==> picture [260 x 15] intentionally omitted <==**

with _t[k] n[∈]_[R][.][The poles in the gamma functions in (][17][) cancel out ‘trivial’ zeroes in the] _[ L]_[-function.] In particular this means that 

**==> picture [313 x 32] intentionally omitted <==**

The zeros _{t[k] n[}]_[,][for][a][fixed] _[k]_[,][share][statistical][properties][with][the][eigenvalues][of][a][random] matrix [44, 12]. The reflection symmetry (18) implies that _ξk_ ([1] 2[+] _[ it]_[)][is][pure][imaginary.] 

The full waveform (7) can be recovered from the xi function via a Mellin transform [42, 43] 

**==> picture [341 x 26] intentionally omitted <==**

where _x_ + _iy_ = _ρe[iθ]_ , in the upper half plane so that 0 _≤ ρ_ and 0 _≤ θ ≤ π_ , and 

**==> picture [387 x 28] intentionally omitted <==**

The function _Kk_ ( _θ, t_ ) obeys the Schrödinger equation 

**==> picture [303 x 26] intentionally omitted <==**

and is odd about _θ_ = _[π]_[Taking][an][inverse][Fourier][transform][of][(][21][)][gives] 2[.] 

**==> picture [337 x 26] intentionally omitted <==**

In (24) the ‘unfolded’ Ψ _k_ ( _ρ, θ_ ), extending over the full upper half plane, is used. Using (24), modular invariance Ψ _k_ ( _ρ, θ_ ) = Ψ _k_ (1 _/ρ, π − θ_ ), together with _Kk_ ( _π − θ, −t_ ) = _−Kk_ ( _θ, t_ ), is seen to imply the reflection symmetry (18) of the xi function. 

We have seen how the _L_ -function, and hence the automorphic waveform, can be specified either in terms of the collection of nontrivial zeros _{t[k] n[}]_[in][(][20][)][or][in][terms][of][the][angles] _[{][θ] p[k][}]_ in (16). We have noted that both of these collections of numbers are (conjecturally) randomly distributed on average, and yet must obey subtle correlations. The existence of these two distinct 

9 

product representations of the _L_ -function leads to ‘explicit formulae’ relating the zeros and the primes [12]. We will elaborate on such formulae in §6.4, meanwhile Fig. 2 illustrates the starting 

**==> picture [228 x 243] intentionally omitted <==**

Figure 2: Schematic illustration of an automorphic _L_ -function in the complex _s_ plane. The nontrivial zeros are shown as black dots along the line _s_ =[1] 2[+] _[ it]_[.][The Euler product representa-] tion is established in the shaded region of absolute convergence of the Dirichlet series. Explicit formulae are obtained by considering contour integrals of _ξ[′]_ ( _s_ ) _/ξ_ ( _s_ ), that pick up the nontrivial zeros, and then deforming the contour into the Euler product region — see §6.4. 

point. In the remainder of this paper we will develop a physical approach to automorphic _L_ - functions that encompasses these two different representations. 

In the following §4 we will use the _SL_ (2 _,_ R) symmetry of the hyperbolic plane to interpret the unfolded waveform as a scattering state in a conformal quantum mechanics (CQM). We will understand this state to live on the boundary of the hyperbolic plane, in the spirit of an AdS2/CQM correspondence [13]. The spectrum _{tn}_ of zeros are seen to be zeros for the dilatation operator in this CQM, reminiscent of ideas proposed by Connes [16], Berry-Keating [17] and Okazaki [18] for the Riemann zeros. In §5 we show that a relationship between the spectrum of zeros and the Fourier coefficients, the ‘approximate functional equation’ (or Riemann-Siegel formula for the case of the Riemann zeta function), follows from relating the wavefunction of the state in the dilatation and translation bases. In §6 we return to the Euler product form of the _L_ -function. This expression is naturally interpreted as the partition function of a dual ‘primon gas’, generalising the observations of [19] for the Riemann zeta function. The _{θp}_ angles appear as chemical potentials of the dual partition function. 

## **4 Conformal quantum mechanics** 

## **4.1** _SL_ (2 _,_ R) **properties of the waveform** 

In this subsection we recast the properties of the waveform in terms of the _SL_ (2 _,_ R) symmetry of the hyperbolic plane. This will then allow an interpretation of the waveform as a state in a 

10 

conformal quantum mechanics. Most immediately, the Laplace equation (5) on the hyperbolic upper half plane can be re-written in terms of the Casimir of _SL_ (2 _,_ R). Let 

**==> picture [397 x 15] intentionally omitted <==**

which obey the _SL_ (2 _,_ R) algebra 

**==> picture [353 x 12] intentionally omitted <==**

The _SL_ (2 _,_ R) Casimir is then 

**==> picture [318 x 15] intentionally omitted <==**

and the Laplace equation (5) becomes 

**==> picture [329 x 27] intentionally omitted <==**

Here the conformal weight 

**==> picture [262 x 23] intentionally omitted <==**

indicating that the waveform is within a principal series representation of _SL_ (2 _,_ R). This is not the more common representation considered in an AdS/CFT context, as it corresponds to bulk fields with mass squared below the Breitenlohner-Freedman bound. We are concerned with a Euclidean signature hyperbolic geometry, and so the dynamical instability associated to the Breitenlohner-Freedman bound is not relevant. As has been emphasised previously in [45], the relevant fact is rather that the principal series representation is unitary. 

In addition to obeying the Laplace equation, the waveform is invariant under _SL_ (2 _,_ Z). This condition can be written in terms of the _SL_ (2 _,_ R) generators in (25) as 

**==> picture [332 x 14] intentionally omitted <==**

Recall that[1][+] _[ K]_[)] _[≡][L]_[0][,][which][has][a][discrete][spectrum.][The][first][of][the][conditions][in][(][30][)] 2[(] _[H]_ is clearly invariance under the _T_ transformation _x → x_ + 1. The second is invariance under the _S_ transformation _x_ + _iy →−_ 1 _/_ ( _x_ + _iy_ ). To see this, note from (25) that _i_ ( _H_ + _K_ ) generates a flow for _z_ ( _s_ ) _≡ x_ ( _s_ ) + _iy_ ( _s_ ) obeying 

**==> picture [255 x 14] intentionally omitted <==**

This differential equation has the solution 

**==> picture [293 x 27] intentionally omitted <==**

which becomes the _S_ transformation at _s_ = _π/_ 2. 

We noted above that _SL_ (2 _,_ Z) invariance together with oddness under _x →−x_ implies vanishing of the waveform on the boundary of the half-fundamental domain. Therefore, in addition to the Laplace equation itself, the Dirichlet boundary conditions can also be imposed 

11 

in an algebraic way. If we unfold the waveform to the entire upper half plane, using _SL_ (2 _,_ Z) transformations and reflections about the _x_ = 0 axis, then we obtain a wavefunction on the _y_ = 0 conformal boundary. In the following subsections we explain how this boundary wavefunction can be characterised by imposing (30) and oddness directly within a one dimensional conformal quantum mechanics. In §4.4 we show that the full bulk waveform can be reconstructed from the boundary wavefunction in a familiar way. The boundary description gives a less cluttered access to the key physical data, because it eschews the purely kinematic _Kk_ ( _θ, t_ ) functions of §3. 

Finally, we can define the Hecke operators using the _SL_ (2 _,_ R) generators (25). The Hecke relations (10) and (11), that express all Dirichlet coefficients in terms of the prime coefficients, follow from the existence of these operators. The prime Hecke operators _Tp_ are given by [8] 

**==> picture [359 x 40] intentionally omitted <==**

In terms of the bulk _SL_ (2 _,_ R) generators (25), we have 

**==> picture [310 x 29] intentionally omitted <==**

Here we used the simple identity _e[iH] −_ 1 = ( _e[iH/p] −_ 1)[�] _[p] j_ =0 _[−]_[1] _[e][ijH/p]_[.][The operators (][34][) manifestly] commute with the Casimir, and therefore act within a representation. It can further be verified that the Hecke operators map automorphic forms to automorphic forms, and therefore preserve the modular invariant state (30). The final term in (34) almost vanishes on invariant states, only picking up frequencies that are multiples of _p_ 

**==> picture [339 x 35] intentionally omitted <==**

This fact leads to the Hecke relations [8]. 

## **4.2 Conformal quantum mechanics in the principal series** 

States in a principal series representation can be written in the ‘noncompact picture’ [46] as 

**==> picture [278 x 25] intentionally omitted <==**

where the wavefunction _ψ_ ( _x_ ) has the usual _L_[2] norm. The _SL_ (2 _,_ R) generators are realised as [47] 

**==> picture [408 x 27] intentionally omitted <==**

From these expressions one verifies that ∆ indeed fixes the Casimir as in (28). From (29) we must then have ∆=[1][For][clarity][we][will][drop][the] _[k]_[subscript][on][all][quantities][in][our] 2[+] _[ iε]_[.] CQM discussion. It is understood, unless stated otherwise, that we are dealing with a specific waveform at a fixed value of _k_ . 

12 

Given the generators (37), the _T_ and _S_ symmetries of the state in (30) are seen to require 

**==> picture [353 x 27] intentionally omitted <==**

This is the transformation of a state in an _even_ principal series representation [46]. In obtaining the _S_ transformation in (38) we restricted to odd parity wavefunctions obeying 

**==> picture [268 x 12] intentionally omitted <==**

corresponding to the odd automorphic waveforms (8). Going forward, it will be simplest to use the oddness (39) to restrict attention to 

**==> picture [243 x 12] intentionally omitted <==**

together with the boundary condition _ψ_ (0) = 0. The generators (37) remain self-adjoint with these restrictions. Within this domain, _S_ -invariance becomes 

**==> picture [281 x 27] intentionally omitted <==**

This is the form we will use. 

To implement the discrete translation invariance (38) it will be easiest to work with nonnormalisable ‘unfolded’ states that are periodic in _x_ .[2] We can think of these as scattering states. However, the vanishing of the wavefunction at _x_ = 0 together with the _T_ invariance in (38) and the _S_ invariance in (41) implies that the wavefunction _ψ_ ( _x_ ) vanishes at all rational numbers. It is therefore a highly irregular function. We will get an intuitive understanding of this fact in §4.4 below, where the wavefunction is obtained as the boundary value of the Maaß waveform. 

In the following §4.3 we show that, in contrast, the wavefunction is smooth in a dilatation basis. The eigenfunctions of the dilatation operator are, from (37) and ∆=[1] 2[+] _[ iε]_[,] 

**==> picture [314 x 16] intentionally omitted <==**

With our restriction to _x ≥_ 0, the inner product is 

**==> picture [290 x 26] intentionally omitted <==**

The wavefunctions (43) are recognised as conventional plane wave states upon making the coordinate change _x_ = _e[y]_ and accounting for the corresponding change in the measure. Therefore, _t ∈_ R in (43) gives a continuous spectrum of delta-function normalisable eigenfunctions. The 

> 2A basis of _normalisable_ states in an even principal series representation is given by the eigenfunctions of _L_ 0 =[1] 2[(] _[H]_[+] _[ K]_[)][with][eigenvalue] _[m][ ∈]_[Z][.][In][our][basis][these][eigenfunctions][are] 

**==> picture [275 x 23] intentionally omitted <==**

> The quantisation of _m_ implies that lim _x→∞ |x|_[2∆] _ψm_ ( _x_ ) = lim _x→−∞ |x|_[2∆] _ψm_ ( _x_ ). The eigenfunction is therefore well-defined on the ‘global’ compact space obtained by setting _x_ = tan _[ϑ]_ 2[with] _[−][π][< ϑ < π]_[,][cf.][[][48][].] 

13 

wavefunction in the basis of dilatation eigenstates is given by the Mellin transform 

**==> picture [299 x 26] intentionally omitted <==**

In this basis, invariance under the _S_ transformation (41) becomes 

**==> picture [265 x 12] intentionally omitted <==**

## **4.3 The wavefunction in the dilatation basis** 

Requiring the wavefunction _ψ_ ( _x_ ) to be invariant under the _T_ generator in (30) and to be odd under _x →−x_ means that we must have 

**==> picture [288 x 31] intentionally omitted <==**

Here the _an_ are, as yet, undetermined coefficients. The dilatation basis wavefunction (45) is then found to be 

**==> picture [272 x 15] intentionally omitted <==**

where, using the reflection and duplication formulae for gamma functions, 

**==> picture [303 x 31] intentionally omitted <==**

Here we set 

**==> picture [274 x 31] intentionally omitted <==**

The reflection invariance (46) is equivalent to Φ( _s_ ) = _−_ Φ(1 _− s_ ). Using (49), this requires 

**==> picture [439 x 39] intentionally omitted <==**

Comparing with the definition of the xi function in (17) and the reflection formula (18), we see that this is precisely the condition obeyed by the automorphic _L_ -functions. There is a unique automorphic form at a given energy level _ε_ . Thus, to solve the reflection condition we must set 

**==> picture [255 x 13] intentionally omitted <==**

where _cn_ are the Fourier coefficients of the Maaß waveform with eigenvalue _ε_ , so that _L_[�] ( _s_ ) = _L_ ( _s_ ) and hence, using (17), 

**==> picture [309 x 32] intentionally omitted <==**

It follows that the dilatation-basis wavefunction vanishes on precisely the zeros of the xi function: 

**==> picture [253 x 12] intentionally omitted <==**

14 

The additional zeros of _ϕ_ due to the inverse gamma functions in (53) are not at real _t_ . As we have advertised above, the wavefunction (53) therefore loosely realises the suggestion by Connes that the zeroes of the _L_ -function are an absorption spectrum. Furthermore, in the spirit of the Berry-Keating scenario, the spectrum in question is that of a dilatation operator. The zeroes are not, however, related to the density of states of the dilatation operator but rather the density of zeros. We will characterise the asymptotic behaviour of (53) in §5 below. 

## **4.4 Interpretation as a boundary state** 

The wavefunction _ϕ_ ( _t_ ) can be obtained as the near-boundary behaviour of the unfolded automorphic waveform. The gamma functions in (53) arise directly from the near-boundary _θ →_ 0 limit of the hypergeometric function in (22), dropping the _k_ labels, 

**==> picture [323 x 32] intentionally omitted <==**

Therefore from (24) we obtain the CQM wavefunction (53) as the boundary value of the ‘bulk’ waveform, Mellin transformed along the boundary direction, 

**==> picture [330 x 28] intentionally omitted <==**

1 Here [ _· · ·_ ][+] instructs us to take the coefficient of the ‘plus’ term, that behaves like _θ_ 2[+] _[iε]_ as _θ →_ 0. There is some arbitrariness in the precise pre-factor in (56) as neither the waveform nor the wavefunction have been normalised. 

The near-boundary limit can also be taken in terms of the _x_ and _y_ coordinates. Expanding the waveform (7) at small _y_ gives 

**==> picture [301 x 28] intentionally omitted <==**

1 where now [ _· · ·_ ][+] instructs us to take the coefficient of _y_ 2[+] _[iε]_ near the boundary, and we used the relation (52) between the _an_ and _cn_ coefficients. 

The operation in (57) can be inverted to reconstruct the full waveform (7) in terms of the CQM wavefunction (47) as 

**==> picture [337 x 34] intentionally omitted <==**

To recover (57) from (58), change variables to _x[′]_ = _x_ + _yx[′′]_ and then take the _y →_ 0 limit. Similarly, in ( _ρ, θ_ ) coordinates we can see that (21) reconstructs the bulk waveform from the boundary dilatation basis wavefunction _ϕ_ ( _t_ ) _∝ ξ_ ( 2[1][+] _[ it]_[)][.][Indeed,][because][the][bulk][dilatation] operator in (25) is simply _D_ = _iρ∂ρ_ then we can directly interpret (21) as giving the waveform in a basis of bulk dilatation eigenstates. 

Viewing the CQM wavefunction as the boundary value of the bulk waveform, as we have just described, elucidates the irregular structure of _ψ_ ( _x_ ) noted in §4.2 above. The odd Maaß 

15 

waveform vanishes on _SL_ (2 _,_ Z) domain boundaries. In Fig. 3 we recall how these boundaries accumulate as _y →_ 0. This leads to an accumulation of zeroes in _ψ_ ( _x_ ). This figure also illustrates the relationship between the various bulk and boundary quantities that we have encountered. 

**==> picture [344 x 246] intentionally omitted <==**

**----- Start of picture text -----**<br>
1.0<br>Maaß<br>⇠ ( [1] 2 [+] [ it] [)] [K] [(] [✓, t] [)]<br>0.8<br>0.6  ( x, y ) φ ( t )<br>y<br>0.4 x ht|<br>coeffs ( )<br>hx|<br>0.2 | i<br>L s<br>( ) h s|<br>CQM<br>0.0<br>0.0 0.1 0.2 0.3 0.4 0.5<br>x<br>bdy.<br>bdy.<br>Mellin<br>Mellin<br>**----- End of picture text -----**<br>


Figure 3: **Left:** The bulk waveform vanishes along _SL_ (2 _,_ Z) domain boundaries, shown as lines in the figure. These accumulate towards the conformal boundary of the hyperbolic plane at _y_ = 0, such that the boundary wavefunction _ψ_ ( _x_ ) vanishes at all rational numbers. See the discussion in [49, 50]. **Right:** relationship between various representations of the state. In the bulk, the Maaß waveform is first defined as Ψ( _x, y_ ). Writing in bulk polar coordinates ( _ρ, θ_ ) and Mellin transforming _ρ ↔ t_ gives the _ξ_ function along the critical axis. The boundary value of the Maaß waveform gives the wavefunction _ψ_ ( _x_ ) of a state _|ψ⟩_ in CQM in the position basis _|x⟩_ . The wavefunction _ϕ_ ( _t_ ) in a basis of dilatation eigenstates _|t⟩_ is proportional to the _ξ_ function. A representation in terms of certain polylogarithmic wavefunctions _|ψs⟩_ gives the _L_ -function on the real axis. This _L_ -function is built using the Fourier coeffcients of the original Maaß waveform. 

## **4.5 The** _L_ **-function on the real axis as an overlap** 

In (54) we have seen that the wavefunction in the dilataton basis is proportional to the _L_ -function along the critical axis in the complex plane. Here we will show how _L_ ( _s_ ) along the real axis can also be obtained from the wavefunction. This is of interest because for _s >_ 1 the _L_ -function can be represented as the Euler product (15). In §6 below we will see that this representation allows _L_ ( _s_ ), and hence the wavefunction, to be interpreted naturally as a partition function of an auxiliary, or dual, primon gas. 

The _L_ -function along the real axis can be obtained from the overlap 

**==> picture [264 x 12] intentionally omitted <==**

where 

**==> picture [317 x 13] intentionally omitted <==**

16 

The Heaviside step functions in (60) means that the overlap (59) involves the integral over _x ∈_ [0 _,_ 1] only. The overlap can equivalently be thought of as involving only the normalisable ‘folded’ wavefunction that is supported on _x ∈_ [0 _,_ 1]. The overlap is most easily computed by writing the polylogarithm as 

**==> picture [301 x 32] intentionally omitted <==**

The wavefunctions in (60) are not orthogonal, with 

**==> picture [279 x 12] intentionally omitted <==**

## **5 Relations between zeros and Fourier coefficients** 

In the previous section we have seen how three natural ways of packaging the automorphic data correspond to different representations of a single CQM state, as illustrated in Fig. 3. The position basis wavefunction _ψ_ ( _x_ ) is a Fourier series built from the _{cn}_ . The dilatation basis wavefunction _ϕ_ ( _t_ ) is built using the zeros _{tn}_ of the _L_ -function along the critical line. In this section we use the position and dilatation space representations to relate the zeros and the Fourier coefficients. In the following §6 we will return to the Euler product representation of _L_ ( _s_ ) along the real axis, which was obtained above from the overlaps of the wavefunction with _ψs_ ( _x_ ). While the ‘approximate functional equation’ discussed in the following subsection relates the zeros to all of the _{cn}_ , the ‘explicit formula’ discussed in §6.4 relates the zeroes directly to the prime coefficients and hence the _{θp}_ . We will drop the _k_ subscript throughout. 

## **5.1 Approximate functional equation** 

This subsection will give an expression for the _L_ -function along the critical line in terms of the _cn_ coefficients of the original Dirichlet series. Such an expression is called an ‘approximate functional equation’, generalising the Riemann-Siegel formula for the Riemann zeta function to automorphic _L_ -functions. An elegant discussion of these approximations for general _L_ -functions can be found in [51]. Our discussion will be heuristic, but we will corroborate the proposal numerically. The following §5.2 will invert this result to obtain the Dirichlet series coefficients in terms of the critical line _L_ -function, giving a strong check on the formula. 

The first step is to isolate the phase of the _L_ -function along the critical axis. We noted below (20) that the xi function is pure imaginary along the critical axis. Using the definition of the xi function in (17), with _s_ = 2[1][+] _[ it]_[along][the][critical][axis,][we][may][therefore][write] 

**==> picture [282 x 15] intentionally omitted <==**

with _Z_ ( _t_ ) real and the phase Θ( _t_ ) of the _L_ -function along the critical axis being the odd function 

**==> picture [345 x 34] intentionally omitted <==**

17 

The asymptotic behaviour of the phase at large positive _t_ is then found to be given by 

**==> picture [298 x 22] intentionally omitted <==**

This asymptotic behaviour of the phase is twice that of the Riemann zeta function, reflecting the fact that the asymptotic zeros are twice as dense. 

The Dirichlet series (14) does not converge along the critical line. One may hope to get an approximation to the correct answer by truncating the sum at some _N_ th term. The essential point of the approximate functional equation is to improve this truncation by enforcing that the truncated series have, to the same approximation, the correct phase. Thus we write 

**==> picture [373 x 71] intentionally omitted <==**

The first term on the right is the naïve Dirichlet series on the critical line, and the second term is the improvement. For the case of the Riemann zeta function, the improvement term can be argued for by Poisson resummation of higher _n_ terms [52, 15]. This suggests that _N_ should not be too large, as including both the original terms and their resummation would risk double counting. We now turn to this point. 

Consider the approximation (67) integrated over _t_ against some test function that is supported on _t < T_ . The contribution to the integral from large _n_ terms in the sum (67) can be obtained with a stationary phase approximation. Using the large _t_ expansion (65) for the phase Θ( _t_ ), the stationary phase point for the _n_ th term is found to be at 

**==> picture [255 x 12] intentionally omitted <==**

An accurate computation of the integral should include all stationary phase points with _t⋆,n < T_ . To capture these accurately we need to include terms in the sum up to _N_ = _T/_ (2 _π_ ). This suggests the expression 

**==> picture [382 x 32] intentionally omitted <==**

which is indeed the correct approximate functional equation for our class of _L_ -functions [51]. In the following §5.2 we will see very explicitly the need for the cutoff _n ≤ t/_ (2 _π_ ) on the sum. In Fig. 4 we have used (69), with numerical Dirichlet coefficients for the _L_ -function corresponding to the lowest odd Maaß waveform taken from `https://www.lmfdb.org/` , to plot _Z_ ( _t_ ). From this plot we can read of all of the zeros with _t <_ 100. This only requires the first fifteen Dirichlet coefficients. The zeros obtained in this way are found to agree with those given in [53], obtained by a different method, to three significant figures (the first couple of zeros only agree to two significant figures). Given that the first thousand Dirichlet coefficients are known, the plot in Fig. 4 could easily be extended to find many more zeros. 

18 

**==> picture [294 x 190] intentionally omitted <==**

**----- Start of picture text -----**<br>
4<br>2<br>0<br>-2<br>-4<br>0 20 40 60 80 100<br>t<br>Z<br>**----- End of picture text -----**<br>


Figure 4: The function _Z_ ( _t_ ) for the lowest energy odd Maaß waveform, with _ε ≈_ 9 _._ 53, computed using the approximate functional equation (69) and numerical _cn_ coefficients from the database `https://www.lmfdb.org/` . We have excluded low values of _t_ from the plot, as the approximation is not expected to be accurate there. 

## **5.2 Formula for the Fourier coefficients** 

In this subsection we obtain an expression for the Fourier coefficients of _ψ_ ( _x_ ), which are also the Dirichlet coefficients of the _L_ -function, as an integral of the _L_ -function along the critical line. This can be thought of as an inverse of the approximate functional equation (69). 

An inverse Mellin transform of (45) gives 

**==> picture [307 x 26] intentionally omitted <==**

The _n_ th Fourier coefficient can therefore be extracted as 

**==> picture [437 x 58] intentionally omitted <==**

where we used (46) in the last step and introduced 

**==> picture [434 x 28] intentionally omitted <==**

The 1 _F_ 2 function (not to be confused with the more familiar 2 _F_ 1 hypergeometric function) can be evaluated efficiently numerically. Thus (71) gives a practical formula to obtain the Fourier coefficients given _ϕ_ ( _t_ ) which, we recall from (53), is proportional to the _L_ -function along the critical line. Note that _Fn_ ( _−z_ ) = _Fn_ ( _z_ ) _[∗]_ . 

It is instructive to recover the Fourier representation (47) for _ψ_ ( _x_ ) from the approximate functional equation. The large _n_ Fourier terms are computed by the large _t_ contribution to the 

19 

integral (70). We focus on these. At large positive _t_ we obtain from (48) and (49) that 

**==> picture [280 x 23] intentionally omitted <==**

Here we used the definition of _Z_ ( _t_ ) in (63) and the asymptotic behaviour (65) of the phase. We now use the approximate functional equation (69) for _Z_ ( _t_ ) in (73) and focus on the contribution of the _n_ th term. Using the reflection property (46) for _ϕ_ ( _t_ ), the contribution of this term to the integral (70) for _ψ_ ( _x_ ) is then seen to be 

**==> picture [385 x 27] intentionally omitted <==**

This integral may now be performed by stationary phase. There are four stationary points. At large _n_ these are at 

**==> picture [325 x 23] intentionally omitted <==**

The first two of these stationary points contribute 

**==> picture [286 x 23] intentionally omitted <==**

recall that _an_ = _cnn[iε]_ and 2∆= 1 + 2 _iε_ , and the latter two contribute 

**==> picture [284 x 13] intentionally omitted <==**

This second expression (77) is immediately recognised as the expected Fourier term (47). In fact, after summing over _n_ , (76) and (77) are equal due to the _S_ invariance (41) of the wavefunction. Either (76) or (77) will do, and the crucial point is not to overcount by including both of them. This is precisely what is enforced by the restriction on the sum in the approximate functional equation (69): for a given value of _x ̸_ = 1, and at large _n_ , only one of the pairs of stationary points in (75) is in the allowed range 2 _πn ≤ t_ . Hence, only one pair of stationary points contributes. The calculation just performed strongly validates the approximate functional equation (69). 

The discussion in the previous paragraph shows that an alternative way to write the approximate functional equation would be to relax the _t_ -dependence of the cutoff on the sum and instead include an overall factor of[1][to][correct][for][double][counting][stationary][points.] 2[,] 

## **6 The conformal primon gas** 

## **6.1 Primon gas of charged bosons** 

We have seen in §4.5 how _L_ ( _s_ ) along the real axis can be extracted from the CQM wavefunction. In this section we will explain how this object can be interpreted as a partition function. As we noted in the introduction, this duality between a wavefunction and partition function can perhaps be thought of in the spirit of the quantum Hall/CFT [20] or dS/CFT [21, 22] correspondences. 

The defining expression for the _L_ -function in (14) is suggestive of a thermal partition function at inverse temperature _s_ . The coefficients in the Dirichlet series are not all positive. As we see shortly, this is due to an imaginary chemical potential. The fact that the partition function 

20 

admits a product representation strongly suggests an interpretation in terms of non-interacting excitations with individual partition functions _L_[(] _k[p]_[)][(] _[s]_[)][in][(][15][).][This][is][the][essential][observation] behind the primon gas interpretation of the Riemann zeta function [19]. Here we give a generalisation of that construction to the automorphic _L_ -function (14). We call the resulting system the automorphic or conformal primon gas. See [54] for earlier work on more general primon gases. 

The local _L_ -functions in (15) can be written, using the factorisation (16), as 

**==> picture [368 x 32] intentionally omitted <==**

In the final equality we have recognised the expression as the partition function of identical bosonic particles and anti-particles, where the Hamiltonian and charge operators 

**==> picture [354 x 21] intentionally omitted <==**

with creation operators _a[†] p_[and] _[b][†] p_[and][single-particle][energy] 

**==> picture [254 x 12] intentionally omitted <==**

The conformal primon gas is at inverse temperature _s_ and chemical potential _iθp[k][/s]_[.] 

We may obtain a path integral representation of the partition function by performing the sums in (78), followed by standard manipulations: 

**==> picture [439 x 129] intentionally omitted <==**

In the final two terms we are not keeping track of an overall (infinite) normalisation in the path integral. The complex field _ϕp_ ( _τ_ ) has been introduced by the Fourier decomposition 

**==> picture [281 x 32] intentionally omitted <==**

so that _ϕp_ (0) = _ϕp_ (1). The full _L_ -function is obtained from the product over primes (15): 

**==> picture [342 x 28] intentionally omitted <==**

where _N_ is an overall normalisation and 

**==> picture [361 x 32] intentionally omitted <==**

21 

## **6.2 Averaging over Dirichlet coefficients** 

The challenge with (86) and (87) is to get a handle on the _θp[k]_[.][As we have noted above, these are] conjectured to follow a Sato-Tate sin[2] _θ_ distribution for a given _k_ [10, 11]. It is difficult to make use of this deep fact because the expression for the partition function involves both _θp[k]_[and] _[ p]_[ and] the relation between these quantities is not known. We can, nonetheless, turn a different aspect of the randomness to our advantage. For each fixed _p_ , the _c[k] p_[coefficients][are][also][essentially] random and have a known (and proven) distribution over _k_ [10, 11] 

**==> picture [338 x 33] intentionally omitted <==**

This is the Kesten-McKay distribution. It is a _p_ -adic (cf. §7.1 below) Plancherel measure and appears in several other contexts including random graph and random matrix theory. From the partition function point of view, (88) is a measure on the space of primon gas theories, labelled by _k_ . The distribution (88) is for a fixed _p_ and does not capture the correlations between different prime coefficients. However, we may consider the logarithm of the partition function, which is a sum over _p_ . Each term in the sum can then be independently averaged. We can expect this averaging to pick out universal aspects of the system. As noted in the introduction, this step is very much in analogy to recent works extracting universal aspects of CFT2 dynamics by – averaging over microscopic data that, as in our case, is subject to a modularity constraint [25 27]. Using the measure (88) we obtain: 

**==> picture [356 x 98] intentionally omitted <==**

The final expression here is more tractable. We observe that the sign in front of the logarithm has changed in going from the second to third line above. The averaging, therefore, seems to reveal that the chemical potentials impart a fermionic nature to the system, as we now explain. 

The averaged logarithm (91) can be interpreted as the logarithm of the Witten index of a system of non-interacting, uncharged fermionic oscillators. That is, if we set 

**==> picture [346 x 30] intentionally omitted <==**

then 

**==> picture [348 x 20] intentionally omitted <==**

This expression says that for every prime _p_ there is an unoccupied and an occupied fermionic state, with _F_ = 0 _,_ 1 respectively. The occupied fermionic state has single-particle energy log _p_ , 

22 

as the bosons did previously. That is, the fermionic Hamiltonian 

**==> picture [263 x 16] intentionally omitted <==**

with anticommuting creation operator _c[†] p_[.][In][(][93][)][the][inverse][temperature][is][now][2] _[s]_[ + 1][.] 

The expression (93) is a well-known relation between the Witten index of a fermionic primon gas and the reciprocal of local factors of the Riemann zeta function [55].[3] An important difference in the full Witten index (92) is that the _p_ th fermion appears with degeneracy _[p][−]_ 2[1][.] Several conformal primon gas partition functions, _Lk_ , are plotted for _s ≥_[1] 2[in Fig.][ 5][, together] with the averaged quantity _e[⟨]_[log] _[ L][k][⟩][k]_ . The individual partition functions vanish linearly at _s_ =[1] 2[.] 

**==> picture [294 x 188] intentionally omitted <==**

**----- Start of picture text -----**<br>
1.5<br>1.0<br>0.5<br>0.0<br>0 2 4 6 8<br>s<br>Lk<br>**----- End of picture text -----**<br>


Figure 5: Thin blue lines: Several odd conformal primon gas partition functions _Lk_ ( _s_ ), chosen to illustrate possible behaviours. From bottom to top: _ε ≈{_ 110 _._ 17 _,_ 9 _._ 53 _,_ 12 _._ 17 _,_ 20 _._ 1 _,_ 173 _._ 7 _}_ . These plots use the first 1000 terms in the Dirichlet series, as given in `https://www.lmfdb.org/` . Thick black line: the average _e[⟨]_[log] _[ L][k][⟩][k]_ , plotted using (91). 

This is because odd automorphic _L_ -functions must have a zero at _s_ =[1] 2[,][as][a][consequence][of] the reflection symmetry (18) of the xi function. Ordinarily, of course, partition functions must be positive. However, the conformal primon gas has imaginary chemical potentials. This zero in the partition function leads to a logarithmic divergence in log _Lk ≈_ log� _s −_ 2[1] �. The averaged logarithm has a similar, but not identical, divergence as _s →_[1] 2[,][also][visible][in][Fig.][5][.][This] divergence can be extracted from the large prime contribution to the sum (91). Recall that the prime counting function _π_ ( _x_ ) _∼_ log _x x_[.][Expanding][the][logarithm][in][(][91][)][at][large] _[p]_[,][doing][the] integral and then taking _s →_ 2[1][,][the][large][prime][contribution][is] 

**==> picture [397 x 32] intentionally omitted <==**

> 3The mathematical expression of this fact is the inversion formula 

**==> picture [262 x 25] intentionally omitted <==**

where the Möbius function _µ_ ( _n_ ) is ( _−_ 1) _[k]_ if _n_ is the product of _k_ distinct primes and 0 if _n_ contains a repeated prime. This function might be thought of as the mathematical discovery of fermions in 1832! 

23 

The additional factor of[1][front][of][the][logarithm][leads][to][a][square][root,][rather][than][linear,] 2[in] vanishing of _e[⟨]_[log] _[ L][k][⟩][k]_ . This difference indicates that averaging does not commute with the limit _s →_[1][We believe that this occurs due to graphs like the top one in Fig.][ 5][, with maxima that get] 2[.] increasingly close to the zero at _s_ = 2[1][.][The average of many such graphs can vanish more slowly] as _s →_[1][any][of][the][individual][partition][functions.][We][might][rationalise][this][phenomenon] 2[than] as follows. Even and odd _L_ -functions have the same statistical properties of Dirichlet coefficients, but the even cases do not have a zero at _s_ =[1][The][factor][of][1][(][96][)][is][then][due][to][an][average] 2[.] 2[in] of even and odd automorphic primon gases. 

We end this subsection with a proposal for visualising the _L_ -function data and their average. In terms of the phases _θp[k]_[the][measure][becomes] 

**==> picture [337 x 31] intentionally omitted <==**

Recall that _θ ∈_ [0 _, π_ ]. We can re-write this expression in terms of unit vectors _⃗x_ and _⃗y_ : 

**==> picture [377 x 34] intentionally omitted <==**

The denominator in (98) suggests associating a given _Lk_ -function, which has a specific set of phases _{θp[k][}]_[,][to][the][set][of][points][on][the][plane] _[{]_[(] _[p]_[ cos] �2 _θp[k]_ � _, p_ sin�2 _θp[k]_ �) _}_ . Examples of such sets are shown in Fig. 6. The angular distribution (97) is then obtained, for each _p_ , by combining the points of many distinct _L_ -functions. This is also illustrated in Fig. 6. 

**==> picture [359 x 234] intentionally omitted <==**

Figure 6: The first five plots show the locations � _p_ cos�2 _θp[k]_ � _, p_ sin�2 _θp[k]_ �� corresponding to the first 168 prime Dirichlet coefficients of the _L_ -functions shown in Fig. 5. Starting on the top left and moving across, _ε ≈{_ 9 _._ 53 _,_ 12 _._ 17 _,_ 20 _._ 1 _,_ 110 _._ 17 _,_ 173 _._ 7 _}_ . The final plot, bottom right, contains all of the points in the previous plots. As more individual _L_ -functions are added, this plot will tend towards the distribution (97) on each prime-radius circle. 

24 

## **6.3 Primon gas of charged fermions** 

In the previous subsection we saw that suitably averaging over bosonic conformal primon gases produced the Witten index of a fermionic primon gas. In this subsection we explain how this correspondence also works in the other direction. We will start by showing that each individual _L_ -function computes the Witten index of a primon gas of charged fermions. We will then see that averaging over these Witten indices produces the logarithm of the partition function of a bosonic primon gas. 

Consider, again, non-interacting particles with Hamiltonian and charge given by (79). Now, however, we take both the _ap_ and _bp_ oscillators to be fermionic. The inverse temperature and chemical potentials are taken as previously. By considering the possible occupied and unoccupied states, the Witten index of this theory is seen to be precisely the reciprocal of the _L_ -function 

**==> picture [383 x 54] intentionally omitted <==**

Averaging the logarithm of the Witten index proceeds identically to before except that, because we now have the reciprocal of the _L_ -function, there is an additional minus sign in front of the final expression (91). This allows the averaged index of the fermionic theory to be interpreted as a sensible bosonic partition function 

**==> picture [286 x 13] intentionally omitted <==**

so that, from (91), 

**==> picture [301 x 36] intentionally omitted <==**

A plot of this function is the reciprocal of the averaged partition function shown in Fig. 5. In particular, it has a divergence rather than a zero as _s →_ 12[.] This allows us to ascribe conventional thermodynamics to the averaged system. As _s_ is the inverse temperature, the behaviour _⟨_ log _Lk_ ( _s_ ) _⟩k ≈−_[1] 2[log] � _s −_[1] 2 � for the logarithm of the partition function — note the opposite sign to (96) — corresponds to a divergence of the energy as 

**==> picture [266 x 27] intentionally omitted <==**

From (103) we obtain a Hagedorn growth in the density of states at large _E_ , 

**==> picture [275 x 16] intentionally omitted <==**

This expression for _Z_ ( _s_ ) in (102) is somewhat similar to the uncharged primon gas partition function [19]. As previously, the extra ingredient is the _[p][−]_ 2[1] degeneracy of each oscillator. Repeating the steps leading to the path integral expression (83) above, the averaged partition 

25 

function is seen to describe the action 

**==> picture [348 x 40] intentionally omitted <==**

Here the _ϕlpm_ are now real and carry an extra index _m_ accounting for the degeneracy. The _p_ = 2 term should strictly be treated separately, as[2] _[−]_ 2[1] =[1] 2[is][not][integer.][We][are][shortly] going to focus on the large _p_ limit. The degeneracy in _m_ , being linear in _p_ , is reminiscent of the azimuthal angular momentum quantum number, and suggests a two dimensional interpretation of the integral. We can make this manifest in the large _p_ limit. In this limit we can treat _p_ and _m_ as continuous variables and set _m_ = _ppθ/_ (4 _π_ ), so that _pθ_ runs from 0 to 2 _π_ . We may then introduce the two dimensional vector _⃗p_ = _p_ (cos _pθ,_ sin _pθ_ ). The action (105) becomes 

**==> picture [359 x 32] intentionally omitted <==**

The additional inverse factor of log _p_ comes from the leading order behavior of the asymptotic density of primes _π[′]_ ( _x_ ) _∼_ 1 _/_ log _x_ . The continuum 2+1 dimensional action (106) captures the Hagedorn growth (104) of the density of states. 

## **6.4 Averaged chemical potentials and the explicit formula** 

In this subsection we will describe a version of the explicit formula for automorphic _L_ -functions. This formula relates the zeros of the _L_ -function and the prime Dirichlet coefficients. This is different from §5, where the zeros were obtained via the approximate functional equation (69) which involves all of the Dirichlet coefficients. The prime coefficients are the basic data of the corresponding primon gas partition function. By averaging over partition functions as in §6.2 we obtain an (averaged) sum rule for the nontrivial zeros. 

Using the Euler product representation (16) one obtains 

**==> picture [322 x 33] intentionally omitted <==**

If _L_ ( _s_ ) is thought of as a partition function, this derivative is the internal energy. The idea now is to perform an integral transform of (107), such that the left hand side becomes an explicit function of the zeros, while the right hand side remains a sum over the chemical potentials. Taking the Bromwich integral we obtain 

**==> picture [419 x 33] intentionally omitted <==**

Here we take _x >_ 1. The sum on the left is over all of the zeroes _L_ ( _s⋆_ ) = 0, trivial and nontrivial. The first equality uses the fact that the derivative of the logarithm of _L_ is a sum of poles at _s_ = _s⋆_ , each with unit residue. In the middle expression, _c >_ 1 to be in the regime of absolute convergence of the Dirichlet series. The sum on the right is over all prime powers less than _x_ . This final expression follows from using (107) and considering the integral of each term in the 

26 

sum separately. Depending whether _x/p[n]_ is greater or less than one we may close the contour to the left or to the right, respectively. In the former case the integral picks up the residue from the pole at _s_ = 0. 

From (108) one can obtain ‘explicit formulae’ for automorphic _L_ -functions. In particular, differentiating with respect to _x_ gives a sum of delta functions on the right hand side 

**==> picture [331 x 26] intentionally omitted <==**

This expression exhibits a Fourier-like relationship between the zeros and prime powers. The nontrivial zeros can be isolated by considering large _x_ . Recall from (17) that the _L_ -function has nontrivial zeros coming from the xi function, at[1] 2[+] _[it][n]_[, and trivial zeros coming from the gamma] functions, at _−_ 1 _± iε −_ 2N. Therefore, 

**==> picture [338 x 31] intentionally omitted <==**

The first sum is over the nontrivial zeros at positive and negative _tn_ . At large _x_ the final contribution from the trivial zeroes is subleading. These terms are easily evaluated if needed. 

The difficulty with using the expansion (110) in (109) directly is that there are large fluctuations in the leading term as a function of _x_ . These fluctuations can be smoothed out by averaging over the set of conformal primon gas partition functions, using the measure (97). The averaging is possible because the right hand side of (109) is a sum over terms each involving a single prime _p_ . It is easily seen that, for _n ≥_ 1, 

**==> picture [333 x 49] intentionally omitted <==**

It can be verified by direct evaluation that performing the average (111) on the right hand side of (108) produces a sum over prime powers that is a non-fluctuating function of _x_ . This is to be contrasted with the highly fluctuating nature of, for example, the Chebyshev function _ψ_ ( _x_ ) =[�] _p[n] ≤x_[log] _[ p]_[arising][in][the][corresponding][expression][for][the][Riemann][zeta][function.][The] smoother behaviour is due to the averaging over chemical potentials. 

We therefore proceed to average (109). Setting _n_ = 2 _m_ we have 

**==> picture [331 x 36] intentionally omitted <==**

The large _x_ limit is dominated by the _m_ = 1 term and can be evaluated to leading order as 

**==> picture [351 x 31] intentionally omitted <==**

1 Here we used the asymptotic density of primes _π[′]_ ( _x_ ) _≈_ log _x_[.][Putting][(][110][),][(][112][)][and][(][113][)] 

27 

together we obtain a sum rule for the averaged nontrivial zeros 

**==> picture [288 x 35] intentionally omitted <==**

The averaging is crucial here, otherwise fluctuations render the limit undefined. 

Retaining the trivial zeros, and thereby working at finite _x_ , there is likely further information about the averaged nontrivial zeros that can be extracted from (112). We will leave that for future work. 

## **7 Future directions** 

## **7.1 Adelic perspective and** _p_ **-adic holography** 

The reflection formula (18) for the xi function has an elegant interpretation via the adelic product. We will make a few brief comments about this perspective here. The emergence of _p_ -adic numbers in our setting, combined with a hyperbolic geometry, suggests that there may be connections to the notion of _p_ -adic holography developed in [56, 57]. 

The adelic perspective on the _ξ_ function starts as follows. Each local factor _L_[(] _k[p]_[)][(] _[s]_[)][in][the] Euler product formula (15) is associated, in a way we describe below, to a ‘place’ of Q, with _p_ -adic norm 

**==> picture [260 x 26] intentionally omitted <==**

where the integers _a_ and _b_ contain no factors of _p_ . The completion of Q under this norm is denoted Q _p_ . The gamma function prefactor of the xi function in (17) can then be associated to the infinite, or ‘Archimedean’, place with the usual absolute value norm, now denoted _| · |∞_ , leading to the completion R. 

As a basic example of an adelic product, the fundamental theorem of arithmetic may be written compactly as 

**==> picture [257 x 24] intentionally omitted <==**

Here _ν_ runs over the finite and infinite places. This expression is easily understood: the _p_ -adic norms in the product cancel out the prime factors of _x_ appearing in _|x|∞_ . It is well-known that the reflection formula for the Riemann zeta function can be written succinctly in a form analogous to (116), see e.g. [58]. We now give an outline of how the xi function reflection formula (18) can be written in a similar way. 

The norms appearing in the product (116) are instances of multiplicative characters, as they obey _|xy|p_ = _|x|p|y|p_ . To write down the reflection formula (18) we need more complicated multiplicative characters, given by 

**==> picture [349 x 16] intentionally omitted <==**

Here _ε_ and _θp_ are the quantities we have encountered above and ord _p_ ( _x_ ) is the exponent _n_ appearing in (115). That is, it counts the number of _p_ factors in _x_ . We do not understand at this point how the expressions in (117) should be combined into a ‘global’ adelic character. 

28 

Nonetheless, we will now see that that these characters encode the reflection formula. 

We will also need the additive character _e_ ( _x_ ) _≡ e_[2] _[πix]_ , which can be generalised to _p_ -adic fields [56]. The additive and multiplicative characters can be combined to construct the local gamma factor 

**==> picture [294 x 28] intentionally omitted <==**

We will not define the _p_ -adic integral here – see e.g. [56]. The _p_ -adic integrals are perfomed by splitting the domain of integration into regions of a fixed ord _p_ ( _x_ ). The integrals evaluate to, using the duplication and reflection formulae of gamma functions for Γ _∞_ , 

**==> picture [356 x 31] intentionally omitted <==**

The reflection formula _ξ_ ( _s_ ) = _−ξ_ (1 _− s_ ), written in the form (51) and with the _L_ -functions written as (16), is then seen to be equivalent to the adelic product 

**==> picture [260 x 24] intentionally omitted <==**

Here the overline is not quite complex conjugation, but means send _ε →−ε_ and _θp →−θp_ . 

## **7.2 Period function** 

We have seen above how the CQM state _|ψ⟩_ can be expressed in different bases. The complementary insights offered by the different representations is related to a certain tension between the _T_ and _S_ invariance of the wavefunction. The _T_ invariance is easily implemented in the position basis, as the periodicity of _ψ_ ( _x_ ) in (47). The _S_ invariance is instead simplest in the dilatation basis, where it acts as the reflection (46) of _ϕ_ ( _t_ ). In this section we will briefly introduce the so-called period function, which unifies the two invariances into a single 3-term functional equation [59]. It seems likely that this function will be important for future studies of our CQM. 

The period function is defined as 

**==> picture [283 x 28] intentionally omitted <==**

where ∆=[¯] 1 _−_ ∆. Using the _S_ and _T_ invariance of _ψ_ ( _x_ ), as given in (38) and (41) above, it is straightforward to show that the period function obeys the 3-term relation 

**==> picture [311 x 27] intentionally omitted <==**

This period function is furthermore seen to be holomorphic in C _\_ ( _−∞,_ 0] and obeys the growth conditions on the real axis that _φ_ ( _x_ ) = _o_ (1) as _x →∞_ and _φ_ ( _x_ ) = _o_ (1 _/x_ ) as _x →_ 0. It is shown in [59] that, conversely, a unique odd Maaß waveform can be constructed from every solution to (122) that is real analytic on R+ and obeys these growth conditions. The 3-term relation (122), together with the growth conditions, therefore provides a succinct characterisation of the invariant CQM states. 

29 

## **7.3 Superimposing waveforms and many-body CQM** 

We have focused throughout on the physics of a single automorphic waveform. A dual description of BKL dynamics — even at the semiclassical level — will involve two further steps. Firstly, the states for distinct levels _ε_ should be combined into a single theory. Secondly, recall that the automorphic billiard description arises independently at each point in the spatial slice undergoing BKL dynamics. These distinct points should also be combined into a single theory. We discuss these issues in turn. 

Within the CQM of §4 it is straightforward to amalgamate the states with differing _ε_ . Each state transforms in a distinct principal series representation, with the allowed representations fixed by the modular invariance conditions (30). With all of the states at hand, one can form wavepackets that correspond to classical BKL spacetimes. It is possible that an uplift of the semiclassical dynamics to a finite quantum theory of the singularity should truncate the allowed ‘energies’ _ε_ . Clearly, a more complete theory becomes necessary as the singularity is approached and the curvatures become large. It is natural to ask if the full theory preserves the conformal and automorphic structure of the semiclassical limit. 

Each point in the spatial slice has its own set of automorphic states. The full theory must tensor all of these states together, leading to a many-body CQM. There are a couple of comments to make here. Firstly, from a fundamental point of view, Planck scale graininess and stringy effects should ultimately discretise the number of independent ‘points’. This may connect to the ideas developed in [60, 61]. Secondly, while the distinct points/tensor factors are non-interacting deep within the BKL regime, at earlier times (away from the singularity) they will start to interact. These interactions are governed by the Einstein equation. This picture suggests that Einstein’s equation emerges as a renormalisation group flow away from the CQM. Unlike in holographic dictionaries anchored at a boundary, there is no UV/IR correspondence here. The non-interacting many-body CQM pertains in the regions of strong curvature and would therefore directly be the UV fixed point of the bulk dynamics. 

Further to this last point, the hyperbolic nature of the gravitational superspace survives away from the strict BKL hard wall limit (2). At earlier times the hard billiard walls are softened to time-dependent exponential potentials [2, 5]. The dynamics in this regime may be amenable to a CQM perspective. 

The conformal primon gas picture of §6 also admits a many-body generalisation in which distinct primon gas partition functions are tensored together. The resulting free energy (log of the partition function) is therefore a sum over the free enegy at each point in the spatial slice. It is possible that such an averaging over space leads, for generic states, to an averaging over energy levels similar to that considered in §6.2 and §6.4. On the other hand, superimposing states to form wavepackets does not seem natural from the point of view of a dual partition function — similarly to the case of the dS/CFT correspondence. 

## **7.4 Superspace holography and conformal field theory** 

The conformal boundary of asymptotically AdS spacetimes has underpinned progress in holography for decades [28]. A non-gravitating clock can be placed at the boundary, endowing the gravitational system with a non-vanishing Hamiltonian and preferred notion of time. Cosmolo- 

30 

gies and black hole interiors do not have such a rigid boundary and need not have a preferred time. However, a choice of 3+1 decomposition can be made and the corresponding Hamiltonian constraint can, in principle, be solved to express one of the field momenta in terms of the others. We may think of the field momentum picked out in this way as a relational Hamiltonian, generating translations in a relational time. The relational time could be, for example, the spatial volume or the conjugate York time. The DeWitt norm is preserved by the evolution generated by such a Hamiltonian, for any choice of relational clock. See also [62] for a recent discussion of norms in this context. 

We have reviewed above how, in the near-singularity BKL regime, there is a relational Hamiltonian (4) that is given by motion in hyperbolic space. For this choice of clock, then, the relational dynamics unfolds in a (Euclidean signature) AdS space. With a similar flavour to the AdS/CFT correspondence, we are suggesting that there is a dual description of this relational dynamics in terms of a many-body conformal quantum mechanics. We could call this ‘superspace holography’. 

A major task for the future is to formulate a relational Hamiltonian that is dual not only to the semiclassical gravitational states, but also the full Hilbert space of quantum string theory close to a singularity. Our hope is that the powerful symmetries emerging in this regime — conformal and modular invariance — can be a guide in this endeavor. It is likely that higher dimensional cosmological billiards is the correct setting for a complete microscopic description [2–6]. One promising aspect are the similarities with the physics of two dimensional conformal field theories. We will now describe various senses in which the individual automorphic waveforms can be thought of as simplified systems with CFT2-like structure. The highly developed understanding of CFT2s may therefore be helpful in assembling and deforming these waveforms into a more complete theory. Firstly, recent work has used Maaß cusp forms as a natural modular-invariant basis for CFT2 partition functions [63–66]. Relatedly, three dimensional quantum cosmology on a spatial torus also leads directly to these waveforms [67]. Secondly, we have seen that there are many solutions to the modular invariance conditions in CQM. While each solution appears largely random, the set of solutions follow nontrivial distributions. As we have noted, this is reminiscent of the emergence of structured randomness in CFT2s [25–27]. Finally, there are multiple tantalising connections to random matrix theory. Both the set of prime phases _{θp}_ and the set of nontrivial zeros _{tn}_ , for each state individually, have statistical properties related to random matrices. We have seen that these descriptions correspond to writing the same state in different bases. Understanding these quantities as the spectrum of a complicated operator in a CQM or CFT2 would, of course, have far-reaching mathematical implications. 

## **Acknowledgements** 

SAH would like to thank the participants of the AfterStrings meeting at TIFR for comments on a talk on this material, and also Darius Shi and Steve Shenker for discussions, some years ago now, about the zeros of the Riemann zeta function. MY acknowledges helpful discussions with Jack Thorne. We also acknowledge helpful comments from Jon Keating, Axel Kleinschmidt and Tom Hartman on a first version. This work has been partially supported by STFC consolidated grant ST/T000694/1. SAH is partially supported by Simons Investigator award #620869. MY was supported by a Gates Scholarship (#OPP1144). 

31 

## **References** 

- [1] V. A. Belinsky, I. M. Khalatnikov and E. M. Lifshitz, Oscillatory approach to a singular point in the relativistic cosmology, Adv. Phys. **19** , 525–573, 1970. 

- [2] T. Damour, M. Henneaux and H. Nicolai, Cosmological billiards, Class. Quant. Grav. **20** , R145–R200, 2003, [arXiv:hep-th/0212256]. 

- [3] A. Kleinschmidt and H. Nicolai, Cosmological quantum billiards, in _Foundations of Space and Time: Reflections on Quantum Gravity_ , pp. 106–124, 2009. [arXiv:0912.0854 [gr-qc]]. 

- [4] A. Kleinschmidt, M. Koehn and H. Nicolai, Supersymmetric quantum cosmological billiards, Phys. Rev. D **80** , 061701, 2009, [arXiv:0907.3048 [gr-qc]]. 

- [5] V. Belinski and M. Henneaux, _The Cosmological Singularity_ . Cambridge Monographs on Mathematical Physics. CUP, 2017, 10.1017/9781107239333. 

- [6] A. Kleinschmidt and H. Nicolai, The E10 Wheeler-DeWitt operator at low levels, JHEP **04** , 092, 2022, [arXiv:2202.12676 [hep-th]]. 

- [7] R. Graham, Chaos and quantum chaos in cosmological models, Chaos, Solitons & Fractals **5** , 1103–1122, 1995. 

- [8] E. B. Bogomolny, B. Georgeot, M. J. Giannoni and C. Schmit, Arithmetical chaos, Phys. Rept. **291** , 219–324, 1997. 

- [9] P. Sarnak, Arithmetic quantum chaos, Blythe Lectures, `https://publications.ias.edu/node/527` , 1993. 

- [10] P. Sarnak, Statistical properties of eigenvalues of the hecke operators, in _Analytic Number Theory and Diophantine Problems: Proceedings of a Conference at Oklahoma State University, 1984_ (A. C. Adolphson, J. B. Conrey, A. Ghosh and R. I. Yager, eds.), ( `https://doi.org/10.1007/978-1-4612-4816-3_19` ), pp. 321–331, Birkhäuser Boston, 1987. 

- [11] G. Steil, Eigenvalues of the Laplacian and of the Hecke operators for _PSL_ (2 _,_ Z), 1994, [https://lib-extopc.kek.jp/preprints/PDF/1994/9405/9405055.pdf]. 

- [12] Z. Rudnick, Zeta functions in arithmetic and their spectral statistics, Lectures at DMV Summer School, `http://www.math.tau.ac.il/~rudnick/papers/ihp.ps` , 2000. 

- [13] C. Chamon, R. Jackiw, S.-Y. Pi and L. Santos, Conformal quantum mechanics as the CFT1 dual to AdS2, Phys. Lett. B **701** , 503–507, 2011, [arXiv:1106.0726 [hep-th]]. 

- [14] M. De Clerck, S. A. Hartnoll and J. E. Santos, Mixmaster chaos in an AdS black hole interior, JHEP **07** , 202, 2024, [arXiv:2312.11622 [hep-th]]. 

- [15] M. V. Berry and J. P. Keating, The riemann zeros and eigenvalue asymptotics, SIAM Review **41** , 236–266, 1999. 

32 

- [16] A. Connes, Trace formula in noncommutative geometry and the zeros of the riemann zeta function, Selecta Mathematica **5** , 29, 1999. 

- [17] M. V. Berry and J. P. Keating, H=xp and the Riemann Zeros, in _Supersymmetry and Trace Formulae: Chaos and Disorder_ (I. V. Lerner, J. P. Keating and D. E. Khmelnitskii, eds.), ( `https://doi.org/10.1007/978-1-4615-4875-1_19` ), pp. 355–367, Springer US, 1999. 

- [18] T. Okazaki, Whittaker vector, Wheeler-DeWitt equation, and the gravity dual of conformal quantum mechanics, Phys. Rev. D **92** , 126010, 2015, [arXiv:1510.04759 [hep-th]]. 

- [19] B. Julia, Statistical theory of numbers, in _Number Theory and Physics: Proceedings of the Winter School, Les Houches, France, March 7–16, 1989_ , pp. 276–293. Springer, 1990. 

- [20] T. H. Hansson, M. Hermanns, S. H. Simon and S. F. Viefers, Quantum Hall physics: Hierarchies and conformal field theory techniques, Rev. Mod. Phys. **89** , 025005, 2017. 

- [21] A. Strominger, The dS/CFT correspondence, JHEP **10** , 034, 2001, [arXiv:hep-th/0106113]. 

- [22] J. M. Maldacena, Non-Gaussian features of primordial fluctuations in single field inflationary models, JHEP **05** , 013, 2003, [arXiv:astro-ph/0210603]. 

- [23] S. A. Hartnoll, Wheeler-DeWitt states of the AdS-Schwarzschild interior, JHEP **01** , 066, 2023, [arXiv:2208.04348 [hep-th]]. 

- [24] G. Araujo-Regado, R. Khan and A. C. Wall, Cauchy slice holography: a new AdS/CFT dictionary, JHEP **03** , 026, 2023, [arXiv:2204.00591 [hep-th]]. 

- [25] S. Collier, A. Maloney, H. Maxfield and I. Tsiares, Universal dynamics of heavy operators in CFT2, JHEP **07** , 074, 2020, [arXiv:1912.00222 [hep-th]]. 

- [26] A. Belin and J. de Boer, Random statistics of OPE coefficients and Euclidean wormholes, Class. Quant. Grav. **38** , 164001, 2021, [arXiv:2006.05499 [hep-th]]. 

- [27] J. Chandra, S. Collier, T. Hartman and A. Maloney, Semiclassical 3D gravity as an average of large-c CFTs, JHEP **12** , 069, 2022, [arXiv:2203.06511 [hep-th]]. 

- [28] J. M. Maldacena, The Large N limit of superconformal field theories and supergravity, Adv. Theor. Math. Phys. **2** , 231–252, 1998, [arXiv:hep-th/9711200]. 

- [29] D. Garfinkle and F. Pretorius, Spike behavior in the approach to spacetime singularities, Phys. Rev. D **102** , 124067, 2020, [arXiv:2010.01399 [gr-qc]]. 

- [30] G. Fournodavlos, I. Rodnianski and J. Speck, Stable big bang formation for einstein’s equations: The complete sub-critical regime, J. Am. Math. Soc. **36** , 827–916, 2023. 

- [31] G. Fournodavlos and J. Luk, Asymptotically Kasner-like singularities, Am. J. Math. **145** , 1183–1272, 2023. 

- [32] W. Li, BKL bounces outside homogeneity: Einstein-Maxwell-scalar field in surface symmetry, 2024, [arXiv:2408.12434 [gr-qc]]. 

33 

- [33] B. S. DeWitt, Quantum Theory of Gravity. 1. The Canonical Theory, Phys. Rev. **160** , 1113–1148, 1967. 

- [34] R. Graham and P. Szepfalusy, Quantum creation of a generic universe, Phys. Rev. D **42** , 2483–2490, 1990. 

- [35] C. W. Misner, Mixmaster universe, Phys. Rev. Lett. **22** , 1071–1074, 1969. 

- [36] D. A. Hejhal, Eigenvalues of the Laplacian for _PSL_ (2 _,_ Z): Some New Results and Computational Techniques, _International Symposium in Memory of Hua Loo Keng: Volume I Number Theory_ , eds. S. Gong, Q-K. Lu, Y. Wang and L. Yang, Springer Berlin Heidelberg, pp. 59–102, 1991. 

- [37] A. Csordás, R. Graham and P. Szépfalusy, Level statistics of a noncompact cosmological billiard, Phys. Rev. A **44** , 1491–1499, 1991. 

- [38] J. Bolte, G. Steil and F. Steiner, Arithmetical chaos and violation of universality in energy level statistics, Phys. Rev. Lett. **69** , 2188–2191, 1992. 

- [39] D. A. Hejhal and S. Arno, On Fourier coefficients of Maass waveforms for _PSL_ (2 _,_ Z), Math. Comp. **61** , 245–267, 1993. 

- [40] D. A. Hejhal and B. N. Rackner, On the topography of Maass waveforms for PSL(2 _,_ **Z** ), Experimental Mathematics **1** , 275 – 305, 1992. 

- [41] M. V. Berry, Regular and irregular semiclassical wavefunctions, J. Phys. A: Mathematical and General **10** , 2083, 1977. 

- [42] J. L. Hafner, Some remarks on odd maass wave forms (and a correction to [1]), Mathematische Zeitschrift **196** , 129–132, 1987. 

- [43] C. Epstein, J. L. Hafner and P. Sarnak, Zeros of _L_ -functions attached to Maass forms, Mathematische Zeitschrift **190** , 113–128, 1985. 

- [44] Z. Rudnick and P. Sarnak, Zeros of principal _L_ -functions and random matrix theory, `http://dml.mathdoc.fr/item/1077245671` , Duke Math. J. **85** , 269–322, 1996. 

- [45] J. de Boer and S. N. Solodukhin, A Holographic reduction of Minkowski space-time, Nucl. Phys. B **665** , 545–593, 2003, [arXiv:hep-th/0303006]. 

- [46] A. Knapp and P. Trapa, Representations of semisimple lie groups, Representation theory of Lie groups (Park City UT, 1998; eds.: Adams, J. et al.). IAS/Park City Math. Ser **8** , 5–87, 2000, `https://www.math.stonybrook.edu/~aknapp/pdf-files/parkcity.pdf` . 

- [47] T. Anous and J. Skulte, An invitation to the principal series, SciPost Phys. **9** , 028, 2020, [arXiv:2007.04975 [hep-th]]. 

- [48] M. Spradlin and A. Strominger, Vacuum states for AdS(2) black holes, JHEP **11** , 021, 1999, [arXiv:hep-th/9904143]. 

34 

- [49] W. Schmid, Automorphic distributions for _SL_ (2 _, R_ ), in _Proceedings of the Conférence Moshé Flato 1999: Quantization, Deformations, and Symmetries_ , Kluwer Academic Publishers Dordrecht, The Netherlands, 2000. 

- [50] S. D. Miller and W. Schmid, The Highly Oscillatory Behavior of Automorphic Distributions for _SL_ (2), Lett. Math. Phys. **69** , 265–286, 2004. 

- [51] J. B. Conrey, Notes on _L_ -functions and random matrix theory, Frontiers Num. Theor., Phys., and Geom. I 107–162, 2006, `https://aimath.org/~kaur/publications/58.pdf` . 

- [52] M. V. Berry, Riemann’s zeta function: A model for quantum chaos?, in _Quantum Chaos and Statistical Nuclear Physics_ (T. H. Seligman and H. Nishioka, eds.), ( `https: //michaelberryphysics.wordpress.com/wp-content/uploads/2013/07/berry154.pdf` ), pp. 1–17, Springer Berlin Heidelberg, 1986. 

- [53] A. R. Booker and H. Then, Rapid computation of l-functions attached to maass forms, Int. J. Num. Theor. **14** , 1459–1485, 2018. 

- [54] I. Bakas and M. J. Bowick, Curiosities of arithmetic gases, J. Math. Phys. **32** , 1881–1884, 1991. 

- [55] D. Spector, Supersymmetry and the Möbius inversion function, Commun. Math. Phys. **127** , 239–252, 1990. 

- [56] S. S. Gubser, J. Knaute, S. Parikh, A. Samberg and P. Witaszczyk, _p_ -adic AdS/CFT, Commun. Math. Phys. **352** , 1019–1059, 2017, [arXiv:1605.01061 [hep-th]]. 

- [57] S. S. Gubser, A _p_ -adic version of AdS/CFT, Adv. Theor. Math. Phys. **21** , 1655–1678, 2017, [arXiv:1705.00373 [hep-th]]. 

- [58] A. Huang, B. Stoica, S.-T. Yau and X. Zhong, Green’s functions for Vladimirov derivatives and Tate’s thesis, Commun. Num. Theor. Phys. **15** , 315–361, 2021, [arXiv:2001.01721 [hep-th]]. 

- [59] J. Lewis and D. Zagier, Period Functions for Maass Wave Forms. I, Ann. Math. **153** , 191–258, 2001, `http://www.jstor.org/stable/2661374` . 

- [60] J. Chakravarty, Overcounting of interior excitations: A resolution to the bags of gold paradox in AdS, JHEP **02** , 027, 2021, [arXiv:2010.03575 [hep-th]]. 

- [61] V. Balasubramanian, A. Lawrence, J. M. Magan and M. Sasieta, Microscopic Origin of the Entropy of Black Holes in General Relativity, Phys. Rev. X **14** , 011024, 2024, [arXiv:2212.02447 [hep-th]]. 

- [62] E. Witten, A note on the canonical formalism for gravity, Adv. Theor. Math. Phys. **27** , 311–380, 2023, [arXiv:2212.08270 [hep-th]]. 

- [63] N. Benjamin, S. Collier, A. L. Fitzpatrick, A. Maloney and E. Perlmutter, Harmonic analysis of 2d CFT partition functions, JHEP **09** , 174, 2021, [arXiv:2107.10744 [hep-th]]. 

35 

- [64] F. M. Haehl, C. Marteau, W. Reeves and M. Rozali, Symmetries and spectral statistics in chaotic conformal field theories, JHEP **07** , 196, 2023, [arXiv:2302.14482 [hep-th]]. 

- [65] G. Di Ubaldo and E. Perlmutter, AdS3/RMT2 duality, JHEP **12** , 179, 2023, [arXiv:2307.03707 [hep-th]]. 

- [66] F. M. Haehl, W. Reeves and M. Rozali, Symmetries and spectral statistics in chaotic conformal field theories II: Maass cusp forms and arithmetic chaos, 2023, [arXiv:2309.00611 [hep-th]]. 

- [67] V. Godet, Quantum cosmology as automorphic dynamics, 2024, [arXiv:2405.09833 [hep-th]]. 

36 

