VERDICT: REPAIR — Both first faces have the expected disk products and the residue cycle has trace one. The fixed-cut comparison stops at enriched sewing of those faces and identification of target specialization with the named heart reduction.

# S3-12. The moving-wire residue on one marked disk

Take any characteristic-zero field $k$ and fix the standard product-framed positive core $V$ in the solid torus, with meridional mark $1\times D^2$ in $S^1\times D^2$. Use the same slit and bank order for the constant source and the once-winding moving target. Bend the source end to read the ordered incoming and outgoing ports $(0,\eta)$. This is the mixed Hom between two one-core objects. Use $A=k[\eta]/\eta^2$, with $|\eta|=(2,-2)$ in $(h,q)$. The disk dot is $X$ of degree $(0,2)$, so $\eta X$ has degree $(2,0)$ and the two entries of the bead differential have degree $(1,0)$ with the indicated shifts. Both $X$ and $\eta$ have even parity. All tensor relations here are over the graded color algebra or over $A$ in the $\delta=h+q$ grading with quantum weights retained on the underlying $k$-modules. The group test points in PR #630 use a separate ungraded coefficient algebra. The test quantifies over $k$ for this single mark, color order, and first Artin displacement, with the straight cylinder and the displayed length-one words. The length-two primitive below is used only to correct their residue internal differential. [Wire point interface](https://github.com/kim-em/exotic-s4/pull/630)

## The two faces and the residue

On the mixed disk the bead has $B=XE_{10}+\eta E_{01}$ and $B^2=\eta X I_Q$. With $e=E_{00}$, $l=E_{10}$ and $g=Xe$, the two faces on the lift $l[g]$ are
```math
b_0(l[g])=lg=Xl,\qquad b_1(l[g])=gl=0 .
```
The signed boundary is $b_0-b_1$ because $g$ is even. For $\widetilde z=e[]-l[g]$, the length-zero total differential is
```math
[B,e]-(lg-gl)=-\eta E_{01}.
```
Thus its length-zero differential vanishes on color reduction. The remaining internal terms vanish there because $d(l)=d(g)=0$ at $\eta=0$. On the disk side the bead entries are bounded free over $A$ in the $\delta$-grading, and the free tensor terms compute derived reduction on these words. Setting $\eta=0$ gives the honest disk cone $Q=\operatorname{Cone}(X)$ and the cycle $z=e[]-l[Xe]$ in bidegree $(0,0)$. This computes the first faces at X 4413–4425. [Lean disk calculation](../../ExoticS4/Spikes/AnnularResidueIdentity.lean)

At the same mark after color reduction, put the straight strand $S$ at index $2$ of the matrix model containing $Q$. The cycle to be marked is $s[]=1_S[]$, with $s=E_{22}$. For the arrows $i=E_{02}$ and $p=E_{20}$ the two faces of $i[p]$ are $ip=e$ and $pi=s$. The internal term matters because $di=Xj$ with $j=E_{12}$. The full identity on the indicated primitive is
```math
z-s[]=d_{\rm tot}\bigl(i[p]+j[Xs\mid p]-j[p\mid Xe]\bigr).
```
In the common disk the trace at $X=0$ is the alternating sum on the even, odd, even indices $(0,1,2)$ in length zero and vanishes in positive lengths. It takes value one on $s[]$ and $z$, and value $1-1=0$ on $1_Q[]$ with $1_Q=E_{00}+E_{11}$. These are the pairings used at X 4430–4435. [Residue primitive and trace](T-annular-defect.md#an-explicit-straight-identity-in-the-bead-bar-at-residue)

## The geometric map and its first missing operation

The marked straight cylinder can be sewn on supports via `MeridionalCut.close` with the product coordinate fixed. At residue its closure is the cylinder on the same positive core. In a supplied annular dg category the map on the single residue generator is $s[]\mapsto\operatorname{id}_{V}$, with `DGCat.id_deg` and `DGCat.id_closed` giving a map on its span as a complex. The first extension of this prescription on the common disk needs the two-chamber placement of $i[p]$ and the signed boundary relation. Its length-zero contribution must be the placed $e[]$ minus that very cylinder, and its length-one contribution must be the placed $-Xj[p]$. On the mixed cut it must also place $l[Xe]$ with the two end concatenations giving the placed $Xl$ and $0$. The corresponding chamber Hom map would be obtained by gluing the collars, with the reversed bank in the cyclic face, then taking the chain for that one-simplex. Pointwise sewing of supports supplies no such chain. `IdentityBandCut` computes both actions for a supplied strict bicategory, and `ReducedRecut` gives planar recut cylinders. Neither identifies the chamber maps for these specific marked wires. This is the first missing operation in the implementation of F 263–266 and 430–438 here. [Meridional support](../../ExoticS4/Lib/Annular/MeridionalCut.lean) [Strict cut](../../ExoticS4/Lib/Annular/IdentityBandCut.lean) [Cut audit](C9-cut-action.md#the-signed-hom-comparison-still-needed)

There is also an interface witness already at residue. `AnnularComparison.glue` applies to ordinary `core P` and `core Q`. Its `closure_trace` lemma requires closed arrows in both slots, so it cannot check $i[p]$ with $di=Xj$. Over a characteristic-zero field, replacing each `glue` by its negative preserves the chain-map condition, quasi-isomorphism, and every image subspace in `closure_span`. It leaves the winding condition untouched. The two maps on the straight class give opposite values. The rank-one ordinary endomorphism group in bidegree $(0,0)$ has a nonzero identity by the cohomological unit law. Hence the interface cannot force the marked cylinder to have the identity's normalization. Equipping the ordinary cut with this normalization still leaves the missing placement into the mixed target. [Annular comparison interface](../../ExoticS4/Paper/AnnularClosure.lean)

## Target reduction and the handoff

Write $W$ for the supplied `HeartReconstruction` and $L_H$ for its heart inclusion. Let $V_A=A\otimes_k V$ be the constant source and $U_A$ the geometrically placed moving wire of color $\eta$. The desired target is
```math
M_A=\operatorname{RHom}_{\mathrm{Ann}_A}(V_A,U_A),
\qquad
M_0=\operatorname{RHom}_{\mathrm{Ann}_k}(V,V).
```
For the handoff one needs the marked identification of the underlying $U_A$ with $L_H(W.\mathrm{wire}\,1)$ and the identification of its geometric reduction with the realization of the arrow
```math
r=W.\mathrm{reduction}\,0\;\gg\;W.\mathrm{residueIso}.\mathrm{hom}.
```
Then extension and restriction of scalars identify a degree-zero $A$-linear arrow with its restriction $f$ along $V\to A\otimes_k V$, and reduction sends it to $f\gg L_H(r)$, with the target identified by the heart's `coreIso`. Indeed on the fibers `reduction_read` sends $b^{(1)}_{j,0}$ to $b^{(0)}_{j,0}$ and kills $b^{(1)}_{j,1}$. Following by `residueIso.hom` sends that surviving column to the core basis transported by this isomorphism. This gives the explicit test for the heart arrow. The linear map from the residue straight generator gives the prescribed identity at the bottom, and the disk computation gives its trace one. Verifying that bottom value for the reduced **geometric comparison** requires identifying the geometric specialization with $r$ and transporting the residue primitive. The heart's basis rule only computes $r$ on the fiber. [Heart interface](../../ExoticS4/Lib/Annular/Heart.lean)

For the whole complex the missing comparison is the gluing quasi-isomorphism from the relative graded Hochschild complex of the marked two-port curved disk to $M_A$. Its derived base change to $k$ must agree with the ordinary marked cut on $M_0$, including on the common disk containing both $S$ and $Q$. It must identify the left and right chamber actions, the internal differential, the signed cyclic last face, and the higher ordered face identities, using the same reduction identifications. The fixed-cut test above determines the normalization and the first equations for that comparison.

X 4406–4408 uses the colored enriched cut, and X 4430–4435 uses its compatibility with the unit and target reduction. Those steps are open in Lean, with the missing operations above. The finite-order comparison in the proof of F:3.6 at F 2122–2142 is the relevant form for X 4355–4364. The displayed localized map of F:3.6 cannot itself be specialized at the nilpotent increment $\eta$. The disk signs and traces in X 4413–4433 check out. The enhanced realization and projection formula of X 4316–4343 remain inputs to the enclosing handoff.

The marked residue step stays at TRL 4 → 4. The III.5 mixed-wire test and the conditional III.11 coefficient stay at TRL 3 → 3. The general III.11 equivariant defect stays at TRL 2 → 2.
