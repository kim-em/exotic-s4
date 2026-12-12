# C9 · Which coefficient does the radial boundary detect?

Work at one colour over the characteristic-zero coefficient field of X 3859–3861. Write
$D=R(1)$, $D_+=\operatorname{cofib}(1\to D)$, and $M=H^2_\delta(D_+)$.
The unit triangle identifies $H^2_\delta(D)$ with $M$. A subscript 1 below denotes
rotation weight one, or internal degree two.

## The missing multiplicity test

X 4721–4745 proves injectivity of the connecting map from the flag line. That is enough
for the stated assertion $H^1_\delta D_T=0$. The Lean field
`RadialBoundaryGeometry.adjoint` also asks for an equivariant isomorphism
$M_1\simeq\mathfrak{sl}_2$. Even a nonzero adjoint test and vanishing ordinary
invariants allow $\mathfrak{sl}_2\oplus\mathrm{Sym}^4(V)\det^{-2}$, with the boundary
in the first summand. The second summand has no invariant and receives no map from the adjoint.
The extra assertion can be recovered in characteristic zero using the following argument,
which expands the earlier [U07 calculation](U07.md).

1. Use the independent positivity argument of X 5054–5068. In degree two it only needs the
   lower bound on $D_+$ and the vacuum comparison on constant simples in internal degrees
   at most zero. Hence $M$ has strictly positive internal weights. A nonconstant coefficient
   of the based-arc coaction lowers the weight, so the based arcs act trivially on $M_1$.
2. For each $e\ge0$ set $T_e=V^{\otimes 2e}\det^{-e}$ at internal degree zero.
   The normalized cochains of the based arcs with constant coefficient $T_e^\vee$
   have no terms of length two or more in rotation weight one. In characteristic zero
   taking constant-group invariants is exact. Consequently both $H^2$ and $H^3$ of
   the unit with this test vanish in rotation weight one. The unit triangle, adjunction,
   and truncation at the bottom degree of $D_+$ identify
   $\operatorname{Hom}_{\mathrm{PGL}_2}(T_e,M_1)$ with the annular $(\delta,q)=(2,2)$
   Hom from the placed $T_e$ to the empty core. Here $h=0$, so meridional excision
   computes the weight-two **cocenter**. This uses the comparison on each placed
   power, including its determinant correction.
3. X 4454–4464 bounds the dimension of that cocenter by the multiplicity of the
   adjoint in $T_e$. A marked outer arc cuts into two rays. The resulting nonnegative
   paths ending at height two index the adjoint multiplicity. For $e=0$ the
   test is zero. For $e=1$ the unbarred dot survives and
   $T_1=1\oplus\mathrm{Ad}$. It therefore gives an injection
   $i:\mathrm{Ad}\hookrightarrow M_1$ by simplicity. For every $e$,
   postcomposition with $i$ is injective, and the preceding upper bound makes
   it surjective. Constant-group representations are semisimple in characteristic
   zero. If the cokernel were nonzero it would contain a finite simple of highest
   weight $2e$ for some $e$. That simple is a summand of $T_e$, so its inclusion
   would yield a nonzero map from $T_e$ to the cokernel. Semisimplicity lifts this
   map to $M_1$, contradicting surjectivity of postcomposition with $i$.
   This proves exhaustion. In the upper-flag convention the torus character of
   the connecting line then places its nonzero image in $kE_{12}$.

The last inference has a Lean proof for the rational constant group. Postcomposition by the inclusion is injective. The finite test-space bound gives surjectivity, and a separating family detects isomorphisms in an abelian category. Finiteness is needed for each test space and imposes no finiteness requirement on the entire coefficient. Applying this to the marked model still requires the adjoint inclusion, the separating balanced powers and their finite cocenter bounds. [Multiplicity criterion](../../ExoticS4/Lib/Annular/RadialInvariants.lean)

The stronger identification can be made after the group reconstruction. For the earlier flag calculation, use just the line injection that X proves. This order avoids using the reconstruction to prove its own flag input.

This argument concerns the characteristic-zero branch. Its all-arity geometric input
is the cocenter estimate for the actual marked powers, including the alternating
neck-cutting signs in X 4454–4458. The single dot and the dimension-one source cannot
replace that estimate. Lemma 7.4 identifies the first-jet **function space** at
X 4399–4405. That is a different object from $M_1$.

## Derived sections in every weight

Restrict the graded comodule to $J$ before taking maps from the trivial comodule. A vector fixed by $J$ may have any rotation weight. Lean identifies maps from the scalar comodule into the cofree resolution with the rational cochain complex, including its differential. Thus the connecting term in degree $n\ge 0$ of the restricted unit triangle is $H^{n+1}(J,k)$ and vanishes by Lemma 7.9. If the marked adjunction computes sections of $D$ by the empty-core endomorphisms and the zero-foot scalar map is a quasi-isomorphism, these sections vanish off degree zero. Exactness then gives zero sections of $D_+$ in every degree $n\ge2$. The lower bound on the cofiber gives the remaining degrees. Truncating at degree two identifies the bottom sections with ordinary fixed vectors, and the unit triangle transports the result to $H^2_\delta D$. This proof uses no adjoint multiplicity hypothesis in the vacuum calculation. [Cofree resolution](../../ExoticS4/Lib/Annular/VacuumExt.lean) · [Restricted triangle and bottom sections](../../ExoticS4/Lib/Annular/VacuumSections.lean)

The scalar comparison has the type of the conclusion of `geometricEmptyUnit_quasiIso`. The signed-excision assembly also transports a scalar calibration of its own zero-foot disk trace to this empty identity by `SignedPowerExcision.emptyIdentity_of_scalar`. The marked complex construction in [#1022](https://github.com/kim-em/exotic-s4/pull/1022) supplies it given the compatible zero-foot foam model. The other input compares sections after restricting the **same** rational defect to $J$ with the direct sum of internal weights of the annular endomorphisms. The existing compact-test adjunction in the rotation-equivariant category does not itself identify this sum or realize all internal shifts.

## The shared geometric inputs

| Field of the construction | First missing identification on the marked annulus |
|---|---|
| Attaching cones | For every cycle between represented objects, produce the annular cone object and a universal cycle inducing quasi-isomorphisms on all signed powers. The cone in right modules and its inclusion are available in [the tower construction](../../ExoticS4/Lib/Annular/ExtensionTower.lean). |
| Braided heart | Identify the oriented smoothing with the nested matching and the other smoothing with the negative adjacent matching in the same four-foot bend. Compare the tensorator on arbitrary extensions with transverse exchange. The required signs are computed in [S3-05h](S3-05h-transverse-exchange.md). |
| Moving wire | Transport the displaced core at every Artin order through the marked mixed-colour cut. Compare reduction of its fiber with the same positive core before reconstructing the action and proving its kernel trivial (X 4355–4398, 4755–4794, 4915–4922). |
| Projection | The [duality formula](../../ExoticS4/Lib/Annular/RealizationProjection.lean) applies to a strong monoidal realization with right adjoint. Identify that right adjoint on the marked unit with the rational defect and descend the cochain tensor model for the two-variable comparison at X 4330–4332. |
| Radial triangle | Construct the comparison from the flag restriction of this defect to the right adjoint at the straight radial unit. Verify both pushforwards of its cone, including the comparison after tensoring with the universal quotient line (X 4673–4717). |
| Vacuum | The zero-foot cut must compute derived maps from the trivial arc representation to this same defect in every internal weight, with the unit sent to the empty identity (X 4342–4343, 4923–4926). |

The cup obstruction in [#1015](https://github.com/kim-em/exotic-s4/pull/1015) explains why the raw matching generators cannot serve as the needed object model. The cup has two graded endomorphism classes, while every candidate zero-foot matching represents a rank-one Hom. Use the additive/perfect closure prescribed by F 1191–1195, 1211–1212 for the object-valued radial adjoint.

Related constructions of the exterior Hom, pants seams, routed disk mates and marked empty/mixed cut are in [#999](https://github.com/kim-em/exotic-s4/pull/999),
[#1006](https://github.com/kim-em/exotic-s4/pull/1006),
[#1005](https://github.com/kim-em/exotic-s4/pull/1005),
[#1015](https://github.com/kim-em/exotic-s4/pull/1015),
[#1020](https://github.com/kim-em/exotic-s4/pull/1020),
[#1032](https://github.com/kim-em/exotic-s4/pull/1032) and
[#1022](https://github.com/kim-em/exotic-s4/pull/1022).
