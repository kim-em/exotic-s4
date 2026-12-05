# GM.2/GM.3 relative targets and the scalar-Cerf limit

`BallContracts.lean` specializes the existing `Syntax` envelope to actual `Filling`
geometry. Restrict both geometry and movie presentations before taking finite
relation closure. The geometric relation requires one specified ambient motion,
stationary outside the same oriented ball chart and on a protected open collar set.
`RealizesMotion` retains dependent labels, chart germs and the surface defining germ.
The supplied `localStep` must be defined by templates independently of this geometric
relation. `BallMovieTargets` asks separately for presentation, realization of every
intermediate movie, coherence of multiple realizations, completeness and soundness.
It has no constructed inhabitant, no concrete template list, and no generic existence
assertion for arbitrary supplied syntax.

The vocabulary handoff with gm1 reuses `Gl2.Tangle.Diagram`, `Morse` and `Movie Event`
with geometric orientation/framing certificates. The gm1/rmaps handoff agrees the
algebraic curl shifts and compensation by component self-writhe. Oriented blue
boundary words and the geometric oriented-template dictionary remain missing;
these statements do not declare the full vocabulary frozen or replace that
worker's event definitions.

`Height.lean` proves only the scalar part: an arbitrarily small relative Morse
perturbation fixed on a neighbourhood of a closed protected set, followed by a finite
sequence of regular critical-band cuts bounding the whole range. It reuses TauCeti
`Morse/Generic/Relative` and `Morse/CriticalPoints`. A band contains at most one
critical **value**, potentially several critical points. Distinct event values,
realizing the height change by an embedded framed-surface isotopy, and simultaneous
projection genericity remain unproved. Protected collars must already satisfy the
required genericity; freezing a nongeneric collar cannot be repaired by an isotopy
stationary there.

Scalar Cerf theory alone does not supply GM.3. For example, time on a link-isotopy
cylinder is regular while its spatial projection can have Reidemeister events.
[Carter–Rieger–Saito, §§3.3–3.5 and 4.1](https://www2.mathematik.uni-halle.de/rieger/advances.pdf)
treat critical points on multiple-point loci as well as on the surface; §4.1 and
Table I identify the additional projection singularities. Their extra still-height
structure also requires additional comparisons. Thus a reduction would still need
relative projection-stratum genericity and classification, or a proved comparison
with another geometric presentation. No such adapter was found in the pinned
TauCeti source; the search found substantial scalar Morse/Cerf machinery, not an
absence of genericity tools.

No false assertion of F was established. The remaining unsupported formal step is
the relative movie classification/collar argument at F:587–601, with the overlap and
boundary/corner comparisons at F:698–713. Neither a scalar height decomposition nor
the conditional ball contract discharges those steps.
