# Smooth outer levels of the actual preferred satellite transition

Paper X, §2.2, lines 652–656, specifies the marked boundary. Section 2.4,
lines 864–883, specifies the satellite exterior and the preferred longitude
used to construct the exterior cuff.

[`ActualPreferredTransitionWitness.exists_smoothOuterLevel`](../ExoticS4/Paper/Manifold/SatelliteActualPreferredTransitionOuterLevels.lean)
ports the theorem from `838f40c2` to the witness from the quantitative
fixed-level comparison.
For the same witness `A`, each signed depth $t=\pm A.\mathrm{reference}.R$
has the exact circle parametrization $w\mapsto C(w,t)$, where $C$ extends
`A.E`. The reference cylinder diffeomorphism sends this to the actual
boundary parametrization $w\mapsto A.T'(\operatorname{cuffInclusion}(2,(w,t)))$
by the exact coordinate identity and the comparison germs at the outer
levels. Its image under `physicalBar` is the physical outer level with
the same signed depth and circle parameter.

The local inverse of the rim-corrected comparison gives a local inverse of
$C$ at each point of the signed outer level, using the coordinate lemma in the
Lean module from #2388 (`d1d49dde`). Restricting $C$ to that level gives an
injective immersion. Compactness of the circle makes it a smooth embedding.
