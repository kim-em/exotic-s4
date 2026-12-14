# C7 model surface and the handlebody realization interface

The separate glued pants quotient constructed in [#2072](https://github.com/kim-em/exotic-s4/pull/2072) is superseded by [P60](P60-C7-pants-on-actual-boundary.md). `ModelSurface n` is now definitionally the intrinsic boundary of the chosen planar solid. The unused quotient, its atlas, orientation, Euler calculation, connectedness proof and quotient-coordinate transfer have been removed. This removes the comparison between two independently constructed surfaces. It does not supply the missing edge cuffs or complementary pants on the actual boundary.

The finite cuff-side bijection survives in `KnotBarPantsCuffSides.lean`. The algebraic orientation convention survives in `KnotBarModelCuffOrientation.lean`; the theorem about leg maps in the deleted quotient was removed. All assertions in `KnotBarPantsRealization.lean` remain unchanged.

## Decision 11

For the stabilized actual positive handlebody V_T, its chosen basis β_T, the chosen planar solid V, its proved basis β_V and the word automorphism A, the required interface remains a smooth handlebody identification F : V → V_T and a basepoint path η satisfying

```text
Cη ∘ F_* ∘ β_V = β_T ∘ A.
```

Here Cη(γ) = η · γ · η⁻¹, with the actual endpoints matched. Decision 11 is open with Kim. No realization theorem is proved or admitted.

Once the actual model boundary pants have been constructed and their oriented cuffs proved to have the ordered edge difference words, restrict F to the boundary and transfer every cuff, annular coordinate and complementary pants chart. The resulting decomposition D must satisfy

```text
∀ r, IsConj (bar.groupEquiv (D.cuffClass r))
  (bar.groupEquiv
    (T.knotPantsInclusion hgen hseven δ
      (A (Pants.cuffWord ((Pants.edgeEquiv n).symm r)))))
```

`KnotBarPantsRealization.ofConjugateCuffs` then chooses tails giving exact based equations. `KnotBarPantsRealization.nonempty_of_basisRealizations` still consumes precisely such geometric realizations for every A. No new hypothesis has been added to either statement.

## Actual surgery ribbons

X 976–978 chooses the braid-axis and small-meridian cores with prescribed parallels. X 1445–1455 requires an initial splitting S₀ carrying their two actual ribbons ρₐ with surface framings:

```text
S₀.surface.incl (R.annulus a (u,t)) = ρₐ (u,t)
  for every a, u and -1 ≤ t ≤ 1.
```

Both the angular and transverse parameters must agree. Relative stabilization preserves this equality for already supplied ribbons and does not construct the initial placement. The available vertex-wall annuli do not identify either actual surgery ribbon. `ReducedDetectionPin` has no ribbon field; no additional hypothesis is added there.

PI-040 remains IMPLICIT at X 976–978, 1445–1455, 1489–1496 and 1512–1522. The missing pants and ribbons are paper-specific geometry, separate from decision 11. The current state and validation are recorded in P60.
