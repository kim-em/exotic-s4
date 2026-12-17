# C7: relative Heegaard existence on the knot exterior

Worker: `p84-c7-exterior-first-splitting`. Branch from #2043 at
`a46e39ff6acc000fa7352ee09718c4e25343a119`. This is an **incomplete draft**:
the exterior splitting and a conditional collar transport lemma are checked;
the attached bar splitting and its two-step compression are not constructed.
No later stack branch is changed. The PR stays draft with auto-merge disabled.

## Restated standard existence statement

In `ExoticS4/External/DiffTopKnotBar.lean`, under
`ExoticS4.External.DiffTop`, the former whole-bar statement is replaced by:

```lean
theorem exists_relativeHeegaardSplitting
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [ConnectedSpace ↥((𝓡∂ 3).boundary M)]
    (orientation : TauCeti.Manifold.Orientation (𝓡∂ 3) M (Fin 3))
    (b : ℕ)
    (boundaryEuler : OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic
      ℚ ↥((𝓡∂ 3).boundary M) (2 - 2 * (b : ℤ))) :
    ∃ g : ℕ, b ≤ g ∧ Nonempty (RelativeHeegaardSplitting M b g) := by
  sorry
```

This is the connected-boundary specialization needed here of Kobayashi,
*Structures of full Haken manifolds*, Theorem 2.1, p.175, with Martelli,
*An Introduction to Geometric Topology*, Theorem 1.7.14, p.42, for smooth
triangulation. It is the same existence admission, restated on a compact
smooth manifold with boundary. There is exactly one source `sorry` in this
file, both before and after this change. No additional admission is made. `ConnectedSpace` includes nonemptiness,
so there is no redundant separate nonempty-boundary hypothesis.

`RelativeHeegaard.lean` uses the intrinsic boundary and interior of an actual
smooth manifold modeled on the three-dimensional half-space. Its splitting
has a closed oriented embedded surface, positive and negative sides, both
complete smooth disk systems, and the entire boundary on the negative side.
For boundary genus `b`, the disk counts are `g` and `g - b`. Because the
frontiers are computed **in the manifold with boundary**, the negative
side's frontier is just the splitting surface. Its intrinsic boundary is
recorded separately. The positive side is proved disjoint from that boundary.

## Proved applications and the remaining construction

`KnotExteriorInitialSplitting.lean` proves `exteriorBoundaryEuler` by the
existing actual boundary-torus homeomorphism and the rational singular Euler
characteristic of the torus. `exists_initialSatelliteExteriorSplitting`
applies the restated theorem to the actual compact smooth satellite exterior
`MarkedSatellite.Exterior p hp`, with `b = 1`. Its connectedness, orientation,
compactness and smooth atlas are existing constructions; there is no assumed
identification of an abstract exterior with this one. The conclusion inherits
only the one existence admission. It is not a bar-splitting theorem.

`BarBoundaryHandleDisjointFeet.lean` uses
`BarBoundaryHandleTransport.exists_move_boundaryHandle_feet` on the finite
union of two supplied disjoint compact feet. It proves a smooth ambient
motion fixing the supplied closed attachment set, carrying both feet to the
new level, where they remain pairwise disjoint and disjoint from that set.
Every hypothesis is used. The product collar, the feet, and avoidance of the
old attachments are still inputs; their existence for the chosen exterior
splitting is not proved by this lemma.

The obstacle to the requested bar constructor is specific. The current
complete negative compression is a **homeomorphism** from the cut side to
`boundary × I`; it does not supply a smooth product collar on which to apply
the transport theorem. The transport theorem itself does not attach a
one-handle. The existing `SatelliteBandDisk` constructs an embedded thickened
rectangular co-core in the compact satellite bar, and `AnnulusCover.comparison`
is a topological comparison with a chosen bar. Neither identifies a smooth
attachment to this chosen exterior splitting and extends its complete disk
systems. Supplying the resulting bar splitting as a new hypothesis would
assume the requested conclusion, so no such constructor or record is added.

Still to prove: produce the negative smooth product collar away from the
exterior compression attachments; identify and transport the two actual
boundary-handle disks; attach the smooth handle to the positive handlebody;
construct the new surface and positive co-core; and establish the complete
negative compression with the same old disks. For exterior genus `h`, the
bar genus is `h + 1`, its positive disk count is `h + 1`, and its negative
disk count is `h - 1 = (h + 1) - 2`. The output must retain the exterior
splitting, the actual boundary handle and the disjoint feet, so that the two
orders `∂H → Σ → Σ_K` and `∂H → ∂E(K) → Σ_K` use the same attachments.
Stabilize inside `E(K)` first and repeat the boundary-handle construction;
an arbitrary stabilization of the whole bar does not retain this information.

## Later stack adjustments (not performed)

The new PR targets upstream `main`, as required by the supplied PR rules,
although its branch starts at #2043. #2043 must be superseded by, or updated
with, this restatement; the two alternative admission statements must not be
merged independently as if they were distinct inputs.

| PR | Required adjustment |
| --- | --- |
| [#2045](https://github.com/kim-em/exotic-s4/pull/2045) | Replace the call to the removed `exists_barHeegaardSplitting` with exterior existence followed by the still unproved boundary-handle constructor on each actual marked bar. Preserve the exterior and attachment data in the output. Its compactness lemmas remain useful. |
| [#2062](https://github.com/kim-em/exotic-s4/pull/2062) | Reconcile `External/DiffTopKnotBar.lean`; restate the existing stabilization input and its records on the exterior, with support inside `E(K)`, then attach the one boundary handle. The final genus is `h + n + 1`. Do not add a second existence admission. |
| [#2064](https://github.com/kim-em/exotic-s4/pull/2064) | Rebase; keep the general free-group theorem, but instantiate its bar adapter only after the attached splitting and complete positive disks are constructed. |
| [#2069](https://github.com/kim-em/exotic-s4/pull/2069) | Rebase; preserve the exterior decomposition through the stabilized-basis adapter. The seven reserved trivial-image generators must come from stabilizations inside `E(K)`. The added boundary-handle generator is separate and is not asserted to be trivial. Use genus `h + n + 1`. |
| [#2072](https://github.com/kim-em/exotic-s4/pull/2072) | Rebase; the eventual model-to-positive-handlebody comparison must use the attached splitting and retain its decomposition for C8. Abstract model pants alone do not supply it. |
| #2073, #2074, #2077, #2080, #2083, #2086, #2089, #2092, #2095, #2098, #2101, #2102, #2105, #2108, #2110, #2112, #2115, #2117, #2118, #2120, #2126 | Rebase their inherited stack after the preceding interfaces are repaired. Their independent model geometry need not change solely because existence is now applied to `E(K)`; the final realization adapter must preserve the exterior-first data. |

The final `KnotBarPantsRealization` / `ReducedDetectionPin` adapter must pass
this decomposition to the fixed C7 marking used by C8. No change to
`Detection.lean` is made in this draft. Model-handlebody identification is a
separate outstanding step, as already recorded in decision 12.

## Paper check and scope

X l.1445–1451, 3421–3425 and 3532–3541 require the exterior-first
construction just described. No false assertion or new missing paper step
was found: the unresolved issue is in the formal construction. Accordingly
no new paper-issue row is added. The two surgery ribbons at X l.1451–1455
belong to the companion-paper comparison and are excluded from this task,
following `decisions/ref-c7-ribbon-check.md`, sections 1(b) and 2.
`ExoticS4/Main.lean`, `PLAN.md`, and the later stack branches are unchanged.

## Local validation

After the final Lean edits, `python3 scripts/generate-lint-imports.py` was
run immediately before the full `nice -n 10 lake build` (34,905 jobs), which
passed, and again immediately before the full `nice -n 10 lake lint`, which
passed. All Lake commands ran sequentially under the brief's disk, load and
memory limits. The expected build warning is the one restated external
existence admission.

The kernel axiom audit reports only `propext`, `Classical.choice` and
`Quot.sound` for `positive_disjoint_boundary`, `exteriorBoundaryEuler`, and
`exists_move_disjoint_boundaryHandle_feet`. The actual exterior-splitting
existence theorem additionally inherits `sorryAx` from the restated standard
existence admission. No other admission, `sorry`, `axiom` or `native_decide`
is added relative to #2043.
