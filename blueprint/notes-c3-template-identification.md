# C3: signed event identifications and coefficients

The remaining task after [#1887](https://github.com/kim-em/exotic-s4/pull/1887)
is to identify the maps of the actual oriented and framed events with the
signed reference maps. Neither a finite list of MM1–MM15 comparisons nor
geometric Carter–Saito completeness supplies these identifications. The merged
[`CarterSaitoMovieAssembly.lean`](../ExoticS4/Lib/Gl2/Tangle/Movie/CarterSaitoMovieAssembly.lean)
already assembles a reference catalogue and consumes such identifications via
`CarterSaitoChartComparison` and `SignedSphericalMovies.ofCarterSaitoCatalog`.
This work uses that merged implementation and does not depend on #1887 merging.

## What a signed identification must prove

For the two actual maps `f` and `g`, endpoint isomorphisms `s` and `t`, and the
two signed reference maps `a` and `b`, the required equations, up to chain
homotopy, are

```
s.inv ≫ f ≫ t.hom ≃ a
s.inv ≫ g ≫ t.hom ≃ b.
```

Both equations must come from the oriented and framed event evaluation. Choosing
an event phase to make the final comparison hold does not establish either
equation. `SignedEvaluatorComparison.homotopic` consumes both equations and the
reference homotopy. `FlagModelChart.signed_comparison` transports independently
calibrated reference equations through a supplied model deformation and signed
recut cylinders; it does not construct the calibrations.

The first unresolved construction is the comparison between oriented red/blue
foams and the shaded colouring matrices, including its action on dots and its
Morse phases. See the existing
[orientation dictionary](orientation-dictionary.md). Reversing a blue tangent
changes the dot convention from `X` to `-X` at `h = 0`; the algebraic transpose
preserves a diagonal dot matrix. Consequently transpose alone cannot implement
the required spatial mirror. The dotted sphere fixes the product of the cup,
cap and dot phases, and allows two different choices of cup/cap phases. It
therefore does not determine the individual event comparisons. The finite
normal-form geometry and the full normal framing on the protected collars must
also be matched to those comparisons. These are implementation gaps, not a
counterexample to the signed movie functor cited in F lines 1272–1275. The smooth
diagram-movie work in [#1912](https://github.com/kim-em/exotic-s4/pull/1912) remains
separate; it has not been copied here.

## The coefficient assumption

The hypothesis is exactly `Function.Injective (algebraMap k R)`. In plain terms,
distinct ground coefficients must remain distinct when regarded as elements of
the ring containing the pigments. MM6 and MM10 use it to turn a coefficient-one
matrix entry into an equality of ground scalars, and in their rank-one Hom
arguments. It is not an embedding of a chain complex, and it is not the
transcendence of `T` needed for the undeformed disk category.

[`CarterSaitoField.lean`](../ExoticS4/Lib/Gl2/Tangle/Movie/CarterSaitoField.lean)
proves `CarterSaitoMove.holds_of_field` and
`CarterSaitoChartComparison.homotopic_of_field` without this hypothesis. A unital
homomorphism from a field to a nonzero ring is injective. In the remaining case,
when `R` is the zero ring, every colouring matrix is equal to every other with
the same indices, so all foam chain maps with fixed endpoints agree exactly.
Thus no extra coefficient assumption is needed for these signed comparisons in
the characteristic-zero field scope of C3. The generic statements over an
arbitrary commutative ground ring retain their original hypotheses.

## The remaining C3 existence statement

`exists_derivedGluingTheory` in `Lib/Gluing/Theory.lean` still contains its
original `sorry`. No new admission is made. The existing theorem
`nonempty_derivedGluingTheory_of_exists_laurentArcInputs`
in [`ArcMovieFunctoriality.lean`](../ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean)
reduces it to the following named fields of `ArcDiskGluingInputs`, with
`R = LaurentPolynomial (AlgebraicClosure k)` and `P = Pigments.laurent i hi`.
The same file already constructs `i`, invertibility of `2`, and transcendence
of `P.teeVal`; this coefficient choice needs no new assumption.

| Remaining construction | Existing fields consumed by `toDerivedGluingTheory` |
| --- | --- |
| Actual oriented/framed local templates and spherical presentations, including their geometric coverage and completeness | `Label`, `templates`, `closedBoundary`, `realizesLink`, `spherical` |
| Signed event maps, their recut/Reidemeister/Carter–Saito comparisons, and the sweep-around comparison | `signedMovies` |
| Compatibility with the empty diagram, radial cylinder, composition and isotopy of fillings | `presentationLaws` |
| Rounded matching links, with the one-arc closure equal to the equatorial framed unknot and the actual diagrams equal to the flat rounded matchings | `round`, `round_oneArc`, `round_diagram` |
| Split links and exterior spherical cobordisms for at least two input balls, compatible with isotopy and grafting | `multiSplit`, `isotopy_compat`, `graft_compat` |

All the listed fields have consumers in the existing construction. No replacement
existence theorem is admitted. This is a conditional reduction of C3, not a proof
of any of the remaining geometric or signed inputs. `ExoticS4/Main.lean` is
unchanged. F lines 238–239 and 1272–1302 contain no new discrepancy found in this
check; the needed signed theorem is explicitly cited there.
