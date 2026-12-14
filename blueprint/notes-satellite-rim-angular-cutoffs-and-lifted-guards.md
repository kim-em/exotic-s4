# Angular cutoffs, preferred collar coverage, and lifted rim guards

Paper X, §2.2, lines 652–656, specifies the three marking annuli whose removal
leaves the two attaching pairs of pants. Section 2.4, lines 864–883, describes
gluing the pants product to the knot exterior along the outer cuff and
constructing the separating exterior circle from a spanning arc with
preferred-longitude winding. The angular and signed-depth bounds below use
the formalization's native outer seam coordinates.
[Paper X](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)

**Given a rim side `b : Bool` and `0 < ε < 1 / 8`.**
`CutPants.exists_nested_regularRim_angularCutoff` gives a closed inner
interval strictly inside a closed outer interval of real angles. The outer
interval has length less than `2 * π` and the circle exponential is injective
there. On it, `rimAngleSide b w` is strictly positive, where the signed
distance is `Re(w) - 1 / 4` for `b = true` and `1 / 4 - Re(w)` for
`b = false`. Every phase with signed distance at least `ε` lies in the
exponential image of the inner interval. On the outer interval outside
the interior of the inner interval, `|Re(w) - 1 / 4| < ε`.
The smooth cutoff takes values in `[0, 1]` and equals one on a neighborhood
of each inner angle, and vanishes on a neighborhood of each outer
endpoint. `exists_regularRimAngularCutoff b hε hε'` gives `⟨P, η, hη⟩`,
where `P : RegularRimAngularIntervals b ε` and
`hη : IsRegularRimAngularCutoff P η`. The standalone cutoff theorem also
records the bound on the outer interval's length.

**Given `p : ℕ`, `hp : Odd p`, a reference homeomorphism `T` from
`MarkedSurface` to the intrinsic boundary of `Bar p hp`, `R : ℝ`,
`K : ActualPreferredBicollarComparison p hp T R`, and `r₀ > 0`.**
`ActualPreferredBicollarComparison.exists_regularRim_core_cover` gives one
`0 < ε < 1 / 8` and one `0 < r < min r₀ (1 / 8)`, with angular intervals
for each side. Each point of either zero-depth outer rim belongs to the
strict preferred bicollar image `K.smoothCollarImage` or has phase in
one of the two compact inner arcs. On either end and side, a point with
angle in the outer interval outside the interior of its inner interval
lies in this same bicollar image for every native signed depth of
absolute value at most `r`. The theorem takes the bicollar comparison
as supplied data and uses its [uniform rim margin](notes-satellite-preferred-collar-rim-margin.md).
Obtain `⟨ε, r, P, hε, hε', hr, hr', hcoreCover, htransition, hcutoffs⟩`
from the cover theorem. The final conclusion `hcutoffs b` supplies a cutoff
on the same intervals `P b` for the rounded rim corrections.

**Given `p : ℕ`, `hp : Odd p`, winding `n : ℤ`, rounding time
`s : I`, `ε : ℝ`, and `P : (b : Bool) → RegularRimAngularIntervals b ε`.**
`exists_protectedRegularRimPatches_for_lifted_guards` finds a common
phase margin `m > 0` and common depth bound `r > 0` with
`2 * r < 1 / 8`. The guard interval on side `b` is the entire closed
outer interval of `P b`. Its angular strip of signed depths `|depth| ≤ r`
maps into the compact support for each end and side. Each support lies in
its open patch, whose closure lies in the corresponding outer seam
image. The four patch closures are pairwise disjoint. Every closure
misses both full ranges `range (closedPunctureWall p hp n b)`, including
their endpoint circles, and its physical image misses every value of
`threeCuffs p hp n s j` for every `j : Fin 3`. These cuffs are the two
marked middle meridians and the rounded exterior cuff. Compactness and
strict positivity on both outer intervals supply the common margin for the
[complete puncture-wall support theorem](notes-satellite-rim-patches-and-closed-puncture-walls.md).
The guard theorem works at any rounding time and winding, including final
rounding and preferred-longitude winding. Pass the family `P` from the cover
directly to the guard theorem. Taking the
smaller of the two supplied signed-depth bounds gives both inclusions on a
common band.

## Migration for the actual rounded rim corrections

Use the cover's `P` and `hcutoffs` together when the correction must use the
same intervals as the physical cover. When choosing intervals independently
of a preferred collar, replace `Classical.choice (nonempty_regularRimAngularPatch b hε hε')`
by unpacking `exists_regularRimAngularCutoff b hε hε'` as above. For both sides,
`choose P hcutoffs using fun b : Bool ↦ exists_regularRimAngularCutoff b hε hε'`
gives the interval family and the cutoff existence for each side.

In `exists_actual_four_rounded_rim_corrections` and
`exists_actual_four_rounded_rim_corrections_closed_nonzero`, take
`P : ∀ b : Bool, RegularRimAngularIntervals b ε` and the sidewise cutoff
existence. With `B := P b`, unpack the conclusion at that same side:

```lean
obtain ⟨η, hη⟩ := hcutoffs b
rcases hη with ⟨hinj, hsmooth, hrange, hcore, hleft, hright⟩
```

Use `η` in place of `B.cutoff`. The six proofs replace `B.angle_inj`,
`B.cutoff_smooth`, `B.cutoff_range`, `B.cutoff_core`, `B.cutoff_left`, and
`B.cutoff_right`, respectively. The four interval proofs still come from `B`.
Pass `η` and `hcore` to `exists_larger_rim_core`, which uses the cutoff being
locally one along the closed core. Where the correction uses the side
`decide (j = 1)`, specialize `hcutoffs` at that side. The actual rim core
cover can carry `P` alone if it only uses `core_cover`, or pass through
`hcutoffs` with the same `P` when supplying intervals for a correction.
