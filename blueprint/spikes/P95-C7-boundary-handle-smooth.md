# C7: smooth local roundings of the actual boundary-handle feet

Worker `p95-c7-boundary-handle-smooth`, stacked on
[#2138](https://github.com/kim-em/exotic-s4/pull/2138) at `df53da6dd`.
Draft [#2140](https://github.com/kim-em/exotic-s4/pull/2140), with auto-merge
disabled. No GitHub comments. **Step 1 remains incomplete.**

## Smooth band and foot interiors

`SatelliteBoundaryHandleSmooth.lean` constructs `interiorParam` from
`(0,1) × (0,1) × (-1/4,1/4)` into the actual satellite bar, with coordinates
arc parameter, height, and signed normal. Its normal interval extends beyond
both feet at `±1/8`. The map factors through the existing smooth regular
pants domain. It is smooth, has injective differential, and is an open
embedding and a local diffeomorphism in the original bar atlas. The inverse
band coordinates prove the differential assertion; no new atlas is placed
on the image.

Its normal slices are smooth embedded rank-two open disks. At the two
foot levels and at zero they agree pointwise with the original feet and
new co-core. These statements concern their interiors, not their four
boundary edges or their corners.

## Local disks and actual corner roundings

`SatelliteBoundaryHandleCorners.lean` promotes each existing inner-cuff
chart to a smooth partial diffeomorphism, including its inverse. Fixing
its meridian angle gives a smooth embedded rank-two half-plane through
an actual foot corner. Its intersection with the intrinsic bar boundary
is exactly the half-plane boundary. All eight such local disk images are
pairwise disjoint. The corner angles and original points are explicit.
These constant-angle disks are preliminary local models, not a global
rounding of a foot.

`SatelliteBoundaryHandleRounding.lean` constructs actual varying-angle
local replacements that can meet the regular portions of the feet.
For signed smooth coordinates `(s,n)`, let `r = s²+n²`, and let `d` be
the native radial depth recovered by the original cuff chart. The formula

```text
χ = smoothTransition (1024 r - 1),     d̃ = χ d
```

has `0 ≤ d̃ ≤ d`, is zero for `r ≤ 1/1024`, and equals `d` for
`r ≥ 1/512`. It is smooth even at the corner: it is identically zero
near the origin and uses the smooth inverse corner coordinates elsewhere.
For foot ordinate `y = ±1/8`, normalize the nonzero complex vector

```text
(±sqrt((1/4+d̃)²-y²), y)
```

to obtain the meridian angle, with the real sign chosen for the facing
side of the appropriate hole. Its radicand is strictly positive. This
angle is smooth through the corner, equals the original corner angle
at the origin, and retains the native foot angle outside the rounding
neighborhood. The native-angle calculation gives precisely ordinate
`y`, rather than merely a homotopy class.

The resulting graphs in the existing cuff charts give smooth embedded
rank-two local foot disks in the actual bar. Their intrinsic boundary
intersection is exactly their half-plane boundary, and they fix the
original foot corners pointwise. All eight rounded patch images are
pairwise disjoint, including throughout the interpolation region.
`roundedFoot_native_ordinate` recovers their actual radial-block
coordinates outside the rounding neighborhood.
`roundedFoot_mem_foot_away` proves that every such point belongs to the
original retained foot: it recovers the original arc parameter with
`BandDisk.coordinates`. This is the proved direction of overlap; no
whole-foot covering or global isotopy is inferred from it.

## Still required for the exterior-first splitting

The local replacements and regular interior must still be joined into
two complete compact properly embedded smooth disks, with compatible
parametrizations on their overlaps and a rounded handle block. The
present PR does not equip the original compact cut complement with a
smooth atlas or identify its enlargement of the exterior smoothly with
the exterior used for the initial splitting.

There is also still no smooth product reaching the chosen exterior
Heegaard surface. The inherited `negativeComplete` is a homeomorphism
to `∂E(K) × I`; the supplied short smooth negative collar does not reach
the splitting surface. Neither the new local roundings nor an abstract
pullback of the product smooth structure proves smoothness of the
inclusion into the original exterior. This is a missing construction,
not an impossibility theorem or a new hypothesis.

Consequently, attachment to the positive handlebody, the bar splitting
of genus `h+1`, its complete positive system of `h+1` disks, its complete
negative system of `h-1` disks, and the retained `∂H → Σ → Σ_K`
decomposition of X 3421–3425 and 3532–3541 remain unconstructed.
The #2045 consumer cannot yet be replaced by an exterior-first bar
constructor. No whole-bar existence application is used as a substitute.
No surgery ribbons or framing comparison are claimed.

## Paper check and validation

No false assertion or new missing paper argument was found at X
1445–1451, 3421–3425, or 3532–3541. The remaining global smooth
comparisons are formalization gaps, already distinguished by #2138.
No new paper-issue row or cited statement is introduced.

The checked `exists_relativeHeegaardSplitting` from #2130 is unchanged,
including its orientation argument. `Main.lean` and `PLAN.md` are
unchanged. No new `sorry`, `axiom`, `native_decide`, or mathematical
hypothesis is added. The inherited relative Heegaard existence admission
remains. The three new filenames were checked against main and the
open C7 drafts before creation. The Lean skill named in the shared
brief is not installed; the pinned toolchain and repository checks are used.

Baseline full local `nice -n 10 lake build` (34,915 jobs) and
`nice -n 10 lake lint` passed, with CILint regenerated immediately before
each. After the last Lean edit, final full local `nice -n 10 lake build`
(34,921 jobs) and `nice -n 10 lake lint` passed, again regenerating CILint
immediately before each. All 60 new public declarations have only
`propext`, `Classical.choice`, and `Quot.sound` as kernel dependencies,
with no `sorryAx`. `git diff --check` passed. The new Lean files have
284, 285, and 522 lines. Shared packages only, one Lake process at a time, with
free disk, available memory, and load checked. Worktree build output is
removed after the final push.
