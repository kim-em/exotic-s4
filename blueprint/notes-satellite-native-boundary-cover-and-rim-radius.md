# Native boundary charts and the outer rim radius of the satellite bar

Claim `I.10.satellite-native-cover-and-rim-radius-followup-full-gate`.
Paper X, §2.2, lines 652–656, describes the three marking annuli and the
two attaching pairs of pants. Section 2.4, lines 857–898, describes the
strand annuli, the product of a pair of pants with an interval, the outer
cuff gluing, and the external circle. The signed depths, phase threshold
and numerical derivative below use the formalization's coordinates.

- `BarAtlas.nativeBoundary_chart_cover`
  gives a native parametrization at every point of the intrinsic boundary
  for an odd satellite parameter and a given meridional winding. The cases
  are an open horizontal end, the open complementary annulus, an open
  puncture wall, an inner edge and a full outer seam. The two seam cases
  use the meridian phase at signed depth zero.
- `CutPants.exists_fullOuterSeam_compact_source_strip`
  takes a compact set of meridian phases strictly on the specified side
  of the external cuff and a planar diffeomorphism fixing `0` and `1`.
  Given an open set containing all associated zero-depth source points,
  it gives one radius `0 < r < 1 / 8` such that the entire closed strip
  over those phases with `|depth| ≤ r` lies in the pants replacement
  domain and its inverse-rescaled source points lie in the open set.
- `EndPantsAnnuli.RadialAngle.hasDerivAt_nativeRimRadius`
  computes the derivative of the native radius at parameter `1` when the
  facing coordinate is strictly less than `1 / 4`. Its value is the
  strand-centered radius plus the projection of the strand center
  onto the ray direction, divided by `16`.
  `deriv_nativeRimRadius_pos` proves that this value is positive.
- `EndPantsAnnuli.RadialAngle.exists_uniform_nativeProfileRadius_strip`
  takes a compact set of real angles satisfying the same strict inequality
  and a positive bound `R`. It gives a common half-width `0 < r < R`
  on which the native radius is smooth with positive derivative in the
  radial parameter. It is below `2` exactly below parameter `1` and
  above `2` exactly above parameter `1`.

The cover and support modules come from `449d5157`. The two radius
modules come from `aa7657a8`. The local prerequisite `4d3e13e7` is the
copy of draft #2189. Its six paths agree with the locally available
`051de2aa` and are outside this follow-up.

All four modules elaborate with pinned Lean 4.37.0-rc1 using the
source-matched import closure of the local prerequisite. The statements
and proofs agree with the two source commits. The six public declarations
depend only on `propext`, `Classical.choice` and `Quot.sound`. Scoped
Batteries lint passed for the four modules.

After an equivalent prerequisite lands, apply only the four modules
and this note. If declarations were renamed, check the full outer-seam
map, domain, rim and zero-depth lemmas in `BarAtlas`; the full-seam
source point and pants replacement in `CutPants`; and the regular-rim
derivative and smoothed radius declarations in `EndPantsAnnuli.RadialAngle`.
Check the native face and inner-edge imports if their module layout changes.
