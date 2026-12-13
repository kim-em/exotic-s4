# C3: genus and composition after the facet construction

Worker: p7-c3-composition-associativity. Both prerequisites
[#2030](https://github.com/kim-em/exotic-s4/pull/2030) and
[#2031](https://github.com/kim-em/exotic-s4/pull/2031) are merged; this work starts
from main at d8b29f54c.

The first target is the parity and upper bound in
`WebPrefoam.existsUnique_gluedGenus_iff`, using the actual constructed boundary
attachments. Subsequent targets are partial-boundary composition, associativity,
and compatibility with every complementary closed evaluation, as specified in
[the signed spatial disk action note](notes-p5-signed-spatial-disk-action.md).
References: BHPW l.458–487, 597–627, 728–740, 759–774;
F l.1213–1219, 1272–1283.

The baseline full local `lake build` and generated-import `lake lint` both passed.
This initial note claims the work; it does not assert completion of any target.
