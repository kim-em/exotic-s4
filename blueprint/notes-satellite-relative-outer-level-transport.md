# Relative isotopy extension at the preferred exterior cuff

Paper X, §2.2, lines 652–656, specifies the cuff marking for the attachment
of the bar. Section 2.4, lines 864–883, describes the satellite bar, the two
pairs of pants on its boundary, and the separating exterior cuff. The Lean
results give a conditional change of target coordinates for the exterior cuff
comparison.

`exists_preferredTransition_outerLevelDiffeomorph` takes two supplied smooth
isotopies through parametrized embeddings of the circle. Their full tracks
lie in disjoint open subsets of the cylinder that avoid its zero-depth circle.
Each track is compact by continuity on $[0,1] \times S^1$. Relative isotopy
extension yields a diffeomorphism supported in a compact subset of each open
set. Their composite realizes both prescribed horizontal circle parametrizations and
fixes the open complement of the union of the two compact sets, which contains
the zero-depth circle.

`exists_preferredTransition_outerLevelTargetCoordinates` assumes that both
open sets lie in the image of the open cuff buffer under its coordinate
embedding $E$. For the resulting cylinder diffeomorphism $H$, the coordinates
$E' = H \circ E$ are an open embedding with the same image as $E$. They have the
prescribed parametrizations at depths $-R$ and $R$ and preserve the original
parametrization at depth zero. Given the physical target diffeomorphism $c$,
the transported $c' = c \circ H^{-1}$ satisfies $c' \circ E' = c \circ E$
pointwise on the open buffer.

Application to the chosen satellite comparison requires constructing the two
smooth isotopies and locating their full tracks in the specified open sets.
The pointwise equality preserves the physical comparison on the buffer. Its
local smooth invertibility and the construction of the two annular corrections
with the required agreement at their boundary circles are separate geometric
steps. See the [closed support conditions](notes-satellite-closed-boundary-corrections.md).
