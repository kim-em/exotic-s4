# C7 connecting handle from the retained exterior surface

Worker `p144-c7-splitting-complete`, draft
[#2242](https://github.com/kim-em/exotic-s4/pull/2242), based on
[#2231](https://github.com/kim-em/exotic-s4/pull/2231) at `45b216fe38`.
Target upstream main; #2231, #2222 and all their exterior-first prerequisites
must merge first. Keep draft and auto-merge disabled. No GitHub comments.
The independent access words belong to p141.

## Proved constructions

`ProductPathGluing.lean` joins two continuous products `A × I → B`
with matching end faces. If both are injective and their only common
points are corresponding points on those faces, the joined product is
injective. For compact `A` and Hausdorff `B` it is a closed embedding.
Its image is the union of the entire two original product images.
The construction uses parametrized path concatenation, and retains
both outer face parametrizations pointwise (X 1445–1451, 3421–3425).

`SatelliteHeegaardConnectingHandle.lean` first proves the exact common
face condition for #2231's thinner handle and each original negative
product, in the actual bar. A point of the thinner handle equals a
point of a negative product if and only if their disk parameters agree,
the handle point is on the corresponding end, and the negative-product
time is zero. The proof uses the exact cut-complement intersection,
the old product embeddings and their disjointness; no new incidence
or avoidance hypothesis is introduced.

Reverse the first negative product, join it to the thinner handle,
and join the result to the second negative product. The resulting
`exteriorConnectingHandle` is a closed embedding of `D² × I` into the
actual compact bar. Its image is exactly the union of those three
whole products. Its first end is the original first selected smooth
disk on `Sigma_K`, pointwise with the original parameters. Its second
end is the original second disk with #2231's radial reparametrization.
The images of both end disks are exactly the original selected images;
no smoothness of that radial reparametrization is asserted.

The whole connecting handle avoids every old negative co-core
neighborhood. It meets the retained positive handlebody exactly in
its two end disks; likewise it meets the retained `Sigma_K` exactly
at interval times zero and one. Every point, including the whole
lateral cylinder and both ends, avoids the intrinsic bar boundary.
For positive times in a negative product, this last assertion uses
invariance of the interior for the injective continuous comparison
from the original exterior into the actual bar. At the lower ends
it uses the proved matching to the thinner handle, which already
misses the boundary. No smooth atlas is transported.

The old positive co-core neighborhoods are treated separately:
`exteriorConnectingHandle_disjoint_positiveDisks_iff` proves that
the full connecting handle avoids them if and only if both originally
selected upper disks avoid them. This is an exact criterion, not a
proof of the missing avoidance or of disk incidence on the modified
surface. Retaining the positive handlebody pointwise under the
boundary isotopy does not establish that criterion.

`exteriorConnectingCoCore` is the full disk cross-section at interval
time `3/8`, corresponding to the thinner handle at time `1/2`.
It is closed embedded and lies in the original band co-core with
explicit original square coordinates. It misses the retained cut
complement, separating this cut from the old negative compressions
in X 3532–3541. It is a topological co-core; a smooth ambient product
neighborhood of the whole disk is not constructed.

## Exact remaining work

Step 1 remains incomplete. The topological connecting handle does not
yet produce a smooth surface or smooth co-core neighborhoods in the
fixed bar atlas. The available vector-valued smooth approximation
can approximate continuous maps at order zero; that alone does not
preserve embeddings, give smooth inverse maps, or retain the exact
junction disks and complementary compression bodies. Its order-one
form starts with differentiable input, absent for this topological
interpolation. No unproved smoothing result is admitted or added as
a geometric existence hypothesis.

Positive-disk incidence still needs a constructed adjustment of the
old positive system or a compatible selection of upper disks. Both
complete systems, of sizes `h+1` and `h-1`, their compression
homeomorphisms, surface Euler characteristic and frontier equations,
and individually nonseparating boundaries remain to be constructed.
There is no genus-`h+1` `BarHeegaardSplitting` in this PR.

The stabilization must be carried out compatibly in the original
exterior, retaining `Sigma_K` and the Section 6.4 decomposition
(X 1456–1461, 3421–3425, 3532–3541). Neither that construction nor the
adapter to #2149's supplied-initial-splitting assembly is proved here.
#2045's obsolete whole-bar constructor is not replaced by an assumed
new splitting. The separate access words and pants modules are untouched.

No new sorry, axiom, native_decide, cited statement, structure field,
dependency change or upstream Lean/Lake patch. Main.lean and PLAN.md
are unchanged from #2231. All of External/DiffTopKnotBar.lean,
including exists_relativeHeegaardSplitting, is byte-for-byte identical
to #2130. Choosing an exterior splitting still uses that inherited
standard admission; the new results hold for any supplied splitting.
Detection's joint-existence admission remains.

## Paper check and validation

No false assertion or new discrepancy established at X 1445–1451,
1456–1461, 3421–3425 or 3532–3541. The remaining steps above are
formalization obligations. PI-040's separate surgery-ribbon qualification
is unchanged; no new paper-issue row is added.

After the last Lean edit, regenerated `ExoticS4/CILint.lean` immediately
before full local `nice -n 10 lake build` (34,989 jobs), which passed
without warnings, and again immediately before full local `nice -n 10
lake lint`, which passed for `ExoticS4.CILint`. Both new modules occur
in the generated imports. All 33 new public declarations were checked
with `#print axioms`: only `propext`, `Classical.choice` and `Quot.sound`,
with no `sorryAx`. Baseline full build and lint also passed.

Protected-file byte comparisons, unique paper-issue identifiers and
`git diff --check` passed. The new Lean modules have 111 and 426 lines.
Candidate filenames were checked against main and every initially open
PR head. Shared prepared packages only, sequential Lake processes,
within the prescribed disk, available-memory and load limits. No
dependency was compiled from source. The Lean skill was read from
`/home/kim/.claude/skills/lean/SKILL.md`. Only this worker's own build
output is removed after the final push. The PR remains draft with
auto-merge disabled.
