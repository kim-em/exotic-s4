# P108: nonreference cuffs on the smooth planar handlebody

Worker `p108-c7-planar-cuffs`, based on
[#2152](https://github.com/kim-em/exotic-s4/pull/2152) at `968f0d174`.
Keep draft and auto-merge disabled. The prerequisite drafts must land first.

The task is to construct simultaneously disjoint smooth nonreference cuffs
with difference-word classes and all complementary pants on
`PlanarHandlebody.Boundary (Pants.genus n)`, then discharge the source-pants
inputs of #2149 using the unchanged decision-12 transfer.
No source existence assumption or additional admission is authorized.

The construction is not complete. The proposed curve on the upper face
encircling two holes requires an orientation check: its two inner peripheral
orientations agree, whereas the desired word is a difference of two original
disk-dual generators. The existing whole-wall calculation fixes their signs.
The sign check and the remaining geometric construction are being investigated.

The full bar splitting is still a separate explicit input. At checked tip
`811af135e`, [#2154](https://github.com/kim-em/exotic-s4/pull/2154) is an audit:
it adds no constructor to #2148. Surgery ribbons are unnecessary.

The current conditional landing set is the 38-file set documented in
[P106](P106-C7-planar-pants.md). There is no final unconditional landing set.
