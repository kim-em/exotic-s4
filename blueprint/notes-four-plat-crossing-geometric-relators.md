# Geometric relators for the four-plat crossing

Paper X, lines 947–955 and 1034–1039, gives the crossing-circle and cap
conventions. Write `a`, `b`, and `t` for the generators indexed by
`Sum.inl 0`, `Sum.inl 1`, and `Sum.inl 2`, and `c`, `e` for those indexed
by `Sum.inr false` and `Sum.inr true`. Put `m = t⁻¹` and `d = (a*b⁻¹)²`.
`crossingGeometricRelators` sets the following five words equal to one.

| Relation | Word |
| --- | --- |
| First exterior strand | `c*b` |
| Second exterior strand | `e⁻¹*(d⁻¹*b*d)⁻¹` |
| First interior strand | `m*a⁻¹*m⁻¹*c⁻¹` |
| Second interior strand | `m*(d⁻¹*a*d)*m⁻¹*e` |
| Exterior disk | `(b⁻¹*a)⁻²*d*(c*e⁻¹)⁻¹` |

`crossingDisk_eq_of_strandRelations` derives the disk equation from
`b = c⁻¹` and `e = d⁻¹*b⁻¹*d`. The disk relator therefore lies in the
normal closure of the two exterior strand relators. After deleting it,
the involution on the free group that inverts `a`, `b`, `t`, and `e`
and fixes `c` takes the four strand relators to the four relators in
`crossingCoverRelators`. The two Tietze equivalences compose to give
`crossingGeometricEquivCover`, with its generator images specified by
`crossingGeometricEquivCover_inl` and `crossingGeometricEquivCover_inr`.
`outsideCircle_eq_of_outsideStrandWords` uses the same disk identity.
