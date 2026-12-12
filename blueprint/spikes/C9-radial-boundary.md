# C9: the radial connecting line

The radial component of `AnnularComparisonPlacement` is `RadialBoundary`.
Its geometric inputs are now separated as `RadialBoundaryData`: the specified
unit triangle and radial comparison triangle, the one-dimensional degree-one
comparison cohomology, and the equivariant identification of the entire
rotation-weight-one part of the degree-two unit cofiber with the adjoint.
These remain construction obligations. The full adjoint identification is
stronger than nonvanishing of the connecting map; PI-074a remains open.

The unit triangle alone gives an isomorphism
`RadialBoundaryData.degreeTwoIso` from degree-two cohomology of the defect to
degree-two cohomology of its unit cofiber, since the rational unit has no
degree-two or degree-three cohomology. The canonical comparison for forgetting
the coaction gives `underlyingDegreeTwoIso`. Thus
`connecting_ne_zero_of_kernel` proves that a nonzero degree-two class killed by
the radial comparison forces the connecting map into the unit cofiber to be
nonzero. This uses exactness of the actual radial comparison triangle, with
its specified arrows (X 4738–4743).

In the traceless two-dimensional matrix adjoint representation, a matrix fixed
by conjugation by `1 + E₁₂` is a multiple of `E₁₂`. The proof computes the lower
left and diagonal entries and uses invertibility of two to eliminate the
scalar matrix. Consequently every nonzero linear map with upper unipotent
fixed image has image exactly the upper root line, for an arbitrary source
vector space. `RadialBoundaryData.ofUnipotentInvariant` uses this calculation
to construct `RadialBoundaryGeometry.boundary_range` from rotation weight one,
upper unipotent equivariance, and nonvanishing.

`RadialBoundaryData.ofKernelClass` combines the two constructions. It retains
the geometric triangles and the full equivariant adjoint identification;
it replaces the equality of the connecting image with the upper root line by a nonzero class killed by the radial
comparison and the weight and unipotent equivariance tests. The resulting
geometry combines with `RadialBoundaryGeometry.ofFiniteTests` to give the
`RadialBoundary` required by a placement. Those finite Hom tests express the
realization comparison in X 4333–4338. The dot calculation and its geometric
transport must supply the killed class (X 4731–4743); the present construction
does not assume that the cocenter dot has already been placed. No new
admission is introduced, and the existence proof in `AnnularClosure.lean`
still contains its original `sorry`.

The placement's other construction obligations remain the annular core
geometry and its surface and localized seam data (X 1742–1961), signed
meridional excision with unit and ordered composition (X 1752–1765;
F 263–266), the placed heart and its reconstruction (X 4202–4222,
4294–4314, 4355–4470, 4915–4922), exact enhanced realization retaining the
grading and its bounded-below rational comparison (X 4316–4353; PI-072), and
the derived projection formula for that realization (X 4330–4332).
The abstract projection formula for a strong monoidal functor on dualizable
objects is already proved in `RealizationProjection.lean`; constructing its
specified rational derived tensor model remains necessary.
