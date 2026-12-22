# Fixed vectors and the bounded-below rational bar totalization

For the rational cochain comparison of X lines 4345–4353 and 4923–4926,
[`BarFixedVectors.lean`](../../ExoticS4/Lib/ArcGroup/Reduction/BarFixedVectors.lean)
constructs the natural inclusion of the fixed-vector cochain complex into the
signed Hochschild totalization. The map is supported in bar degree zero, where
the coefficient differential has positive sign. In each horizontal row the
map induces the identification of degree-zero Hochschild cohomology with
fixed vectors. If the coefficient object is injective, the row comparison is
a quasi-isomorphism by positive Hochschild cohomology vanishing.

[`BarFixedVectorComparison.lean`](../../ExoticS4/Lib/ArcGroup/Reduction/BarFixedVectorComparison.lean)
proves that the natural inclusion is a quasi-isomorphism for any bounded-below
complex of injective rational comodules. The finite-diagonal isomorphism
identifies total cochains by their finitely many components. If a cochain has
differential supported in bar degree zero, its highest positive bar component
is a horizontal cocycle. Subtracting the total coboundary of a horizontal
preimage removes that component. Repeating this step reduces both a cocycle
and a cochain bounding a fixed-vector class to bar degree zero. The
degree-zero horizontal kernel then gives a fixed-vector representative or
primitive, respectively.

Together with `quasiIso_barTotalization_map`, the result supplies the
rational cochain comparison along a bounded-below injective replacement.
PI-072 still requires the comparison with the Ind-derived coefficient
category and equivariant base change at the point atlas.
