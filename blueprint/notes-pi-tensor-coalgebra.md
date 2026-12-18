# Hopf algebra structure on tensor powers and matrix pullbacks

Paper F, proof of Theorem 6.1, F l.≈4051–4058: the Tor page of the gluing of the meridian caps
is computed over the tensor power `E^{⊗r}` of the meridian sphere algebra, and "Unimodular row
and column changes act by Hopf automorphisms preserving the counits" (F l.≈4055).

[`PiTensorCoalgebra.lean`](../ExoticS4/Lib/Algebra/PiTensorCoalgebra.lean) puts a bialgebra
structure on the tensor product `⨂ᵢ Aᵢ` of a finite family of commutative bialgebras over a
commutative semiring (`PiTensorCoalgebra.instBialgebra`). The comultiplication is the tensor
product of the comultiplications followed by the regrouping `⨂ᵢ (Aᵢ ⊗ Aᵢ) ≅ (⨂ᵢ Aᵢ) ⊗ (⨂ᵢ Aᵢ)`:
on the slot inclusions `ιᵢ` it is `Δ(ιᵢ a) = (ιᵢ ⊗ ιᵢ)(Δ a)`, so
`Δ(⊗ᵢ aᵢ) = ∏ᵢ (ιᵢ ⊗ ιᵢ)(Δ aᵢ)` (`comul_singleAlgHom`, `comul_tprod`). The counit is
`ε(⊗ᵢ aᵢ) = ∏ᵢ ε(aᵢ)` (`counit_tprod`). Coassociativity and the two counit laws are proved.
If every `Aᵢ` is a commutative Hopf algebra, `⨂ᵢ Aᵢ` is a Hopf algebra with antipode
`S(ιᵢ a) = ιᵢ(S a)` (`PiTensorCoalgebra.instHopfAlgebra`, `antipode_singleAlgHom`). Because the
factors are commutative, all structure maps are algebra maps determined by their restrictions
to the slots (`tensorLift`, moved here from `MatrixPullback.lean`), and the axioms are checked
slot by slot. For a constant family, `piTensorProductTensorToFun_comp_piTensorMap_comulAlgHom`
in `LoopSurgeryAssembly.lean` identifies the comultiplication with the composite of `⨂ᵢ Δ` and
the existing regrouping `piTensorProductTensorEquiv`.

In [`MatrixPullback.lean`](../ExoticS4/Paper/LoopSurgery/MatrixPullback.lean), for a commutative
cocommutative Hopf algebra `H`, `tensorCounit_eq` and `tensorAntipode_eq` identify `ε^{⊗ι}` and
`S^{⊗ι}` with the counit and antipode of `H^{⊗ι}`.
`map_comp_comulAlgHom_matrixPullback` shows `([M]^* ⊗ [M]^*) ∘ Δ = Δ ∘ [M]^*` for every integer
matrix `M`. On the `j`th slot both sides are `f ↦ (f ⊗ f) ∘ Δ` applied to `∏ᵢ ιᵢ^{* M_{ji}}`.
For cocommutative `H` this map `G(C) → G(C ⊗ C)` is the product of the two homomorphisms
induced by the inclusions `C → C ⊗ C` (`convTensorSquareHom`), hence a group homomorphism.
With `tensorCounit_comp_matrixPullback` this gives the bialgebra map
`matrixPullbackBialgHom`. For `P ∈ GL_κ(ℤ)`, `matrixPullbackBialgEquiv` is the bialgebra
automorphism with underlying algebra automorphism `matrixPullbackEquiv`, a Hopf automorphism
preserving the counit. `matrixPullbackHopfBialgEquiv` in `LoopSurgeryAssembly.lean` is the same
statement for the automorphism `matrixPullbackHopfEquiv` of `H^{⊗r}` for `det A ≠ 0`.

Open: the tensor products are ungraded (the Koszul signs of the bigraded algebra `E` are dropped,
as in `ChargeSplitting.lean`), and the bialgebra structure on a tensor product of
noncommutative bialgebras is not constructed.
