# Finite-dimensional bigraded subcoalgebras (F, Lemma 6.5)

In the paragraph "Inverting the power maps" of the proof of Lemma 6.5 (F l.≈3980-3995), paper F
puts each element of the charge-zero Hopf factor `H` in a finite-dimensional bigraded
subcoalgebra (F l.≈3981-3984). By the fundamental theorem of coalgebras the element lies in a
finite-dimensional subcoalgebra. Adjoining the homogeneous components of a basis gives a
finite-dimensional bigraded subcoalgebra. The weight argument for termination of the binomial
series in `J = id − ηε` then works on this subcoalgebra.

The fundamental theorem of coalgebras over a field is already in TauCeti as
`TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem`. A subcoalgebra there is a
submodule `D` with `Δ(D) ⊆ D ⊗ D`.

[GradedSubcoalgebra.lean](../ExoticS4/Lib/Algebra/GradedSubcoalgebra.lean) proves the graded
step. Let `C = ⊕_s 𝒜 s` be a coalgebra over a field, graded by an additive commutative group,
with homogeneous coproduct `Δ(𝒜 s) ⊆ ∑_a 𝒜 a ⊗ 𝒜 (s − a)` (`IsHomogeneousComul`). Let `D` be a
subcoalgebra and `π_s` the projection onto `𝒜 s`. Then the homogeneous components
`D_s = π_s(D)` satisfy `Δ(D_s) ⊆ ∑_a D_a ⊗ D_{s − a}` (`map_comul_gradedPiece_le`). The proof
uses the identity `(π_a ⊗ π_{s−a}) ∘ Δ = (π_a ⊗ π_{s−a}) ∘ Δ ∘ π_s`, which follows from
homogeneity. If `D` is finite-dimensional, only finitely many `D_s` are nonzero, and every
element of `D` lies in their sum. Together with the fundamental theorem this gives
`exists_graded_subcoalgebra_mem`.

The structure `ConilpotentBigrading` in
[LoopSurgeryAssembly.lean](../ExoticS4/Paper/LoopSurgery/LoopSurgeryAssembly.lean) used to
contain the existence of these subcoalgebras as a field. It now records the facts that are
actually used: `H` is the internal direct sum of the pieces `H^{h,q}`, and the coproduct is
homogeneous. The old field is the theorem `ConilpotentBigrading.existsSubcoalgebra`. Likewise,
`powerMap_bijective_of_degree_bounds` in
[HopfConilpotent.lean](../ExoticS4/Paper/LoopSurgery/HopfConilpotent.lean) now takes the
bigrading and the homogeneity of the coproduct as hypotheses instead of the subcoalgebras.

Still open: the bigrading of `H`, the homogeneity of its coproduct, and the degree bounds
`H^{h,q} = 0` for `h > 0` or `h = 0, q > 0` and `H^{0,0} = k · 1` (F l.≈3924-3979) remain
fields of `ConilpotentBigrading`.
