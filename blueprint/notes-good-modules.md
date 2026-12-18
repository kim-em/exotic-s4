# Good and positive modules (X Definition 10.2, Lemma 10.3)

[GoodModules.lean](../ExoticS4/Lib/Algebra/GoodModules.lean) defines the classes of good and
positive modules of Definition 10.2 (X l.6176-6198) and proves the three statements of the first
paragraph of Lemma 10.3 (X l.6206-6208), following its proof (X l.6229-6236).

Both classes are instances of one inductive predicate `GoodClass b`, the smallest class of abelian
groups with a connection `∂` and a quantum grading that contains the lattice generators whose
lattice is supported in `q ≥ b`, contains the increasing generators, and is closed under
`∂`-stable subgroups and filtered extensions (exhaustive increasing filtrations from zero by
`∂`-stable subgroups with successive quotients in the class). Good modules are `GoodClass 0`
(`IsGoodModule`), positive modules `GoodClass 1` (`IsPositiveModule`). The successive quotients
carry the induced connection and the image grading.

A lattice generator (`IsLatticeGenerator`) is an `A`-module `M` over a `ℚ`-algebra `A` with a
derivation `D`, with a connection satisfying the Leibniz rule over `D`, and a chain of `∂`-stable
submodules `N 0 ⊆ ⋯ ⊆ N k = M` with `N (i + 1) = N i [1 / s i]` for first jets `s i`. Here `N 0`
is the lattice `H⁰_δ Y` before first-jet inversion, and the jets are inverted one at a time, as in
the proof (X l.6229-6233). That `s i` is a nonzero divisor on `N i` follows from the embedding of
`N i` into its localization. That `D (s i)` is a nonzero divisor on `N i / s i N i` is kept as a
hypothesis (`regular_quot`): in the paper it is derived from relative bound zero of `Y` over `A`
and from the smooth charts of Lemma 10.1 (X l.6220-6229), which are not formalized here.

Proved:
- `IsLatticeGenerator.mem_of_horizontal`: every horizontal vector of a lattice generator lies in
  the lattice before first-jet inversion (X l.6207-6208), by iterating `mem_range_of_horizontal`
  from [HorizontalPoles.lean](../ExoticS4/Lib/Algebra/HorizontalPoles.lean).
- `GoodClass.eq_zero_of_horizontal`: a module in `GoodClass b` has no nonzero horizontal vectors
  of degree `q < b`, by induction over the class (X l.6233-6236).
- `IsGoodModule.eq_zero_of_horizontal` (no horizontal vectors in `q < 0`) and
  `IsPositiveModule.eq_zero_of_horizontal` (none in `q ≤ 0`).

The horizontal bounds do not use the module structure over the slot ring `T_f`, the quantum
degree two of the connection, or gradedness of the filtrations of increasing generators and of
the submodules, so these conditions are not imposed; `GoodClass b` contains the class of
Definition 10.2.

Open: complexes of relative bound zero and the derivation of the regularity of the first jets
from them (X l.6220-6229, Lemma 10.1), and the second half of Lemma 10.3 on the functor
`F(X) = H⁰_δ(X ⊗ D₀)` (X l.6209-6219, 6237-6255), including that `F` carries good modules to
positive modules.
