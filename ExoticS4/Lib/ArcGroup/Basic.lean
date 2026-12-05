/-
The arc groups `SL₂[[u]]` and `PGL₂[[u]]` of paper X, Section 7, and the statement of Lemma 7.9.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Jet
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Averaging

/-!
# Arc groups of rank two and their rational cohomology

For an affine group `G` over `k`, paper X ("Exotic four-spheres detected by Khovanov homology",
lines 3877-3878) writes `G[[u]](A) = G(A[[u]])` on commutative `k`-algebras `A`. Theorem 7.1
(X lines 3883-3884) involves `J = PGL₂[[u]]`, and Lemma 7.9 (X lines 4830-4832) asserts that the
rational cohomology of `SL₂[[u]]` and of `PGL₂[[u]]` with trivial coefficients is `k` in degree
zero and vanishes in positive degrees.

## The model

Tau Ceti provides everything needed to state this without new foundations:

* `TauCeti.HopfAlgebra.positiveLoopHopfAlgebra k H` is the coordinate Hopf algebra of the positive
  loop group `L⁺G = G[[u]]` of `G = Spec H`: the directed colimit of the coordinate Hopf algebras
  of the jet groups `A ↦ G(A[X]/(X^N))`. Its `A`-points are `G(A⟦X⟧)`
  (`TauCeti.HopfAlgebra.positiveLoopPointsMulEquiv`).
* `TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k` is the coordinate Hopf algebra of
  the group *scheme* `PGL₂`, whose `A`-points are the `A`-algebra automorphisms of `M₂(A)`
  (not the naive quotient `GL₂(A) / Aˣ`).
* `TauCeti.Comodule.Cohomology.cochainComplex k H M` is the Hochschild complex
  `M → M ⊗ H → M ⊗ H ⊗ H → ⋯` of a comodule (Jantzen, *Representations of algebraic groups*,
  I.4.14-4.16). Over a field every Hopf algebra is flat, so its cohomology is the rational
  cohomology `H^*(G, M)`.

So "rational cohomology of `G[[u]]` with trivial coefficients" is
`rationalCohomology k (positiveLoopHopfAlgebra k 𝒪(G)) n`: the Hochschild cohomology of the arc
Hopf algebra with coefficients in the trivial comodule `k`. Because the arc Hopf algebra is the
colimit of the jet Hopf algebras, a cochain involves only finitely many jet coordinates; this is
the paper's "rational cochains on the arc group" (X lines 4895-4901).

## Main definitions

* `ExoticS4.ArcGroup.rationalCohomology k H n`: `Hⁿ(Spec H, k)`.
* `ExoticS4.ArcGroup.SL2Arc k`, `ExoticS4.ArcGroup.PGL2Arc k`: the arc Hopf algebras.
* `ExoticS4.ArcGroup.PositiveCohomologyVanishes k H`: `Hⁿ(Spec H, k) = 0` for all `n > 0`.
* `ExoticS4.ArcGroup.CohomologyOfRankTwoArcs k`: the statement of X Lemma 7.9.

## Main results

* `ExoticS4.ArcGroup.rationalCohomologyZeroIso`: `H⁰(G, k) = k` for every affine group.
* `ExoticS4.ArcGroup.positiveCohomologyVanishes_SL2`, `positiveCohomologyVanishes_PGL2`: in
  characteristic zero the *constant* groups `SL₂`, `PGL₂` have no higher rational cohomology
  (linear reductivity; this is the weight-zero input "standard-costandard orthogonality at
  highest weight zero" of the proof of Lemma 7.9, X lines 4899-4901).

## Status of Lemma 7.9

`CohomologyOfRankTwoArcs k` is a `Prop`-valued definition, not a theorem: it is not proved here.
The paper's proof (X lines 4833-4909) goes through the structure-sheaf cohomology of the lattice
varieties `Q_d` (the Schubert filtration of the affine Grassmannian of `SL₂`), the theorem on
formal functions, an inverse limit over pole bounds and a weight-by-weight stabilisation. As the
review `blueprint/astra-final.md` (Section 3C) stresses, the finite jet groups do *not* have
vanishing higher cohomology (their kernels to `SL₂` are unipotent), so the statement is about the
colimit Hopf algebra and cannot be obtained level by level.

In characteristic zero there is a purely algebraic alternative, which avoids coherent cohomology:

1. `L⁺G = K₁ ⋊ G` with `G` linearly reductive, so `H^*(L⁺G, k) = H^*(K₁, k)^G`
   (`TauCeti.HopfAlgebra.ker_positiveLoopEvalZero`, `constantPositiveLoop`).
2. `K₁` is pro-unipotent, so `H^*(K₁, k)` is the (restricted, weight-graded) Lie algebra
   cohomology of `u 𝔤[u]`.
3. `H^{>0}(u 𝔤[u], k)^𝔤 = 0`, equivalently `H^*(𝔤[u], 𝔤; k) = k`: Garland-Lepowsky,
   *Lie algebra homology and the Macdonald-Kac formulas*, Invent. Math. 34 (1976), where
   `H^j(u 𝔤[u])` for `𝔤 = 𝔰𝔩₂` and `j > 0` is a nontrivial irreducible `𝔤`-module.

Neither route is available in Mathlib or Tau Ceti at present.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup

variable (k : Type u) [Field k]

/-- The rational cohomology `Hⁿ(G, k)` of the affine group `G = Spec H` with coefficients in the
trivial representation: the cohomology of the Hochschild complex `k → H → H ⊗ H → ⋯`. -/
abbrev rationalCohomology (H : Type u) [Ring H] [Bialgebra k H] (n : ℕ) : ModuleCat.{u} k :=
  letI : Comodule k H k := Comodule.trivial
  Comodule.Cohomology.cohomology k H k n

/-- The rational cohomology of `Spec H` with trivial coefficients vanishes in all positive
degrees. -/
def PositiveCohomologyVanishes (H : Type u) [Ring H] [Bialgebra k H] : Prop :=
  ∀ n : ℕ, Limits.IsZero (rationalCohomology k H (n + 1))

/-- `H⁰(G, k) = k` for every affine group `G = Spec H`: the first assertion of X Lemma 7.9, which
needs nothing about the group. -/
def rationalCohomologyZeroIso (H : Type u) [Ring H] [Bialgebra k H] :
    rationalCohomology k H 0 ≅ ModuleCat.of k k :=
  letI : Comodule k H k := Comodule.trivial
  Comodule.Cohomology.cohomologyZeroIso k H k ≪≫
    (LinearEquiv.ofTop (Comodule.fixedSubcomodule k H k).toSubmodule (by
      ext m
      simp [Comodule.mem_fixedSubcomodule])).toModuleIso

/-- A linearly reductive group has no higher rational cohomology. -/
theorem positiveCohomologyVanishes_of_isLinearlyReductive {H : Type u} [Ring H] [Bialgebra k H]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) : PositiveCohomologyVanishes k H :=
  fun n =>
    letI : Comodule k H k := Comodule.trivial
    hH.isZero_cohomology_succ k n

/-- The coordinate Hopf algebra of the arc group `SL₂[[u]]`, `A ↦ SL₂(A⟦X⟧)`. -/
abbrev SL2Arc : Type u :=
  HopfAlgebra.positiveLoopHopfAlgebra k (SpecialLinear.coordinateHopfAlgebra k 2)

/-- The coordinate Hopf algebra of the arc group `J = PGL₂[[u]]`, `A ↦ PGL₂(A⟦X⟧)`, of
X Theorem 7.1 (X line 3884) and X Section 8.1 (`P(A) = G(A[[u]])`, X lines 4951-4952). -/
abbrev PGL2Arc : Type u :=
  HopfAlgebra.positiveLoopHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)

/-- In characteristic zero the constant group `SL₂` has no higher rational cohomology. -/
theorem positiveCohomologyVanishes_SL2 [CharZero k] :
    PositiveCohomologyVanishes k (SpecialLinear.coordinateHopfAlgebra k 2) :=
  positiveCohomologyVanishes_of_isLinearlyReductive k
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2))

/-- In characteristic zero the constant group `PGL₂` has no higher rational cohomology. -/
theorem positiveCohomologyVanishes_PGL2 [CharZero k] :
    PositiveCohomologyVanishes k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) :=
  positiveCohomologyVanishes_of_isLinearlyReductive k
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k))

/-- **X Lemma 7.9 (Cohomology of rank-two arcs)**, X lines 4830-4832: "Over an algebraically
closed field, the rational cohomology of `SL₂[[u]]` with trivial coefficients is `k` in degree
zero and vanishes in positive degrees. The same holds for `PGL₂[[u]]` if the characteristic is
different from two."

The degree-zero assertion holds for every bialgebra (the invariants of the trivial comodule `k`
are `k`, `TauCeti.Comodule.Cohomology.cohomologyZeroIso`), so the content is the vanishing.
The paper assumes `k` algebraically closed; this definition makes sense over any field, and the
intended instances are algebraically closed `k`. Section 8 of X uses the `PGL₂` clause in
characteristic zero and in good odd characteristic. This is a statement, not a theorem: see the
module docstring. -/
def CohomologyOfRankTwoArcs : Prop :=
  PositiveCohomologyVanishes k (SL2Arc k) ∧
    ((2 : k) ≠ 0 → PositiveCohomologyVanishes k (PGL2Arc k))

end ExoticS4.ArcGroup
