module

public import ExoticS4.Lib.Algebra.LatticeThirdCohomology

/-!
# Associator cocycles on the radial grading lattice

## Scope

Every scalar associator cocycle on the radial lattice with values in `kˣ` is the
coboundary of a 2-cochain (paper X, §7.3, l.5161–5174). Any two such cocycles are
cohomologous. The constant cocycle `1` thus represents the unique class.

The construction of the monoidal category of graded lines, its fiber functor, braidedness,
the hexagon equations, and the connections to the bar construction and dgCat are outside
this result. The 2-cocycle `detPair / 2` describes the commutator pairing. It plays no
role in the associator obstruction in degree three.
-/

@[expose] public section

namespace ExoticS4.RadialAssociator

open LatticeThirdCohomology

local notation "Λ" => RadialLambda.radialLatticeAddSubgroup

variable {k : Type*} [CommRing k]

/-- For a graded line family with chosen product identifications (X §7.3, l.5161–5174),
the scalar associator satisfies the pentagon equation `IsMultThreeCocycle`. -/
abbrev IsAssociatorCocycle (ω : Λ → Λ → Λ → kˣ) : Prop := IsMultThreeCocycle ω

/-- The pointwise quotient of two scalar associator cocycles is a cocycle
(X §7.3, l.5161–5174). -/
theorem IsAssociatorCocycle.div {ω₁ ω₂ : Λ → Λ → Λ → kˣ}
    (h₁ : IsAssociatorCocycle ω₁) (h₂ : IsAssociatorCocycle ω₂) :
    IsAssociatorCocycle (ω₁ / ω₂) :=
  (isMultThreeCocycle_iff_additive _).2
    (((isMultThreeCocycle_iff_additive _).1 h₁).sub ((isMultThreeCocycle_iff_additive _).1 h₂))

/-- The subgroup of scalar associator cocycles under pointwise multiplication
(X §7.3, l.5161–5174). -/
def assocCocycleSubgroup (R : Type*) [CommRing R] : Subgroup (Λ → Λ → Λ → Rˣ) :=
  Subgroup.ofDiv {ω | IsAssociatorCocycle ω}
    ⟨1, by intro x y z w; simp⟩
    (fun x h₁ y h₂ => by
      change IsAssociatorCocycle (x * y⁻¹)
      rw [← div_eq_mul_inv]
      exact IsAssociatorCocycle.div (k := R) h₁ h₂)

/-- The type of scalar associator cocycles (X §7.3, l.5161–5174), with its pointwise
commutative group structure. -/
abbrev AssocCocycle (R : Type*) [CommRing R] := ↥(assocCocycleSubgroup R)

/-- Every scalar cocycle satisfying the pentagon admits a trivializing 2-cochain
(X §7.3, l.5161–5174). Constructing the graded lines and a natural monoidal isomorphism
realizing this cochain remains outside the theorem. -/
theorem associator_trivialize (ω : Λ → Λ → Λ → kˣ) (hω : IsAssociatorCocycle ω) :
    ∃ β : Λ → Λ → kˣ, multCoboundary₂ β = ω :=
  radialLattice_units_h3_trivial ω hω

/-- Any two radial associator cocycles represent the same class in `H³(Λ, kˣ)`
(X §7.3, l.5161–5174). -/
theorem associator_cohomologous (ω₁ ω₂ : Λ → Λ → Λ → kˣ)
    (h₁ : IsAssociatorCocycle ω₁) (h₂ : IsAssociatorCocycle ω₂) :
    ∃ β : Λ → Λ → kˣ, multCoboundary₂ β = ω₁ / ω₂ :=
  associator_trivialize _ (h₁.div h₂)

end ExoticS4.RadialAssociator
