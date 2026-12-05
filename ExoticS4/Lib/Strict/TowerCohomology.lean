/-
Cohomology of a product transformation tower, Route S K.0; F l.1330-1340.
-/
module

public import ExoticS4.Lib.Strict.Totalization
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Cohomology of the completed transformation complex

`Tower.Cohomology T n` is the quotient of degree-`n` cycles in the product
totalization by differentials of degree-`n-1` elements. In particular `T.H0`
uses the product over strings required for derived 2-morphisms, rather than
replacing it by a direct-sum `GComplex` or by strict natural transformations.
The input tower must still be supplied; this does not construct the
transformation tower of bimodules over arbitrary dg sources.
-/

@[expose] public section

namespace ExoticS4.Strict.Tower

variable {k : Type} [CommRing k] (T : Tower k)

/-- Homogeneous cycles in the product totalization. -/
def cycles (n : ℤ) : Submodule k T.Tot := T.totDeg n ⊓ LinearMap.ker T.D

/-- Boundaries inside the cycle module. -/
def boundaries (n : ℤ) : Submodule k (T.cycles n) :=
  ((T.totDeg (n - 1)).map T.D).comap (T.cycles n).subtype

/-- Cohomology of a tower, with its completed (product) totalization. -/
abbrev Cohomology (n : ℤ) := (T.cycles n) ⧸ T.boundaries n

/-- Degree-zero derived transformation classes for a specified tower. -/
abbrev H0 := T.Cohomology 0

/-- The class of a homogeneous cocycle. -/
def classOf {n : ℤ} (φ : T.cycles n) : T.Cohomology n := Submodule.Quotient.mk φ

/-- Equality of classes is precisely a homogeneous chain homotopy.
This is the quotient used for 2-morphisms in Route S, not equality of
zeroth components of transformations. -/
theorem classOf_eq_iff {n : ℤ} (φ ψ : T.cycles n) :
    T.classOf φ = T.classOf ψ ↔
      ∃ h ∈ T.totDeg (n - 1), T.D h = (φ : T.Tot) - (ψ : T.Tot) :=
  Submodule.Quotient.eq (T.boundaries n)

/-- A cocycle represents zero exactly when it has a homogeneous primitive. -/
theorem classOf_eq_zero_iff {n : ℤ} (φ : T.cycles n) :
    T.classOf φ = 0 ↔ ∃ h ∈ T.totDeg (n - 1), T.D h = (φ : T.Tot) :=
  Submodule.Quotient.mk_eq_zero (T.boundaries n)

/-- The existing tower vanishing theorem descends to cohomology classes. -/
theorem classOf_eq_zero_of_neg (hex : T.NegExact) {n : ℤ} (hn : n < 0)
    (φ : T.cycles n) : T.classOf φ = 0 :=
  (T.classOf_eq_zero_iff φ).mpr
    (T.exists_primitive_of_neg hex hn φ.property.1 φ.property.2)

end ExoticS4.Strict.Tower
