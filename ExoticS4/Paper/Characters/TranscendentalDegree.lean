import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Adjoining an independent variable in Proposition 3.3

In the orbit-size calculation (X, lines 1407–1411), adjoining a rational
function variable preserves the degree of an algebraic element. We work in a
common overfield containing the element and the rational function field.
-/

namespace ExoticS4.Characters

open Polynomial

variable {K : Type*} [Field K]

/-- A monic irreducible polynomial remains irreducible over the rational function field. -/
theorem irreducible_map_ratFunc {p : K[X]} (hm : p.Monic) (hi : Irreducible p) :
    Irreducible (p.map (algebraMap K (RatFunc K))) := by
  have hC : Irreducible (C p : K[X][X]) := (prime_C_iff.mpr hi.prime).irreducible
  have hmap : Irreducible (p.map (C : K →+* K[X])) := by
    rw [← Bivariate.swap_C, MulEquiv.irreducible_iff]
    exact hC
  have h := (Monic.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc K) (hm.map (C : K →+* K[X]))).mp hmap
  simpa only [Polynomial.map_map, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C] using h

variable {L : Type*} [Field L] [Algebra K L] [Algebra (RatFunc K) L]
  [IsScalarTower K (RatFunc K) L] {a : L}

/-- Scalar extension from `K` to `K(t)` preserves the minimal polynomial of
an element algebraic over `K`, after mapping its coefficients. -/
theorem minpoly_ratFunc_eq_map (ha : IsIntegral K a) :
    minpoly (RatFunc K) a = (minpoly K a).map (algebraMap K (RatFunc K)) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · exact irreducible_map_ratFunc (minpoly.monic ha) (minpoly.irreducible ha)
  · rw [aeval_map_algebraMap, minpoly.aeval]
  · exact (minpoly.monic ha).map _

/-- The orbit degree used in Proposition 3.3 is unchanged after adjoining one
independent variable. The statement can be iterated along a rational tower. -/
theorem natDegree_minpoly_ratFunc (ha : IsIntegral K a) :
    (minpoly (RatFunc K) a).natDegree = (minpoly K a).natDegree := by
  rw [minpoly_ratFunc_eq_map ha, natDegree_map]

end ExoticS4.Characters
