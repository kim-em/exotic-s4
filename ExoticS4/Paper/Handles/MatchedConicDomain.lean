module

public import ExoticS4.Paper.Handles.MatchedMonic
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The generic conic rings of the matching surface

The first conic is integral under the exclusions for its meridian and longitude
parameters. The second conic remains integral over the function field of the first
(X 1166–1185, 6124–6146).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open Polynomial

/-- A monic quadratic over a field is irreducible if its discriminant is nonsquare. -/
theorem quadratic_irreducible {K : Type*} [Field K] (b d : K)
    (h : ¬ IsSquare (b ^ 2 - 4 * d)) :
    Irreducible (X ^ 2 - C b * X + C d : K[X]) := by
  have he : (X ^ 2 - C b * X + C d : K[X]) = X ^ 2 + (-C b * X + C d) := by ring
  have hd : degree (-C b * X + C d : K[X]) < (2 : ℕ) := by
    compute_degree
    norm_num
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hd' : degree (-C b * X + C d : K[X]) < degree ((X : K[X]) ^ 2) := by
      simpa [degree_X_pow] using hd
    rw [he, natDegree_add_eq_left_of_degree_lt hd', natDegree_pow, natDegree_X]
    decide
  · intro u hu
    have hz : u ^ 2 - b * u + d = 0 := by simpa [IsRoot] using hu
    exact h ⟨2 * u - b, by linear_combination -4 * hz⟩

variable {k : Type} [Field k]

/-- The first conic in X 6124–6126 divided by its nonzero longitude parameter,
with (y) as the monic generator over the polynomial ring in (x). -/
def matchingFirstConic (c h : k) : k[X][X] :=
  X ^ 2 - C (C c * X) * X + C (X ^ 2 + C (c ^ 2 - 4) - C h⁻¹ * (X - 2))

private theorem matchingFirstConic_eq_X_pow_add (c h : k) :
    matchingFirstConic c h =
      X ^ 2 + (-C (C c * X) * X + C (X ^ 2 + C (c ^ 2 - 4) - C h⁻¹ * (X - 2))) := by
  unfold matchingFirstConic
  ring

private theorem matchingFirstConic_lower_degree (c h : k) :
    (-C (C c * X) * X + C (X ^ 2 + C (c ^ 2 - 4) - C h⁻¹ * (X - 2)) : k[X][X]).degree <
      (2 : ℕ) := by
  compute_degree
  norm_num

/-- The first conic is monic in (y) (X l.6124–6126). -/
theorem matchingFirstConic_monic (c h : k) : (matchingFirstConic c h).Monic := by
  rw [matchingFirstConic_eq_X_pow_add]
  exact monic_X_pow_add (matchingFirstConic_lower_degree c h)

/-- The monic first conic has degree two in (y) (X l.6124–6126). -/
theorem matchingFirstConic_degree (c h : k) : (matchingFirstConic c h).degree = 2 := by
  rw [matchingFirstConic_eq_X_pow_add, degree_add_eq_left_of_degree_lt, degree_X_pow]
  · rfl
  · simpa only [degree_X_pow] using matchingFirstConic_lower_degree c h

variable [CharZero k]

/-- The first conic is integral. The discriminant of its discriminant as a quadratic
in (x) is (16(h(4-c²)-1)²/h²) (X l.1166–1185, 6124–6126). -/
theorem matchingFirstConic_isDomain (c h : k) (hh : h ≠ 0) (hδ : h * (4 - c ^ 2) ≠ 1) :
    IsDomain (AdjoinRoot (matchingFirstConic c h)) := by
  let f : k[X] →+* RatFunc k := algebraMap _ _
  let b := RatFunc.C c * RatFunc.X
  let d := RatFunc.X ^ 2 + RatFunc.C (c ^ 2 - 4) - RatFunc.C h⁻¹ * (RatFunc.X - 2)
  have hmap : (matchingFirstConic c h).map f = X ^ 2 - C b * X + C d := by
    simp [matchingFirstConic, f, b, d, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_ofNat]
  have he : b ^ 2 - 4 * d =
      f (C (c ^ 2 - 4) * X ^ 2 + C (4 * h⁻¹) * X + C (4 * (4 - c ^ 2) - 8 * h⁻¹)) := by
    simp [f, b, d, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_ofNat]
    ring
  have hex : (4 * h⁻¹) ^ 2 - 4 * (c ^ 2 - 4) * (4 * (4 - c ^ 2) - 8 * h⁻¹) =
      16 * (h * (4 - c ^ 2) - 1) ^ 2 / h ^ 2 := by
    field_simp [hh]
    ring
  have hn : ¬ IsSquare (b ^ 2 - 4 * d) := by
    rw [he]
    apply not_isSquare_conicQuadratic
    exact sub_ne_zero.mp (hex ▸ by
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hδ)))
        (pow_ne_zero _ hh))
  let : Fact (Irreducible (X ^ 2 - C b * X + C d)) := ⟨quadratic_irreducible b d hn⟩
  exact (adjoinRoot_map_injective f (IsFractionRing.injective _ _) _
    (matchingFirstConic_monic c h) _ hmap).isDomain _

/-- The monic second conic is irreducible over the rational function field in (X)
when (B) and (C²-4) are nonzero (X l.1166–1185, 6124–6126). -/
theorem matchingSecondConic_irreducible (c B : k) (hc : c ^ 2 ≠ 4) (hB : B ≠ 0) :
    Irreducible ((matchingSecondConic c B).map (algebraMap k[X] (RatFunc k))) := by
  have he : (matchingSecondConic c B).map (algebraMap k[X] (RatFunc k)) =
      X ^ 2 - C (RatFunc.C c * RatFunc.X) * X + C (RatFunc.X ^ 2 - RatFunc.C B) := by
    simp [matchingSecondConic, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [he]
  apply quadratic_irreducible
  have hdisc : (RatFunc.C c * RatFunc.X) ^ 2 - 4 * (RatFunc.X ^ 2 - RatFunc.C B) =
      algebraMap k[X] (RatFunc k) (C (c ^ 2 - 4) * X ^ 2 + C 0 * X + C (4 * B)) := by
    simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_ofNat]
    ring
  rw [hdisc]
  refine not_isSquare_conicQuadratic _ _ _ ?_
  simp only [zero_pow (by decide : 2 ≠ 0), ne_comm (a := (0 : k))]
  exact mul_ne_zero (mul_ne_zero (by norm_num : (4 : k) ≠ 0) (sub_ne_zero.mpr hc))
    (mul_ne_zero (by norm_num : (4 : k) ≠ 0) hB)

end ExoticS4.Handles.MatchedArcs
