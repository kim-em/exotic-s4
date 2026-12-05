/-
The marked seam lattices of paper X, Table 1, and the integral bar shears.
-/
module

public import ExoticS4.Paper.Manifold.Monomial

/-!
# Integral markings for the Route B seams and bars

This file records the exact integral data which geometric seam charts must realize.
`seamLeg` and `seamEulerNumber` are Table 1 (X l.580–595), including the exceptional legs
10 and 11. `slopeImage` gives the twelve displayed classes in the proposed basis `(x,y,b)`.
`tableOne` checks every row, and `midpointSlopes` and `exceptionalSlopes` check the integral
half-sums and the corner meridian. These are identities in a free abelian group, **not** a
computation of the homology of `OSpace`.

`sectionCoefficient` is an explicit choice of the coefficients `h_ir` of X l.636–648.
Their row sums are the Euler numbers; all eleven exposed matches of Table 2 and the
unexposed exceptional match have the prescribed coefficient sum. This supplies concrete
input for the geometric shears, without assuming the extension of a boundary map to pants.
-/

@[expose] public section

open scoped Matrix

namespace ExoticS4.KnotBar

/-- The three ordered leg labels of each seam, Table 1 (X l.580–595).
For the two cable seams the last leg is the removed exceptional fiber. -/
def seamLeg : Fin 8 → Fin 3 → Fin 12 :=
  ![![3, 6, 5], ![8, 4, 7], ![9, 4, 5], ![0, 8, 9],
    ![1, 2, 6], ![0, 2, 7], ![0, 4, 10], ![1, 5, 11]]

/-- Relative Euler numbers for these ordered sections (X l.580–595). -/
def seamEulerNumber : Fin 8 → ℤ := ![3, 1, 1, 1, 2, 1, 1, 2]

/-- The classes of `x₀,…,x₁₁` in the free lattice on `(x,y,b)` (Table 1).
No identification of this lattice with `H₁ O` is assumed here. -/
def slopeImage : Fin 12 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![-2, -1, 0], ![4, 1, -2],
    ![0, 0, 1], ![-3, -1, 0], ![2, 0, 2], ![-2, 0, 0],
    ![2, 1, -1], ![1, 0, -1], ![1, 0, 1], ![-1, 0, 0]]

/-- **Every row of Table 1**, as an integral equality: the three leg sections sum to
`eᵢ xᵢ` (X l.568–595). The geometric realization of these classes remains separate. -/
theorem tableOne (i : Fin 8) :
    (∑ r : Fin 3, slopeImage (seamLeg i r)) = seamEulerNumber i • slopeImage (i.castAdd 4) := by
  decide +kernel +revert

/-- The two midpoint slopes are integral and have the required half-sums (X l.526–532). -/
theorem midpointSlopes :
    2 • slopeImage 8 = slopeImage 1 + slopeImage 3 ∧
    2 • slopeImage 9 = slopeImage 2 + slopeImage 3 := by
  decide +kernel +revert

/-- Both exceptional meridians, including the corner meridian `x₇ + 2x₀`, vanish
in the proposed homology lattice (X l.513–516, 541–545). -/
theorem exceptionalSlopes :
    2 • slopeImage 10 - slopeImage 6 = 0 ∧
    2 • slopeImage 11 - slopeImage 7 = 0 ∧
    slopeImage 11 = slopeImage 7 + slopeImage 0 ∧
    slopeImage 7 + 2 • slopeImage 0 = 0 := by
  decide +kernel +revert

/-- A local seam lattice: fiber and two product leg sections. The third section is
`eᵢ fiber − leg₀ − leg₁`, so its projection is the third positive pants leg. -/
def localLegSection (e : ℤ) : Fin 3 → Fin 3 → ℤ :=
  ![![0, 1, 0], ![0, 0, 1], ![e, -1, -1]]

/-- The Euler relation in a seam's own lattice, before mapping into `H₁ O`. -/
theorem localEulerRelation (e : ℤ) :
    (∑ r : Fin 3, localLegSection e r) = ![e, 0, 0] := by
  ext k; fin_cases k <;> simp [localLegSection, Fin.sum_univ_succ]

/-- One concrete solution for `h_ir`, in the leg order `seamLeg` (X l.636–648).
Negative coefficients are allowed: the external section on seam 5 has coefficient `−1`. -/
def sectionCoefficient : Fin 8 → Fin 3 → ℤ :=
  ![![2, 0, 1], ![0, 1, 0], ![1, 0, 0], ![0, 1, 0],
    ![1, 1, 0], ![2, -1, 0], ![1, 0, 0], ![1, 0, 1]]

/-- Each attaching pants has precisely the required relative Euler sum (X l.638–640). -/
theorem sectionCoefficient_sum (i : Fin 8) :
    ∑ r : Fin 3, sectionCoefficient i r = seamEulerNumber i := by
  decide +kernel +revert

/-- An exposed strip in Table 2, or the exceptional strip of bar 67 (X l.600–648).
Legs are indexed by their position in `seamLeg`, rather than by the adjacent slope label. -/
structure BarMatch where
  firstSeam : Fin 8
  firstLeg : Fin 3
  secondSeam : Fin 8
  secondLeg : Fin 3
  twist : ℤ
  sign : ℤ
  deriving DecidableEq

/-- The nine handle-bar strips, two exposed cable-bar strips, and exceptional strip,
in that order. The last strip is filled by solid tori and is not a boundary slot. -/
def barMatch : Fin 12 → BarMatch :=
  ![⟨0, 0, 0, 1, 2, 1⟩, ⟨3, 1, 3, 2, 1, 1⟩, ⟨0, 2, 3, 0, 1, 1⟩,
    ⟨1, 1, 1, 2, 1, 1⟩, ⟨2, 1, 2, 2, 0, 1⟩, ⟨1, 0, 2, 0, 1, -1⟩,
    ⟨4, 0, 4, 2, 1, 1⟩, ⟨5, 0, 5, 2, 2, 1⟩, ⟨4, 1, 5, 1, 0, -1⟩,
    ⟨6, 0, 7, 1, 1, -1⟩, ⟨6, 1, 7, 0, 1, -1⟩, ⟨6, 2, 7, 2, 1, -1⟩]

/-- All match equations `h_ir + h_js = k`, including the exceptional match
(X l.640–648). This verifies the actual coefficients, rather than only four twist sums. -/
theorem sectionCoefficient_match (m : Fin 12) :
    sectionCoefficient (barMatch m).firstSeam (barMatch m).firstLeg +
      sectionCoefficient (barMatch m).secondSeam (barMatch m).secondLeg = (barMatch m).twist := by
  decide +kernel +revert

/-- Changing between any two section coefficient choices with the same Euler sum
produces boundary degrees summing to zero (X l.644–646). -/
theorem coefficientChange_sum (h h' : Fin 3 → ℤ) (he : ∑ r, h r = ∑ r, h' r) :
    ∑ r, (h r - h' r) = 0 := by
  simpa only [Finset.sum_sub_distrib, sub_eq_zero] using he

/-- In the `(fiber,section)` order, the exceptional cable match has `ε = −1`, `k = 1`.
It sends the primitive solid-torus meridian `2 section − fiber` to itself (X l.647–648). -/
def cableMatchMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; 0, 1]

/-- The primitive exceptional meridian is preserved with its orientation. -/
theorem cableMatch_meridian : cableMatchMatrix *ᵥ ![-1, 2] = ![-1, 2] := by
  decide +kernel +revert

/-- The cable match reverses the regular fiber. -/
theorem cableMatch_fiber : cableMatchMatrix *ᵥ ![1, 0] = ![-1, 0] := by
  decide +kernel +revert

end ExoticS4.KnotBar
