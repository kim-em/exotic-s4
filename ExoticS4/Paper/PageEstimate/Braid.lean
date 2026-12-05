/-
Finite certificates for the pillowcase calculation, X Section 11.5, lines 7214–7241.
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
This is a combinatorial certificate for the four meridians of a four-punctured sphere.
It is deliberately NOT a definition of the geometric torus braid group. Transporting
the certificate to that group requires a realization of the pillowcase and its constant
marking; see `blueprint/sec10-11.md`. No braid relation is imposed as a quotient relation.
-/

@[expose] public section

namespace ExoticS4.PageCalculation

/-- Order in Figure 7, read counterclockwise in the pillowcase, X l.7228–7240. -/
inductive Chord | A | B0 | H | I
  deriving DecidableEq, Fintype

/-- Twice the displacement in the node rectangle. Avoids rounding half-periods. -/
def displacement : Chord → ℤ × ℤ
  | .A => (0, 1)
  | .B0 => (0, -1)
  | .H => (2, -1)
  | .I => (2, 1)

/-- The six unoriented edges of an oriented tetrahedron. Its boundary models the
pillowcase sphere; puncture one point in each face. -/
inductive Edge | e01 | e02 | e03 | e12 | e13 | e23
  deriving DecidableEq

/-- Based positive face boundaries in the tetrahedron. A, B0, H use faces 012, 023,
031; I uses 132, transported to the base vertex 0 along edge 01. Every face has
the induced orientation. `true` means traversal from the smaller vertex. -/
def meridian : Chord → List (Edge × Bool)
  | .A => [(.e01, true), (.e12, true), (.e02, false)]
  | .B0 => [(.e02, true), (.e23, true), (.e03, false)]
  | .H => [(.e03, true), (.e13, false), (.e01, false)]
  | .I => [(.e01, true), (.e13, true), (.e23, false), (.e12, false), (.e01, false)]

/-- Four independent, explicitly specified loops, before any reduction. -/
def boundaryWord : List (Edge × Bool) :=
  meridian .A ++ meridian .B0 ++ meridian .H ++ meridian .I

/-- Kernel computation of all cancellations. No geometric relation is assumed. -/
theorem boundaryWord_reduces : FreeGroup.reduce boundaryWord = [] := by
  decide

/-- The corresponding identity in the free group of edges. -/
theorem boundaryWord_identity : FreeGroup.mk boundaryWord = (1 : FreeGroup Edge) := by
  exact FreeGroup.reduce.exact boundaryWord_reduces

/-- A constant marking has zero winding on each oriented edge. This records the
combinatorial framing extension; its geometric realization is a separate obligation. -/
def markingWinding (_ : Edge) : ℤ := 0

def wordWinding (w : List (Edge × Bool)) : ℤ :=
  (w.map fun e => if e.2 then markingWinding e.1 else -markingWinding e.1).sum

/-- The same four-meridian certificate has no framing winding. -/
theorem boundaryWord_marking : wordWinding boundaryWord = 0 := by
  decide

/-- Universal transport of the finite relation, including a chosen marking, to any
group. A geometric application must provide this homomorphism and identify its four
meridian images with the four positive marked half twists. -/
theorem transport_boundary {G : Type*} [Group G] (f : FreeGroup Edge →* G) :
    f (FreeGroup.mk boundaryWord) = 1 := by
  simp only [boundaryWord_identity, map_one]

/-- Explicit four-factor form of the relation. The only hypothesis on the target
is that all six oriented edges have a common, multiplicative realization. -/
theorem four_meridians {G : Type*} [Group G] (f : FreeGroup Edge →* G) :
    f (FreeGroup.mk (meridian .A)) * f (FreeGroup.mk (meridian .B0)) *
      f (FreeGroup.mk (meridian .H)) * f (FreeGroup.mk (meridian .I)) = 1 := by
  simpa only [← map_mul, FreeGroup.mul_mk, boundaryWord] using transport_boundary f

/-- The midpoint of a chord, expressed in quarter-period units. The four midpoints
are distinct modulo the period lattice (4ℤ)². -/
def midpointQuarter (c : Chord) : ℤ × ℤ := displacement c

theorem midpointQuarter_table :
    [midpointQuarter .A, midpointQuarter .B0, midpointQuarter .H, midpointQuarter .I] =
      [(0, 1), (0, -1), (2, -1), (2, 1)] := by
  decide

/-- Each midpoint is fixed modulo the period lattice by
ι(x,y)=(-x,1/2-y). All coordinates here are in quarter periods. -/
theorem branch_midpoints_fixed : ∀ c,
    (2 * (midpointQuarter c).1) % 4 = 0 ∧
      (2 - 2 * (midpointQuarter c).2) % 4 = 0 := by
  decide

/-- The four branch values used in the certificate are pairwise distinct. -/
theorem branch_midpoints_distinct : ∀ c d,
    (midpointQuarter c).1 % 4 = (midpointQuarter d).1 % 4 →
    (midpointQuarter c).2 % 4 = (midpointQuarter d).2 % 4 → c = d := by
  decide

end ExoticS4.PageCalculation
