/-
Whole-cube delooping for Reidemeister III (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeResolution
public import ExoticS4.Lib.Gl2.Tangle.CxExpand

/-!
# Delooping the R3 complexes

The eight-vertex cube is replaced by nine summands, splitting its unique circle
vertex into two quantum shifts of the turnback. The differential and both chain
maps are explicit conjugates using the cups, caps and subdivision cylinders of
`ThreeResolution.lean`. This is the first step of the R3 Gaussian calculation,
not the Reidemeister III equivalence itself (F l.1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The unique circle-bearing index in either signed cube. -/
def circleVertex (leftWord positive : Bool) :
    (word (P := P) (k := k) leftWord positive).complex.X.ι :=
  vertex leftWord positive (!positive) positive (!positive)

open Classical in
/-- The replacement family: two turnback summands at the circle, singleton
summands elsewhere. Quantum shifts are those of the explicit local delooping. -/
def deloopedVertex (leftWord positive : Bool)
    (i : (word (P := P) (k := k) leftWord positive).complex.X.ι) :
    Mat_ (FoamCat P k (Fin 3)) :=
  if i = circleVertex leftWord positive then
    (⟨Fin 3, smoothing leftWord true, if positive then -2 else 2⟩ :
      FoamCat P k (Fin 3)).circlePair
  else (Mat_.embedding (FoamCat P k (Fin 3))).obj
    ((word leftWord positive).complex.X.X i)

open Classical in
/-- The named isomorphism at each vertex; the exceptional block is the explicit
circle-vertex delooping, and all remaining blocks are identities. -/
def deloopVertexIso (leftWord positive : Bool)
    (i : (word (P := P) (k := k) leftWord positive).complex.X.ι) :
    (Mat_.embedding (FoamCat P k (Fin 3))).obj
      ((word leftWord positive).complex.X.X i) ≅ deloopedVertex leftWord positive i :=
  if h : i = circleVertex leftWord positive then
    (Mat_.embedding (FoamCat P k (Fin 3))).mapIso
      (eqToIso (congrArg (word leftWord positive).complex.X.X h)) ≪≫
      circleVertexDelooping leftWord positive ≪≫
      eqToIso (by simp [deloopedVertex, h])
  else eqToIso (by simp [deloopedVertex, h])

/-- The actual nine-summand cube, with its transported signed differential. -/
def deloopedComplex (leftWord positive : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.expand (word leftWord positive).complex (deloopedVertex leftWord positive)
    (deloopVertexIso leftWord positive)

/-- Explicit forward and inverse chain maps from the R3 cube to its delooped
cube. Their composites are exactly identities, before any Gaussian cancellation. -/
def deloopIso (leftWord positive : Bool) :
    (word (P := P) (k := k) leftWord positive).complex ≅ deloopedComplex leftWord positive :=
  Cx.expandIso (word leftWord positive).complex (deloopedVertex leftWord positive)
    (deloopVertexIso leftWord positive)

/-- Every entry retains the original cube sign, between the local projection
and inclusion components selected above. -/
theorem delooped_d_apply (leftWord positive : Bool)
    (p q : (deloopedComplex (P := P) (k := k) leftWord positive).X.ι) :
    (deloopedComplex leftWord positive).d p q =
      (deloopVertexIso leftWord positive p.1).inv p.2 PUnit.unit ≫
        (word leftWord positive).complex.d p.1 q.1 ≫
          (deloopVertexIso leftWord positive q.1).hom PUnit.unit q.2 :=
  Cx.expand_d_apply _ _ _ p q

open Classical in
/-- The exceptional vertex contributes exactly two summands, all others one. -/
theorem deloopedVertex_card (leftWord positive : Bool)
    (i : (word (P := P) (k := k) leftWord positive).complex.X.ι) :
    Fintype.card (deloopedVertex leftWord positive i).ι =
      if i = circleVertex leftWord positive then 2 else 1 := by
  by_cases h : i = circleVertex leftWord positive
  · simp [deloopedVertex, h, FoamCat.circlePair]
  · simp [deloopedVertex, h, Mat_.embedding]

/-- Delooping replaces the single circle vertex by two summands. -/
theorem delooped_card (leftWord positive : Bool) :
    Fintype.card (deloopedComplex (P := P) (k := k) leftWord positive).X.ι = 9 := by
  classical
  simp only [deloopedComplex, Cx.expand, Cx.expandedX, Fintype.card_sigma,
    deloopedVertex_card]
  simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.filter_eq' Finset.univ (circleVertex (P := P) (k := k) leftWord positive),
    Finset.filter_ne' Finset.univ (circleVertex (P := P) (k := k) leftWord positive)]
  simp only [Finset.mem_univ, ite_true, Finset.card_singleton, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  cases leftWord <;> cases positive <;> rfl

/-- Homological degree at each actual signed cube vertex (F l.1281–1283). -/
theorem resolution_deg (leftWord positive i j l : Bool) :
    (word (P := P) (k := k) leftWord positive).complex.deg
      (vertex leftWord positive i j l) =
        (crossingDegree positive i + crossingDegree positive j) + crossingDegree positive l := by
  cases leftWord <;> cases positive <;> rfl

/-- Both delooped circle summands retain the homological degree of the circle. -/
theorem delooped_deg (leftWord positive : Bool)
    (p : (deloopedComplex (P := P) (k := k) leftWord positive).X.ι) :
    (deloopedComplex leftWord positive).deg p =
      (word leftWord positive).complex.deg p.1 := rfl

end ExoticS4.Gl2.Tangle.ReidemeisterThree
