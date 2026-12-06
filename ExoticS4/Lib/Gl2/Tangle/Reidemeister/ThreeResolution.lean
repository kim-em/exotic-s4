/-
Resolution geometry for the braid R3 complexes (paper F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeBasic
public import ExoticS4.Lib.Gl2.Tangle.Subdivision
public import ExoticS4.Lib.Gl2.Tangle.Local

/-!
# Concrete resolutions of the three-strand braid words

Smoothing indices in this file record turnbacks: `true` is the cup-cap smoothing and
`false` is the straight smoothing. Thus negative cube indices are used directly and
positive cube indices are complemented. The unique circle occurs at `101` in these
smoothing indices, hence at `010` in the positive cube. This is the vertex to deloop
before Gaussian elimination in the local R3 calculation (F l.1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open Equiv CategoryTheory

/-- The nine arcs in the fixed parenthesization of either R3 word. -/
abbrev Arcs := (Fin 3 ⊕ Fin 3) ⊕ Fin 3

/-- A local smoothing: `firstSite` selects the first rather than second pair of strands. -/
def smoothing (firstSite turnback : Bool) : Web (Fin 3) (Fin 3) :=
  ⟨if turnback then swap (if firstSite then 0 else 1) 2 else 1,
    Function.Embedding.refl (Fin 3)⟩

@[simp] theorem smoothing_out (firstSite turnback : Bool) (c : Fin 3) :
    (smoothing firstSite turnback).out c = c := rfl

/-- The same checkerboard stacking as the diagram endpoints, at the web level. -/
def stackWeb {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F) :
    Web (Fin 3) (E ⊕ F) :=
  ((W.tensor V).reglue (sumComm (Fin 3) (Fin 3))).reindex stackingBoundary

/-- Stacking joins each outgoing cut of the upper web to the lower incoming cut. -/
theorem stackWeb_next_upper {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (c : Fin 3) :
    (stackWeb W V).next (.inl (W.out c)) = .inr (V.next (V.out c)) :=
  Web.reglue_next_out (W.tensor V) (sumComm (Fin 3) (Fin 3)) (.inl c)

/-- The lower outgoing cuts join to the upper incoming cuts before the exterior is cut. -/
theorem stackWeb_next_lower {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (c : Fin 3) :
    (stackWeb W V).next (.inr (V.out c)) = .inl (W.next (W.out c)) :=
  Web.reglue_next_out (W.tensor V) (sumComm (Fin 3) (Fin 3)) (.inr c)

/-- Internal arcs of the upper input retain their successor when stacking. -/
theorem stackWeb_next_internal {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (p : E) (hp : p ∉ Set.range W.out) :
    (stackWeb W V).next (.inl p) = .inl (W.next p) := by
  exact Web.reglue_next_of_notMem (W.tensor V) (sumComm (Fin 3) (Fin 3))
    (by simpa [Web.tensor, Set.mem_range] using hp)

/-- The eight resolutions of either braid word; `leftWord = true` means `121`. -/
def resolution (leftWord i j l : Bool) : Web (Fin 3) Arcs :=
  stackWeb (stackWeb (smoothing leftWord i) (smoothing (!leftWord) j))
    (smoothing leftWord l)

/-- All resolutions have the same three external cuts. -/
theorem resolution_out (leftWord i j l : Bool) (c : Fin 3) :
    (resolution leftWord i j l).out c =
      if c = 2 then .inr c else .inl (.inl c) := by
  fin_cases c <;> rfl

/-- The complete successor table, exposing the internal edges of every resolution. -/
def successor (leftWord i j l : Bool) : Arcs → Arcs
  | .inl (.inl c) =>
      if c = 2 then .inl (.inr ((smoothing (!leftWord) j).next 2))
      else .inr ((smoothing leftWord l).next c)
  | .inl (.inr c) =>
      if c = 2 then .inr ((smoothing leftWord l).next 2)
      else .inl (.inl ((smoothing leftWord i).next c))
  | .inr c =>
      if c = 2 then .inl (.inl ((smoothing leftWord i).next 2))
      else .inl (.inr ((smoothing (!leftWord) j).next c))

/-- At an internal lower cut the turnback chooses the other active strand. -/
theorem smoothing_next_two (firstSite turnback : Bool) :
    (smoothing firstSite turnback).next 2 =
      if turnback then (if firstSite then 0 else 1) else 2 := by
  cases firstSite <;> cases turnback <;> decide

/-- The successor table is the permutation of the actual stacked smoothing. -/
theorem resolution_next (leftWord i j l : Bool) (p : Arcs) :
    (resolution leftWord i j l).next p = successor leftWord i j l p := by
  rcases p with ((p | p) | p) <;> fin_cases p
  · exact stackWeb_next_upper _ _ 0
  · exact stackWeb_next_upper _ _ 1
  · exact (stackWeb_next_internal (stackWeb (smoothing leftWord i) (smoothing (!leftWord) j))
        (smoothing leftWord l) (.inl 2) (by decide +revert)).trans
          (congrArg Sum.inl (stackWeb_next_upper _ _ 2))
  · exact (stackWeb_next_internal (stackWeb (smoothing leftWord i) (smoothing (!leftWord) j))
      (smoothing leftWord l) (.inr 0) (by decide +revert)).trans
        (congrArg Sum.inl (stackWeb_next_lower _ _ 0))
  · exact (stackWeb_next_internal (stackWeb (smoothing leftWord i) (smoothing (!leftWord) j))
      (smoothing leftWord l) (.inr 1) (by decide +revert)).trans
        (congrArg Sum.inl (stackWeb_next_lower _ _ 1))
  · exact stackWeb_next_upper _ _ 2
  · exact (stackWeb_next_lower _ _ 0).trans
      (congrArg Sum.inl (stackWeb_next_upper _ _ 0))
  · exact (stackWeb_next_lower _ _ 1).trans
      (congrArg Sum.inl (stackWeb_next_upper _ _ 1))
  · exact (stackWeb_next_lower _ _ 2).trans
      (congrArg Sum.inl (stackWeb_next_lower _ _ 2))

/-- Six optional arcs are the common presentation size after subdivision. -/
abbrev SubdividedArcs := Option (Option (Option (Option (Option (Option (Fin 3))))))

/-- Explicit arc names for the circle vertex, with the circle based at the upper arc `2`. -/
def circleArcMap (leftWord : Bool) : SubdividedArcs → Arcs
  | none => .inr (if leftWord then 1 else 0)
  | some none => .inl (.inr (if leftWord then 1 else 0))
  | some (some none) => .inl (.inr 2)
  | some (some (some none)) => .inr (if leftWord then 0 else 1)
  | some (some (some (some none))) => .inl (.inr (if leftWord then 0 else 1))
  | some (some (some (some (some none)))) => .inl (.inl 2)
  | some (some (some (some (some (some c))))) =>
      if c = 2 then .inr c else .inl (.inl c)

/-- The listed names are a bijective relabelling of all nine arcs. -/
theorem circleArcMap_bijective (leftWord : Bool) : Function.Bijective (circleArcMap leftWord) := by
  cases leftWord <;> decide

/-- The circle vertex is a turnback and a bare circle with five subdivision arcs. -/
def circleSubdivision (leftWord : Bool) : Web (Fin 3) SubdividedArcs :=
  let W₀ := (smoothing leftWord true).addCircle
  let W₁ := W₀.subdivide none
  let W₂ := W₁.subdivide none
  let W₃ := W₂.subdivide none
  let W₄ := W₃.subdivide (some (some (some (some (if leftWord then 1 else 0)))))
  W₄.subdivide none

/-- The successor table agrees with the subdivision presentation before renaming. -/
theorem circleArcMap_next (leftWord : Bool) (p : SubdividedArcs) :
    successor leftWord true false true (circleArcMap leftWord p) =
      circleArcMap leftWord ((circleSubdivision leftWord).next p) := by
  decide +revert

/-- The arc bijection used by the circle-vertex cylinder. -/
def circleArcEquiv (leftWord : Bool) : SubdividedArcs ≃ Arcs :=
  Equiv.ofBijective (circleArcMap leftWord) (circleArcMap_bijective leftWord)

@[simp] theorem circleArcEquiv_apply (leftWord : Bool) (p : SubdividedArcs) :
    circleArcEquiv leftWord p = circleArcMap leftWord p := rfl

/-- The `101` smoothing is exactly a subdivided turnback with a circle, on either side. -/
theorem circle_resolution (leftWord : Bool) :
    resolution leftWord true false true =
      (circleSubdivision leftWord).relabel (circleArcEquiv leftWord) := by
  exact Web.ext (Equiv.ext fun p => (resolution_next leftWord true false true p).trans
    (by simpa only [Web.relabel_next, ← circleArcEquiv_apply, Equiv.apply_symm_apply] using
      circleArcMap_next leftWord ((circleArcEquiv leftWord).symm p)))
    (Function.Embedding.ext fun c => resolution_out leftWord true false true c)

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Either of the two actual braid-word endpoints, in the shared parenthesization. -/
def word (leftWord positive : Bool) : Diagram P k (Fin 3) :=
  bif leftWord then left positive else right positive

/-- Convert a signed crossing-cube index to the turnback smoothing index. -/
def smoothingIndex (positive b : Bool) : Bool := bif positive then !b else b

/-- The shift and homological degree contributed by one crossing (F l.1281). -/
def crossingDegree (positive b : Bool) : ℤ :=
  bif positive then (bif b then 0 else -1) else (bif b then 1 else 0)

/-- The common Boolean cube indices, transported through the endpoint case distinction. -/
def vertex (leftWord positive i j l : Bool) :
    (word (P := P) (k := k) leftWord positive).complex.X.ι :=
  match leftWord, positive with
  | false, false => ((i, j), l)
  | false, true => ((i, j), l)
  | true, false => ((i, j), l)
  | true, true => ((i, j), l)

/-- Stacking on quantum-shifted web objects. Keeping this as an object-valued operation
allows vertex identities to rewrite before unfolding the dependent arc types. -/
def stackObject (X Y : FoamCat P k (Fin 3)) : FoamCat P k (Fin 3) :=
  ⟨X.E ⊕ Y.E, stackWeb X.web Y.web, X.shift + Y.shift⟩

/-- Stacking acts on individual vertices by the displayed web operation. -/
theorem stack_obj (D E : Diagram P k (Fin 3)) (i : D.complex.X.ι) (j : E.complex.X.ι) :
    (stack D E).complex.X.X (i, j) = stackObject (D.complex.X.X i) (E.complex.X.X j) := rfl

/-- The first positive leaf has the complemented turnback index. -/
theorem first_positive_obj (i : Bool) :
    (first (P := P) (k := k) true).complex.X.X i =
      ⟨Fin 3, smoothing true (!i), crossingDegree true i⟩ := by
  cases i <;> simp [first, cond, Diagram.complex, FoamCat.posCrossing, Cx.twoTerm,
    Cx.twoTermX, FoamCat.surgery, FoamCat.shiftBy, firstTurnback, Web.surgery,
    smoothing, crossingDegree]

/-- The second positive leaf has the complemented turnback index. -/
theorem second_positive_obj (i : Bool) :
    (second (P := P) (k := k) true).complex.X.X i =
      ⟨Fin 3, smoothing false (!i), crossingDegree true i⟩ := by
  cases i <;> simp [second, cond, Diagram.complex, FoamCat.posCrossing, Cx.twoTerm,
    Cx.twoTermX, FoamCat.surgery, FoamCat.shiftBy, secondTurnback, Web.surgery,
    smoothing, crossingDegree]

/-- The first negative leaf uses the turnback index directly. -/
theorem first_negative_obj (i : Bool) :
    (first (P := P) (k := k) false).complex.X.X i =
      ⟨Fin 3, smoothing true i, crossingDegree false i⟩ := by
  cases i <;> rfl

/-- The second negative leaf uses the turnback index directly. -/
theorem second_negative_obj (i : Bool) :
    (second (P := P) (k := k) false).complex.X.X i =
      ⟨Fin 3, smoothing false i, crossingDegree false i⟩ := by
  cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The vertices of the actual R3 cube have the computed nine-arc webs. -/
theorem resolution_obj (leftWord positive i j l : Bool) :
    (word (P := P) (k := k) leftWord positive).complex.X.X (vertex leftWord positive i j l) =
      ⟨Arcs, resolution leftWord (smoothingIndex positive i) (smoothingIndex positive j)
        (smoothingIndex positive l),
        (crossingDegree positive i + crossingDegree positive j) + crossingDegree positive l⟩ := by
  cases leftWord <;> cases positive <;>
    simp only [word, vertex, cond, left, right, stack_obj]
  all_goals simp only [first_positive_obj, second_positive_obj, first_negative_obj,
    second_negative_obj]
  all_goals rfl

/-- The turnback together with the circle, before inserting presentation arcs. -/
def circleBase (leftWord : Bool) (n : ℤ) : FoamCat P k (Fin 3) :=
  ⟨Option (Fin 3), (smoothing leftWord true).addCircle, n⟩

/-- Five explicit birth-saddle cylinders and a renaming identify the actual circle vertex.
Both directions belong to the degree-zero foam lattice (F l.1272–1283). -/
def circleCylinder (leftWord : Bool) (n : ℤ) :
    circleBase (P := P) (k := k) leftWord n ≅
      (⟨Arcs, resolution leftWord true false true, n⟩ : FoamCat P k (Fin 3)) :=
  let X₀ := circleBase (P := P) (k := k) leftWord n
  let X₁ := X₀.subdivide none
  let X₂ := X₁.subdivide none
  let X₃ := X₂.subdivide none
  let a := some (some (some (some (if leftWord then 1 else 0))))
  let X₄ := X₃.subdivide a
  let X₅ := X₄.subdivide none
  X₀.subdivisionIso none ≪≫ X₁.subdivisionIso none ≪≫ X₂.subdivisionIso none ≪≫
    X₃.subdivisionIso a ≪≫ X₄.subdivisionIso none ≪≫ X₅.relabelIso (circleArcEquiv leftWord) ≪≫
      eqToIso (congrArg (fun W => (⟨Arcs, W, n⟩ : FoamCat P k (Fin 3)))
        (circle_resolution leftWord).symm)

/-- Deloop the circle vertex of either R3 cube by explicit foam matrices. This is over the
full equivariant lattice, before specialization, and chooses no admitted equivalence. -/
def circleDelooping (leftWord : Bool) (n : ℤ) :
    (Mat_.embedding (FoamCat P k (Fin 3))).obj ⟨Arcs, resolution leftWord true false true, n⟩ ≅
      (⟨Fin 3, smoothing leftWord true, n⟩ : FoamCat P k (Fin 3)).circlePair :=
  (Mat_.embedding (FoamCat P k (Fin 3))).mapIso (circleCylinder leftWord n).symm ≪≫
    FoamCat.delooping ⟨Fin 3, smoothing leftWord true, n⟩

/-- The circle is at `010` for the positive word and `101` for the negative word. -/
theorem circle_vertex_obj (leftWord positive : Bool) :
    (word (P := P) (k := k) leftWord positive).complex.X.X
      (vertex leftWord positive (!positive) positive (!positive)) =
      ⟨Arcs, resolution leftWord true false true, if positive then -2 else 2⟩ :=
  match positive with
  | false => by simpa [smoothingIndex, crossingDegree, cond] using
      resolution_obj (P := P) (k := k) leftWord false true false true
  | true => by simpa [smoothingIndex, crossingDegree, cond] using
      resolution_obj (P := P) (k := k) leftWord true false true false

/-- The explicit delooping isomorphism at the actual signed cube vertex on either side. -/
def circleVertexDelooping (leftWord positive : Bool) :
    (Mat_.embedding (FoamCat P k (Fin 3))).obj
      ((word (P := P) (k := k) leftWord positive).complex.X.X
        (vertex leftWord positive (!positive) positive (!positive))) ≅
      (⟨Fin 3, smoothing leftWord true, if positive then -2 else 2⟩ :
        FoamCat P k (Fin 3)).circlePair :=
  (Mat_.embedding (FoamCat P k (Fin 3))).mapIso (eqToIso (circle_vertex_obj leftWord positive)) ≪≫
    circleDelooping leftWord (if positive then -2 else 2)

end ExoticS4.Gl2.Tangle.ReidemeisterThree

