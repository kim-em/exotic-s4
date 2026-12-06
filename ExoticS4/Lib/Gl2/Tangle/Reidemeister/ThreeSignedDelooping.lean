/- Signed braid cube resolutions and circle delooping (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R3Inputs
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeDelooping

/-!
# Delooping the signed R3 braid cubes

The signs of a single word are read in crossing order. Across a Reidemeister III
the first and third signs exchange, as in `MovieTool.R3Input`. The same geometric
smoothing carries the circle in every cube. Its shift is zero for the mixed
height-compatible triples.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open MovieTool.R3Input (leftSigned rightSigned)

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Either word with the signs in its local crossing order (F l.1280–1283). -/
def signedWord (w p q r : Bool) : Diagram P k (Fin 3) :=
  bif w then leftSigned p q r else rightSigned r q p

/-- The vertex at the specified three crossing bits. -/
def signedVertex (w p q r : Bool) (b : (Bool × Bool) × Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.X.ι := by
  cases w <;> cases p <;> cases q <;> cases r <;> exact b

/-- The concrete indexing of the signed cube by its three crossing bits. -/
def signedIndex (w p q r : Bool) :
    ((Bool × Bool) × Bool) ≃ (signedWord (P := P) (k := k) w p q r).complex.X.ι :=
  Equiv.ofBijective (signedVertex w p q r) (by
    cases w <;> cases p <;> cases q <;> cases r <;> exact Function.bijective_id)

/-- The actual shift and web at each signed cube term (F l.1280–1283). -/
theorem signedIndex_obj (w p q r i j l : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.X.X
      (signedIndex w p q r ((i, j), l)) =
        ⟨Arcs, resolution w (smoothingIndex p i) (smoothingIndex q j) (smoothingIndex r l),
          (crossingDegree p i + crossingDegree q j) + crossingDegree r l⟩ := by
  change (signedWord (P := P) (k := k) w p q r).complex.X.X
    (signedVertex w p q r ((i, j), l)) = _
  cases w <;> cases p <;> cases q <;> cases r <;>
    simp only [signedWord, signedVertex, cond, leftSigned, rightSigned]
  all_goals erw [stack_obj, stack_obj]
  all_goals simp only [first_positive_obj, second_positive_obj, first_negative_obj,
    second_negative_obj]
  all_goals rfl

/-- The actual homological degree at each signed cube term (F l.1280–1283). -/
theorem signedIndex_deg (w p q r i j l : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.deg
      (signedIndex w p q r ((i, j), l)) =
        (crossingDegree p i + crossingDegree q j) + crossingDegree r l := by
  cases w <;> cases p <;> cases q <;> cases r <;> rfl

/-- The shift of the circle resolution is the sum of the two outer turnback shifts. -/
def signedCircleShift (p r : Bool) : ℤ :=
  crossingDegree p (!p) + crossingDegree r (!r)

/-- The shift vanishes at all four mixed compatible braid triples (F l.1280–1283). -/
theorem signedCircleShift_mixed {p r : Bool} (h : p ≠ r) :
    signedCircleShift p r = 0 := by
  cases p <;> cases r <;> simp_all [signedCircleShift, crossingDegree]

/-- The two outer turnbacks and the middle through smoothing carry the circle. -/
def signedCircleIndex (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.X.ι :=
  signedIndex w p q r ((!p, q), !r)

/-- The signed circle vertex is identified with the common nine-arc circle web. -/
theorem signedCircleIndex_obj (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.X.X (signedCircleIndex w p q r) =
      ⟨Arcs, resolution w true false true, signedCircleShift p r⟩ := by
  cases p <;> cases q <;> cases r <;>
    exact signedIndex_obj w _ _ _ _ _ _

/-- The circle term of a mixed signed braid is in degree zero (F l.1280–1283). -/
theorem signedCircleIndex_deg_mixed (w p q r : Bool) (h : p ≠ r) :
    (signedWord (P := P) (k := k) w p q r).complex.deg (signedCircleIndex w p q r) = 0 := by
  rw [signedCircleIndex, signedIndex_deg]
  cases p <;> cases q <;> cases r <;> first | contradiction | rfl

/-- The all-oriented term also has degree zero, for any signs (F l.1280–1283). -/
theorem signedOrientedIndex_deg (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.deg
        (signedIndex w p q r ((p, q), r)) = 0 := by
  rw [signedIndex_deg]
  cases p <;> cases q <;> cases r <;> rfl

/-- The circle term is distinct from the all-oriented term, including in mixed degree zero. -/
theorem signedCircleIndex_ne_oriented (w p q r : Bool) :
    signedCircleIndex (P := P) (k := k) w p q r ≠ signedIndex w p q r ((p, q), r) := by
  intro h
  have hp := congrArg (fun b : (Bool × Bool) × Bool => b.1.1)
    ((signedIndex w p q r).injective h)
  cases p <;> contradiction

open Classical in
/-- The replacement family splits the circle vertex and retains the other seven terms. -/
def signedDeloopedVertex (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    Mat_ (FoamCat P k (Fin 3)) :=
  if i = signedCircleIndex w p q r then
    (⟨Fin 3, smoothing w true, signedCircleShift p r⟩ : FoamCat P k (Fin 3)).circlePair
  else (Mat_.embedding (FoamCat P k (Fin 3))).obj ((signedWord w p q r).complex.X.X i)

open Classical in
/-- The signed circle block uses the existing concrete subdivision and circle isomorphisms. -/
def signedDeloopVertexIso (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    (Mat_.embedding (FoamCat P k (Fin 3))).obj
      ((signedWord w p q r).complex.X.X i) ≅ signedDeloopedVertex w p q r i :=
  if h : i = signedCircleIndex w p q r then
    (Mat_.embedding (FoamCat P k (Fin 3))).mapIso
      (eqToIso ((congrArg (signedWord w p q r).complex.X.X h).trans
        (signedCircleIndex_obj w p q r))) ≪≫
      circleDelooping w (signedCircleShift p r) ≪≫
      eqToIso (by simp only [signedDeloopedVertex, h, ite_true])
  else eqToIso (by simp only [signedDeloopedVertex, ite_eq_right h])

/-- The actual signed differential conjugated by the circle isomorphism. -/
def signedDeloopedComplex (w p q r : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.expand (signedWord w p q r).complex (signedDeloopedVertex w p q r)
    (signedDeloopVertexIso w p q r)

/-- The original and delooped signed cubes are explicitly chain isomorphic. -/
def signedDeloopIso (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex ≅ signedDeloopedComplex w p q r :=
  Cx.expandIso (signedWord w p q r).complex (signedDeloopedVertex w p q r)
    (signedDeloopVertexIso w p q r)

/-- The expanded entries use the actual differential, retaining its original Koszul signs
between the indicated inclusion and projection components (F l.1283). -/
theorem signedDelooped_d_apply (w p q r : Bool)
    (a b : (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι) :
    (signedDeloopedComplex w p q r).d a b =
      (signedDeloopVertexIso w p q r a.1).inv a.2 PUnit.unit ≫
        (signedWord w p q r).complex.d a.1 b.1 ≫
          (signedDeloopVertexIso w p q r b.1).hom PUnit.unit b.2 :=
  Cx.expand_d_apply _ _ _ a b

open Classical in
/-- The exceptional vertex contributes two summands; the others each contribute one. -/
theorem signedDeloopedVertex_card (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    Fintype.card (signedDeloopedVertex w p q r i).ι =
      if i = signedCircleIndex w p q r then 2 else 1 := by
  by_cases h : i = signedCircleIndex w p q r
  · simp [signedDeloopedVertex, h, FoamCat.circlePair]
  · simp [signedDeloopedVertex, h, Mat_.embedding]

/-- Each signed word has a nine-term delooped presentation. -/
theorem signedDelooped_card (w p q r : Bool) :
    Fintype.card (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι = 9 := by
  classical
  simp only [signedDeloopedComplex, Cx.expand, Cx.expandedX, Fintype.card_sigma,
    signedDeloopedVertex_card]
  simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.filter_eq' Finset.univ (signedCircleIndex (P := P) (k := k) w p q r),
    Finset.filter_ne' Finset.univ (signedCircleIndex (P := P) (k := k) w p q r)]
  simp only [Finset.mem_univ, ite_true, Finset.card_singleton, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_congr (signedIndex (P := P) (k := k) w p q r).symm]
  rfl

end ExoticS4.Gl2.Tangle.ReidemeisterThree
