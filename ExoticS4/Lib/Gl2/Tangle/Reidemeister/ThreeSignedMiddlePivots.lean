/- Middle-edge pivots of the mixed signed R3 cubes (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedEdges

/-!
# Mixed R3 middle pivots

Project the incoming middle edge with the undotted cap, or include the
outgoing middle edge with the undotted cup. The known uniform matrices
give explicit reflected inverses for both mixed types.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem transportedFoam_val {C : Type} {X X' Y Y' : FoamCat P k C}
    (hx : X = X') (hy : Y = Y') (f : X ⟶ Y) :
    (eqToHom hx.symm ≫ f ≫ eqToHom hy).val =
      fun σ τ => f.val (σ ∘ Equiv.cast (congrArg FoamCat.E hx))
        (τ ∘ Equiv.cast (congrArg FoamCat.E hy)) := by
  cases hx
  cases hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.cast_refl,
    Equiv.coe_refl, Function.comp_id]

/-- The web and quantum shift of one signed cube term in the common nine-arc coordinates. -/
def signedCubeObject (w p q r : Bool) (b : (Bool × Bool) × Bool) :
    FoamCat P k (Fin 3) :=
  ⟨Arcs, resolution w (smoothingIndex p b.1.1) (smoothingIndex q b.1.2) (smoothingIndex r b.2),
    (crossingDegree p b.1.1 + crossingDegree q b.1.2) + crossingDegree r b.2⟩

/-- The actual differential entry, transported to the common nine-arc objects. -/
def signedCubeArrow (w p q r : Bool) (a b : (Bool × Bool) × Bool) :
    signedCubeObject (P := P) (k := k) w p q r a ⟶ signedCubeObject w p q r b :=
  eqToHom (signedIndex_obj w p q r a.1.1 a.1.2 a.2).symm ≫
    (signedWord w p q r).complex.d (signedIndex w p q r a) (signedIndex w p q r b) ≫
      eqToHom (signedIndex_obj w p q r b.1.1 b.1.2 b.2)

/-- The change to nine-arc objects has exactly the stated matrix. -/
theorem signedCubeArrow_val (w p q r : Bool) (a b : (Bool × Bool) × Bool) :
    (signedCubeArrow (P := P) (k := k) w p q r a b).val =
      signedCubeMatrix (P := P) (k := k) w p q r a b :=
  transportedFoam_val (signedIndex_obj w p q r a.1.1 a.1.2 a.2)
    (signedIndex_obj w p q r b.1.1 b.1.2 b.2) _

/-- With a positive middle sign, the middle edge arrives at the circle.
The undotted cap projects to the summand of shift minus one. -/
def mixedMiddleCap (w p : Bool) :
    (⟨Arcs, resolution w true true true, -1⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  match p with
  | false => signedCubeArrow w false true true ((true, false), false) ((true, true), false) ≫
      circleProjection w 0
  | true => signedCubeArrow w true true false ((false, false), true) ((false, true), true) ≫
      circleProjection w 0

/-- With a negative middle sign, the edge leaves the circle.
The undotted cup includes the summand of shift one. -/
def mixedMiddleCup (w p : Bool) :
    (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy 1 ⟶
      (⟨Arcs, resolution w true true true, 1⟩ : FoamCat P k (Fin 3)) :=
  match p with
  | false => circleInclusion w 0 ≫
      signedCubeArrow w false false true ((true, false), false) ((true, true), false)
  | true => circleInclusion w 0 ≫
      signedCubeArrow w true false false ((false, false), true) ((false, true), true)

/-- The mixed cap pivot has the verified positive middle-pivot matrix. -/
theorem mixedMiddleCap_val (w p : Bool) :
    (mixedMiddleCap (P := P) (k := k) w p).val =
      positiveFirstMatrix (P := P) (k := k) w := by
  have h := mixedMiddleEdge_eq_uniform (P := P) (k := k) w p true
  cases p <;> simp only [mixedMiddleCap, FoamCat.comp_val, signedCubeArrow_val]
  all_goals erw [h, circleProjection_val_shift w 0 (-2)]
  all_goals exact (positiveFirstMatrix_eq w).symm

/-- The mixed cup pivot has the verified negative middle-pivot matrix. -/
theorem mixedMiddleCup_val (w p : Bool) :
    (mixedMiddleCup (P := P) (k := k) w p).val =
      negativeSecondMatrix (P := P) (k := k) w := by
  have h := mixedMiddleEdge_eq_uniform (P := P) (k := k) w p false
  cases p <;> simp only [mixedMiddleCup, FoamCat.comp_val, signedCubeArrow_val]
  all_goals erw [h, circleInclusion_val, circleProjection_val_shift w 0 2]
  all_goals change (circleProjection (P := P) (k := k) w 2).val.transpose ⬝
    negativeSecondEdgeMatrix (P := P) (k := k) w = _
  all_goals simpa only [circleInclusion_val] using
    (negativeSecondMatrix_eq (P := P) (k := k) w).symm

/-- The mixed middle cap is an isomorphism with its reflected inverse. -/
def mixedMiddleCapIso (w p : Bool) :
    (⟨Arcs, resolution w true true true, -1⟩ : FoamCat P k (Fin 3)) ≅
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy (-1) where
  hom := mixedMiddleCap w p
  inv := FoamCat.reverseCylinder (by rfl) (mixedMiddleCap w p)
  hom_inv_id := by
    apply FoamCat.hom_ext
    change (mixedMiddleCap (P := P) (k := k) w p).val ⬝ (mixedMiddleCap w p).val.transpose = _
    rw [mixedMiddleCap_val]
    exact positiveFirstMatrix_mul_transpose (P := P) (k := k) w
  inv_hom_id := by
    apply FoamCat.hom_ext
    change (mixedMiddleCap (P := P) (k := k) w p).val.transpose ⬝ (mixedMiddleCap w p).val = _
    rw [mixedMiddleCap_val]
    exact positiveFirstMatrix_transpose_mul (P := P) (k := k) w

/-- The mixed middle cup is an isomorphism with its reflected inverse. -/
def mixedMiddleCupIso (w p : Bool) :
    (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy 1 ≅
      (⟨Arcs, resolution w true true true, 1⟩ : FoamCat P k (Fin 3)) where
  hom := mixedMiddleCup w p
  inv := FoamCat.reverseCylinder (by rfl) (mixedMiddleCup w p)
  hom_inv_id := by
    apply FoamCat.hom_ext
    change (mixedMiddleCup (P := P) (k := k) w p).val ⬝ (mixedMiddleCup w p).val.transpose = _
    rw [mixedMiddleCup_val]
    exact negativeSecondMatrix_mul_transpose (P := P) (k := k) w
  inv_hom_id := by
    apply FoamCat.hom_ext
    change (mixedMiddleCup (P := P) (k := k) w p).val.transpose ⬝ (mixedMiddleCup w p).val = _
    rw [mixedMiddleCup_val]
    exact negativeSecondMatrix_transpose_mul (P := P) (k := k) w

end ExoticS4.Gl2.Tangle.ReidemeisterThree
