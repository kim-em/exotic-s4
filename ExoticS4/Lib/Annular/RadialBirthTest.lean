module

public import ExoticS4.Lib.Annular.RadialPushforwardTests
public import ExoticS4.Lib.Annular.RadialFibre

/-!
# Testing the flag comparison against the reduced birth

An additive realization sends the disk delooping to an actual biproduct.
The first flag test requires identifying its pushed arrow with this birth,
and the second with the realized mate of the flag quotient (X 4685–4708).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.RadialClosure.Fibre

open CategoryTheory Limits Pretriangulated Gl2 Gl2.Tangle

variable {k R B : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)] {P : Pigments R}
  {V : Type*} [Category* V] [Preadditive V] [HasBinaryBiproducts V]
  (F : FoamCat₀ P k B ⥤ V) [F.Additive] (X : FoamCat P k B)

local notation "Q" => FoamCat₀.reduce P k B

/-- The two grading shifts cancel by the actual identity foam. -/
def cylinderIso : X ≅ (X.shiftBy (-1)).shiftBy 1 where
  hom := unitCylinder X
  inv := FoamCat.homMk X.web.proj ((IsFoam.id X.web).of_eq (by
    change 0 = X.shift - (X.shift + (-1) + 1)
    omega))
  hom_inv_id := FoamCat.hom_ext (IsFoam.id (k := k) (P := P) X.web).supported.proj_mul
  inv_hom_id := FoamCat.hom_ext (IsFoam.id (k := k) (P := P) X.web).supported.proj_mul

/-- The two complementary caps and cups give the biproduct after realization. -/
def realizedCircle (Y : FoamCat P k B) :
    (Q ⋙ F).obj Y.circleObject ≅ (Q ⋙ F).obj (Y.shiftBy 1) ⊞ (Q ⋙ F).obj (Y.shiftBy (-1)) where
  hom := biprod.lift ((Q ⋙ F).map Y.circleDotCap) ((Q ⋙ F).map Y.circleCap)
  inv := biprod.desc ((Q ⋙ F).map Y.circleCup) ((Q ⋙ F).map Y.circleDotCup)
  hom_inv_id := by
    rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      Y.circle_resolution, (Q ⋙ F).map_id]
  inv_hom_id := by
    apply biprod.hom_ext
    all_goals apply biprod.hom_ext' <;>
      simp [Category.assoc, ← Functor.map_comp, FoamCat.circleCup_dotCap, FoamCat.circleCup_cap,
        FoamCat.circleDotCup_dotCap, FoamCat.circleDotCup_cap]

/-- The reduced birth, read by any additive realization, is the inclusion
of the first summand with the shift-cancelling cylinder on the source. -/
def realizedBirth :
    Arrow.mk (F.map (adjunction.unit.app ((Q).obj X))) ≅
      Arrow.mk (biprod.inl : (Q ⋙ F).obj ((X.shiftBy (-1)).shiftBy 1) ⟶
        (Q ⋙ F).obj ((X.shiftBy (-1)).shiftBy 1) ⊞
          (Q ⋙ F).obj ((X.shiftBy (-1)).shiftBy (-1))) := by
  refine Arrow.isoMk ((Q ⋙ F).mapIso (cylinderIso X))
    (((Q ⋙ F).mapIso (closedCircleIso X)) ≪≫ realizedCircle F (X.shiftBy (-1))) ?_
  let Y := X.shiftBy (-1)
  let u := adjunction.unit.app ((Q).obj X)
  let c := (closedCircleIso X).hom
  change (Q ⋙ F).map (unitCylinder X) ≫ biprod.inl =
    F.map u ≫ (Q ⋙ F).map c ≫
      biprod.lift ((Q ⋙ F).map Y.circleDotCap) ((Q ⋙ F).map Y.circleCap)
  obtain ⟨first, second⟩ := unit_components X
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.inl_fst, Category.comp_id, biprod.lift_fst]
    simpa only [u, c, Y, Functor.map_comp, Functor.comp_map] using (congrArg F.map first).symm
  · simp only [Category.assoc, biprod.inl_snd, Limits.comp_zero]
    erw [biprod.lift_snd]
    simpa only [u, c, Y, Functor.map_comp, Functor.comp_map, F.map_zero] using
      (congrArg F.map second).symm

section Triangle

variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A] [HasZeroObject V]
  [HasShift A ℤ] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated A] [Pretriangulated V]
  (T : Triangle A) (hT : T ∈ distTriang A)

/-- Only the identification of the first pushed arrow with the realized
marked disk birth remains in the untwisted flag test (X 4692–4705). -/
def cone_of_marked_birth (push : A ⥤ V) [push.CommShift ℤ] [push.IsTriangulated]
    (chart : Arrow.mk (push.map T.mor₁) ≅ Arrow.mk (F.map (adjunction.unit.app ((Q).obj X)))) :
    push.obj T.obj₃ ≅ (Q ⋙ F).obj ((X.shiftBy (-1)).shiftBy (-1)) := by
  let e := chart ≪≫ realizedBirth F X
  exact Triangle.π₃.mapIso ((exists_iso_of_arrow_iso (push.mapTriangle.obj T) _
    (push.map_distinguished T hT) (binaryBiproductTriangle_distinguished _ _) e).choose)

include hT in
omit [HasBinaryBiproducts V] [F.Additive] in
/-- The twisted test on the same triangle uses the actual reduced disk
mate of the marked quotient (X 4696–4708). -/
theorem zero_of_marked_quotient (twist : A ⥤ V) [twist.CommShift ℤ] [twist.IsTriangulated]
    {U Ushift : FoamCat₀ P k B} {L : FoamCat₀ P k (B ⊕ Unit)}
    (quotient : place.obj U ⟶ L) (nonzero : quotient ≠ 0)
    (shifts : Nonempty (close.obj L ≅ U) ∨ Nonempty (close.obj L ≅ Ushift))
    (negative : Subsingleton (U ⟶ Ushift)) (scalar : ∀ f : U ⟶ U, ∃ r : k, f = r • 𝟙 U)
    (chart : Arrow.mk (twist.map T.mor₁) ≅ Arrow.mk (F.map (adjunction.homEquiv _ _ quotient))) :
    IsZero (twist.obj T.obj₃) := by
  have := isIso_closed_quotient adjunction quotient nonzero shifts negative scalar
  exact radialTwistedCone T hT twist F _ chart

end Triangle
end ExoticS4.Annular.RadialClosure.Fibre
