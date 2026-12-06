module

public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Lib.Gluing.SupportedReconnection
public import ExoticS4.Lib.Gluing.SweepAlgebra.PassageCone
public import ExoticS4.Lib.Strict.LowerWidthQuotient

/-!
# The Verdier test for the signed leading page arrow

F 2864–2873 and 2920–2976. An exact placement sends the explicit adjacent
crossing map to a quotient isomorphism once its two mixed corners have
smaller width. The paired trace uses the two opposite displacements on the
same lifted page. Its cone can be tested after taking fractions.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepPerfectPage

open CategoryTheory Limits Pretriangulated Strict.LowerWidth SweepAlgebra.PassageCone

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {F : FaceTheory k o cut T} (P : SweepPerfectPage (F := F))
  (G : SweepFaceGeometry F) (p : G.geometry.AdaptedPresentation)
  (t : Fin G.geometry.numCuts) (i : Fin G.geometry.numColors)

local notation "I" => thick (P.generators G p t i)

/-- A supported mixed resolution with two removed feet belongs to the
actual page denominator. The feet are counted on the transverse middle
level of the replacement. The untouched lift and disjoint-cut bounds
come from agreement outside the collar (F 2874–2878, 2917–2923, 2954–2961). -/
theorem mixedResolution_mem (r : G.geometry.AdaptedPresentation) {s : ℝ}
    (outside : r.toLiftedPresentation.AgreeOutside p.toLiftedPresentation (G.geometry.bandInterior t))
    (middle : r.toLiftedPresentation.FactorizationAt t s)
    (throughs : p.toLiftedPresentation.configuration (G.geometry.slice t 0) i ≃
      (r.toLiftedPresentation.configuration (G.geometry.slice t s) i ⊕ Fin 2))
    (spectators : ∀ j, j ≠ i →
      (r.toLiftedPresentation.configuration (G.geometry.slice t s) j) ↪
        (p.toLiftedPresentation.configuration (G.geometry.slice t 0) j)) :
    I (P.obj (F.obj (G.link r))) := by
  refine le_thick _ _ ⟨r, p.lowerFactorization_of_supported r t i outside middle ?_ ?_, rfl⟩
  · let : Finite (r.toLiftedPresentation.configuration (G.geometry.slice t s) i) := (middle.transverse i).1
    exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      ((Nat.card_congr throughs).trans (Nat.card_sum.trans (congrArg (_ + ·) (Nat.card_fin 2)))).symm
  · exact fun j hj =>
      let : Finite (p.toLiftedPresentation.configuration (G.geometry.slice t 0) j) := (p.transverse t j).1
      Nat.card_le_card_of_injective (spectators j hj) (spectators j hj).injective

section Passage

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {A B D E : CochainComplex C ℤ} {v : A ⟶ D} {w : B ⟶ E} {a : A ⟶ B} {b : D ⟶ E}
  (H : Homotopy (v ≫ b) (a ≫ w))
  (place : HomotopyCategory C (.up ℤ) ⥤ P.Cat) [place.CommShift ℤ] [place.IsTriangulated]

local notation "Q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- The upper route in Figure 3 has an inverse on the specified lifted page
after localizing. Only the two mixed resolution objects need to be compared
with the lower-width stacks (F 2868–2873, 2920–2927). -/
def adjacentPassageIso (hA : I (place.obj ((Q).obj A))) (hE : I (place.obj ((Q).obj E))) :
    (I).trW.Q.obj (place.obj ((Q).obj (CochainComplex.mappingCone w))) ≅
      (I).trW.Q.obj (place.obj ((Q).obj (CochainComplex.mappingCone (a⟦(1 : ℤ)⟧')))) :=
  Localization.isoOfHom (I).trW.Q (I).trW (place.map ((Q).map (upper H)))
    (((I).inverseImage_trW_iff place _).mp (upper_mem H ((I).inverseImage place) hA hE))

end Passage

/-- Suppose the cyclic product for each orientation has been computed in the
lifted quotient, with the bidegrees absorbed in their targets. Matching the
paired reading there suffices for the actual C4 cone on the original lift.
No representative of either inverse in the original Hom is needed
(F 2925–2933, 2965–2976). -/
theorem leading_of_paired_quotient (R : SignedSweepReading (G.endComplex p))
    {middle : (I).trW.Localization}
    (outward : (I).trW.Q.obj (P.obj (F.obj (G.link p))) ≅ middle)
    (returning : middle ≅ (I).trW.Q.obj
      ((shiftFunctor P.Cat (2 * (p.width t i : ℤ))).obj
        ((P.quantumShift (-(2 * (p.width t i : ℤ)))).obj (P.obj (F.obj (G.link p))))))
    (reading : (I).trW.Q.map (P.leadingArrow G p t i R) = outward.hom ≫ returning.hom) :
    (I).trW (P.leadingArrow G p t i R) :=
  (trW_iff_quotient_isIso (I) _).2 (reading ▸ (outward ≪≫ returning).isIso_hom)

end ExoticS4.SweepPerfectPage
