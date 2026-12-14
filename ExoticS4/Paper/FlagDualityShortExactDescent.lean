import ExoticS4.Lib.Annular.BoundedAcyclicGeneration
import ExoticS4.Paper.TannakianHeartRealizationBridge

/-!
# Bounded realization descent from short exact sequences

The acyclicity test for bounded realization in X, lines 4320–4324, reduces to
three-term complexes of short exact sequences. This applies the test to the bounded
realization used with flag duality in X, lines 4673–4717.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace ExoticS4.Annular.FlagDualityDescentPackage

variable {k : Type} [Field k] {C : DGCat k} {H : Type*} [Category* H] [Abelian H]
  [HasDerivedCategory H]
  [HasZeroObject C.DerivedRightModules] [Preadditive C.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor C.DerivedRightModules n).Additive]
  [Pretriangulated C.DerivedRightModules]

/-- Given a triangulated functor from the bounded homotopy category that sends each
three-term complex of a short exact sequence to a zero object, and given the
rotation-twist comparisons, construct its flag-duality descent package
(X, lines 4320–4324 and 4673–4717). -/
def ofShortExactSequences
    (G : TauCeti.HomotopyCategory.Bounded H ⥤ C.DerivedRightModules)
    [G.CommShift ℤ] [G.IsTriangulated]
    (killTests : ∀ K, HeartRealization.shortExactComplexes H K → IsZero (G.obj K))
    (twistK : TauCeti.HomotopyCategory.Bounded H ⥤ TauCeti.HomotopyCategory.Bounded H)
    (twistD : DerivedCategory.Bounded H ⥤ DerivedCategory.Bounded H)
    (twistDescend : TauCeti.DerivedCategory.Bounded.Qh H ⋙ twistD ≅
      twistK ⋙ TauCeti.DerivedCategory.Bounded.Qh H)
    (twistHomotopy : twistK ⋙ G ≅ G ⋙ C.derivedBidegShift 2 (-2)) :
    FlagDualityDescentPackage C H :=
  ofTriangEnvelopeTests G (HeartRealization.shortExactComplexes H)
    (HeartRealization.subcategoryAcyclic_le_triangEnvelope_shortExactComplexes H) killTests
    twistK twistD twistDescend twistHomotopy

end ExoticS4.Annular.FlagDualityDescentPackage
