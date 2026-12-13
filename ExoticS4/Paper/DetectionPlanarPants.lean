import ExoticS4.Paper.DetectionKnotBarPants
import ExoticS4.Paper.Manifold.KnotBarStabilizedModelPants

/-! # Reduced C7 from smooth planar source pants

Starting with any supplied initial splittings, the existing dual bases,
relative stabilization and decision-12 diffeomorphism construct the target
markings (X 1490–1522, 1595–1618). Only the smooth source pants and their
solid cuff classes remain geometric inputs to this conditional assembly.
-/

open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4

open KnotBar

variable {m : DetectionManifold}
  {pin₀ : MatchedPinData ℂ
    (Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
  {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
  (cuffs : ∀ n, Fin (3 * Pants.genus n - 3) → C(Circle, Pants.ModelBoundary n))
  (tails : ∀ n r, Path (Pants.modelCutBasepoint n) (cuffs n r 1).val)
  (pants : ∀ n, SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) (cuffs n))
  (cuff_classes : ∀ n r, IsConj (planarBasedCuffClass (cuffs n) (tails n) r)
    (Pants.modelCutFreeBasis n (Pants.cuffWord ((Pants.edgeEquiv n).symm r))))

include pants cuff_classes in
/-- Stabilize the two supplied initial splittings, prescribe the canonical
independent words and construct reduced C7 from the source smooth pants
(X 1500–1522, 1595–1618). No positive basis, target genus, inclusion
surjectivity or reserved-generator equation is assumed. -/
theorem ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants
    {g : Fin 2 → ℕ}
    (S : (i : Fin 2) → BarHeegaardSplitting
      (m.sphere.placedBar i.castSucc).marked.space (g i)) :
    Nonempty (ReducedDetectionPin m pin₀ hmer) := by
  choose n hn R hR using fun i : Fin 2 =>
    exists_knotPantsRealization_of_initialSplitting m.groups.bars
      (m.sphere.placedBar i.castSucc).marked (S i)
      (fun n => Characters.independentKnotPantsWords m.groups.bars pin₀ hmer n i)
      cuffs tails pants cuff_classes
  exact ⟨ReducedDetectionPin.ofKnotPantsRealizations R hR⟩

include pants cuff_classes in
/-- The source smooth pants and their solid cuff classes suffice for reduced
C7, using the inherited relative Heegaard existence and stabilization
admissions and the approved decision-12 identification (X 1445–1522).
This constructs no satellite surgery ribbons and asserts no source-pants
existence. The preceding theorem accepts an independently constructed
initial splitting instead. -/
theorem ReducedDetectionPin.nonempty_of_planarPants :
    Nonempty (ReducedDetectionPin m pin₀ hmer) := by
  obtain ⟨g, S, _⟩ := exists_initialKnotBarSplittings
    (fun i => (m.sphere.placedBar i.castSucc).marked)
  exact ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants
    cuffs tails pants cuff_classes S

end ExoticS4
