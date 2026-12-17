import ExoticS4.Paper.DetectionKnotBarPants
import ExoticS4.Paper.Manifold.KnotBarModelPantsRealization

/-! # Reduced C7 from smooth model pants on the two positive handlebodies

This conditional adapter uses the actual positive splittings and based
inclusions, and the existing independent words (X 1490–1522, 1595–1618).
It does not assert existence of the missing smooth source pants, change
Detection's joint existence theorem, or place surgery ribbons.
-/

open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4

open KnotBar

/-- Once the actual smooth model pants and their solid cuff classes are
constructed, the existing stabilized basis inputs give reduced C7 for
both bars, with the canonical independent words (X 1490–1522, 1595–1618).
Any supplied positive splitting is accepted, including an exterior-first
splitting after boundary-handle attachment. No initial splitting or genus
bound is chosen in this adapter. -/
theorem ReducedDetectionPin.nonempty_of_smoothModelPants {m : DetectionManifold}
    {pin₀ : MatchedPinData ℂ
      (Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    (n : Fin 2 → ℕ)
    (T : (i : Fin 2) → BarHeegaardSplitting
      (m.sphere.placedBar i.castSucc).marked.space (Pants.genus (n i)))
    (v : (i : Fin 2) → (T i).positive)
    (β : (i : Fin 2) → FreeGroup (Pants.BasisLabel (n i)) ≃* PathGroup (T i).positive (v i))
    (δ : (i : Fin 2) → Path (m.sphere.placedBar i.castSucc).marked.space.basepoint (v i).val)
    (c : (i : Fin 2) → Fin (3 * Pants.genus (n i) - 3) → C(Circle, Pants.ModelBoundary (n i)))
    (σ : (i : Fin 2) → ∀ r, Path (Pants.modelCutBasepoint (n i)) (c i r 1).val)
    (D : (i : Fin 2) → SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants (n i)) (c i))
    (old_surjective : ∀ i, Function.Surjective (FreeGroup.lift
      (fun a : Fin 20 ⊕ Fin (n i) =>
        markedPositiveInclusion (m.sphere.placedBar i.castSucc).marked
          (T i) (v i) (β i) (δ i) (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ i b,
      markedPositiveInclusion (m.sphere.placedBar i.castSucc).marked
        (T i) (v i) (β i) (δ i) (FreeGroup.of (.inr b)) = 1)
    (hc : ∀ i r, IsConj (planarBasedCuffClass (c i) (σ i) r)
      (Pants.modelCutFreeBasis (n i) (Pants.cuffWord ((Pants.edgeEquiv (n i)).symm r)))) :
    Nonempty (ReducedDetectionPin m pin₀ hmer) := by
  choose R hR using fun i => exists_knotPantsRealization_of_modelPants m.groups.bars
    (m.sphere.placedBar i.castSucc).marked
    (Characters.independentKnotPantsWords m.groups.bars pin₀ hmer (n i) i)
    (T i) (v i) (β i) (δ i) (c i) (σ i) (D i)
    (old_surjective i) (reserved_trivial i) (hc i)
  exact ⟨ReducedDetectionPin.ofKnotPantsRealizations R hR⟩

end ExoticS4
