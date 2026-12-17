import ExoticS4.External.DiffTopKnotBar
import ExoticS4.Paper.Manifold.KnotBarModelFreeGroup

/-! # Realizing the based positive-handlebody marking

This is audit item 5 of X 1512–1522 for the existing smooth planar model.
It accepts the positive side of any supplied splitting, so it is independent
of whether that splitting is built on the bar or from the knot exterior.
Identifying the unrounded face-prism exterior with this smooth model remains
a separate geometric construction.
-/

noncomputable section
namespace ExoticS4.KnotBar

/-- The actual diffeomorphism realizes the whole based marking equation
`Cη ∘ F_* ∘ β_M = β_T ∘ A` (X 1512–1522). The path starts at the target
basepoint, and the boundary map is the restriction of this same map. -/
theorem exists_smooth_marked_positive_identification {H : CollaredGenusTwoEnd} {n : ℕ}
    (T : BarHeegaardSplitting H (Pants.genus n)) (w : T.positive)
    (β_T : FreeGroup (Pants.BasisLabel n) ≃* PathGroup T.positive w)
    (A : FreeGroup (Pants.BasisLabel n) ≃* FreeGroup (Pants.BasisLabel n))
    (β_M : FreeGroup (Pants.BasisLabel n) ≃*
      PathGroup (Pants.ModelHandlebody n) (Pants.modelCutBasepoint n) :=
        Pants.modelCutFreeBasis n) :
    ∃ F : PlanarPositiveDiffeomorph T,
      ∃ η : Path w (F.toHomeomorph (Pants.modelCutBasepoint n)),
        (F.basedMap η).comp β_M.toMonoidHom =
          β_T.toMonoidHom.comp A.toMonoidHom := by
  obtain ⟨F, η, h⟩ := External.DiffTop.exists_planarPositiveDiffeomorph T
    (Pants.modelCutBasepoint n) w (β_M.symm.trans (A.trans β_T))
  exact ⟨F, η, MonoidHom.ext (fun x => by simp [h])⟩

/-- The marked equation remains exact after the actual positive inclusion
and its actual ambient base path (X 1512–1522). -/
theorem PlanarPositiveDiffeomorph.basedAmbientMap_basis
    {H : CollaredGenusTwoEnd} {n : ℕ} {T : BarHeegaardSplitting H (Pants.genus n)}
    (F : PlanarPositiveDiffeomorph T) {w : T.positive}
    (β_T : FreeGroup (Pants.BasisLabel n) ≃* PathGroup T.positive w)
    (A : FreeGroup (Pants.BasisLabel n) ≃* FreeGroup (Pants.BasisLabel n))
    (δ : Path H.basepoint w.val) (η : Path w (F.toHomeomorph (Pants.modelCutBasepoint n)))
    {β_M : FreeGroup (Pants.BasisLabel n) ≃*
      PathGroup (Pants.ModelHandlebody n) (Pants.modelCutBasepoint n)}
    (h : (F.basedMap η).comp β_M.toMonoidHom =
      β_T.toMonoidHom.comp A.toMonoidHom) (x : FreeGroup (Pants.BasisLabel n)) :
    F.basedAmbientMap δ η (β_M x) =
      PathGroup.conjPath δ (T.positiveInclusion w.property (β_T (A x))) :=
  congrArg (fun z => PathGroup.conjPath δ (T.positiveInclusion w.property z))
    (DFunLike.congr_fun h x)

end ExoticS4.KnotBar
