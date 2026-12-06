module

public import ExoticS4.Lib.Gluing.Sweep

/-!
# The zero-coefficient test for geometric sweep width

With the cut and its intersection set fixed, the leading clause of F 2491–2496
forces a leading coefficient of positive width to vanish only if the input object
already belongs to the specified smaller-width thick subcategory.
-/

@[expose] public section

namespace ExoticS4.SweepTheory

open CategoryTheory Pretriangulated

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}

/-- Erasing a positive-width leading coefficient forces the original object into the
actual lower-width thick subcategory. A zero arrow's cone contains the shifted
source as a retract (F 2491–2496, X 2223–2237). -/
theorem mem_lowerWidth_of_leading_eq_zero (S : SweepTheory k F G)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) (hwire : p.toLiftedPresentation.IdentityBand t)
    (hbalance : p.toLiftedPresentation.Balanced t 0) (hwidth : 0 < p.width t i)
    (hzero : (S.collarReading p t i).coeff (-(p.width t i : ℤ)) = 0) :
    Strict.LowerWidth.thick (S.perfectPage.generators G p t i)
      (S.perfectPage.obj (F.obj (G.link p))) := by
  have hArrow : S.perfectPage.leadingArrow G p t i (S.collarReading p t i) = 0 := by
    unfold SweepPerfectPage.leadingArrow
    exact (congrArg (S.perfectPage.shiftedHom _ _ _ _) (Subtype.ext hzero)).trans (map_zero _)
  let lower := Strict.LowerWidth.thick (S.perfectPage.generators G p t i)
  have hCone := S.atCuts.leading p t i hwire hbalance hwidth
  rw [hArrow] at hCone
  obtain ⟨Z, g, h, hTriangle, hZ⟩ := hCone
  let : Epi h := Triangle.epi₃ _ hTriangle rfl
  let : IsSplitEpi h := isSplitEpi_of_epi h
  exact (lower.prop_shift_iff_of_isStableUnderShift _ (1 : ℤ)).mp
    (lower.prop_of_retract ⟨section_ h, h, IsSplitEpi.id h⟩ hZ)

end ExoticS4.SweepTheory
