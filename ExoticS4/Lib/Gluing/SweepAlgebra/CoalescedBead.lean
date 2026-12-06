module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BoundaryDots
public import ExoticS4.Lib.Strict.LowerWidth

/-!
# Generation at a coalesced bead

At coincidence the two-term bead is the cone of the dot on the continued
wire. F l.1666–1685 uses two successive quantum shifts of that bead to
recover the wire in the perfect hull. Here the dot acts on an actual
marked foam object in the homogeneous fibre at T = 0.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C : Type}

/-- The differential of the coalesced bead at the indicated actual port,
with its quantum shift (F l.1607–1613, 1672–1681). -/
abbrev coalescedDot (b : BoundaryMark C) (X : FoamCat P k C) :=
  (FoamCat₀.reduce P k C).map (boundaryDot b X)

theorem coalescedDot_comp (b : BoundaryMark C) (X : FoamCat P k C) :
    coalescedDot b X ≫ coalescedDot b (shiftObj X 2) = 0 := by
  refine (Functor.map_comp _ _ _).symm.trans ((FoamCat₀.map_eq_zero_iff _).mpr ?_)
  exact ⟨X.web.proj, (IsFoam.id X.web).of_eq (by simp [shiftObj]; omega),
    (Web.dotMat_mul_dotMat P X.web (boundaryArc b X)).symm⟩

variable {B : Type*} [Category* B] [HasZeroObject B] [HasShift B ℤ]
  [Preadditive B] [∀ n : ℤ, (CategoryTheory.shiftFunctor B n).Additive]
  [Pretriangulated B] [IsTriangulated B]

/-- In every additive placement of the reduced foam disk the two shifted
coalesced bead cones generate the continued wire at the original ends.
The two cone memberships are expressed by the Verdier morphism property
of any thick subcategory (F l.1672–1685, 2083–2086). -/
theorem wire_of_coalesced_beads (place : FoamCat₀ P k C ⥤ B) [place.Additive]
    (S : ObjectProperty B) [S.IsTriangulated] [S.IsStableUnderRetracts]
    (b : BoundaryMark C) (X : FoamCat P k C)
    (first : S.trW (place.map (coalescedDot b X)))
    (second : S.trW (place.map (coalescedDot b (shiftObj X 2)))) :
    S (place.obj ((FoamCat₀.reduce P k C).obj X)) := by
  have composite := S.trW.comp_mem _ _ first second
  rw [← place.map_comp, coalescedDot_comp, place.map_zero] at composite
  obtain ⟨Z, g, h, triangle, hZ⟩ := composite
  let : Epi h := Triangle.epi₃ _ triangle rfl
  let : IsSplitEpi h := isSplitEpi_of_epi h
  exact (S.prop_shift_iff_of_isStableUnderShift _ (1 : ℤ)).mp
    (S.prop_of_retract ⟨section_ h, h, IsSplitEpi.id h⟩ hZ)

end ExoticS4.Gl2.Tangle.FoamCat
