module

public import ExoticS4.Lib.Annular.MeridionalLiftChains
public import ExoticS4.Lib.Annular.MeridionalExteriorPlacement

/-!
# Simultaneous cuts of a marked meridional movie

The two time halves of the retained exterior and two input blocks form a
six-piece compact cover. The local lifts may vary independently subject to
equality on overlaps. Sewing is continuous in the six pieces. F 233–236, 354–368, 427–435.
-/

public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open Set Topology
open scoped unitInterval ExoticS4.FramedLift

/-- The two input blocks of F 358–368 and their retained exterior, taken in
the actual solid torus of X 1752–1760. -/
def AperturePatch (r : I) : Option Bool → Type
  | none => ExteriorPlacement.exterior (coreInputs r)
  | some _ => I × Disk

instance (r : I) (i : Option Bool) : TopologicalSpace (AperturePatch r i) :=
  match i with
  | none => inferInstanceAs (TopologicalSpace (ExteriorPlacement.exterior (coreInputs r)))
  | some _ => inferInstanceAs (TopologicalSpace (I × Disk))

instance (r : I) (i : Option Bool) : CompactSpace (AperturePatch r i) :=
  match i with
  | none => inferInstanceAs (CompactSpace (ExteriorPlacement.exterior (coreInputs r)))
  | some _ => inferInstanceAs (CompactSpace (I × Disk))

/-- The spatial embedding of a retained exterior patch or input block
(F 313–324, 358–368). -/
def aperturePatch (r : I) : (i : Option Bool) → C(AperturePatch r i, SolidTorus)
  | none => ⟨Subtype.val, continuous_subtypeVal⟩
  | some b => (coreInputs r).comp ((ContinuousMap.const _ b).prodMk (ContinuousMap.id _))

open Classical in
private theorem patch_cover (r : I) (w : SolidTorus) : ∃ i u, aperturePatch r i u = w :=
  if h : w ∈ ExteriorPlacement.exterior (coreInputs r) then ⟨none, ⟨w, h⟩, rfl⟩
  else
    let ⟨⟨b, u⟩, hu⟩ :=
      interior_subset (Classical.not_not.mp h : w ∈ interior (range (coreInputs r)))
    ⟨some b, u, hu⟩

/-- Each of the two time halves recovers the retained exterior and both
independently parametrized inputs (F 233–236, 358–368). -/
def moviePatch (r : I) (i : Bool × Option Bool) : C(I × AperturePatch r i.2, I × SolidTorus) :=
  ((ContinuousMap.id I).prodMap (aperturePatch r i.2)).comp (timeHalf i.1)

/-- Every movie point lies in a time half and a spatial patch (F 354–368, 569–576). -/
theorem movie_cover (r : I) (w : I × SolidTorus) : ∃ i u, moviePatch r i u = w :=
  let ⟨b, v, hv⟩ := patch_cover r w.2
  let ⟨t, u, hu⟩ := timeHalf_cover (w.1, v)
  ⟨(t, b), u, (congrArg ((ContinuousMap.id I).prodMap (aperturePatch r b)) hu).trans
    (Prod.ext rfl hv)⟩

/-- A global marking from the two time halves of each input and of the
exterior. All six lifts may vary subject to the physical overlap equations
(F 223–236, 358–368, 427–435). -/
def sewMovieGrid (T : ThomModel) (S : SurfaceData (I × SolidTorus)) (r : I) :
    CoverLifts T S (moviePatch r) ≃ₜ FramedLift T S :=
  (coverLiftHomeomorph T S (moviePatch r) (movie_cover r)).symm

/-- Sewing retains the full marking of the specified time half in the
specified input or exterior (F 223–236, 358–368). -/
theorem sewMovieGrid_restrict (T : ThomModel) (S : SurfaceData (I × SolidTorus)) (r : I)
    (L : CoverLifts T S (moviePatch r)) (i : Bool × Option Bool) :
    (sewMovieGrid T S r L).pullback (moviePatch r i) = L.val i :=
  coverLiftHomeomorph_symm_restrict T S (moviePatch r) (movie_cover r) L i

end ExoticS4.Annular.MeridionalCut
