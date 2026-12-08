import ExoticS4.Paper.Manifold.ClosedPatchRetraction
import ExoticS4.Paper.Manifold.SatelliteAnnulusEndpoint
import ExoticS4.Paper.Manifold.CompactPantsGroup
import ExoticS4.Paper.Manifold.SatelliteExteriorConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

/-!
# Open neighborhoods of the compact satellite-bar constituents

Enlarge the two actual closed constituents using the open patch around their common
meridional annulus. Retraction of the patch to the marked annulus gives homotopy
equivalences from the closed constituents to their respective open neighborhoods
(X l.857–879).
-/

open Set Topology TauCeti CategoryTheory Limits
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

noncomputable section



open AnnulusEndpoint

variable (p : ℕ) (hp : Odd p)

/-- Thicken the actual pants constituent by the open patch around its attaching annulus. -/
def pantsNeighborhood : Set (Bar p hp) :=
  ClosedPatches.neighborhood (range (fromExterior p hp)) (patch p hp)

/-- Thicken the actual satellite exterior by the same annular patch. -/
def exteriorNeighborhood : Set (Bar p hp) :=
  ClosedPatches.neighborhood (range (fromPants p hp)) (patch p hp)

theorem isOpen_pantsNeighborhood : IsOpen (pantsNeighborhood p hp) :=
  (fromExterior_closed p hp).isClosed_range.isOpen_compl.union (isOpen_patch p hp)

theorem isOpen_exteriorNeighborhood : IsOpen (exteriorNeighborhood p hp) :=
  (fromPants_closed p hp).isClosed_range.isOpen_compl.union (isOpen_patch p hp)

private theorem compactPieces_cover :
    range (fromPants p hp) ∪ range (fromExterior p hp) = univ :=
  TauCeti.TopCat.range_union_range_of_isPushout (IsPushout.of_hasPushout
    (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp)))

private theorem intersection_subset_patch :
    range (fromPants p hp) ∩ range (fromExterior p hp) ⊆ patch p hp := by
  rintro z ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  obtain ⟨q,hq,-⟩ := (bar_identify_iff p hp x y).mp (hx.trans hy.symm)
  exact ((congrArg (fromPants p hp) hq).trans hx) ▸ attachment_mem_patch p hp q

theorem neighborhoods_cover : pantsNeighborhood p hp ∪ exteriorNeighborhood p hp = univ :=
  ClosedPatches.neighborhoods_cover (intersection_subset_patch p hp)

theorem neighborhoods_intersection :
    pantsNeighborhood p hp ∩ exteriorNeighborhood p hp = patch p hp :=
  ClosedPatches.neighborhoods_intersection (compactPieces_cover p hp)

private theorem patchAttaching_mem_pieces (q : Circle × I) :
    (patchAttaching p hp q).val ∈ range (fromPants p hp) ∩ range (fromExterior p hp) := by
  rw [patchAttaching_apply]
  exact ⟨mem_range_self _, ⟨meridionalAnnulus p hp q,
    ((bar_identify_iff p hp _ _).mpr ⟨q,rfl,rfl⟩).symm⟩⟩

private theorem mem_range_patchAttaching_of_mem_pieces (x : ↥(patch p hp))
    (h : x.val ∈ range (fromPants p hp) ∩ range (fromExterior p hp)) :
    x ∈ range (patchAttaching p hp) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨q,hq,-⟩ := (bar_identify_iff p hp a b).mp (ha.trans hb.symm)
  exact ⟨q, Subtype.ext ((patchAttaching_apply p hp q).trans ((congrArg (fromPants p hp) hq).trans ha))⟩

private theorem patchRetraction_one_mem_pieces (x : ↥(patch p hp)) :
    ((patchRetraction p hp) (1,x)).val ∈
      range (fromPants p hp) ∩ range (fromExterior p hp) := by
  change ((patchRetraction p hp).toFun (1,x)).val ∈ _
  rw [(patchRetraction p hp).map_one_left]
  exact patchAttaching_mem_pieces p hp _

/-- The native pants product includes by a homotopy equivalence into its open neighborhood. -/
def pantsNeighborhoodEquiv : ContinuousMap.HomotopyEquiv (Pants × I) ↥(pantsNeighborhood p hp) :=
  (fromPants_closed p hp).isEmbedding.toHomeomorph.toHomotopyEquiv.trans
    (ClosedPatches.inclusionHomotopyEquiv (fromPants_closed p hp).isClosed_range
      (fromExterior_closed p hp).isClosed_range (compactPieces_cover p hp)
      (intersection_subset_patch p hp) (patchRetraction p hp).toContinuousMap
      (patchRetraction p hp).map_zero_left (patchRetraction_one_mem_pieces p hp)
      (fun t x hx ↦ (patchRetraction p hp).eq_fst t (mem_range_patchAttaching_of_mem_pieces p hp x hx)))

/-- The native satellite exterior includes by a homotopy equivalence into its open neighborhood. -/
def exteriorNeighborhoodEquiv :
    ContinuousMap.HomotopyEquiv (Exterior p hp) ↥(exteriorNeighborhood p hp) :=
  (fromExterior_closed p hp).isEmbedding.toHomeomorph.toHomotopyEquiv.trans
    (ClosedPatches.inclusionHomotopyEquiv (fromExterior_closed p hp).isClosed_range
      (fromPants_closed p hp).isClosed_range ((union_comm _ _).trans (compactPieces_cover p hp))
      (fun _ hx ↦ intersection_subset_patch p hp ⟨hx.2,hx.1⟩) (patchRetraction p hp).toContinuousMap
      (patchRetraction p hp).map_zero_left (fun x ↦
        ⟨(patchRetraction_one_mem_pieces p hp x).2,(patchRetraction_one_mem_pieces p hp x).1⟩)
      (fun t x hx ↦ (patchRetraction p hp).eq_fst t
        (mem_range_patchAttaching_of_mem_pieces p hp x ⟨hx.2,hx.1⟩)))

@[simp] theorem pantsNeighborhoodEquiv_apply (q : Pants × I) :
    (pantsNeighborhoodEquiv p hp q).val = fromPants p hp q := rfl

@[simp] theorem exteriorNeighborhoodEquiv_apply (q : Exterior p hp) :
    (exteriorNeighborhoodEquiv p hp q).val = fromExterior p hp q := rfl

/-- The parametrized meridional strip includes by a homotopy equivalence into the
intersection of the two open neighborhoods. -/
def neighborhoodOverlapEquiv :
    ContinuousMap.HomotopyEquiv (Circle × I) ↥(pantsNeighborhood p hp ∩ exteriorNeighborhood p hp) :=
  (patchAttachingHomotopyEquiv p hp).trans
    (Homeomorph.setCongr (neighborhoods_intersection p hp).symm).toHomotopyEquiv

/-- The basepoint of the compact bar specified by a point of the physical attaching strip. -/
def compactBarBase (q : Circle × I) : Bar p hp := (patchAttaching p hp q).val

theorem fromPants_base_eq (q : Circle × I) :
    fromPants p hp (pantsAnnulus q) = compactBarBase p hp q :=
  (patchAttaching_apply p hp q).symm

theorem fromExterior_base_eq (q : Circle × I) :
    fromExterior p hp (meridionalAnnulus p hp q) = compactBarBase p hp q :=
  ((bar_identify_iff p hp _ _).mpr ⟨q,rfl,rfl⟩).symm.trans (fromPants_base_eq p hp q)

private abbrev overlapBase (q : Circle × I) := neighborhoodOverlapEquiv p hp q
private abbrev leftBase (q : Circle × I) : ↥(pantsNeighborhood p hp) :=
  ⟨compactBarBase p hp q, (overlapBase p hp q).property.1⟩
private abbrev rightBase (q : Circle × I) : ↥(exteriorNeighborhood p hp) :=
  ⟨compactBarBase p hp q, (overlapBase p hp q).property.2⟩

private theorem openPushout [PathConnectedSpace (Exterior p hp)] (q : Circle × I) :
    IsPushout
      (GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) (overlapBase p hp q)))
      (GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) (overlapBase p hp q)))
      (GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.subtypeVal _) (leftBase p hp q)))
      (GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.subtypeVal _) (rightBase p hp q))) := by
  let _ : PathConnectedSpace StandardMarking.planarPants :=
    inferInstanceAs (PathConnectedSpace TauCeti.ThricePuncturedSphere)
  let _ : PathConnectedSpace Pants := StandardMarking.compactPantsHomotopyEquiv.symm.pathConnectedSpace
  have hP := (pantsNeighborhoodEquiv p hp).pathConnectedSpace
  have hE := (exteriorNeighborhoodEquiv p hp).pathConnectedSpace
  have hO := (neighborhoodOverlapEquiv p hp).pathConnectedSpace
  exact isPushout_fundamentalGroup
    (by rw [(isOpen_pantsNeighborhood p hp).interior_eq, (isOpen_exteriorNeighborhood p hp).interior_eq,
      neighborhoods_cover])
    (isPathConnected_iff_pathConnectedSpace.mpr hP)
    (isPathConnected_iff_pathConnectedSpace.mpr hE)
    (isPathConnected_iff_pathConnectedSpace.mpr hO)
    (overlapBase p hp q).property.1 (overlapBase p hp q).property.2

private def inducedIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {x : X} {y : Y} (h : e x = y) :
    GrpCat.of (FundamentalGroup X x) ≅ GrpCat.of (FundamentalGroup Y y) :=
  (MulEquiv.ofBijective (FundamentalGroup.mapOfEq e.toFun h) (by
    subst y
    simpa only [FundamentalGroup.mapOfEq_rfl] using e.fundamentalGroup_map_bijective x)).toGrpIso

private theorem basedSquare {X Y Y' Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z] {x : X} {y : Y} {y' : Y'} {z : Z}
    (f : C(X,Y)) (g : C(Y,Z)) (f' : C(X,Y')) (g' : C(Y',Z))
    (hf : f x = y) (hg : g y = z) (hf' : f' x = y') (hg' : g' y' = z)
    (h : g.comp f = g'.comp f') :
    (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) =
      (FundamentalGroup.mapOfEq g' hg').comp (FundamentalGroup.mapOfEq f' hf') := by
  apply MonoidHom.ext
  intro γ
  simp only [MonoidHom.comp_apply]
  rw [FundamentalGroup.mapOfEq_comp, FundamentalGroup.mapOfEq_comp]
  apply FundamentalGroup.mapOfEq_congr h

/-- The actual closed meridional-annulus square induces a pushout of based fundamental groups.
Its bottom maps are the original constituent maps. -/
theorem isPushout_compactBar_fundamentalGroup (q : Circle × I) :
    IsPushout
      (GrpCat.ofHom (FundamentalGroup.map pantsAnnulus q))
      (GrpCat.ofHom (FundamentalGroup.map (meridionalAnnulus p hp) q))
      (GrpCat.ofHom (FundamentalGroup.mapOfEq (fromPants p hp).hom (fromPants_base_eq p hp q)))
      (GrpCat.ofHom (FundamentalGroup.mapOfEq (fromExterior p hp).hom (fromExterior_base_eq p hp q))) := by
  let _ := exterior_pathConnected p hp
  let L := pantsNeighborhoodEquiv p hp
  let R := exteriorNeighborhoodEquiv p hp
  let O := neighborhoodOverlapEquiv p hp
  have hl : L (pantsAnnulus q) = leftBase p hp q :=
    Subtype.ext ((pantsNeighborhoodEquiv_apply p hp _).trans (fromPants_base_eq p hp q))
  have hr : R (meridionalAnnulus p hp q) = rightBase p hp q :=
    Subtype.ext ((exteriorNeighborhoodEquiv_apply p hp _).trans (fromExterior_base_eq p hp q))
  let inclL : C(↥(pantsNeighborhood p hp ∩ exteriorNeighborhood p hp), ↥(pantsNeighborhood p hp)) :=
    ContinuousMap.inclusion inter_subset_left
  let inclR : C(↥(pantsNeighborhood p hp ∩ exteriorNeighborhood p hp), ↥(exteriorNeighborhood p hp)) :=
    ContinuousMap.inclusion inter_subset_right
  let forgetL := ContinuousMap.subtypeVal (pantsNeighborhood p hp)
  let forgetR := ContinuousMap.subtypeVal (exteriorNeighborhood p hp)
  have hleft : inclL.comp O.toFun = L.toFun.comp pantsAnnulus := by
    ext t : 1
    exact Subtype.ext <| ((pantsNeighborhoodEquiv_apply p hp _).trans (fromPants_base_eq p hp t)).symm
  have hright : inclR.comp O.toFun = R.toFun.comp (meridionalAnnulus p hp) := by
    ext t : 1
    exact Subtype.ext <| ((exteriorNeighborhoodEquiv_apply p hp _).trans (fromExterior_base_eq p hp t)).symm
  have hforgetL : forgetL.comp L.toFun = (ContinuousMap.id _).comp (fromPants p hp).hom := by
    ext t : 1
    exact pantsNeighborhoodEquiv_apply p hp t
  have hforgetR : forgetR.comp R.toFun = (ContinuousMap.id _).comp (fromExterior p hp).hom := by
    ext t : 1
    exact exteriorNeighborhoodEquiv_apply p hp t
  refine (openPushout p hp q).of_iso' (inducedIso O (x := q) rfl)
    (inducedIso L hl) (inducedIso R hr) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply GrpCat.hom_ext
    change (FundamentalGroup.map inclL (O q)).comp (FundamentalGroup.mapOfEq O.toFun rfl) =
      (FundamentalGroup.mapOfEq L.toFun hl).comp (FundamentalGroup.map pantsAnnulus q)
    rw [← FundamentalGroup.mapOfEq_rfl (x := O q) inclL,
      ← FundamentalGroup.mapOfEq_rfl (x := q) pantsAnnulus]
    exact basedSquare O.toFun inclL pantsAnnulus L.toFun
      (x := q) (y := O q) (y' := pantsAnnulus q) rfl rfl rfl hl hleft
  · apply GrpCat.hom_ext
    change (FundamentalGroup.map inclR (O q)).comp (FundamentalGroup.mapOfEq O.toFun rfl) =
      (FundamentalGroup.mapOfEq R.toFun hr).comp (FundamentalGroup.map (meridionalAnnulus p hp) q)
    rw [← FundamentalGroup.mapOfEq_rfl (x := O q) inclR,
      ← FundamentalGroup.mapOfEq_rfl (x := q) (meridionalAnnulus p hp)]
    exact basedSquare O.toFun inclR (meridionalAnnulus p hp) R.toFun
      (x := q) (y := O q) (y' := meridionalAnnulus p hp q) rfl rfl rfl hr hright
  · apply GrpCat.hom_ext
    change (FundamentalGroup.map forgetL (leftBase p hp q)).comp (FundamentalGroup.mapOfEq L.toFun hl) =
      (MonoidHom.id _).comp (FundamentalGroup.mapOfEq (fromPants p hp).hom (fromPants_base_eq p hp q))
    rw [MonoidHom.id_comp]
    apply MonoidHom.ext
    intro γ
    rw [MonoidHom.comp_apply, ← FundamentalGroup.mapOfEq_rfl (x := leftBase p hp q) forgetL]
    have h := DFunLike.congr_fun (basedSquare L.toFun forgetL (fromPants p hp).hom (ContinuousMap.id _)
      (x := pantsAnnulus q) (y := leftBase p hp q) (y' := compactBarBase p hp q)
      (z := compactBarBase p hp q) hl rfl (fromPants_base_eq p hp q) rfl hforgetL) γ
    exact h.trans (FundamentalGroup.mapOfEq_id (x := compactBarBase p hp q) rfl _)
  · apply GrpCat.hom_ext
    change (FundamentalGroup.map forgetR (rightBase p hp q)).comp (FundamentalGroup.mapOfEq R.toFun hr) =
      (MonoidHom.id _).comp (FundamentalGroup.mapOfEq (fromExterior p hp).hom (fromExterior_base_eq p hp q))
    rw [MonoidHom.id_comp]
    apply MonoidHom.ext
    intro γ
    rw [MonoidHom.comp_apply, ← FundamentalGroup.mapOfEq_rfl (x := rightBase p hp q) forgetR]
    have h := DFunLike.congr_fun (basedSquare R.toFun forgetR (fromExterior p hp).hom (ContinuousMap.id _)
      (x := meridionalAnnulus p hp q) (y := rightBase p hp q) (y' := compactBarBase p hp q)
      (z := compactBarBase p hp q) hr rfl (fromExterior_base_eq p hp q) rfl hforgetR) γ
    exact h.trans (FundamentalGroup.mapOfEq_id (x := compactBarBase p hp q) rfl _)

end

end ExoticS4.KnotBar.Satellite.MarkedSatellite
