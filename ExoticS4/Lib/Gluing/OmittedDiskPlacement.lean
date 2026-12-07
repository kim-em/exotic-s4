module

public import ExoticS4.Lib.Annular.MeridionalExteriorFamilies
public import ExoticS4.Lib.Gluing.OmittedDisk

/-!
# The two punctured-page charts with their appended bands

For F 2712–2717 and 2770–2772, split each omitted chart at half radius.
The resulting cap, closed annular band and punctured exterior cover the
physical movie. On the common refinement one can specify a different
lifted family on every piece, matching its neighbours only on overlaps.
-/

@[expose] public noncomputable section

namespace ExoticS4.PageDisk

open Set CategoryTheory Annular.MeridionalCut

variable {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
  [TopologicalSpace W] [CompactSpace W] [T2Space W]

/-- The three parts of one restored chart (F 2712–2717, 2770–2772). -/
inductive Part | exterior | band | disk
  deriving DecidableEq, Fintype

variable (D : PageDisk (Q := Q))

omit [T2Space Q] in
/-- Move the cap boundary inward in its given chart, making room for the
appended band (F 2770–2772). -/
def innerDisk : PageDisk (Q := Q) where
  chart := D.chart
  center := D.center
  radius := D.radius / 2
  radius_pos := half_pos D.radius_pos
  in_source :=
    (Metric.closedBall_subset_closedBall (half_le_self D.radius_pos.le)).trans D.in_source

/-- Physical domains in the original page, with both circular rims
retained on adjacent pieces (F 2712–2717, 2770–2772). -/
def region : Part → Set Q
  | .exterior => D.openingᶜ
  | .band => D.cap ∩ D.innerDisk.openingᶜ
  | .disk => D.innerDisk.cap

omit [T2Space Q] in
/-- In the original smooth coordinates the intervening band is exactly the
closed annulus, with its two specified radii (F 2770–2772). -/
theorem band_coordinates :
    D.region .band = D.chart '' (Metric.closedBall D.center D.radius \
      Metric.ball D.center (D.radius / 2)) :=
  ((D.chart.toPartialEquiv.injOn.mono D.in_source).image_sdiff_subset
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self D.radius_pos.le)))).symm

theorem isClosed_region (i : Part) : IsClosed (D.region i) := by
  exact match i with
    | .exterior => D.isOpen_opening.isClosed_compl
    | .band => D.isCompact_cap.isClosed.inter D.innerDisk.isOpen_opening.isClosed_compl
    | .disk => D.innerDisk.isCompact_cap.isClosed

omit [T2Space Q] in
theorem region_cover (x : Q) : ∃ i, x ∈ D.region i :=
  (em (x ∈ D.opening)).elim (fun hx => (em (x ∈ D.innerDisk.opening)).elim
    (fun hi => ⟨.disk, D.innerDisk.opening_subset_cap hi⟩)
    (fun hi => ⟨.band, D.opening_subset_cap hx, hi⟩)) (fun hx => ⟨.exterior, hx⟩)

variable (π : C(W, Q))

/-- The projection retains all coordinates of a patch in the physical movie,
including time and the longitudinal circle (F 2712–2717, 2770–2772). -/
abbrev chartLeg (i : Part) := pageRegion π (D.region i)

instance (i : Part) : CompactSpace (π ⁻¹' D.region i : Set W) :=
  isCompact_iff_compactSpace.mp ((D.isClosed_region i).preimage π.continuous).isCompact

omit [T2Space Q] [CompactSpace W] [T2Space W] in
theorem chartCover (w : W) : ∃ i u, D.chartLeg π i u = w :=
  let ⟨i, h⟩ := D.region_cover (π w)
  ⟨i, ⟨w, h⟩, rfl⟩

variable (d : Bool → PageDisk (Q := Q)) (T : ThomModel)

/-- Patch of the twice cut movie. Both banks of each annulus keep their
actual boundary points (F 2712–2717, 2770–2772). -/
def commonRegion (i : Bool → Part) : Set Q := ⋂ b, (d b).region (i b)

/-- Inclusion of a common patch into the physical movie (F 2712–2717). -/
abbrev commonLeg (i : Bool → Part) := pageRegion π (commonRegion d i)

instance (i : Bool → Part) : CompactSpace (π ⁻¹' commonRegion d i : Set W) :=
  isCompact_iff_compactSpace.mp
    (((isClosed_iInter fun b => (d b).isClosed_region (i b))).preimage π.continuous).isCompact

omit [T2Space Q] [CompactSpace W] [T2Space W] in
theorem commonCover (w : W) : ∃ i u, commonLeg π d i u = w :=
  let h b := (d b).region_cover (π w)
  ⟨fun b => (h b).choose, ⟨w, mem_iInter.mpr fun b => (h b).choose_spec⟩, rfl⟩

/-- Cut the second chart inside the retained pieces of the first, keeping
both appended bands (F 2713–2714, 2770–2772). -/
def cutOther (b : Bool) :
    patchFamilies T ((d b).chartLeg π) ⟶ patchFamilies T (commonLeg π d) :=
  refineFamily T _ _ (fun i => i b)
    (fun _ => ⟨fun x => ⟨x.val, mem_iInter.mp x.property b⟩,
      continuous_subtypeVal.subtype_mk _⟩) (fun _ _ => rfl)

/-- Restoring one omitted chart leaves the other puncture, its band and
its cap marked. Its inverse cuts each of these pieces in physical
coordinates (F 2712–2717, 2770–2772). -/
def fillOther (b : Bool) :
    patchFamilies T (commonLeg π d) ≅ patchFamilies T ((d b).chartLeg π) :=
  familySewing T _ (commonCover π d) ≪≫ (familySewing T _ ((d b).chartCover π)).symm

/-- Restoring is inverse to the actual restrictions onto the common
patches, including the independently supplied annulus movies (F 2770–2772). -/
theorem fillOther_inv (b : Bool) : (fillOther π d T b).inv = cutOther π d T b := by
  exact (cancel_mono (familySewing T _ (commonCover π d)).hom).mp <|
    (show (fillOther π d T b).inv ≫ _ = _ from by simp [fillOther]).trans
      (refineFamily_sew T _ ((d b).chartCover π) _ (fun i => i b)
        (fun _ => ⟨fun x => ⟨x.val, mem_iInter.mp x.property b⟩,
          continuous_subtypeVal.subtype_mk _⟩) (fun _ _ => rfl) (commonCover π d)).symm

/-- A family specified on the common patches has a unique intermediate
filling in each punctured chart. The test compares actual restrictions on
the exterior, annuli and caps (F 2712–2717, 2770–2772). -/
theorem existsUnique_intermediate (b : Bool) (n : SimplexCategoryᵒᵖ)
    (s : (patchFamilies T (commonLeg π d)).obj n) :
    ∃! v, (cutOther π d T b).app n v = s := by
  exact (fillOther_inv π d T b) ▸
    ((fillOther π d T b).app n).toEquiv.symm.bijective.existsUnique s

/-- Restore the last omitted disk on the singly punctured presentation
(F 2712–2717, 2770–2772). -/
abbrev fillLast (b : Bool) := familySewing T _ ((d b).chartCover π)

/-- The two successive fillings send independently matched pieces to the
same simplex of lifted germs on the closed movie (F 2712–2717, 2770–2772). -/
theorem fill_orders :
    (fillOther π d T false).hom ≫ (fillLast π d T false).hom =
      (fillOther π d T true).hom ≫ (fillLast π d T true).hom := by
  simp [fillOther, fillLast]

section Longitudinal

open scoped unitInterval
variable [CompactSpace Q]

/-- The two meridional slabs through every piece of the common refinement.
The second coordinate retains the actual position in the page, also on the
boundary of either annulus (F 427–438, 2712–2717, 2770–2772). -/
def meridianLeg (j : Bool × (Bool → Part)) :
    C(I × (commonRegion d j.2), Circle × Q) :=
  ((ContinuousMap.id Circle).prodMap
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(commonRegion d j.2, Q))).comp (slab j.1)

instance (j : Bool → Part) : CompactSpace (commonRegion d j) :=
  isCompact_iff_compactSpace.mp (isClosed_iInter (fun b => (d b).isClosed_region (j b))).isCompact

omit [T2Space Q] [CompactSpace Q] in
theorem meridianCover (w : Circle × Q) : ∃ j u, meridianLeg d j u = w :=
  let h b := (d b).region_cover w.2
  let i b := (h b).choose
  let v : commonRegion d i := ⟨w.2, mem_iInter.mpr fun b => (h b).choose_spec⟩
  let ⟨b, u, hu⟩ := slab_cover (w.1, v)
  ⟨(b,i), u, congrArg (fun z : Circle × commonRegion d i => (z.1,z.2.val)) hu⟩

/-- In either singly punctured presentation each meridional slab lies in a
specific retained patch. No entire longitude is put in a ball (F 2770–2772). -/
def slabInRegion (b : Bool) (j : Bool × (Bool → Part)) :
    C(I × (commonRegion d j.2), (ContinuousMap.snd : C(Circle × Q, Q)) ⁻¹'
      (d b).region (j.2 b)) :=
  ⟨fun u => ⟨meridianLeg d j u, mem_iInter.mp u.2.property b⟩,
    (meridianLeg d j).continuous.subtype_mk _⟩

/-- Read all the longitudinal pieces directly in the original punctured
chart using their geometric positions (F 427–438, 2770–2772). -/
def cutMeridians (b : Bool) :
    patchFamilies T ((d b).chartLeg (ContinuousMap.snd : C(Circle × Q, Q))) ⟶
      patchFamilies T (meridianLeg d) :=
  refineFamily T _ _ (fun j => j.2 b) (slabInRegion d b) (fun _ _ => rfl)

/-- Filling the meridional pieces reconstructs the singly punctured
reading with the entire annulus, including any strands that cross both
meridians (F 427–438, 2712–2717, 2770–2772). -/
theorem cutMeridians_sew (b : Bool) :
    cutMeridians d T b ≫ (familySewing T _ (meridianCover d)).hom =
      (fillLast (ContinuousMap.snd : C(Circle × Q, Q)) d T b).hom :=
  refineFamily_sew T _ ((d b).chartCover ContinuousMap.snd) (meridianLeg d) (fun j => j.2 b)
    (slabInRegion d b) (fun _ _ => rfl) (meridianCover d)

end Longitudinal

end ExoticS4.PageDisk
