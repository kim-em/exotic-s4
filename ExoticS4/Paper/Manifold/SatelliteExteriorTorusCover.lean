import ExoticS4.Paper.Manifold.ClosedPatchRetraction
import ExoticS4.Paper.Manifold.SatelliteCompanionSeam
import ExoticS4.Paper.Manifold.SatelliteExteriorConnected
import ExoticS4.Paper.Manifold.SatelliteVanKampen

/-!
# The actual marked torus cover of the compact satellite exterior

The signed crossing collar is the common open part of the thickened link and
companion pieces. It retracts to the actual attaching torus, fixing that torus
pointwise. The two native exterior inclusions into the thickened pieces are
homotopy equivalences (X l.947–961).
-/

open Set Topology TauCeti
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

noncomputable section

open CompanionSeam

variable (p : ℕ) (hp : Odd p)

private abbrev Torus := Circle × Circle
private abbrev Signed := Ioo (-1 : ℝ) 1

private def zeroDepth : Signed := ⟨0, by norm_num⟩

/-- The zero-depth slice is the actual link-side attaching map in preferred coordinates. -/
private theorem crossingPatch_zero (q : Torus) :
    exteriorChart p hp (q,zeroDepth) = fromLink p hp (FourPlat.crossingBoundary q) := by
  have h := exteriorChart_link p hp (q, ⟨0, by norm_num⟩)
  have he : IsCollar.signedInl (q, ⟨0, by norm_num⟩) = (q,zeroDepth) := rfl
  rw [he] at h
  exact h.trans (congrArg (fromLink p hp) (isCollar_linkHalf.apply_zero q))

/-- The signed crossing collar as an open subset of the actual satellite exterior. -/
def crossingPatch : Set (Exterior p hp) := range (exteriorChart p hp)

private theorem crossingPatch_open : IsOpen (crossingPatch p hp) :=
  (exteriorChart_isOpenEmbedding p hp).isOpen_range

private def patchEquiv : (Torus × Signed) ≃ₜ ↥(crossingPatch p hp) :=
  (exteriorChart_isOpenEmbedding p hp).isEmbedding.toHomeomorph

private theorem mem_crossing_intersection_iff (z : Exterior p hp) :
    z ∈ range (fromLink p hp) ∩ range (fromCompanion p hp) ↔
      ∃ q : Torus, exteriorChart p hp (q,zeroDepth) = z := by
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    obtain ⟨q,hq,-⟩ := (identify_iff p hp x y).mp (hx.trans hy.symm)
    exact ⟨q,(crossingPatch_zero p hp q).trans ((congrArg (fromLink p hp) hq).trans hx)⟩
  · rintro ⟨q,rfl⟩
    rw [crossingPatch_zero]
    exact ⟨mem_range_self _, ⟨companionBoundary p hp q, (identify p hp q).symm⟩⟩

private theorem crossing_intersection_in_patch :
    range (fromLink p hp) ∩ range (fromCompanion p hp) ⊆ crossingPatch p hp := by
  intro z hz
  obtain ⟨q,hq⟩ := (mem_crossing_intersection_iff p hp z).mp hz
  exact ⟨(q,zeroDepth),hq⟩

private theorem scaledDepth_mem (t : I) (s : Signed) : (1 - (t : ℝ)) * (s : ℝ) ∈ Signed := by
  have h := (convex_Ioo (-1 : ℝ) 1) s.property zeroDepth.property
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  simpa only [smul_eq_mul, mul_zero, add_zero, zeroDepth] using h

private def signedTrack : C(I × (Torus × Signed), Torus × Signed) :=
  ⟨fun q ↦ (q.2.1, ⟨(1 - (q.1 : ℝ)) * (q.2.2 : ℝ), scaledDepth_mem q.1 q.2.2⟩),
    (continuous_fst.comp continuous_snd).prodMk ((by fun_prop :
      Continuous (fun q : I × (Torus × Signed) ↦ (1 - (q.1 : ℝ)) * (q.2.2 : ℝ))).subtype_mk _)⟩

private def crossingTrack : C(I × ↥(crossingPatch p hp), ↥(crossingPatch p hp)) :=
  (patchEquiv p hp).toContinuousMap.comp
    (signedTrack.comp ((Homeomorph.refl I).prodCongr (patchEquiv p hp).symm).toContinuousMap)

private theorem crossingTrack_zero (x : ↥(crossingPatch p hp)) : crossingTrack p hp (0,x) = x := by
  let e := patchEquiv p hp
  change e (signedTrack (0,e.symm x)) = x
  have h : signedTrack (0,e.symm x) = e.symm x := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (1 - (0 : ℝ)) * ((e.symm x).2 : ℝ) = _
    ring
  rw [h, Homeomorph.apply_symm_apply]

private theorem crossingTrack_one (x : ↥(crossingPatch p hp)) :
    (crossingTrack p hp (1,x)).val ∈ range (fromLink p hp) ∩ range (fromCompanion p hp) := by
  let e := patchEquiv p hp
  apply (mem_crossing_intersection_iff p hp _).mpr
  refine ⟨(e.symm x).1, ?_⟩
  change exteriorChart p hp ((e.symm x).1,zeroDepth) = exteriorChart p hp (signedTrack (1,e.symm x))
  apply congrArg (exteriorChart p hp)
  refine Prod.ext rfl (Subtype.ext ?_)
  change (0 : ℝ) = (1 - 1) * ((e.symm x).2 : ℝ)
  ring

private theorem crossingTrack_fixed (t : I) (x : ↥(crossingPatch p hp))
    (h : x.val ∈ range (fromLink p hp) ∩ range (fromCompanion p hp)) :
    crossingTrack p hp (t,x) = x := by
  let e := patchEquiv p hp
  obtain ⟨q,hq⟩ := (mem_crossing_intersection_iff p hp x.val).mp h
  have hx : e (q,zeroDepth) = x := Subtype.ext hq
  change e (signedTrack (t,e.symm x)) = x
  rw [← hx, Homeomorph.symm_apply_apply]
  apply congrArg e
  refine Prod.ext rfl (Subtype.ext ?_)
  change (1 - (t : ℝ)) * 0 = 0
  exact mul_zero _

private abbrev linkOpen := ClosedPatches.neighborhood (range (fromCompanion p hp)) (crossingPatch p hp)
private abbrev companionOpen := ClosedPatches.neighborhood (range (fromLink p hp)) (crossingPatch p hp)

private def linkOpenEquiv : ContinuousMap.HomotopyEquiv FourPlat.Exterior ↥(linkOpen p hp) :=
  (fromLink_closed p hp).isEmbedding.toHomeomorph.toHomotopyEquiv.trans
    (ClosedPatches.inclusionHomotopyEquiv (fromLink_closed p hp).isClosed_range
      (fromCompanion_closed p hp).isClosed_range (covers p hp) (crossing_intersection_in_patch p hp)
      (crossingTrack p hp) (crossingTrack_zero p hp) (crossingTrack_one p hp) (crossingTrack_fixed p hp))

private def companionOpenEquiv : ContinuousMap.HomotopyEquiv (Companion p hp) ↥(companionOpen p hp) :=
  (fromCompanion_closed p hp).isEmbedding.toHomeomorph.toHomotopyEquiv.trans
    (ClosedPatches.inclusionHomotopyEquiv (fromCompanion_closed p hp).isClosed_range
      (fromLink_closed p hp).isClosed_range ((union_comm _ _).trans (covers p hp))
      (fun _ hx ↦ crossing_intersection_in_patch p hp ⟨hx.2,hx.1⟩)
      (crossingTrack p hp) (crossingTrack_zero p hp)
      (fun x ↦ ⟨(crossingTrack_one p hp x).2,(crossingTrack_one p hp x).1⟩)
      (fun t x hx ↦ crossingTrack_fixed p hp t x ⟨hx.2,hx.1⟩))

/-- An actual open cover of the compact satellite exterior, with the torus coordinates agreeing
with the prescribed crossing-seam marking. -/
def exteriorTorusCover : Satellite.TorusCover (Exterior p hp) where
  linkRegion := ⟨linkOpen p hp,
    (fromCompanion_closed p hp).isClosed_range.isOpen_compl.union (crossingPatch_open p hp)⟩
  companionRegion := ⟨companionOpen p hp,
    (fromLink_closed p hp).isClosed_range.isOpen_compl.union (crossingPatch_open p hp)⟩
  covers := ClosedPatches.neighborhoods_cover (crossing_intersection_in_patch p hp)
  link_pathConnected := by
    let _ := FourPlat.exterior_pathConnected
    exact isPathConnected_iff_pathConnectedSpace.mpr (linkOpenEquiv p hp).pathConnectedSpace
  companion_pathConnected := by
    let _ := companion_pathConnected p hp
    exact isPathConnected_iff_pathConnectedSpace.mpr (companionOpenEquiv p hp).pathConnectedSpace
  collar := ((Homeomorph.refl Torus).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph).trans
    ((patchEquiv p hp).trans
      (Homeomorph.setCongr (ClosedPatches.neighborhoods_intersection (covers p hp)).symm))

/-- Inclusion of the native link exterior into the link region of the marked cover. -/
def exteriorTorusCoverLinkEquiv :
    ContinuousMap.HomotopyEquiv FourPlat.Exterior (exteriorTorusCover p hp).linkRegion :=
  linkOpenEquiv p hp

/-- Inclusion of the native companion exterior into the companion region of the marked cover. -/
def exteriorTorusCoverCompanionEquiv :
    ContinuousMap.HomotopyEquiv (Companion p hp) (exteriorTorusCover p hp).companionRegion :=
  companionOpenEquiv p hp

theorem exteriorTorusCoverLinkEquiv_apply (q : FourPlat.Exterior) :
    (exteriorTorusCoverLinkEquiv p hp q).val = fromLink p hp q := rfl

theorem exteriorTorusCoverCompanionEquiv_apply (q : Companion p hp) :
    (exteriorTorusCoverCompanionEquiv p hp q).val = fromCompanion p hp q := rfl

theorem exteriorTorusCover_collar_zero (q : Torus) :
    ((exteriorTorusCover p hp).collar (q,0)).val = fromLink p hp (FourPlat.crossingBoundary q) := by
  change exteriorChart p hp (q, orderIsoIooNegOneOne ℝ 0) = _
  rw [show orderIsoIooNegOneOne ℝ (0 : ℝ) = zeroDepth by
    apply Subtype.ext
    simp [orderIsoIooNegOneOne, zeroDepth]]
  exact crossingPatch_zero p hp q

theorem exteriorTorusCover_collar_zero_companion (q : Torus) :
    ((exteriorTorusCover p hp).collar (q,0)).val = fromCompanion p hp (companionBoundary p hp q) :=
  (exteriorTorusCover_collar_zero p hp q).trans (identify p hp q)

end

end ExoticS4.KnotBar.Satellite.MarkedSatellite
