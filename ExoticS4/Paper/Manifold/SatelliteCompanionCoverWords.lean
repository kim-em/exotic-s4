import ExoticS4.Paper.Manifold.CompanionOrientedPeripheralWords
import ExoticS4.Paper.Manifold.SatelliteCompanionCoverMarking

/-!
# The oriented words of the companion constituent in the satellite cover

The marked compact exterior includes into the actual knot complement.
Its common attaching coordinates are the preferred longitude followed
by the positive meridian. The companion word comparison therefore gives
both marked images required by satellite van Kampen.
-/

open TauCeti Set Topology FundamentalGroup Multiplicative
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open CompanionGeometricPresentation

variable (p : ℕ) (hp : Odd p)

private abbrev T := companionTube (companionKnot p hp)

private abbrev x := CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp)
private abbrev f := companionExteriorHomotopyEquiv p hp

private abbrev classOf {X : Type*} [TopologicalSpace X] {y : X} (q : Path y y) :
    FundamentalGroup X y := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)

private theorem imageBase : f p hp (companionBoundaryBase p hp) = x p hp := by
  change f p hp (companionBoundaryBase p hp) =
    CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp)
  rw [CompanionTubeLocal.localBase_in_coreComplement]
  apply Subtype.ext
  change ((T p hp).markedCompanionBoundary (1,1) : CompanionSphere) =
    ((T p hp).torusInComplement (1,1) : CompanionSphere)
  rw [(T p hp).markedCompanionBoundary_longitude]
  rfl

private theorem mapOfEq_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {y : X} {z : Y} (h : e y = z) :
    Function.Bijective (FundamentalGroup.mapOfEq e.toFun h) := by
  subst z
  rw [FundamentalGroup.mapOfEq_rfl]
  exact e.fundamentalGroup_map_bijective y

private def compactToCore : FundamentalGroup (Companion p hp) (companionBoundaryBase p hp) ≃*
    FundamentalGroup (CompanionComplement p hp) (x p hp) :=
  MulEquiv.ofBijective _ (mapOfEq_bijective (f p hp) (imageBase p hp))

private theorem mapOfEq_classOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X,Y)) {y : X} {z : Y} (h : g y = z) (q : Path y y) :
    FundamentalGroup.mapOfEq g h (classOf q) =
      classOf ((q.map g.continuous).cast h.symm h.symm) := by
  subst z
  rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_fromPath, Path.cast_rfl_rfl]

private theorem torusCurve_meridian (t : I) : torusCurve 0 1 t = (1, Circle.expLoop t) := by
  simp [Circle.expLoop_apply]

private theorem torusCurve_longitude (t : I) : torusCurve 1 0 t = (Circle.expLoop t, 1) := by
  simp [Circle.expLoop_apply]

private theorem compactToCore_meridian :
    compactToCore p hp (classOf (companionBoundarySlope p hp 0 1)) = selectedMeridianClass p hp := by
  change FundamentalGroup.mapOfEq (f p hp).toFun (imageBase p hp)
    (classOf (companionBoundarySlope p hp 0 1)) = _
  rw [mapOfEq_classOf, selectedMeridianClass, FundamentalGroup.map_fromPath]
  apply congrArg classOf
  apply Path.ext
  funext t
  apply Subtype.ext
  change ((T p hp).markedCompanionBoundary (torusCurve 0 1 t) : CompanionSphere) =
    (CompanionTubeLocal.localMeridian p hp t : CompanionSphere)
  rw [torusCurve_meridian, (T p hp).markedCompanionBoundary_longitude,
    CompanionTubeLocal.localMeridian_coe]
  rfl

private theorem compactToCore_longitude :
    compactToCore p hp (classOf (companionBoundarySlope p hp 1 0)) = selectedLongitudeClass p hp := by
  change FundamentalGroup.mapOfEq (f p hp).toFun (imageBase p hp)
    (classOf (companionBoundarySlope p hp 1 0)) = _
  rw [mapOfEq_classOf, selectedLongitudeClass]
  apply congrArg classOf
  apply Path.ext
  funext t
  apply Subtype.ext
  change ((T p hp).markedCompanionBoundary (torusCurve 1 0 t) : CompanionSphere) =
    ((T p hp).torusInComplement (torusCurve (-(T p hp).peripheralFramingNumber) 1 t) : CompanionSphere)
  rw [torusCurve_longitude, (T p hp).markedCompanionBoundary_meridian]
  change ((T p hp).collaredTube_isNeighborhood.exteriorFrontierHomeomorph
      ((Circle.expLoop t) ^ (-(T p hp).peripheralFramingNumber), Circle.expLoop t) :
        CompanionSphere) =
    ((T p hp).collaredTube_isNeighborhood.exteriorFrontierHomeomorph
      (torusCurve (-(T p hp).peripheralFramingNumber) 1 t) : CompanionSphere)
  apply congrArg (fun q ↦ ((T p hp).collaredTube_isNeighborhood.exteriorFrontierHomeomorph q : CompanionSphere))
  rw [torusCurve_apply, Circle.expLoop_apply, ← Circle.exp_zsmul]
  apply Prod.ext
  · apply congrArg Circle.exp
    simp only [zsmul_eq_mul]
    ring
  · simp

/-- The actual thickened companion region has the marked based torus-knot presentation,
with the two actual overlap generators reading the preferred longitude and positive meridian
in the order of the common link-side coordinates. -/
theorem exists_companionCover_words :
    let S := exteriorTorusCover p hp
    ∃ read : FundamentalGroup S.companionRegion S.companionBase ≃* TorusKnotGroup p,
      read (S.intoCompanion (S.basis.symm (ofAdd 1, 1))) = companionLongitude p ∧
        read (S.intoCompanion (S.basis.symm (1, ofAdd 1))) = companionMeridian p := by
  obtain ⟨a, hm, hl⟩ := exists_selectedOrientedPeripheral_words p hp
  let read := (fundamentalGroupMulEquivOfPath a).symm.trans (groupEquiv p hp)
  let e := companionCoverEquiv p hp
  let g := compactToCore p hp
  refine ⟨e.symm.trans (g.trans read), ?_, ?_⟩
  · have he := intoCompanion_basis_symm p hp 1 0
    rw [ofAdd_zero] at he
    rw [he]
    change read (g (e.symm (e (classOf (companionBoundarySlope p hp 1 0))))) = _
    rw [MulEquiv.symm_apply_apply, compactToCore_longitude]
    exact hl
  · have he := intoCompanion_basis_symm p hp 0 1
    rw [ofAdd_zero] at he
    rw [he]
    change read (g (e.symm (e (classOf (companionBoundarySlope p hp 0 1))))) = _
    rw [MulEquiv.symm_apply_apply, compactToCore_meridian]
    exact hm

end ExoticS4.KnotBar.Satellite.MarkedSatellite
