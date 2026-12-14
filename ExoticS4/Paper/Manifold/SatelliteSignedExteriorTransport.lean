import ExoticS4.Paper.Manifold.SatelliteSignedCapPresentation

/-!
# Based loops in the link constituent of the signed satellite exterior

Given the two cap slope words, the signed exterior equivalence sends a compact
link loop based along a path from the crossing boundary to the link inclusion
of its cap-based image (X, lines 953–961 and 1034–1039).
-/

open TauCeti

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open FourPlat

noncomputable section

/-- The satellite amalgam for the compact crossing meridian sign
(X, lines 953–961 and 1009–1027). -/
abbrev SignedSatelliteKnotGroup (p : ℕ) :=
  GroupOf (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
    (companionMeridian p) (companionLongitude p)

/-- The homomorphism from the link group into the signed satellite amalgam
(X, lines 953–961 and 1009–1027). -/
abbrev signedSatelliteLinkHom (p : ℕ) : LinkGroup →* SignedSatelliteKnotGroup p :=
  link (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
    (companionMeridian p) (companionLongitude p)

private abbrev crossingBase := FourPlat.boundaryMap 1 (1, 1)

variable (p : ℕ) (hp : Odd p)

private theorem fromLink_crossingBase :
    fromLink p hp crossingBase = (exteriorTorusCover p hp).base := by
  change fromLink p hp (boundaryMap 1 (1, 1)) = _
  rw [← linkBoundaryBase_eq]
  exact (exteriorTorusCover_collar_zero p hp (1, 1)).symm

/-- The image in the satellite exterior of a path from the compact crossing
boundary basepoint, based at the torus cover basepoint (X, lines 953–961). -/
def signedFromLinkAccess {y : FourPlat.Exterior} (a : Path crossingBase y) :
    Path (exteriorTorusCover p hp).base (fromLink p hp y) :=
  (a.map (fromLink p hp).hom.continuous).cast (fromLink_crossingBase p hp).symm rfl

private theorem mapConjPathAtSource {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} {x' : Y} (hx : f x = x') (a : Path x y) (m : Path y y) :
    PathGroup.conjPath ((a.map f.continuous).cast hx.symm rfl)
        (pathClass (m.map f.continuous)) =
      PathGroup.mapOfEq f hx (PathGroup.conjPath a (pathClass m)) := by
  subst x'
  simp only [Path.cast_rfl_rfl, PathGroup.conjPath_pathClass, PathGroup.mapOfEq_pathClass,
    Path.map_trans, Path.map_symm]

private theorem ordinaryMapOfEq_pathClass {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X} {y : Y}
    (h : f x = y) (a : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (.mk a)) =
      FundamentalGroup.fromPath (.mk ((a.map f.continuous).cast h.symm h.symm)) := by
  subst y
  rw [FundamentalGroup.mapOfEq_rfl, TauCeti.FundamentalGroup.map_fromPath, Path.cast_rfl_rfl]

private theorem fromLink_class (a : Path crossingBase crossingBase) :
    pathGroupEquiv (PathGroup.mapOfEq (fromLink p hp).hom (fromLink_crossingBase p hp)
      (pathClass a)) = (exteriorTorusCover p hp).fromLink (linkCoverEquiv p hp
        (FundamentalGroup.fromPath (.mk
          (a.symm.cast linkBoundaryBase_eq linkBoundaryBase_eq)))) := by
  rw [PathGroup.mapOfEq_pathClass, pathGroupEquiv_pathClass]
  change FundamentalGroup.fromPath (.mk
    (((a.map (fromLink p hp).hom.continuous).cast
      (fromLink_crossingBase p hp).symm
      (fromLink_crossingBase p hp).symm).symm)) =
    FundamentalGroup.map (ContinuousMap.subtypeVal _) _ (FundamentalGroup.mapOfEq
      (exteriorTorusCoverLinkEquiv p hp).toFun (linkBoundaryBase_in_cover p hp)
        (FundamentalGroup.fromPath (.mk (a.symm.cast linkBoundaryBase_eq linkBoundaryBase_eq))))
  rw [ordinaryMapOfEq_pathClass, TauCeti.FundamentalGroup.map_fromPath]
  rfl

variable (e : PathGroup LinkComplement capTwistBase ≃* LinkGroup)
  (hm : e capCrossingMeridian = LinkGroup.mJ⁻¹)
  (hl : e (PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel)) =
    LinkGroup.lJ)

/-- Given the two cap slope words, the signed exterior equivalence sends a loop
transported along a compact link path to its cap-based image under the link
inclusion. The two changes of multiplication order cancel
(X, lines 953–961 and 1034–1039). -/
theorem signedCapGroupEquiv_fromLink_conjPath {y : FourPlat.Exterior}
    (a : Path crossingBase y) (m : Path y y) :
    signedCapGroupEquiv p hp e hm hl
      (pathGroupEquiv (PathGroup.conjPath (signedFromLinkAccess p hp a)
        (pathClass (m.map (fromLink p hp).hom.continuous)))) =
      signedSatelliteLinkHom p (e (PathGroup.conjPath signedCapBasepointPath
        (PathGroup.conjPath (a.map exteriorInComplement.continuous)
          (pathClass (m.map exteriorInComplement.continuous))))) := by
  let A := (a.trans m).trans a.symm
  have ha : PathGroup.conjPath (signedFromLinkAccess p hp a)
        (pathClass (m.map (fromLink p hp).hom.continuous)) =
      PathGroup.mapOfEq (fromLink p hp).hom (fromLink_crossingBase p hp) (pathClass A) := by
    rw [show pathClass A = PathGroup.conjPath a (pathClass m) from
      (PathGroup.conjPath_pathClass a m).symm]
    exact mapConjPathAtSource (fromLink p hp).hom (fromLink_crossingBase p hp) a m
  rw [ha, fromLink_class, signedCapGroupEquiv_link, capLinkCoverEquiv_fromPath,
    capExteriorRead_path, ← Path.map_symm, pathClass_symm]
  simp only [map_inv, inv_inv]
  have hA : pathClass (A.map exteriorInComplement.continuous) =
      PathGroup.conjPath (a.map exteriorInComplement.continuous)
        (pathClass (m.map exteriorInComplement.continuous)) := by
    rw [← PathGroup.map_pathClass, show pathClass A = PathGroup.conjPath a (pathClass m) from
      (PathGroup.conjPath_pathClass a m).symm, PathGroup.map_conjPath, PathGroup.map_pathClass]
  rw [hA]

end

end ExoticS4.KnotBar.Satellite.MarkedSatellite
