import ExoticS4.Paper.Manifold.SatelliteCompanionCoverMarking
import ExoticS4.Paper.Manifold.SatelliteCompanionCoverWords
import ExoticS4.Paper.Manifold.SatelliteLinkPeripheralInversion

/-!
# Cap-based slope marking for the compact satellite cover

A spherical cap-based presentation gives a based presentation for the link region
of the native torus cover. Both slope images are evaluated through a single path
to the compact boundary basepoint (X, lines 953–961 and 1034–1039).
-/

open TauCeti Multiplicative

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

private def transportFundamentalGroup {X : Type*} [TopologicalSpace X] {x y : X}
    (h : x = y) : FundamentalGroup X x ≃* FundamentalGroup X y := by
  subst y
  exact MulEquiv.refl _

private theorem transportFundamentalGroup_fromPath {X : Type*} [TopologicalSpace X]
    {x y : X} (h : x = y) (a : Path x x) :
    transportFundamentalGroup h (FundamentalGroup.fromPath (.mk a)) =
      FundamentalGroup.fromPath (.mk (a.cast h.symm h.symm)) := by
  subst y
  rw [Path.cast_rfl_rfl]
  rfl

private theorem transportFundamentalGroup_fromPath_cast {X : Type*} [TopologicalSpace X]
    {x y : X} (h : x = y) (a : Path y y) :
    transportFundamentalGroup h (FundamentalGroup.fromPath (.mk (a.cast h h))) =
      FundamentalGroup.fromPath (.mk a) := by
  subst y
  rw [Path.cast_rfl_rfl]
  rfl

variable (p : ℕ) (hp : Odd p)

private abbrev S := exteriorTorusCover p hp

variable (e : PathGroup FourPlat.LinkComplement FourPlat.capTwistBase ≃* LinkGroup)
  (q : Path FourPlat.capTwistBase (FourPlat.exteriorInComplement (FourPlat.boundaryMap 1 (1, 1))))

/-- Given a cap-based presentation `e` and a path `q` to the compact boundary basepoint,
transport the presentation to the link region of the torus cover
(X, lines 953–961 and 1028–1039). -/
def capLinkCoverEquiv :
    FundamentalGroup (S p hp).linkRegion (S p hp).linkBase ≃* LinkGroup :=
  (linkCoverEquiv p hp).symm.trans <| (transportFundamentalGroup linkBoundaryBase_eq).trans <|
    (FourPlat.capExteriorRead q).trans e

/-- Given a cap-based presentation `e` and a path `q` to the compact boundary basepoint, a
compact boundary-based loop is evaluated at the cap after its exact basepoint cast into the
covered link region (X, lines 953–961 and 1034–1039). -/
theorem capLinkCoverEquiv_fromPath
    (a : Path (FourPlat.boundaryMap 1 (1, 1)) (FourPlat.boundaryMap 1 (1, 1))) :
    capLinkCoverEquiv p hp e q (linkCoverEquiv p hp
      (FundamentalGroup.fromPath (.mk (a.cast linkBoundaryBase_eq linkBoundaryBase_eq)))) =
      e (FourPlat.capExteriorRead q (FundamentalGroup.fromPath (.mk a))) := by
  change e (FourPlat.capExteriorRead q (transportFundamentalGroup linkBoundaryBase_eq
    ((linkCoverEquiv p hp).symm (linkCoverEquiv p hp
      (FundamentalGroup.fromPath (.mk (a.cast linkBoundaryBase_eq linkBoundaryBase_eq))))))) = _
  rw [MulEquiv.symm_apply_apply, transportFundamentalGroup_fromPath_cast]

/-- The compact positive meridian loop at the attaching point used by `FourPlat.capExteriorRead`
(X, lines 953–961). -/
def capLinkBoundaryMeridian :
    Path (FourPlat.boundaryMap 1 (1, 1)) (FourPlat.boundaryMap 1 (1, 1)) :=
  (linkBoundarySlope 1 0).cast linkBoundaryBase_eq.symm linkBoundaryBase_eq.symm

/-- The positive meridian is also the first coordinate circle of the original tube
parametrization (X, lines 953–961). -/
theorem capLinkBoundaryMeridian_eq :
    capLinkBoundaryMeridian = (torusCurve 1 0).map (FourPlat.boundaryMap 1).continuous := by
  apply Path.ext
  funext t
  change FourPlat.boundaryMap 1 (FourPlat.crossingCoordinates (torusCurve 1 0 t)) = _
  apply congrArg (FourPlat.boundaryMap 1)
  simp [FourPlat.crossingCoordinates, torusCurve_apply]

/-- Given a cap-based presentation `e` and a basepoint path `q`, the first positive overlap
generator has the compact meridian word transported along `q` (X, lines 953–961). -/
theorem capLinkCoverEquiv_meridian :
    capLinkCoverEquiv p hp e q ((S p hp).intoLink ((S p hp).basis.symm (ofAdd 1, 1))) =
      e (FourPlat.capExteriorRead q (FundamentalGroup.fromPath (.mk capLinkBoundaryMeridian))) := by
  have h := intoLink_basis_symm p hp 1 0
  rw [ofAdd_zero] at h
  rw [h]
  change e (FourPlat.capExteriorRead q (transportFundamentalGroup linkBoundaryBase_eq
    ((linkCoverEquiv p hp).symm (linkCoverEquiv p hp
      (FundamentalGroup.fromPath (.mk (linkBoundarySlope 1 0))))))) = _
  rw [MulEquiv.symm_apply_apply, transportFundamentalGroup_fromPath]
  rfl

/-- Given a cap-based presentation `e` and a basepoint path `q`, the second positive overlap
generator has the framing-corrected compact longitude word transported along `q`
(X, lines 953–961 and 1034–1039). -/
theorem capLinkCoverEquiv_longitude :
    capLinkCoverEquiv p hp e q ((S p hp).intoLink ((S p hp).basis.symm (1, ofAdd 1))) =
      e (FourPlat.capExteriorRead q (FundamentalGroup.fromPath (.mk
        FourPlat.exteriorCrossingLongitude))) := by
  have h := intoLink_basis_symm p hp 0 1
  rw [ofAdd_zero] at h
  rw [h]
  change e (FourPlat.capExteriorRead q (transportFundamentalGroup linkBoundaryBase_eq
    ((linkCoverEquiv p hp).symm (linkCoverEquiv p hp
      (FundamentalGroup.fromPath (.mk (linkBoundarySlope 0 1))))))) = _
  rw [MulEquiv.symm_apply_apply, linkBoundarySlope_longitude,
    transportFundamentalGroup_fromPath_cast]

/-- Given a cap-based presentation `e`, a basepoint path `q`, and the two inverse
crossing-circle slope words along `q`, construct the positive peripheral marking using the
companion slope comparison (X, lines 953–961). -/
def peripheralMarkingOfInverseCapSlopes
    (hm : e (FourPlat.capExteriorRead q (FundamentalGroup.fromPath (.mk capLinkBoundaryMeridian))) =
      LinkGroup.mJ⁻¹)
    (hl : e (FourPlat.capExteriorRead q
      (FundamentalGroup.fromPath (.mk FourPlat.exteriorCrossingLongitude))) = LinkGroup.lJ⁻¹) :
    PeripheralMarking (S p hp) p :=
  let hc := exists_companionCover_words p hp
  PeripheralMarking.ofInverseLinkSlopes (capLinkCoverEquiv p hp e q) hc.choose
    ((capLinkCoverEquiv_meridian p hp e q).trans hm)
    ((capLinkCoverEquiv_longitude p hp e q).trans hl) hc.choose_spec.1 hc.choose_spec.2

end ExoticS4.KnotBar.Satellite.MarkedSatellite
