import ExoticS4.Paper.Manifold.SatelliteKnotBarAssembly
import ExoticS4.Paper.Manifold.SatelliteLinkPeripheralInversion

/-!
# Changing the access path for the compact-bar meridian

The path from the satellite torus cover basepoint to the bar attaching annulus can be
chosen to send the geometric meridian to the presentation meridian exactly if its
initial image is conjugate to that meridian (X, lines 857–898, 956–961, 1034–1039).
-/

open TauCeti
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite

noncomputable section

variable {p : ℕ} {hp : Odd p} {t : I}
  (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
  (γ₀ : Path (MarkedSatellite.exteriorTorusCover p hp).base
    (MarkedSatellite.meridionalAnnulus p hp (1, t)))

/-- Prepending a loop to the attaching-annulus access path conjugates the original image by
the image of that loop at the torus cover basepoint (X, lines 857–898 and 956–961). -/
theorem exteriorPathEquiv_prepend
    (τ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.exteriorTorusCover p hp).base)
    (g : PathGroup (MarkedSatellite.Exterior p hp)
      (MarkedSatellite.meridionalAnnulus p hp (1, t))) :
    let a := (pathGroupEquiv.trans M.groupEquiv) (pathClass τ)
    exteriorPathEquiv p hp t M (τ.trans γ₀) g = a * exteriorPathEquiv p hp t M γ₀ g * a⁻¹ := by
  let e := pathGroupEquiv.trans M.groupEquiv
  change e (PathGroup.conjPath (τ.trans γ₀) g) =
    e (pathClass τ) * e (PathGroup.conjPath γ₀ g) * (e (pathClass τ))⁻¹
  rw [PathGroup.conjPath_trans, PathGroup.conjPath_loop_apply, map_mul, map_mul, map_inv]

/-- Lift a conjugator to a loop at the torus cover basepoint and prepend that loop to the
initial access path to obtain the exact attaching-meridian image (X, lines 857–898, 956–961). -/
theorem exists_meridianCalibration_prepend (a : SatelliteKnotGroup p)
    (ha : a * exteriorPathEquiv p hp t M γ₀ (MarkedSatellite.compactBarMeridian p hp t) * a⁻¹ =
      satelliteMeridian p) :
    ∃ τ : Path (MarkedSatellite.exteriorTorusCover p hp).base
        (MarkedSatellite.exteriorTorusCover p hp).base,
      (pathGroupEquiv.trans M.groupEquiv) (pathClass τ) = a ∧
        exteriorPathEquiv p hp t M (τ.trans γ₀) (MarkedSatellite.compactBarMeridian p hp t) =
          satelliteMeridian p := by
  let e := pathGroupEquiv.trans M.groupEquiv
  obtain ⟨τ, hτ⟩ := pathClass_surjective (MarkedSatellite.exteriorTorusCover p hp).base (e.symm a)
  have he : e (pathClass τ) = a := by rw [hτ, MulEquiv.apply_symm_apply]
  refine ⟨τ, he, ?_⟩
  rw [exteriorPathEquiv_prepend, he]
  exact ha

/-- The meridian hypothesis of `satelliteBarPresentationEquiv` is attainable by a choice of
attaching-annulus access path exactly when the initial image is conjugate to the presentation
meridian (X, lines 857–898 and 956–961). -/
theorem exists_meridianCalibration_iff :
    (∃ γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
        (MarkedSatellite.meridionalAnnulus p hp (1, t)),
      exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
        satelliteMeridian p) ↔
      IsConj (exteriorPathEquiv p hp t M γ₀ (MarkedSatellite.compactBarMeridian p hp t))
        (satelliteMeridian p) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    let τ := γ.trans γ₀.symm
    refine ⟨(pathGroupEquiv.trans M.groupEquiv) (pathClass τ), ?_⟩
    rw [← exteriorPathEquiv_prepend M γ₀ τ]
    unfold exteriorPathEquiv
    change (pathGroupEquiv.trans M.groupEquiv)
      (PathGroup.conjPath ((γ.trans γ₀.symm).trans γ₀)
        (MarkedSatellite.compactBarMeridian p hp t)) = satelliteMeridian p
    rw [PathGroup.conjPath_trans, PathGroup.conjPath_trans, PathGroup.conjPath_symm,
      MulEquiv.symm_apply_apply]
    exact hγ
  · rintro ⟨a, ha⟩
    obtain ⟨τ, _, hτ⟩ := exists_meridianCalibration_prepend M γ₀ a ha
    exact ⟨τ.trans γ₀, hτ⟩

/-- After peripheral inversion the first top-cap meridian represents the satellite meridian
conjugated by the image of the twist word followed by the crossing-circle meridian
(X, lines 956–961 and 1034–1039). -/
theorem satelliteLinkHom_peripheralInversion_u (p : ℕ) :
    satelliteLinkHom p (LinkGroup.peripheralInversion LinkGroup.u) =
      satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ) * satelliteMeridian p *
        (satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ))⁻¹ := by
  change satelliteLinkHom p (LinkGroup.peripheralInversion LinkGroup.u) =
    satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ) * satelliteLinkHom p LinkGroup.u *
      (satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ))⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [LinkGroup.peripheralInversion_u, ← LinkGroup.conj_mJ_u]
  group

/-- The inverted presentation sends the preferred longitude to its conjugate by the same
element as the meridian (X, lines 954–961 and 1034–1039). -/
theorem satelliteLinkHom_peripheralInversion_lD (p : ℕ) :
    satelliteLinkHom p (LinkGroup.peripheralInversion LinkGroup.lD) =
      satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ) * satelliteLongitude p *
        (satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ))⁻¹ := by
  change satelliteLinkHom p (LinkGroup.peripheralInversion LinkGroup.lD) =
    satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ) * satelliteLinkHom p LinkGroup.lD *
      (satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ))⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  simp only [LinkGroup.lD, map_mul, map_inv, LinkGroup.peripheralInversion_c,
    LinkGroup.peripheralInversion_mJ, inv_inv]
  group

/-- If the initial meridian image is the link inclusion of the inverted first top-cap
meridian, the inverse of the image of `c * mJ` gives a loop that calibrates the new
access path (X, lines 857–898, 956–961, 1034–1039). -/
theorem exists_meridianCalibration_of_peripheralInversion_u
    (hword : exteriorPathEquiv p hp t M γ₀ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteLinkHom p (LinkGroup.c * LinkGroup.v * LinkGroup.c⁻¹)) :
    ∃ τ : Path (MarkedSatellite.exteriorTorusCover p hp).base
        (MarkedSatellite.exteriorTorusCover p hp).base,
      (pathGroupEquiv.trans M.groupEquiv) (pathClass τ) =
        (satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ))⁻¹ ∧
      exteriorPathEquiv p hp t M (τ.trans γ₀) (MarkedSatellite.compactBarMeridian p hp t) =
        satelliteMeridian p := by
  apply exists_meridianCalibration_prepend M γ₀
  rw [hword, ← LinkGroup.peripheralInversion_u, satelliteLinkHom_peripheralInversion_u]
  group

/-- One loop prepended to the initial access path restores both peripheral classes
of the surviving component. With `compactBarLongitude p hp` at height zero this gives
the two calibrations of `satelliteBarPresentationEquiv_barExternalClass`
(X, lines 857–898, 954–961 and 1034–1039). -/
theorem exists_peripheralCalibration_of_peripheralInversion
    (longitudeClass : PathGroup (MarkedSatellite.Exterior p hp)
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmword : exteriorPathEquiv p hp t M γ₀ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteLinkHom p (LinkGroup.peripheralInversion LinkGroup.mD))
    (hlword : exteriorPathEquiv p hp t M γ₀ longitudeClass =
      satelliteLinkHom p (LinkGroup.peripheralInversion LinkGroup.lD)) :
    ∃ τ : Path (MarkedSatellite.exteriorTorusCover p hp).base
        (MarkedSatellite.exteriorTorusCover p hp).base,
      (pathGroupEquiv.trans M.groupEquiv) (pathClass τ) =
        (satelliteLinkHom p (LinkGroup.c * LinkGroup.mJ))⁻¹ ∧
      exteriorPathEquiv p hp t M (τ.trans γ₀) (MarkedSatellite.compactBarMeridian p hp t) =
        satelliteMeridian p ∧
      exteriorPathEquiv p hp t M (τ.trans γ₀) longitudeClass = satelliteLongitude p := by
  have hm : exteriorPathEquiv p hp t M γ₀ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteLinkHom p (LinkGroup.c * LinkGroup.v * LinkGroup.c⁻¹) := by
    simpa only [LinkGroup.mD, LinkGroup.peripheralInversion_u] using hmword
  obtain ⟨τ, hτ, hmer⟩ := exists_meridianCalibration_of_peripheralInversion_u M γ₀ hm
  refine ⟨τ, hτ, hmer, ?_⟩
  rw [exteriorPathEquiv_prepend, hτ, hlword, satelliteLinkHom_peripheralInversion_lD]
  group

end

end ExoticS4.KnotBar.Satellite
