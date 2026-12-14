import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialReparametrization
import ExoticS4.Paper.Manifold.SatelliteRadialInnerRescale

/-!
# Rescaled radial comparison on the compact satellite boundary

Precomposing by the inverse interval rescaling makes the radial parameter
equal to the original polar depth near each inner boundary of the end pants.
The three parametrized cuffs are fixed (X l.652–656, 864–883).
-/

open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli InnerRadialRescale SeparatingSlit DrilledTube CornerRounding StandardMarking
open SmoothRadialModel

/-- Apply the inverse radial rescaling before smoothing each half-annulus
(X l.652–656, 864–883). -/
def innerRadialParameterChange : RadialParameterChange where
  homeomorph := intervalHomeomorph.symm
  zero := Subtype.ext (by
    rw [intervalHomeomorph_symm_eq_mul 0 (by norm_num)]
    norm_num)
  one := intervalHomeomorph_symm_eq_self 1 (by norm_num)

/-- A cut-side coordinate with the same phase and height and the inverse-rescaled
radial parameter (X l.652–656, 864–883). -/
def rescaledPolarPoint (b : Bool) (x : polarSide b) : polarSide b :=
  polarSideWith innerRadialParameterChange b x

/-- The rescaling keeps the original angular coordinate and height
(X l.652–656, 864–883). -/
theorem rescaledPolarPoint_val (b : Bool) (x : polarSide b) :
    (rescaledPolarPoint b x).val =
      ((x.val.1.1, intervalHomeomorph.symm x.val.1.2), x.val.2) :=
  polarSideWith_val innerRadialParameterChange b x

/-- The inverse rescaling fixes every cut-side coordinate of radial parameter
at least one sixth (X l.652–656, 864–883). -/
theorem rescaledPolarPoint_eq_of_ge (b : Bool) (x : polarSide b)
    (hr : 1 / 6 ≤ (x.val.1.2 : ℝ)) :
    rescaledPolarPoint b x = x := by
  apply Subtype.ext
  rw [rescaledPolarPoint_val, intervalHomeomorph_symm_eq_self _ hr]

/-- On the fixed inner band the smooth half-annulus is precomposed by multiplying
the original radial parameter by eight (X l.652–656, 864–883). -/
theorem rescaledPolarPoint_radius_of_le (b : Bool) (x : polarSide b)
    (hr : (x.val.1.2 : ℝ) ≤ 1 / 192) :
    ((rescaledPolarPoint b x).val.1.2 : ℝ) = 8 * (x.val.1.2 : ℝ) := by
  rw [rescaledPolarPoint_val]
  exact intervalHomeomorph_symm_eq_mul _ hr

/-- On the fixed inner band the actual smooth half-annulus gives polar radius
one quarter plus the original parameter (X l.652–656, 864–883). -/
theorem smoothHalfAnnulus_rescaledPolarPoint_of_le (b : Bool) (x : polarSide b)
    (hr : (x.val.1.2 : ℝ) ≤ 1 / 192) :
    (smoothHalfAnnulus b (rescaledPolarPoint b x).val.1).val.val =
      ray b x.val.1.1 (1 / 4 + (x.val.1.2 : ℝ)) := by
  have ht : ((rescaledPolarPoint b x).val.1.2 : ℝ) ≤ 1 / 3 := by
    rw [rescaledPolarPoint_radius_of_le b x hr]
    linarith
  rw [smoothHalfAnnulus_apply_coe,
    RadialCollar.profile_eqOn_of_chi_zero (S := Set.Iic (1 / 3))
      (fun _ hu ↦ cutoff_eq_zero hu) b _ ht,
    rescaledPolarPoint_radius_of_le b x hr]
  congr 1
  ring

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The compact physical radial boundary comparison with the adjusted inner
radial parameter (X l.652–656, 864–883). -/
def radialRescaledPhysicalBoundary (s : I) : boundaryFaces p hp ≃ₜ boundaryFaces p hp :=
  radialPhysicalBoundaryWith innerRadialParameterChange p hp n s

/-- The physical comparison along either original polar placement applies the
inverse rescaling before the original smoothed polar map (X l.652–656, 864–883). -/
theorem radialRescaledPhysicalBoundary_polar (s : I) (b : Bool) (x : polarSide b) :
    radialRescaledPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (polarHomeomorph p hp n b x).val) =
      physicalAmbient p hp n s (smoothPolarHomeomorph p hp n b (rescaledPolarPoint b x)).val :=
  radialPhysicalBoundary_polarWith innerRadialParameterChange p hp n s b x

/-- In the original product coordinates the rescaled compact placement uses
the original angular coordinate, radial distance one quarter plus the parameter,
and the original height on the fixed inner band (X l.652–656, 864–883). -/
theorem radialRescaledPhysicalBoundary_polar_inner
    (s : I) (b : Bool) (x : polarSide b) (hr : (x.val.1.2 : ℝ) ≤ 1 / 192) :
    let y := radialRescaledPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (polarHomeomorph p hp n b x).val)
    let z := (placementHomeomorph p hp n).symm ((physicalAmbient p hp n s).symm y)
    (z.val.1.val, z.val.2) = (ray b x.val.1.1 (1 / 4 + (x.val.1.2 : ℝ)), x.val.2) := by
  dsimp only
  rw [radialRescaledPhysicalBoundary_polar, Homeomorph.symm_apply_apply]
  have h := smoothPolarHomeomorph_placement p hp n b (rescaledPolarPoint b x)
  exact (congrArg (fun v : Pants × I ↦ (v.1.val, v.2)) h).trans
    (Prod.ext (smoothHalfAnnulus_rescaledPolarPoint_of_le b x hr) rfl)

/-- The actual comparison agrees with the unrescaled smoothed polar comparison
at radial parameter at least one sixth (X l.652–656, 864–883). -/
theorem radialRescaledPhysicalBoundary_polar_of_ge
    (s : I) (b : Bool) (x : polarSide b) (hr : 1 / 6 ≤ (x.val.1.2 : ℝ)) :
    radialRescaledPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (polarHomeomorph p hp n b x).val) =
    radialPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (polarHomeomorph p hp n b x).val) := by
  rw [radialRescaledPhysicalBoundary_polar, radialPhysicalBoundary_polar,
    rescaledPolarPoint_eq_of_ge b x hr]

/-- The rescaled radial comparison fixes both self circles and the rounded
external circle with their original parameters (X l.652–656, 864–883). -/
theorem radialRescaledPhysicalBoundary_threeCuffs (s : I) (r : Fin 3) (w : Circle) :
    radialRescaledPhysicalBoundary p hp n s (threeCuffs p hp n s r w) =
      threeCuffs p hp n s r w :=
  radialPhysicalBoundary_threeCuffsWith innerRadialParameterChange p hp n s r w

/-- The standard marked homeomorphism on the physical compact satellite boundary,
with the exact rescaled pants and exterior collar formulas (X l.652–656, 864–883). -/
theorem exists_radialRescaledStandardBoundary :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)), (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ boundaryFaces p hp,
        (∀ (i : Fin 2) (z : planarPants), H (pantsInclusion i z) =
          radialRescaledPhysicalBoundary p hp n s
            ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)) ∧
        (∀ (r : Fin 3) (w : Circle),
          H (markedCuff r w) = threeCuffs p hp n s r (modelCuffPhase p hp n r w)) ∧
        ∀ x : Circle × ℝ, H (cuffInclusion 2 x) =
          radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s x) :=
  exists_radialStandardBoundaryWith innerRadialParameterChange p hp n

/-- The same marked homeomorphism in the intrinsic compact satellite bar boundary
(X l.652–656, 864–883). -/
theorem exists_intrinsicRadialRescaledStandardBoundary :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)), (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
        (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
          (radialRescaledPhysicalBoundary p hp n s
            ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
        (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
        ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
          (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s x)).val :=
  exists_intrinsicRadialStandardBoundaryWith innerRadialParameterChange p hp n

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
