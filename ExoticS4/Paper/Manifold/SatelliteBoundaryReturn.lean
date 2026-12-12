import ExoticS4.Paper.Manifold.DrilledBarBoundary
import ExoticS4.Paper.Manifold.SatelliteBoundarySurface

/-!
# The preferred return on the drilled satellite boundary

The two opposite end meridians and their joining path in X l.868–883 lie on the
embedded boundary surface. The meridional winding of the joining path is the
one prescribed by the preferred longitude of the physical satellite tube.
-/

open Set
open scoped unitInterval commutatorElement

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube

variable (p : ℕ) (hp : Odd p)

/-- The boundary surface placed in the physical drilled bar by the compact-bar comparison. -/
def boundaryFaces : Set (physicalExterior p hp) :=
  physicalBar p hp '' range (boundarySurface p hp)

/-- Either end pants maps to the boundary faces with its actual drilling coordinates. -/
def endPantsOnBoundary (t : I) (ht : t = 0 ∨ t = 1) : C(Pants, boundaryFaces p hp) :=
  ⟨fun z ↦ ⟨physicalSlice p hp t z, fromPants p hp (z, t),
      ⟨_, boundarySurface_retained p hp ⟨(z, t), ht.imp_right Or.inl⟩⟩, rfl⟩,
    (physicalSlice p hp t).continuous.subtype_mk _⟩

/-- The complete winding path is on the outside annulus, including both endpoint meridians. -/
theorem spanningArc_eq_outsideAnnulus (n : ℤ) (t : I) :
    spanningArc p hp n t = physicalBar p hp (outsideAnnulus p hp
      (Circle.exp (n * (2 * Real.pi) * t.val), σ t)) := by
  change physicalTorus p hp (_, Circle.exp (1 / 2 + (2 * Real.pi - 1) * t.val)) =
    physicalTorus p hp (_, Circle.exp (-(1 / 2) - (2 * Real.pi - 1) * (1 - t.val)))
  apply congrArg (physicalTorus p hp)
  apply Prod.ext
  · rfl
  change Circle.exp _ = Circle.exp _
  rw [← Circle.exp_add_two_pi (-(1 / 2) - (2 * Real.pi - 1) * (1 - t.val))]
  congr 1
  ring

/-- The based arc from the high pants to the low pants, lifted to the actual boundary faces. -/
def outsidePathOnBoundary (n : ℤ) :
    Path (endPantsOnBoundary p hp 1 (Or.inr rfl) (outerCuff 1))
      (endPantsOnBoundary p hp 0 (Or.inl rfl) (outerCuff 1)) where
  toFun t := ⟨outsidePath p hp n t, _, ⟨_, boundarySurface_outer p hp _⟩,
    (spanningArc_eq_outsideAnnulus p hp n t).symm⟩
  continuous_toFun := (outsidePath p hp n).continuous.subtype_mk _
  source' := Subtype.ext (outsidePath p hp n).source
  target' := Subtype.ext (outsidePath p hp n).target

/-- The oriented return word on the boundary faces, based at the low outer cuff. -/
def boundaryReturn (g : PathGroup Pants (outerCuff 1)) :
    PathGroup (boundaryFaces p hp) (endPantsOnBoundary p hp 0 (Or.inl rfl) (outerCuff 1)) :=
  PathGroup.map (endPantsOnBoundary p hp 0 (Or.inl rfl)) _ g *
    PathGroup.conjPath (outsidePathOnBoundary p hp longitudeWinding).symm
      (PathGroup.map (endPantsOnBoundary p hp 1 (Or.inr rfl)) _ g)⁻¹

private theorem endWord_inclusion (t : I) (ht : t = 0 ∨ t = 1)
    (g : PathGroup Pants (outerCuff 1)) :
    PathGroup.map (ContinuousMap.subtypeVal _) _
      (PathGroup.map (endPantsOnBoundary p hp t ht) _ g) = endWord p hp t g := by
  rw [← MonoidHom.comp_apply, ← PathGroup.map_comp]
  rfl

/-- Inclusion of the actual boundary faces gives the already based external word in the bar. -/
theorem map_boundaryReturn (g : PathGroup Pants (outerCuff 1)) :
    PathGroup.map (ContinuousMap.subtypeVal _) _ (boundaryReturn p hp g) =
      externalReturn p hp g := by
  rw [boundaryReturn, externalReturn, map_mul, PathGroup.map_conjPath, map_inv,
    endWord_inclusion, endWord_inclusion]
  rfl

/-- For the one-hole meridian the based boundary word evaluates to the commutator with
the inverse preferred longitude in the physical drilled exterior (X l.876–883). -/
theorem boundaryReturn_preferred :
    PathGroup.map (ContinuousMap.subtypeVal _) _ (boundaryReturn p hp innerMeridianOne) =
      ⁅endWord p hp 0 innerMeridianOne,
        (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ :=
  (map_boundaryReturn p hp _).trans (externalReturn_eq p hp _ _
    (closingLoop_degrees _).1 (closingLoop_degrees _).2)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube
