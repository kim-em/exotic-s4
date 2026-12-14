import ExoticS4.Paper.Manifold.SatelliteHeegaardDiskPlacement

/-! # The selected inner disks in the actual boundary-handle feet

The strict placement from #2217 determines exact disk parametrizations
in the original handle cross-sections. Their lower-end gluings retain the
selected negative products and their original smooth upper disks on
`Sigma_K` (X l.1445–1451, 3421–3425).
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- The boundary isotopy placing the whole selected lower disks strictly
inside their corresponding actual feet (X l.1445–1451). -/
def innerFeetIsotopy : AmbientIsotopy (Circle × Circle) :=
  (exists_selectedLowerDisksInsideFeet p hp S).choose

/-- Strict containment for the chosen placement, including the boundary
of each selected closed disk (X l.1445–1451). -/
theorem innerFeetIsotopy_subset (i : Fin 2) :
    (innerFeetIsotopy p hp S).final '' range (selectedLowerDisk p hp S i) ⊆
      interior (range (absorbedFootBoundary i)) :=
  (exists_selectedLowerDisksInsideFeet p hp S).choose_spec i

/-- The selected lower disk, with its original parametrization, after
the chosen boundary motion (X l.1445–1451). -/
def innerFootTorus (i : Fin 2) : C(closedBall (0 : ℂ) 1, Circle × Circle) :=
  (innerFeetIsotopy p hp S).finalHomeomorph.toContinuousMap.comp
    (selectedLowerDisk p hp S i)

/-- Each transported selected lower disk remains a closed embedding
(X l.1445–1451). -/
theorem innerFootTorus_closed (i : Fin 2) : IsClosedEmbedding (innerFootTorus p hp S i) :=
  (innerFeetIsotopy p hp S).finalHomeomorph.isClosedEmbedding.comp
    ((ExteriorAtlas.boundaryTorus p hp).symm.isClosedEmbedding.comp
      (S.surfaceDiskBoundary_closed i))

/-- The unique coordinates of the selected inner disk in the original
square parametrization of its actual foot (X l.1445–1451). -/
def innerFoot (i : Fin 2) : C(closedBall (0 : ℂ) 1, I × I) :=
  (absorbedFootBoundary_closed p hp i).isEmbedding.toHomeomorph.symm.toContinuousMap.comp
    ⟨fun z ↦ ⟨innerFootTorus p hp S i z,
      interior_subset (innerFeetIsotopy_subset p hp S i
        (mem_image_of_mem _ (mem_range_self z)))⟩,
      (innerFootTorus p hp S i).continuous.subtype_mk _⟩

/-- Exact parametrized matching to the inner disk, without matching it
to the entire original foot (X l.1445–1451). -/
@[simp] theorem absorbedFootBoundary_innerFoot (i : Fin 2) (z : closedBall (0 : ℂ) 1) :
    absorbedFootBoundary i (innerFoot p hp S i z) = innerFootTorus p hp S i z := by
  exact congrArg Subtype.val
    (((absorbedFootBoundary_closed p hp i).isEmbedding.toHomeomorph).apply_symm_apply
      ⟨innerFootTorus p hp S i z, _⟩)

/-- The exact original-foot coordinates are themselves a closed
embedded disk (X l.1445–1451). -/
theorem innerFoot_closed (i : Fin 2) : IsClosedEmbedding (innerFoot p hp S i) := by
  exact (innerFoot p hp S i).continuous.isClosedEmbedding fun _ _ h ↦
    (innerFootTorus_closed p hp S i).injective
      ((absorbedFootBoundary_innerFoot p hp S i _).symm.trans
        ((congrArg (absorbedFootBoundary i) h).trans
          (absorbedFootBoundary_innerFoot p hp S i _)))

/-- The transported selected negative product glues pointwise to the
inner disk of the actual foot. Its upper end is unchanged
(X l.1445–1451, 3421–3425). -/
theorem selectedProduct_zero_eq_innerFoot (i : Fin 2)
    (z : closedBall (0 : ℂ) 1) :
    surfaceDiskProductAfterBoundaryIsotopy p hp S (innerFeetIsotopy p hp S).symm i (z, 0) =
      feetInComplement p hp (i, innerFoot p hp S i z) := by
  exact (relativeCutComplementHomeomorph p hp S).injective
    ((surfaceDiskProductAfterShrink_lower p hp S (innerFeetIsotopy p hp S) i z).trans
      ((congrArg (knotBoundary p hp) (absorbedFootBoundary_innerFoot p hp S i z)).symm.trans
        (relativeCutComplementHomeomorph_foot p hp S i (innerFoot p hp S i z)).symm))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
