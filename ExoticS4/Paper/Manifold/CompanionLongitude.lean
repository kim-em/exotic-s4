import ExoticS4.Paper.Manifold.SatelliteCompanionExterior
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Orientation

/-!
# The preferred longitude of the geometric companion

X l.953–963 and (3.1), l.984–989. Choose an oriented solid torus strictly inside the
existing normal tube of the same embedded knot. On its boundary the Seifert correction
to the product longitude gives a based peripheral curve with zero linking number.
-/

open TauCeti Set Topology Metric Manifold
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.Satellite

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

namespace NormalCompanionTube

variable {K : SmoothCircleEmbedding (𝓡 3) CompanionSphere} (T : NormalCompanionTube K)

/-- The coordinate orientation of the four-dimensional ambient Euclidean space. -/
noncomputable abbrev ambientOrientation := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

private theorem exists_oriented_parametrization :
    ∃ Φ : SolidTorus → CompanionSphere, IsSolidTorusNeighborhood K Φ ∧
      range Φ ⊆ {x | T.equation x < 0} ∧ IsOrientationPreservingAtCore Φ ambientOrientation :=
  exists_isSolidTorusNeighborhood_isOrientationPreservingAtCore
    (K.contMDiff.of_le (by simp)) (fun z ↦ K.isImmersion.mfderiv_injective (by simp) z)
    K.isEmbedding.injective ambientOrientation
    ((isOpen_lt T.equation.contMDiff.continuous continuous_const).mem_nhdsSet.mpr
      (Set.range_subset_iff.mpr T.equation_knot_neg))

/-- An oriented solid-torus parametrization about the same companion core (X l.956–961). -/
noncomputable def peripheralTube : SolidTorus → CompanionSphere :=
  T.exists_oriented_parametrization.choose

/-- The parametrization has the given knot as core. -/
theorem peripheralTube_isNeighborhood : IsSolidTorusNeighborhood K T.peripheralTube :=
  T.exists_oriented_parametrization.choose_spec.1

/-- The whole solid torus lies inside the smooth normal tube used for the compact exterior. -/
theorem peripheralTube_inside : range T.peripheralTube ⊆ {x | T.equation x < 0} :=
  T.exists_oriented_parametrization.choose_spec.2.1

/-- The normal disc and core orientations agree with the boundary orientation of the sphere. -/
theorem peripheralTube_oriented :
    IsOrientationPreservingAtCore T.peripheralTube ambientOrientation :=
  T.exists_oriented_parametrization.choose_spec.2.2

/-- The half-radius tube inside the oriented chart, with room on both sides for gluing. -/
noncomputable abbrev collaredTube := T.peripheralTube ∘ SolidTorus.halve

/-- Its core is the same parametrized companion. -/
theorem collaredTube_isNeighborhood : IsSolidTorusNeighborhood K T.collaredTube :=
  T.peripheralTube_isNeighborhood.comp_halve

private abbrev sphereH₁ :=
  isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)

private abbrev sphereH₂ :=
  isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)

/-- The linking number of the product push-off in the chosen oriented parametrization. -/
noncomputable def peripheralFramingNumber : ℤ :=
  T.collaredTube_isNeighborhood.framingNumber sphereH₁ sphereH₂

/-- The boundary meridian followed by the homologically normalized companion longitude
(X l.956–961, 984–989). -/
noncomputable abbrev preferredPeripheralTorus : FramedBoundaryTorus :=
  T.collaredTube_isNeighborhood.preferredFramedBoundaryTorus sphereH₁ sphereH₂

/-- The actual circle of slope `(-framingNumber,1)` on the frontier of the companion
exterior in the solid-torus coordinates. -/
noncomputable def preferredLongitudeCircle :
    C(Circle, T.preferredPeripheralTorus.torus.carrier) where
  toFun z := T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph
    (z ^ (-T.peripheralFramingNumber), z)
  continuous_toFun := T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph.continuous.comp
    ((continuous_id.zpow _).prodMk continuous_id)

/-- The preferred longitude is an embedded circle on that frontier. -/
theorem preferredLongitudeCircle_embedding : IsEmbedding T.preferredLongitudeCircle :=
  T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph.isEmbedding.comp
    ((Homeomorph.prodComm Circle Circle).isEmbedding.comp
      (isEmbedding_graph (continuous_id.zpow (-T.peripheralFramingNumber))))

/-- This integral curve is precisely the longitude of the Seifert basis (X l.956–961). -/
theorem preferredLongitudeClass :
    FramedBoundaryTorus.torusCurveClass T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph
        (-T.peripheralFramingNumber) 1 = T.preferredPeripheralTorus.basis 1 := by
  apply T.collaredTube_isNeighborhood.framedBoundaryTorus.coord.injective
  simp [preferredPeripheralTorus,
    peripheralFramingNumber, IsSolidTorusNeighborhood.framedBoundaryTorus]

/-- The preferred circle has zero class in the complement of the *actual* embedded knot. -/
theorem preferredLongitudeClass_vanishes :
    T.collaredTube_isNeighborhood.boundaryHomologyMap
      (FramedBoundaryTorus.torusCurveClass
        T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph
        (-T.peripheralFramingNumber) 1) = 0 :=
  T.preferredLongitudeClass ▸
    T.collaredTube_isNeighborhood.boundaryHomologyMap_preferredFramedBoundaryTorus_basis_one
      sphereH₁ sphereH₂

/-- A single change of torus coordinates swaps the link slopes and removes the
framing number on the companion. The input order is `(μ_J, λ_J)` (X l.956–961). -/
noncomputable def gluingCoordinates : Circle × Circle ≃ₜ Circle × Circle where
  toFun q := (q.2 * q.1 ^ (-T.peripheralFramingNumber), q.1)
  invFun q := (q.2, q.1 * q.2 ^ T.peripheralFramingNumber)
  left_inv _ := by simp [mul_assoc]
  right_inv _ := by simp [mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The companion boundary in link coordinates at the common basepoint. -/
noncomputable def markedCompanionBoundary :
    Circle × Circle ≃ₜ ↥(frontier (knotExterior (Φ := T.collaredTube))) :=
  T.gluingCoordinates.trans T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph

/-- The crossing-circle meridian goes to the preferred longitude pointwise. -/
@[simp] theorem markedCompanionBoundary_meridian (z : Circle) :
    T.markedCompanionBoundary (z, 1) = T.preferredLongitudeCircle z := by
  change T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph (1 * _, z) = _
  rw [one_mul]
  rfl

/-- The crossing-circle longitude goes to the disc meridian pointwise. -/
@[simp] theorem markedCompanionBoundary_longitude (z : Circle) :
    T.markedCompanionBoundary (1, z) =
      T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph (z, 1) := by
  change T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph (z * 1 ^ _, 1) = _
  simp

/-- A two-sided open geometric collar in the same link coordinates, with zero slice
the marked boundary of the compact companion exterior (X l.956–961). -/
noncomputable def satelliteBicollar (q : (Circle × Circle) × ℝ) : CompanionSphere :=
  halveBicollar T.peripheralTube (T.gluingCoordinates q.1, q.2)

/-- The zero slice of the bicollar has the two marked slope readings above. -/
theorem isBicollar_satelliteBicollar :
    IsBicollar (fun q ↦ (T.markedCompanionBoundary q : CompanionSphere)) T.satelliteBicollar :=
  ⟨T.peripheralTube_isNeighborhood.isBicollar_halveBicollar.isOpenEmbedding.comp
      (T.gluingCoordinates.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
    fun q ↦ (T.peripheralTube_isNeighborhood.isBicollar_halveBicollar.apply_zero
      (T.gluingCoordinates q)).trans
      (T.collaredTube_isNeighborhood.coe_exteriorFrontierHomeomorph_apply _).symm⟩

/-- Which side of the marked collar is retained in the exterior. -/
theorem satelliteBicollar_mem_exterior_iff (q : (Circle × Circle) × ℝ) :
    T.satelliteBicollar q ∈ knotExterior (Φ := T.collaredTube) ↔ 0 ≤ q.2 := by
  have h := Set.ext_iff.mp T.peripheralTube_isNeighborhood.preimage_halveBicollar_knotExterior
    (T.gluingCoordinates q.1, q.2)
  simpa only [satelliteBicollar, collaredTube, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
    Set.mem_Ici, true_and] using h

/-- The actual map of the product boundary torus into the complement of the companion core. -/
noncomputable def torusInComplement : C(Circle × Circle, ↥(range K)ᶜ) :=
  (ContinuousMap.inclusion T.collaredTube_isNeighborhood.frontier_subset_compl_range).comp
    T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph.toContinuousMap

/-- The based preferred longitude as a loop in the actual knot complement (X l.984–989). -/
noncomputable def longitudeLoop :
    Path (T.torusInComplement (1, 1)) (T.torusInComplement (1, 1)) :=
  (torusCurve (-T.peripheralFramingNumber) 1).map T.torusInComplement.continuous

open TauCeti.HurewiczOne in
/-- The integral Hurewicz class of the specified based loop vanishes. -/
theorem longitudeLoop_nullHomologous :
    H₁AddEquivHomology ℤ (TopCat.of ↥(range K)ᶜ) (loopClass ℤ T.longitudeLoop) = 0 := by
  rw [longitudeLoop, ← ContinuousMap.singularHomologyMap_torusClass,
    torusInComplement, ContinuousMap.singularHomologyMap_comp]
  exact T.preferredLongitudeClass_vanishes

end NormalCompanionTube

/-- The geometric companion longitude of X (3.1) for every odd parameter, based at
the marked peripheral torus of the actual embedding `T(2,p)`. -/
noncomputable abbrev torusCompanionLongitudeLoop (p : ℕ) (hp : Odd p) :=
  (companionTube (companionKnot p hp)).longitudeLoop
end ExoticS4.KnotBar.Satellite
