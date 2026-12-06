import ExoticS4.Paper.Manifold.CompanionLongitude
import ExoticS4.Paper.Manifold.FourPlatLink
import TauCeti.Topology.Category.TopCat.DisjointOpens
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Compact marked satellite gluing

X l.947–961 glues the crossing-circle boundary of the concrete link exterior to
the exterior of the torus companion, interchanging the two preferred slopes.
-/

open TauCeti Topology Set Manifold CategoryTheory Limits
open scoped Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite
namespace FourPlat

private abbrev h₁ :=
  isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)
private abbrev h₂ :=
  isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)

/-- The raw tube on the crossing circle, restricted to half radius. -/
abbrev crossingTube := tubes 1 ∘ SolidTorus.halve

/-- The orientation and parametrized core are inherited from the labeled link. -/
theorem crossingTube_isNeighborhood : IsSolidTorusNeighborhood (link 1) crossingTube :=
  (tubes_isNeighborhood.neighborhood 1).comp_halve

/-- The linking number of the raw crossing-circle push-off (X l.953–958). -/
def crossingFramingNumber : ℤ := crossingTube_isNeighborhood.framingNumber h₁ h₂

/-- Coordinates `(meridian, preferred longitude)` on the crossing-circle boundary. -/
def crossingCoordinates : (Circle × Circle) ≃ₜ Circle × Circle where
  toFun q := (q.1 * q.2 ^ (-crossingFramingNumber), q.2)
  invFun q := (q.1 * q.2 ^ crossingFramingNumber, q.2)
  left_inv _ := by simp [mul_assoc]
  right_inv _ := by simp [mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The raw slope `(-n,1)` on the actual crossing circle is null homologous
in that component's complement. -/
theorem crossingLongitudeClass_vanishes :
    crossingTube_isNeighborhood.boundaryHomologyMap
      (FramedBoundaryTorus.torusCurveClass crossingTube_isNeighborhood.exteriorFrontierHomeomorph
        (-crossingFramingNumber) 1) = 0 := by
  have h : FramedBoundaryTorus.torusCurveClass
      crossingTube_isNeighborhood.exteriorFrontierHomeomorph (-crossingFramingNumber) 1 =
        (crossingTube_isNeighborhood.preferredFramedBoundaryTorus h₁ h₂).basis 1 := by
    apply crossingTube_isNeighborhood.framedBoundaryTorus.coord.injective
    simp [crossingFramingNumber, IsSolidTorusNeighborhood.framedBoundaryTorus]
  rw [h]
  exact crossingTube_isNeighborhood.boundaryHomologyMap_preferredFramedBoundaryTorus_basis_one h₁ h₂

/-- Inclusion of either of the two labeled raw tori into the compact link exterior. -/
def boundaryMap (i : Fin 2) : C(Circle × Circle, Exterior) :=
  ⟨fun q ↦ (boundaryTori ⟨i, q⟩).val,
    continuous_subtypeVal.comp (boundaryTori.continuous.comp continuous_sigmaMk)⟩

theorem boundaryMap_injective (i : Fin 2) : Function.Injective (boundaryMap i) := by
  intro x y h
  have he := boundaryTori.injective (Subtype.ext h : boundaryTori ⟨i, x⟩ = boundaryTori ⟨i, y⟩)
  simpa using he

/-- Attaching map in preferred coordinates on the link side of X l.956–958. -/
def crossingBoundary := (boundaryMap 1).comp crossingCoordinates.toContinuousMap

end FourPlat

namespace MarkedSatellite

variable (p : ℕ) (hp : Odd p)

/-- The compact companion constituent with the same marked frontier as its preferred longitude. -/
abbrev Companion := ↥(knotExterior (Φ := (companionTube (companionKnot p hp)).collaredTube))

private abbrev T := companionTube (companionKnot p hp)

instance : CompactSpace (Companion p hp) :=
  isCompact_iff_compactSpace.mp (T p hp).collaredTube_isNeighborhood.isCompact_exterior

/-- The attaching map in the common coordinates on the companion side (X l.956–958). -/
def companionBoundary : C(Circle × Circle, Companion p hp) :=
  ⟨fun q ↦ ⟨((T p hp).markedCompanionBoundary q).val,
    frontier_subset_iff_isClosed.mpr
      (T p hp).collaredTube_isNeighborhood.isOpen_image.isClosed_compl
      ((T p hp).markedCompanionBoundary q).property⟩,
    (continuous_subtypeVal.comp (T p hp).markedCompanionBoundary.continuous).subtype_mk _⟩

private abbrev left := TopCat.ofHom FourPlat.crossingBoundary
private abbrev right := TopCat.ofHom (companionBoundary p hp)

private theorem left_closed : IsClosedEmbedding left :=
  FourPlat.crossingBoundary.continuous.isClosedEmbedding
    ((FourPlat.boundaryMap_injective 1).comp FourPlat.crossingCoordinates.injective)

private theorem right_closed : IsClosedEmbedding (right p hp) :=
  (companionBoundary p hp).continuous.isClosedEmbedding fun _ _ h ↦
    (T p hp).markedCompanionBoundary.injective (Subtype.ext
      (congrArg (fun v : Companion p hp ↦ (v : CompanionSphere)) h))

/-- The compact pushout of the two marked exteriors at their common torus (X l.956–961). -/
abbrev Exterior : TopCat := pushout left (right p hp)

/-- The copy of the link exterior in the glued space. -/
abbrev fromLink := pushout.inl left (right p hp)

/-- The copy of the companion exterior in the glued space. -/
abbrev fromCompanion := pushout.inr left (right p hp)

private theorem square : IsPushout left (right p hp) (fromLink p hp) (fromCompanion p hp) :=
  IsPushout.of_hasPushout _ _

instance : CompactSpace (Exterior p hp) := TauCeti.TopCat.compactSpace_of_isPushout (square p hp)

instance : T2Space (Exterior p hp) :=
  TauCeti.TopCat.t2Space_of_isPushout_of_isClosedEmbedding (square p hp) left_closed
    (right_closed p hp)

instance : SecondCountableTopology (Exterior p hp) :=
  TauCeti.TopCat.secondCountableTopology_of_isPushout (square p hp) left_closed (right_closed p hp)

/-- The link constituent is embedded with closed image. -/
theorem fromLink_closed : IsClosedEmbedding (fromLink p hp) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (square p hp) (right_closed p hp)

/-- The companion constituent is embedded with closed image. -/
theorem fromCompanion_closed : IsClosedEmbedding (fromCompanion p hp) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (square p hp).flip left_closed

/-- Every point comes from one of the two constituents. -/
theorem covers : range (fromLink p hp) ∪ range (fromCompanion p hp) = univ :=
  TauCeti.TopCat.range_union_range_of_isPushout (square p hp)

/-- The only identifications between the two pieces are those of the marked torus. -/
theorem identify_iff (x : FourPlat.Exterior) (y : Companion p hp) :
    fromLink p hp x = fromCompanion p hp y ↔
      ∃ q : Circle × Circle, FourPlat.crossingBoundary q = x ∧ companionBoundary p hp q = y :=
  Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    ((forget TopCat).map_isPushout (square p hp)).isColimit left_closed.injective x y

/-- Pointwise identification of the two slope circles at the common basepoint. -/
theorem identify (q : Circle × Circle) :
    fromLink p hp (FourPlat.crossingBoundary q) = fromCompanion p hp (companionBoundary p hp q) :=
  (square p hp).w_apply q

/-- The crossing-circle meridian is identified with the geometric preferred
longitude on the companion, at their specified basepoints (X l.956–958). -/
theorem meridian_glued_to_longitude (z : Circle) :
    fromLink p hp (FourPlat.boundaryMap 1 (z, 1)) =
      fromCompanion p hp (companionBoundary p hp (z, 1)) := by
  simpa [FourPlat.crossingBoundary, FourPlat.crossingCoordinates] using identify p hp (z, 1)

/-- The preferred longitude of the crossing circle becomes the disc meridian
of the companion (X l.956–958). -/
theorem longitude_glued_to_meridian (z : Circle) :
    fromLink p hp (FourPlat.boundaryMap 1 (z ^ (-FourPlat.crossingFramingNumber), z)) =
      fromCompanion p hp (companionBoundary p hp (1, z)) := by
  simpa [FourPlat.crossingBoundary, FourPlat.crossingCoordinates] using identify p hp (1, z)

/-- The unglued boundary torus of the satellite, coming from the four-plat component. -/
def knotBoundary : C(Circle × Circle, Exterior p hp) :=
  (fromLink p hp).hom.comp (FourPlat.boundaryMap 0)

/-- The four-plat torus is still embedded after the companion is attached. -/
theorem knotBoundary_closed : IsClosedEmbedding (knotBoundary p hp) :=
  (knotBoundary p hp).continuous.isClosedEmbedding
    ((fromLink_closed p hp).injective.comp (FourPlat.boundaryMap_injective 0))

/-- The surviving torus is disjoint from the entire companion constituent. -/
theorem knotBoundary_disjoint :
    Disjoint (range (knotBoundary p hp)) (range (fromCompanion p hp)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨q, rfl⟩ ⟨y, hy⟩
  obtain ⟨s, hs, -⟩ := (identify_iff p hp _ _).mp hy.symm
  have eq := FourPlat.boundaryTori.injective (Subtype.ext hs :
    FourPlat.boundaryTori ⟨1, FourPlat.crossingCoordinates s⟩ = FourPlat.boundaryTori ⟨0, q⟩)
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Sigma.fst eq)

end MarkedSatellite
end ExoticS4.KnotBar.Satellite
