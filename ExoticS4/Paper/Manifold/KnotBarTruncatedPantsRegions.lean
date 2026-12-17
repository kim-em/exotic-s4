import ExoticS4.Paper.Manifold.KnotBarBoundaryIncidence
import ExoticS4.Paper.Manifold.KnotBarMeridianAnnuli

/-!
# Truncated-triangle regions on the C7 exterior boundary

Cut each truncated triangle back from its three original edges by the
annulus width `1/16`. The resulting hexagon has three sides at coordinate
`3/4` and three at coordinate `1/16`. Its two cap copies are joined by
the three face-disk sectors (X 1489–1496). The constructions here are
topological; no smoothness or comparison with a smooth pants model is
inferred from a sphere homeomorphism.
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The central closed hexagon in an original triangle, after removing
the interiors of its three annular edge strips (X 1489–1496). -/
def trimmedTriangle {n : ℕ} (P : Face n) : Set (Realization (sphereAbstractComplex n)) :=
  {x | x ∈ truncatedTriangle P ∧ ∀ v ∈ faceVertices P, 1 / 16 ≤ x.val v}

/-- The entire closed truncated triangle is a closed subset of the
original finite sphere (X 1489–1496). -/
theorem isClosed_truncatedTriangle {n : ℕ} (P : Face n) : IsClosed (truncatedTriangle P) := by
  have he : truncatedTriangle P =
      range ((sphereAbstractComplex n).faceInclusion (dualVertex P)) ∩
        ⋂ v : Vertex n, {x | x.val v ≤ (3 / 4 : ℝ)} := by
    ext x
    exact and_congr ((sphereAbstractComplex n).mem_range_faceInclusion_iff (dualVertex P) x).symm
      (by simp only [mem_iInter, mem_ofPred_eq])
  rw [he]
  exact (isCompact_range (continuous_faceInclusion _ _)).isClosed.inter
    (isClosed_iInter fun v => isClosed_le
      ((continuous_apply v).comp (continuous_realization_coe _)) continuous_const)

/-- The central hexagon is compact, retaining all six sides and their
corners (X 1489–1496). -/
theorem isClosed_trimmedTriangle {n : ℕ} (P : Face n) : IsClosed (trimmedTriangle P) := by
  change IsClosed (truncatedTriangle P ∩ {x | ∀ v ∈ faceVertices P, 1 / 16 ≤ x.val v})
  apply (isClosed_truncatedTriangle P).inter
  simp only [ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le continuous_const
    ((continuous_apply v).comp (continuous_realization_coe _))

instance {n : ℕ} (P : Face n) : CompactSpace (trimmedTriangle P) :=
  isCompact_iff_compactSpace.mp (isClosed_trimmedTriangle P).isCompact

/-- Every hexagon point has all three original triangle vertices in
its support (X 1489–1496). -/
theorem trimmedTriangle_support {n : ℕ} (P : Face n) (x : trimmedTriangle P) :
    x.val.val.support = faceVertices P :=
  x.property.1.1.antisymm (fun v hv => Finsupp.mem_support_iff.mpr
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16) (x.property.2 v hv))))

/-- Two cap hexagons joined by the three face-disk sectors, in original
triangle coordinates (X 1489–1496). -/
def trimmedTriangleBoundary {n : ℕ} (P : Face n) : Set (trimmedTriangle P × I) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ ∃ v : Vertex n, p.1.val.val v = 3 / 4}

/-- The full double-hexagon region is closed, including its three
rectangular peripheral circles (X 1489–1496). -/
theorem isClosed_trimmedTriangleBoundary {n : ℕ} (P : Face n) :
    IsClosed (trimmedTriangleBoundary P) := by
  simp only [trimmedTriangleBoundary, ofPred_or, ofPred_exists]
  exact (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_iUnion_of_finite fun v => isClosed_eq
        ((continuous_apply v).comp ((continuous_realization_coe _).comp
          (continuous_subtypeVal.comp continuous_fst))) continuous_const))

instance {n : ℕ} (P : Face n) : CompactSpace (trimmedTriangleBoundary P) :=
  isCompact_iff_compactSpace.mp (isClosed_trimmedTriangleBoundary P).isCompact

/-- Place the entire double-hexagon region on the actual exterior
frontier, retaining all face-disk sectors (X 1489–1496). -/
def trimmedTriangleBoundaryParam {n : ℕ} (P : Face n) (p : trimmedTriangleBoundary P) :
    frontier (closedFacePrismUnion n) :=
  triangleBoundaryParam P ⟨(⟨p.val.1.val, p.val.1.property.1⟩, p.val.2), p.property⟩

/-- The whole double-hexagon region is continuously placed
(X 1489–1496). -/
theorem continuous_trimmedTriangleBoundaryParam {n : ℕ} (P : Face n) :
    Continuous (trimmedTriangleBoundaryParam P) :=
  (continuous_sphereBand.comp
    (((originalSphereHomeomorph n).continuous.comp
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).prodMk
        (continuous_facePrismTime.comp (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _

/-- The placement retains both its original hexagon and height
coordinates (X 1489–1496). -/
theorem trimmedTriangleBoundaryParam_injective {n : ℕ} (P : Face n) :
    Function.Injective (trimmedTriangleBoundaryParam P) :=
  fun p _q h => Subtype.ext (Prod.ext
    (Subtype.ext ((originalSphereHomeomorph n).injective
      (((sphereBand_eq_iff _ _).mp (congrArg Subtype.val h)).2
        (facePrismTime_ne_zero p.val.2) (facePrismTime_ne_one p.val.2))))
    (facePrismTime_injective ((sphereBand_eq_iff _ _).mp (congrArg Subtype.val h)).1))

/-- Every whole double-hexagon region is closed embedded on the actual
exterior boundary (X 1489–1496). -/
theorem isClosedEmbedding_trimmedTriangleBoundaryParam {n : ℕ} (P : Face n) :
    IsClosedEmbedding (trimmedTriangleBoundaryParam P) :=
  (continuous_trimmedTriangleBoundaryParam P).isClosedEmbedding
    (trimmedTriangleBoundaryParam_injective P)

/-- Regions of distinct original triangles are disjoint, including
their three peripheral circles (X 1489–1496). -/
theorem pairwise_disjoint_trimmedTriangleBoundaryParam (n : ℕ) :
    Pairwise (fun P Q : Face n => Disjoint (range (trimmedTriangleBoundaryParam P))
      (range (trimmedTriangleBoundaryParam Q))) := by
  intro P Q hPQ
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha⟩ ⟨b, hb⟩
  have hc := (sphereBand_eq_iff _ _).mp (congrArg Subtype.val (ha.trans hb.symm))
  have hp := (originalSphereHomeomorph n).injective
    (hc.2 (facePrismTime_ne_zero a.val.2) (facePrismTime_ne_one a.val.2))
  exact hPQ (faceVertices_injective n ((trimmedTriangle_support P a.val.1).symm.trans
    ((congrArg (fun x : Realization (sphereAbstractComplex n) => x.val.support) hp).trans
      (trimmedTriangle_support Q b.val.1))))

/-- The original triangle barycentre lies in the central hexagon,
so none of the constructed regions is empty (X 1489–1496). -/
def trimmedTriangleCentre {n : ℕ} (P : Face n) : trimmedTriangle P :=
  let x := (sphereAbstractComplex n).faceInclusion (dualVertex P)
    ⟨faceBarycenter (sphereAbstractComplex n) (dualVertex P), faceBarycenter_mem _ _⟩
  ⟨x, ⟨by simp only [x, faceInclusion_val, support_faceBarycenter, dualVertex, Finset.Subset.refl],
    fun v => if hv : v ∈ faceVertices P then by
      norm_num [x, faceInclusion_val, dualVertex, card_faceVertices, hv]
    else by norm_num [x, faceInclusion_val, dualVertex, hv]⟩,
    fun v hv => by norm_num [x, faceInclusion_val, dualVertex, card_faceVertices, hv]⟩

/-- A specified point in each entire double-hexagon region
(X 1489–1496). -/
def trimmedTriangleBoundaryCentre {n : ℕ} (P : Face n) : trimmedTriangleBoundary P :=
  ⟨(trimmedTriangleCentre P, 0), Or.inl rfl⟩

/-- Conventional indices for the `2g−2` closed embedded double-hexagon
regions on the actual boundary (X 1489–1496). -/
def indexedTrimmedTriangleBoundaryParam (n : ℕ) (r : Fin (2 * genus n - 2)) :
    trimmedTriangleBoundary ((faceEquiv n).symm r) → frontier (closedFacePrismUnion n) :=
  trimmedTriangleBoundaryParam _

/-- Each conventionally indexed region is closed embedded (X 1489–1496). -/
theorem isClosedEmbedding_indexedTrimmedTriangleBoundaryParam (n : ℕ)
    (r : Fin (2 * genus n - 2)) : IsClosedEmbedding (indexedTrimmedTriangleBoundaryParam n r) :=
  isClosedEmbedding_trimmedTriangleBoundaryParam _

/-- Every indexed region is nonempty (X 1489–1496). -/
theorem range_indexedTrimmedTriangleBoundaryParam_nonempty (n : ℕ)
    (r : Fin (2 * genus n - 2)) : (range (indexedTrimmedTriangleBoundaryParam n r)).Nonempty :=
  ⟨_, ⟨trimmedTriangleBoundaryCentre _, rfl⟩⟩

/-- Reindexing preserves disjointness of all closed regions
(X 1489–1496). -/
theorem pairwise_disjoint_indexedTrimmedTriangleBoundaryParam (n : ℕ) :
    Pairwise (fun r s : Fin (2 * genus n - 2) =>
      Disjoint (range (indexedTrimmedTriangleBoundaryParam n r))
        (range (indexedTrimmedTriangleBoundaryParam n s))) :=
  fun _ _ h => pairwise_disjoint_trimmedTriangleBoundaryParam n
    ((faceEquiv n).symm.injective.ne h)

end ExoticS4.KnotBar.Pants
