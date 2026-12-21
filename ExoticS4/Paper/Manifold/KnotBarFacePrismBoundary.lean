import ExoticS4.Lib.Simplicial.ShrunkStarCoordinates
import ExoticS4.Paper.Manifold.KnotBarFacePrismCore
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Barycentric boundary coordinates for the C7 exterior

For X 1489–1496, the two cap boundaries carry the truncated triangles of
the original sphere. Their sides at coordinate `3/4` are joined through
the lateral boundaries of the face prisms. These are coordinates on the
actual compact exterior, before smooth rounding.
-/

open AbstractSimplicialComplex Set Topology
open ExoticS4.FiniteSimplicial
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Membership in each original closed disk is an exact barycentric
inequality (X 1489–1496). -/
theorem mem_sphereClosedFaceDisk_iff {n : ℕ} (v : Vertex n) (x : C7Sphere) :
    x ∈ sphereClosedFaceDisk v ↔
      3 / 4 ≤ ((originalSphereHomeomorph n).symm x).val v :=
  ⟨fun ⟨y, hy, he⟩ => by
    simpa only [← he, Homeomorph.symm_apply_apply] using
      (mem_shrunkStar_iff (sphereAbstractComplex n) v y).mp hy,
    fun hx => ⟨(originalSphereHomeomorph n).symm x,
      (mem_shrunkStar_iff (sphereAbstractComplex n) v _).mpr hx,
      (originalSphereHomeomorph n).apply_symm_apply x⟩⟩

/-- The compact exterior is the union of the individual two-cap cores
(X 1489–1496). -/
theorem closedFacePrismUnion_eq_iUnion_core (n : ℕ) :
    closedFacePrismUnion n = ⋃ v : Vertex n, facePrismCore v := by
  ext x
  simp only [closedFacePrismUnion, facePrismCore, mem_union, mem_iUnion]
  exact ⟨fun h => h.elim (fun hc => ⟨.inl 0, Or.inl hc⟩)
    (fun ⟨v, hv⟩ => ⟨v, Or.inr hv⟩), fun ⟨_, h⟩ => h.elim Or.inl
      (fun hv => Or.inr ⟨_, hv⟩)⟩

/-- Exact suspension-coordinate membership in the actual compact exterior,
including both polar fibres (X 1489–1496). -/
theorem sphereBand_mem_closedFacePrismUnion_iff {n : ℕ} (x : C7Sphere) (t : I) :
    sphereBand (x, t) ∈ closedFacePrismUnion n ↔
      t.val ≤ 1 / 4 ∨ 3 / 4 ≤ t.val ∨
        ∃ v : Vertex n, 3 / 4 ≤ ((originalSphereHomeomorph n).symm x).val v := by
  simp only [closedFacePrismUnion_eq_iUnion_core, mem_iUnion,
    sphereBand_mem_facePrismCore_iff, mem_sphereClosedFaceDisk_iff, exists_or, exists_const]

/-- Truncated triangles retain their complete original sides and exclude
the interiors of the shrunken vertex disks (X 1489–1496). -/
def truncatedTriangle {n : ℕ} (P : Face n) : Set (Realization (sphereAbstractComplex n)) :=
  {x | x.val.support ⊆ faceVertices P ∧ ∀ v, x.val v ≤ 3 / 4}

/-- Move a point of a closed triangle towards its barycentre, within that
same triangle (X 1489–1496). -/
def triangleContraction {n : ℕ} (P : Face n) (x : Realization (sphereAbstractComplex n))
    (hx : x.val.support ⊆ faceVertices P) (s : I) : Realization (sphereAbstractComplex n) :=
  (sphereAbstractComplex n).faceInclusion (dualVertex P)
    (StandardSimplex.lineMap
      ⟨x.val, Realization.mem_convexHull_of_support_subset (sphereAbstractComplex n) x hx⟩
      ⟨faceBarycenter (sphereAbstractComplex n) (dualVertex P), faceBarycenter_mem _ _⟩ s)

/-- The contraction is continuous in its interval parameter (X 1489–1496). -/
theorem continuous_triangleContraction {n : ℕ} (P : Face n)
    (x : Realization (sphereAbstractComplex n)) (hx : x.val.support ⊆ faceVertices P) :
    Continuous (triangleContraction P x hx) :=
  (continuous_faceInclusion _ _).comp (StandardSimplex.continuous_lineMap _ _)

/-- The contraction starts at the specified point (X 1489–1496). -/
theorem triangleContraction_zero {n : ℕ} (P : Face n)
    (x : Realization (sphereAbstractComplex n)) (hx : x.val.support ⊆ faceVertices P) :
    triangleContraction P x hx 0 = x := by
  simp only [triangleContraction, StandardSimplex.lineMap_zero, faceInclusion,
    Set.inclusion, Subtype.coe_eta]

/-- Original barycentric coordinates throughout the contraction (X 1489–1496). -/
theorem triangleContraction_apply {n : ℕ} (P : Face n)
    (x : Realization (sphereAbstractComplex n)) (hx : x.val.support ⊆ faceVertices P)
    (s : I) (v : Vertex n) :
    (triangleContraction P x hx s).val v = (1 - s.val) * x.val v +
      s.val * (if v ∈ faceVertices P then (1 / 3 : ℝ) else 0) := by
  simp only [triangleContraction, faceInclusion_val, StandardSimplex.lineMap_apply,
    faceBarycenter_apply, dualVertex, card_faceVertices, Nat.cast_ofNat, one_div]

/-- At every positive time the contraction avoids all closed face disks
(X 1489–1496). -/
theorem triangleContraction_lt {n : ℕ} (P : Face n)
    (x : truncatedTriangle P) (s : I) (hs : 0 < s.val) (v : Vertex n) :
    (triangleContraction P x.val x.property.1 s).val v < 3 / 4 := by
  nlinarith [triangleContraction_apply P x.val x.property.1 s v,
    mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr (x.property.2 v)),
    mul_nonneg s.property.1 (sub_nonneg.mpr
      (show (if v ∈ faceVertices P then (1 / 3 : ℝ) else 0) ≤ 1 / 3 from
        if h : v ∈ faceVertices P then by simp only [h, ↓reduceIte, le_refl]
        else by norm_num [h]))]

/-- Exact inequalities for the open complement in suspension coordinates
(X 1489–1496). -/
theorem sphereBand_notMem_closedFacePrismUnion_iff {n : ℕ} (x : C7Sphere) (t : I) :
    sphereBand (x, t) ∉ closedFacePrismUnion n ↔
      1 / 4 < t.val ∧ t.val < 3 / 4 ∧
        ∀ v : Vertex n, ((originalSphereHomeomorph n).symm x).val v < 3 / 4 := by
  simp only [sphereBand_mem_closedFacePrismUnion_iff, not_or, not_le, not_exists]

private def approachMiddle (t s : I) : I :=
  Icc.convexComb t ⟨1 / 2, by norm_num⟩ s

private theorem continuous_approachMiddle (t : I) : Continuous (approachMiddle t) := by
  fun_prop [approachMiddle]

private theorem approachMiddle_pos (t s : I) (hs : 0 < s.val) :
    0 < (approachMiddle t s).val := by
  nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1,
    show (approachMiddle t s).val = (1 - s.val) * t.val + s.val * (1 / 2) from rfl]

private theorem approachMiddle_lt_one (t s : I) (hs : 0 < s.val) :
    (approachMiddle t s).val < 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr t.property.2),
    show (approachMiddle t s).val = (1 - s.val) * t.val + s.val * (1 / 2) from rfl]

private def exteriorApproach {n : ℕ} (P : Face n) (x : truncatedTriangle P) (t s : I) :
    C7AmbientSphere :=
  sphereBand (originalSphereHomeomorph n (triangleContraction P x.val x.property.1 s),
    facePrismTime (approachMiddle t s))

private theorem continuous_exteriorApproach {n : ℕ} (P : Face n)
    (x : truncatedTriangle P) (t : I) : Continuous (exteriorApproach P x t) :=
  continuous_sphereBand.comp
    (((originalSphereHomeomorph n).continuous.comp
      (continuous_triangleContraction P x.val x.property.1)).prodMk
        (continuous_facePrismTime.comp (continuous_approachMiddle t)))

private theorem exteriorApproach_zero {n : ℕ} (P : Face n)
    (x : truncatedTriangle P) (t : I) :
    exteriorApproach P x t 0 = sphereBand (originalSphereHomeomorph n x.val, facePrismTime t) := by
  simp only [exteriorApproach, triangleContraction_zero, approachMiddle, Icc.convexComb_zero]

private theorem exteriorApproach_notMem {n : ℕ} (P : Face n)
    (x : truncatedTriangle P) (t s : I) (hs : 0 < s.val) :
    exteriorApproach P x t s ∉ closedFacePrismUnion n := by
  apply (sphereBand_notMem_closedFacePrismUnion_iff _ _).mpr
  exact ⟨by dsimp only [facePrismTime]; linarith [approachMiddle_pos t s hs],
    by dsimp only [facePrismTime]; linarith [approachMiddle_lt_one t s hs],
    fun v => by simpa only [Homeomorph.symm_apply_apply] using triangleContraction_lt P x s hs v⟩

/-- Every truncated triangle point at a middle-band height is a limit of
points outside the compact exterior (X 1489–1496). -/
theorem truncatedTriangle_mem_closure_compl {n : ℕ} (P : Face n)
    (x : truncatedTriangle P) (t : I) :
    sphereBand (originalSphereHomeomorph n x.val, facePrismTime t) ∈
      closure (closedFacePrismUnion n)ᶜ := by
  rw [← exteriorApproach_zero P x t]
  exact closure_mono (s := exteriorApproach P x t '' Ioi (0 : I))
    (t := (closedFacePrismUnion n)ᶜ)
    (fun _ ⟨s, hs, he⟩ => he ▸ exteriorApproach_notMem P x t s hs)
    (mem_closure_image (f := exteriorApproach P x t) (s := Ioi (0 : I))
      (continuous_exteriorApproach P x t).continuousAt
      (show (0 : I) ∈ closure (Ioi (0 : I)) by
        simpa only [closure_Ioi' (a := (0 : I)) ⟨1, zero_lt_one⟩, mem_Ici]
          using (le_rfl : (0 : I) ≤ 0)))

/-- The doubled truncated-triangle points which lie on a cap boundary or
a face-disk boundary belong to the actual exterior frontier (X 1489–1496). -/
theorem truncatedTriangle_mem_frontier {n : ℕ} (P : Face n)
    (x : truncatedTriangle P) (t : I)
    (h : t = 0 ∨ t = 1 ∨ ∃ v : Vertex n, x.val.val v = 3 / 4) :
    sphereBand (originalSphereHomeomorph n x.val, facePrismTime t) ∈
      frontier (closedFacePrismUnion n) := by
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure ((sphereBand_mem_closedFacePrismUnion_iff _ _).mpr
    (h.elim (fun ht => Or.inl (by norm_num [facePrismTime, ht]))
      (fun h => h.elim (fun ht => Or.inr (Or.inl (by norm_num [facePrismTime, ht])))
        (fun ⟨v, hv⟩ => Or.inr (Or.inr ⟨v, by
          simpa only [Homeomorph.symm_apply_apply] using hv.ge⟩))))),
    truncatedTriangle_mem_closure_compl P x t⟩

/-- The full unrounded boundary portion over an original triangle,
including all vertical face-disk sectors (X 1489–1496). -/
def triangleBoundary {n : ℕ} (P : Face n) : Set (truncatedTriangle P × I) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ ∃ v : Vertex n, p.1.val.val v = 3 / 4}

/-- The doubled truncated triangle lies on the actual topological
boundary, with its original point inclusion (X 1489–1496). -/
def triangleBoundaryParam {n : ℕ} (P : Face n) (p : triangleBoundary P) :
    frontier (closedFacePrismUnion n) :=
  ⟨sphereBand (originalSphereHomeomorph n p.val.1.val, facePrismTime p.val.2),
    truncatedTriangle_mem_frontier P p.val.1 p.val.2 p.property⟩

/-- Continuity of the entire boundary parametrization over a triangle
(X 1489–1496). -/
theorem continuous_triangleBoundaryParam {n : ℕ} (P : Face n) :
    Continuous (triangleBoundaryParam P) :=
  (continuous_sphereBand.comp
    (((originalSphereHomeomorph n).continuous.comp
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).prodMk
        (continuous_facePrismTime.comp (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _

/-- Distinct boundary points retain all original triangle and height
coordinates; no additional quotient is imposed (X 1489–1496). -/
theorem triangleBoundaryParam_injective {n : ℕ} (P : Face n) :
    Function.Injective (triangleBoundaryParam P) :=
  fun p _q h => Subtype.ext (Prod.ext
    (Subtype.ext ((originalSphereHomeomorph n).injective
      (((sphereBand_eq_iff _ _).mp (congrArg Subtype.val h)).2
        (facePrismTime_ne_zero p.val.2) (facePrismTime_ne_one p.val.2))))
    (facePrismTime_injective ((sphereBand_eq_iff _ _).mp (congrArg Subtype.val h)).1))

end ExoticS4.KnotBar.Pants
