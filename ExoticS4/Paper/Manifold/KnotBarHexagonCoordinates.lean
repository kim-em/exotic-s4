import ExoticS4.Paper.Manifold.KnotBarExteriorIntersections

/-!
# Common affine coordinates for the C7 central hexagons

The three barycentric coordinates identify each trimmed triangle with
one fixed planar hexagon, retaining the six closed sides (X 1489–1496).
These are topological coordinates on the actual finite realization.
No smoothness of its map into the ambient sphere is asserted.
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The common planar hexagon of the central triangle pieces
(X 1489–1496). -/
def centralHexagon : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (1 / 16) (3 / 4) ∧ p.2 ∈ Icc (1 / 16) (3 / 4) ∧
    1 - p.1 - p.2 ∈ Icc (1 / 16) (3 / 4)}

/-- All three original vertex coordinates sum to one on the central
hexagon (X 1489–1496). -/
theorem trimmedTriangle_coordinate_sum {n : ℕ} (P : Face n) (x : trimmedTriangle P) :
    x.val.val (face P 0) + x.val.val (face P 1) + x.val.val (face P 2) = 1 := by
  simpa [faceVertices, (face_incidence P).1, (face_incidence P).2.1,
    (face_incidence P).2.2.1, add_comm, add_left_comm, add_assoc] using
    Realization.sum_eq_one_of_support_subset (sphereAbstractComplex n) x.val x.property.1.1

/-- The first two barycentric coordinates determine a point of the
fixed planar hexagon (X 1489–1496). -/
def trimmedTriangleCoordinates {n : ℕ} (P : Face n) (x : trimmedTriangle P) :
    centralHexagon :=
  ⟨(x.val.val (face P 0), x.val.val (face P 1)),
    ⟨⟨x.property.2 _ (by simp [faceVertices]), x.property.1.2 _⟩,
      ⟨x.property.2 _ (by simp [faceVertices]), x.property.1.2 _⟩,
      by
        convert (show x.val.val (face P 2) ∈ Icc (1 / 16) (3 / 4) from
          ⟨x.property.2 _ (by simp [faceVertices]), x.property.1.2 _⟩) using 1;
          linarith [trimmedTriangle_coordinate_sum P x]⟩⟩

/-- The affine inverse expressed in the three original vertex labels
(X 1489–1496). -/
def centralHexagonWeights {n : ℕ} (P : Face n) (q : centralHexagon) : Vertex n →₀ ℝ :=
  Finsupp.single (face P 0) q.val.1 + Finsupp.single (face P 1) q.val.2 +
    Finsupp.single (face P 2) (1 - q.val.1 - q.val.2)

/-- Affine weights stay in the specified original triangle
(X 1489–1496). -/
theorem centralHexagonWeights_support {n : ℕ} (P : Face n) (q : centralHexagon) :
    (centralHexagonWeights P q).support ⊆ faceVertices P := by
  exact Finsupp.support_add.trans (Finset.union_subset
    (Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_single_subset.trans (by simp [faceVertices]))
      (Finsupp.support_single_subset.trans (by simp [faceVertices]))))
    (Finsupp.support_single_subset.trans (by simp [faceVertices])))

private theorem centralHexagonWeights_nonneg {n : ℕ} (P : Face n) (q : centralHexagon) :
    0 ≤ centralHexagonWeights P q := by
  exact add_nonneg (add_nonneg
    (Finsupp.single_nonneg.mpr (le_trans (by norm_num) q.property.1.1))
    (Finsupp.single_nonneg.mpr (le_trans (by norm_num) q.property.2.1.1)))
    (Finsupp.single_nonneg.mpr (le_trans (by norm_num) q.property.2.2.1))

private theorem centralHexagonWeights_sum {n : ℕ} (P : Face n) (q : centralHexagon) :
    (centralHexagonWeights P q).sum (fun _ z => z) = 1 := by
  simp only [centralHexagonWeights,
    Finsupp.sum_add_index' (h := fun (_ : Vertex n) (z : ℝ) => z)
      (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (h := fun (_ : Vertex n) (z : ℝ) => z) (by rfl)]
  ring

/-- The three weights are exactly the ordered affine coordinates,
including on all six sides (X 1489–1496). -/
theorem centralHexagonWeights_face {n : ℕ} (P : Face n) (q : centralHexagon) (r : Fin 3) :
    centralHexagonWeights P q (face P r) =
      (![q.val.1, q.val.2, 1 - q.val.1 - q.val.2] : Fin 3 → ℝ) r := by
  fin_cases r <;> simp [centralHexagonWeights, (face_incidence P).1,
    (face_incidence P).2.1, (face_incidence P).2.2.1,
    Ne.symm (face_incidence P).1, Ne.symm (face_incidence P).2.1,
    Ne.symm (face_incidence P).2.2.1]

private theorem centralHexagonWeights_mem_Icc {n : ℕ} (P : Face n) (q : centralHexagon)
    (r : Fin 3) : centralHexagonWeights P q (face P r) ∈ Icc (1 / 16) (3 / 4) := by
  rw [centralHexagonWeights_face]
  fin_cases r
  · exact q.property.1
  · exact q.property.2.1
  · exact q.property.2.2

private theorem mem_faceVertices_iff_exists {n : ℕ} (P : Face n) (v : Vertex n) :
    v ∈ faceVertices P ↔ ∃ r : Fin 3, face P r = v := by
  simp [faceVertices, Fin.exists_fin_succ, eq_comm]

private theorem centralHexagonWeights_lower {n : ℕ} (P : Face n) (q : centralHexagon)
    (v : Vertex n) (hv : v ∈ faceVertices P) : 1 / 16 ≤ centralHexagonWeights P q v :=
  let ⟨r, hr⟩ := (mem_faceVertices_iff_exists P v).mp hv
  hr ▸ (centralHexagonWeights_mem_Icc P q r).1

private theorem centralHexagonWeights_upper {n : ℕ} (P : Face n) (q : centralHexagon)
    (v : Vertex n) : centralHexagonWeights P q v ≤ 3 / 4 := by
  by_cases hv : v ∈ faceVertices P
  · exact let ⟨r, hr⟩ := (mem_faceVertices_iff_exists P v).mp hv
          hr ▸ (centralHexagonWeights_mem_Icc P q r).2
  · have hz := Finsupp.notMem_support_iff.mp
      (fun h => hv (centralHexagonWeights_support P q h))
    exact hz ▸ (by norm_num)

/-- The affine inverse lands in the actual trimmed triangle with all
of its closed edges, not just its interior (X 1489–1496). -/
def centralHexagonPoint {n : ℕ} (P : Face n) (q : centralHexagon) : trimmedTriangle P :=
  ⟨⟨centralHexagonWeights P q, mem_realization_iff.mpr
    ⟨faceVertices P, (dualVertex P).property, by
      simpa only [Finset.coe_image] using (mem_standardSimplex_iff.mpr
        ⟨centralHexagonWeights_nonneg P q, centralHexagonWeights_sum P q,
          centralHexagonWeights_support P q⟩)⟩⟩,
    ⟨centralHexagonWeights_support P q, centralHexagonWeights_upper P q⟩,
    centralHexagonWeights_lower P q⟩

/-- Forward coordinates recover both planar coordinates exactly
(X 1489–1496). -/
@[simp] theorem trimmedTriangleCoordinates_centralHexagonPoint {n : ℕ}
    (P : Face n) (q : centralHexagon) :
    trimmedTriangleCoordinates P (centralHexagonPoint P q) = q := by
  exact Subtype.ext (Prod.ext
    (centralHexagonWeights_face P q 0) (centralHexagonWeights_face P q 1))

/-- The inverse recovers every original barycentric coordinate,
including vertices absent from this triangle (X 1489–1496). -/
@[simp] theorem centralHexagonPoint_trimmedTriangleCoordinates {n : ℕ}
    (P : Face n) (x : trimmedTriangle P) :
    centralHexagonPoint P (trimmedTriangleCoordinates P x) = x := by
  refine Subtype.ext (Subtype.ext (Finsupp.ext fun v => ?_))
  by_cases hv : v ∈ faceVertices P
  · obtain ⟨r, rfl⟩ := (mem_faceVertices_iff_exists P v).mp hv
    change centralHexagonWeights P (trimmedTriangleCoordinates P x) (face P r) = _
    rw [centralHexagonWeights_face]
    fin_cases r
    · rfl
    · rfl
    · change 1 - x.val.val (face P 0) - x.val.val (face P 1) = x.val.val (face P 2)
      linarith [trimmedTriangle_coordinate_sum P x]
  · exact (Finsupp.notMem_support_iff.mp (fun h =>
      hv (centralHexagonWeights_support P (trimmedTriangleCoordinates P x) h))).trans
      (Finsupp.notMem_support_iff.mp (fun h => hv (x.property.1.1 h))).symm

/-- The affine coordinates are continuous on the whole closed hexagon
(X 1489–1496). -/
theorem continuous_trimmedTriangleCoordinates {n : ℕ} (P : Face n) :
    Continuous (trimmedTriangleCoordinates P) :=
  (((continuous_apply (face P 0)).comp
    ((continuous_realization_coe _).comp continuous_subtypeVal)).prodMk
    ((continuous_apply (face P 1)).comp
      ((continuous_realization_coe _).comp continuous_subtypeVal))).subtype_mk _

/-- The affine inverse is continuous for the weak realization topology
(X 1489–1496). -/
theorem continuous_centralHexagonPoint {n : ℕ} (P : Face n) :
    Continuous (centralHexagonPoint P) := by
  apply Continuous.subtype_mk
  apply ((sphereAbstractComplex n).isClosedEmbedding_realization_coe
    (Set.toFinite _)).isEmbedding.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro v
  simp only [Function.comp_def, centralHexagonWeights, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> fun_prop

/-- Every central triangle is parametrized by the same closed planar
hexagon, with explicit affine maps in both directions (X 1489–1496). -/
def trimmedTriangleHomeomorph {n : ℕ} (P : Face n) :
    trimmedTriangle P ≃ₜ centralHexagon where
  toFun := trimmedTriangleCoordinates P
  invFun := centralHexagonPoint P
  left_inv := centralHexagonPoint_trimmedTriangleCoordinates P
  right_inv := trimmedTriangleCoordinates_centralHexagonPoint P
  continuous_toFun := continuous_trimmedTriangleCoordinates P
  continuous_invFun := continuous_centralHexagonPoint P

/-- All three ordered vertex coordinates are retained by the
homeomorphism, including the dependent third one (X 1489–1496). -/
theorem trimmedTriangleCoordinates_face {n : ℕ} (P : Face n)
    (x : trimmedTriangle P) (r : Fin 3) :
    (![ (trimmedTriangleCoordinates P x).val.1, (trimmedTriangleCoordinates P x).val.2,
      1 - (trimmedTriangleCoordinates P x).val.1 - (trimmedTriangleCoordinates P x).val.2] :
        Fin 3 → ℝ) r = x.val.val (face P r) :=
  (centralHexagonWeights_face P (trimmedTriangleCoordinates P x) r).symm.trans
    (congrArg (fun y : trimmedTriangle P => y.val.val (face P r))
      (centralHexagonPoint_trimmedTriangleCoordinates P x))

/-- The three face-disk sides are retained exactly, excluding all
vertices outside the original triangle (X 1489–1496). -/
theorem trimmedTriangle_wall_iff {n : ℕ} (P : Face n) (x : trimmedTriangle P) :
    (∃ v : Vertex n, x.val.val v = 3 / 4) ↔
      ∃ r : Fin 3, (![ (trimmedTriangleCoordinates P x).val.1,
        (trimmedTriangleCoordinates P x).val.2,
        1 - (trimmedTriangleCoordinates P x).val.1 -
          (trimmedTriangleCoordinates P x).val.2] : Fin 3 → ℝ) r = 3 / 4 := by
  simp_rw [trimmedTriangleCoordinates_face]
  constructor
  · rintro ⟨v, hv⟩
    have hm : v ∈ faceVertices P := x.property.1.1
      (Finsupp.mem_support_iff.mpr (hv ▸ (by norm_num)))
    obtain ⟨r, rfl⟩ := (mem_faceVertices_iff_exists P v).mp hm
    exact ⟨r, hv⟩
  · rintro ⟨r, hr⟩
    exact ⟨face P r, hr⟩

/-- Two copies of the fixed hexagon joined by its three face-disk
sides. The other three sides give the peripheral circles (X 1489–1496). -/
def centralHexagonBoundary : Set (centralHexagon × I) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ ∃ r : Fin 3,
    (![p.1.val.1, p.1.val.2, 1 - p.1.val.1 - p.1.val.2] : Fin 3 → ℝ) r = 3 / 4}

/-- The whole actual double-hexagon region has one fixed local model.
This retains both cap copies and all three vertical sectors, including
their corners (X 1489–1496). -/
def trimmedTriangleBoundaryHomeomorph {n : ℕ} (P : Face n) :
    trimmedTriangleBoundary P ≃ₜ centralHexagonBoundary :=
  ((trimmedTriangleHomeomorph P).prodCongr (Homeomorph.refl I)).subtype
    (fun p => or_congr Iff.rfl (or_congr Iff.rfl (trimmedTriangle_wall_iff P p.1)))

/-- The common local coordinates retain the actual height coordinate
pointwise (X 1489–1496). -/
@[simp] theorem trimmedTriangleBoundaryHomeomorph_height {n : ℕ} (P : Face n)
    (p : trimmedTriangleBoundary P) :
    (trimmedTriangleBoundaryHomeomorph P p).val.2 = p.val.2 := rfl

/-- The map from the fixed double hexagon onto its actual closed
embedded region on the exterior frontier (X 1489–1496). -/
def centralHexagonRegionHomeomorph {n : ℕ} (P : Face n) :
    centralHexagonBoundary ≃ₜ range (trimmedTriangleBoundaryParam P) :=
  (trimmedTriangleBoundaryHomeomorph P).symm.trans
    (isClosedEmbedding_trimmedTriangleBoundaryParam P).isEmbedding.toHomeomorph

/-- The placement into the exterior is the original finite-geometric
placement with the explicit affine inverse (X 1489–1496). -/
@[simp] theorem centralHexagonRegionHomeomorph_apply {n : ℕ} (P : Face n)
    (p : centralHexagonBoundary) :
    (centralHexagonRegionHomeomorph P p).val =
      trimmedTriangleBoundaryParam P ((trimmedTriangleBoundaryHomeomorph P).symm p) := rfl

/-- The entire peripheral circle of a central region is detected by
its original opposite-vertex coordinate, including its four corners
(X 1493–1496). -/
theorem trimmedTriangleBoundaryParam_mem_leg_iff {n : ℕ} (P : Face n)
    (j : Fin 3) (p : trimmedTriangleBoundary P) :
    trimmedTriangleBoundaryParam P p ∈ range (exteriorTriangleLeg P j) ↔
      p.val.1.val.val (edgeLinkVertex (pants P j) (edgeLinkSide P j)) = 1 / 16 := by
  constructor
  · rintro ⟨a, ha⟩
    have hc := (sphereBand_eq_iff _ _).mp (congrArg Subtype.val ha)
    have hx : meridianAnnulusPoint (pants P j) (RectangularCircle.coord a).1
        (meridianAnnulusEnd (edgeLinkSide P j)) = p.val.1.val :=
      (originalSphereHomeomorph n).injective
        (hc.2 (facePrismTime_ne_zero (RectangularCircle.coord a).2)
          (facePrismTime_ne_one (RectangularCircle.coord a).2))
    exact (congrArg (fun x : Realization (sphereAbstractComplex n) =>
      x.val (edgeLinkVertex (pants P j) (edgeLinkSide P j))) hx).symm.trans
      (meridianAnnulusPoint_end_transverse _ _ _)
  · intro hp
    obtain ⟨s, r, hr⟩ := exists_meridianAnnulusPoint (pants P j) (edgeLinkSide P j)
      ⟨p.val.1.val, (edgeLinkSide_face P j) ▸ p.val.1.property.1⟩ hp.le
    obtain ⟨k, hk, hr'⟩ := meridianAnnulusPoint_in_trimmedTriangle (pants P j) s r P
      (hr.symm ▸ p.val.1.property)
    have hkj : k = j := pants_injective P hk
    subst k
    subst r
    have hper : s = 0 ∨ s = 1 ∨ p.val.2 = 0 ∨ p.val.2 = 1 := by
      rcases p.property with h | h | ⟨v, hv⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact (meridianAnnulusPoint_disk_side (pants P j) s _ v (hr.symm ▸ hv)).elim
          Or.inl (fun h => Or.inr (Or.inl h))
    obtain ⟨a, ha⟩ := RectangularCircle.exists_coord s p.val.2 hper
    refine ⟨a, Subtype.ext ?_⟩
    change sphereBand (originalSphereHomeomorph n
      (meridianAnnulusPoint (pants P j) (RectangularCircle.coord a).1
        (meridianAnnulusEnd (edgeLinkSide P j))),
      facePrismTime (RectangularCircle.coord a).2) =
        sphereBand (originalSphereHomeomorph n p.val.1.val, facePrismTime p.val.2)
    simp only [ha, hr]

/-- The opposite vertex of each displayed leg has the fixed cyclic
index `2,0,1`; it is not a further choice of sphere coordinates
(X 1493–1496). -/
theorem edgeLinkSide_opposite_vertex {n : ℕ} (P : Face n) (j : Fin 3) :
    edgeLinkVertex (pants P j) (edgeLinkSide P j) = face P (![2, 0, 1] j) := by
  have hm : edgeLinkVertex (pants P j) (edgeLinkSide P j) ∈ faceVertices P :=
    (edgeLinkSide_vertices P j).symm ▸ Finset.mem_insert_self _ _
  have hn := edgeLinkVertex_notMem (pants P j) (edgeLinkSide P j)
  simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton] at hm
  fin_cases j
  · change edgeLinkVertex (pants P 0) (edgeLinkSide P 0) ∉ edgeVertices (pants P 0) at hn
    rw [edgeVertices_pants_zero] at hn
    change edgeLinkVertex (pants P 0) (edgeLinkSide P 0) = face P 2
    grind
  · change edgeLinkVertex (pants P 1) (edgeLinkSide P 1) ∉ edgeVertices (pants P 1) at hn
    rw [edgeVertices_pants_one] at hn
    change edgeLinkVertex (pants P 1) (edgeLinkSide P 1) = face P 0
    grind
  · change edgeLinkVertex (pants P 2) (edgeLinkSide P 2) ∉ edgeVertices (pants P 2) at hn
    rw [edgeVertices_pants_two] at hn
    change edgeLinkVertex (pants P 2) (edgeLinkSide P 2) = face P 1
    grind

/-- The three whole peripheral circles of the fixed doubled hexagon,
indexed by the original leg order (X 1493–1496). -/
def centralHexagonPeripheral (j : Fin 3) : Set centralHexagonBoundary :=
  {p | (![p.val.1.val.1, p.val.1.val.2,
    1 - p.val.1.val.1 - p.val.1.val.2] : Fin 3 → ℝ) (![2, 0, 1] j) = 1 / 16}

/-- The common local coordinates preserve each entire original leg,
with its label and all corners (X 1493–1496). -/
theorem centralHexagonRegionHomeomorph_mem_leg_iff {n : ℕ} (P : Face n)
    (j : Fin 3) (p : centralHexagonBoundary) :
    (centralHexagonRegionHomeomorph P p).val ∈ range (exteriorTriangleLeg P j) ↔
      p ∈ centralHexagonPeripheral j := by
  rw [centralHexagonRegionHomeomorph_apply, trimmedTriangleBoundaryParam_mem_leg_iff,
    edgeLinkSide_opposite_vertex]
  change centralHexagonWeights P p.val.1 (face P (![2, 0, 1] j)) = 1 / 16 ↔ _
  rw [centralHexagonWeights_face]
  rfl

end ExoticS4.KnotBar.Pants
