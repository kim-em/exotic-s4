import ExoticS4.Paper.Manifold.KnotBarPantsSeedSphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization

/-!
# The C7 sphere after any number of subdivisions

The actual faceVertices family of X 1489–1504 is a combinatorial sphere.
Its weak geometric realization is therefore homeomorphic to the unit
sphere, for every genus `27+n`. This does not identify its dual-graph
exterior with the chosen solid or its face crossings with reference paths.
-/

open PreAbstractSimplicialComplex ExoticS4.FiniteSimplicial

namespace ExoticS4.KnotBar.Pants

/-- The closed triangle with its given C7 vertices (X 1489–1504). -/
def faceVertices {n : ℕ} (P : Face n) : Finset (Vertex n) :=
  {face P 0, face P 1, face P 2}

/-- The finite generating triangles of the refined sphere (X 1489–1504). -/
def triangles (n : ℕ) : Finset (Finset (Vertex n)) := Finset.univ.image faceVertices

/-- The simplicial complex with exactly the specified C7 triangles
(X 1489–1504). -/
def sphereComplex (n : ℕ) : PreAbstractSimplicialComplex (Vertex n) := complex (triangles n)

/-- All specified triangles have three distinct vertices (X 1489–1504). -/
theorem card_faceVertices {n : ℕ} (P : Face n) : (faceVertices P).card = 3 := by
  simp [faceVertices, (face_incidence P).1, (face_incidence P).2.1,
    (face_incidence P).2.2.1]

/-- A triangle is a maximal simplex in this family (X 1489–1504). -/
theorem faceVertices_subset_iff {n : ℕ} (P Q : Face n) :
    faceVertices P ⊆ faceVertices Q ↔ faceVertices P = faceVertices Q :=
  ⟨fun h => Finset.eq_of_subset_of_card_le h (by rw [card_faceVertices, card_faceVertices]),
    fun h => h ▸ Finset.Subset.rfl⟩

/-- An unchanged triangle retains all its vertices (X 1500–1504). -/
theorem faceVertices_oldFace {n : ℕ} (P : Face n) (hP : P ≠ .inl 51) :
    faceVertices (oldFace P) = (faceVertices P).image oldVertex := by
  simp [faceVertices, unchanged_faces P hP]

set_option maxHeartbeats 2000000 in
-- The seed case checks all 52 original faces.
/-- The distinguished triangle is not repeated elsewhere in the incidence
(X 1500–1504). -/
theorem faceVertices_eq_patch {n : ℕ} (P : Face n) :
    faceVertices P = faceVertices (n := n) (.inl 51) ↔ P = .inl 51 := by
  constructor
  · intro h
    cases P with
    | inl P =>
      by_cases hP : P = 51
      · exact congrArg Sum.inl hP
      · cases n with
        | zero =>
          have hz : ∀ Q : Face 0,
              faceVertices Q = faceVertices (.inl 51) ↔ Q = .inl 51 := by decide +kernel
          exact (hz (.inl P)).mp h
        | succ n =>
          have hm : (.inr (Fin.last n) : Vertex (n + 1)) ∈ faceVertices (.inl 51) := by
            simp [faceVertices, face, tip, Fin.ext_iff]
          rw [← h] at hm
          simp [faceVertices, face, hP] at hm
    | inr P =>
      rcases P with ⟨j, t⟩
      fin_cases t
      · have hm : (.inl 16 : Vertex n) ∈ faceVertices (.inl 51) := by simp [faceVertices, face]
        rw [← h] at hm
        simp [faceVertices, face, tip] at hm
        split_ifs at hm; simp_all
      · have hm : (.inl 20 : Vertex n) ∈ faceVertices (.inl 51) := by simp [faceVertices, face]
        rw [← h] at hm
        simp [faceVertices, face, tip] at hm
        split_ifs at hm; simp_all
  · rintro rfl
    rfl

/-- Under subdivision, the unaltered faces and the three new triangles
exhaust all face labels (X 1500–1504). -/
theorem faces_succ (n : ℕ) :
    (Finset.univ : Finset (Face (n + 1))) =
      ((Finset.univ.erase (.inl 51 : Face n)).image oldFace) ∪
        {(.inl 51 : Face (n + 1)), .inr (Fin.last n, 0), .inr (Fin.last n, 1)} := by
  apply Finset.Subset.antisymm
  · intro P _
    cases P with
    | inl P =>
      by_cases hP : P = 51
      · simp [hP]
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨.inl P, by simp [hP], rfl⟩)
    | inr P =>
      rcases P with ⟨j, t⟩
      refine Fin.lastCases ?_ (fun k => ?_) j
      · fin_cases t <;> simp
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨.inr (k, t), by simp, rfl⟩)
  · exact Finset.subset_univ _

/-- The new triangles, as actual vertex sets, replace just the selected
triangle (X 1500–1504). -/
theorem triangles_succ (n : ℕ) :
    triangles (n + 1) =
      ((Finset.univ.erase (.inl 51 : Face n)).image
        (fun P => (faceVertices P).image oldVertex)) ∪
      {faceVertices (n := n + 1) (.inl 51),
        faceVertices (.inr (Fin.last n, 0)), faceVertices (.inr (Fin.last n, 1))} := by
  rw [triangles, faces_succ, Finset.image_union, Finset.image_image]
  congr 1
  · exact Finset.image_congr fun P hP => faceVertices_oldFace P (Finset.mem_erase.mp hP).1
  · simp

/-- The mapped selected triangle is contained in no other mapped triangle
(X 1500–1504). -/
theorem patch_subset_image_iff {n : ℕ} (P : Face n) :
    (faceVertices (n := n) (.inl 51)).image oldVertex ⊆
        (faceVertices P).image oldVertex ↔ P = .inl 51 := by
  rw [Finset.image_subset_image_iff (oldVertex_injective n), faceVertices_subset_iff, eq_comm,
    faceVertices_eq_patch]

set_option maxHeartbeats 2000000 in
-- Normalize the three explicit stellar subtriangles.
/-- The finite generator formula for the actual next subdivision
(X 1500–1504). -/
theorem starFacets_triangles (n : ℕ) :
    starFacets ((triangles n).image (Finset.image oldVertex))
      ((faceVertices (n := n) (.inl 51)).image oldVertex) (newVertex n) =
        triangles (n + 1) := by
  rw [triangles_succ]
  simp only [starFacets, triangles, Finset.image_image, Finset.filter_image,
    Function.comp_apply, patch_subset_image_iff]
  simp only [Finset.filter_ne', Finset.filter_eq', Finset.mem_univ, ite_true,
    Finset.image_singleton, Finset.singleton_biUnion]
  congr 1
  cases n with
  | zero =>
    simpa [faceVertices, face, oldVertex, newVertex, tip,
      Finset.erase_insert_of_ne, Fin.ext_iff, Fin.last] using
      (triangle_cones (.inl 20 : Vertex 1) (.inl 16) (.inl 18) (.inr 0))
  | succ n =>
    simpa [faceVertices, face, oldVertex, newVertex, tip,
      Finset.erase_insert_of_ne, Fin.ext_iff, Fin.last] using
      (triangle_cones (.inl 20 : Vertex (n + 2)) (.inl 16) (.inr ⟨n, by omega⟩)
        (.inr (Fin.last (n + 1))))

/-- At genus 27 the labelled triangles are exactly the original seed
triangles, under inclusion of the original vertices (X 1489–1504). -/
theorem faceVertices_zero (P : Fin 52) :
    faceVertices (n := 0) (.inl P) =
      ({Seed.face P 0, Seed.face P 1, Seed.face P 2} : Finset (Fin 28)).image Sum.inl := by
  by_cases hP : P = 51
  · subst P
    rfl
  · simp [faceVertices, face, hP]

/-- The initial refined complex has precisely the seed's labels
(X 1489–1504). -/
theorem triangles_zero : triangles 0 = Seed.triangles.image (Finset.image Sum.inl) := by
  apply Finset.ext
  intro τ
  simp only [triangles, Seed.triangles, Finset.image_image, Finset.mem_image,
    Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨P, rfl⟩
    cases P with
    | inl P => exact ⟨P, (faceVertices_zero P).symm⟩
    | inr P => exact Fin.elim0 P.1
  · rintro ⟨P, rfl⟩
    exact ⟨.inl P, faceVertices_zero P⟩

/-- The seed complex is a combinatorial sphere by its explicit stellar
sequence, rather than by Euler characteristic (X 1489–1496). -/
theorem Seed.isCombinatorialSphere_sphereComplex : IsCombinatorialSphere Seed.sphereComplex 2 :=
  Seed.sphereComplex_equivalent.isCombinatorialSphere_iff.mp
    (isCombinatorialSphere_simplexBoundary (by decide))

/-- The new vertex occurs in none of the mapped old faces (X 1500–1504). -/
theorem newVertex_notMem_oldComplex (n : ℕ) :
    ({newVertex n} : Finset (Vertex (n + 1))) ∉ (sphereComplex n).map oldVertex := by
  intro h
  obtain ⟨v, _, hv⟩ := singleton_mem_map_iff.mp h
  exact newVertex_not_old v hv

/-- The selected mapped triangle is a face of the old complex
(X 1500–1504). -/
theorem patch_mem_oldComplex (n : ℕ) :
    (faceVertices (n := n) (.inl 51)).image oldVertex ∈ (sphereComplex n).map oldVertex :=
  mem_map_iff.mpr ⟨faceVertices (.inl 51),
    ⟨by simp [faceVertices], faceVertices (.inl 51),
      Finset.mem_image.mpr ⟨.inl 51, Finset.mem_univ _, rfl⟩, Finset.Subset.rfl⟩, rfl⟩

/-- The entire refined complex is the stellar subdivision of the preceding
complex at the selected triangle (X 1500–1504). -/
theorem sphereComplex_succ (n : ℕ) :
    sphereComplex (n + 1) =
      stellarSubdivision ((sphereComplex n).map oldVertex)
        ((faceVertices (n := n) (.inl 51)).image oldVertex) (newVertex n) := by
  rw [sphereComplex, ← starFacets_triangles, complex_starFacets, ← complex_image]
  · rfl
  · rw [← complex_image]
    exact newVertex_notMem_oldComplex n

/-- The given triangulation is a combinatorial two-sphere in every genus
`27+n` (X 1489–1504). -/
theorem isCombinatorialSphere_sphereComplex (n : ℕ) :
    IsCombinatorialSphere (sphereComplex n) 2 := by
  induction n with
  | zero =>
    rw [sphereComplex, triangles_zero, ← complex_image]
    exact Seed.isCombinatorialSphere_sphereComplex.map Sum.inl Sum.inl_injective
  | succ n ih =>
    rw [sphereComplex_succ]
    exact (ih.map oldVertex (oldVertex_injective n)).stellarSubdivision
      (patch_mem_oldComplex n) (newVertex_notMem_oldComplex n)

/-- The weak polyhedron of all specified triangles (X 1489–1504). -/
abbrev SphereRealization (n : ℕ) :=
  {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Vertex n)) //
    x.val.support ∈ sphereComplex n}

/-- A geometric realization of the actual C7 triangulation as the unit
sphere, for every stabilized genus (X 1489–1504). -/
noncomputable def sphereHomeomorph (n : ℕ) : SphereRealization n ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Classical.choice ((isCombinatorialSphere_sphereComplex n).nonempty_homeomorph_sphere
    (fun _ h => TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      ((sphereComplex n).isRelLowerSet_faces.prop_of_mem h)))

end ExoticS4.KnotBar.Pants
