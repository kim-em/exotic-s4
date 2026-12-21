import ExoticS4.Paper.Manifold.KnotBarPantsSphere
import ExoticS4.Paper.Manifold.KnotBarPantsRefinementIncidence
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# The embedded C7 dual graph

The dual graph in X 1489–1496 consists of the barycentric segments from
each edge centre to its incident triangle centres. It is a closed
subspace of the realized two-sphere, with the original C7 incidence labels.
No regular neighborhood, smooth exterior, or comparison with the chosen
solid's disk system is inferred from this embedding.
-/

open PreAbstractSimplicialComplex ExoticS4.FiniteSimplicial
open AbstractSimplicialComplex

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Every original vertex still occurs away from the refined triangle
(X 1489–1504). -/
theorem Seed.vertices_away_patch : ∀ v : Fin 28, ∃ P : Fin 52,
    P ≠ 51 ∧ v ∈ ({Seed.face P 0, Seed.face P 1, Seed.face P 2} : Finset (Fin 28)) := by
  decide +kernel

/-- Every vertex occurs in a specified triangle (X 1489–1504). -/
theorem vertex_mem_triangle {n : ℕ} (v : Vertex n) :
    ∃ P : Face n, v ∈ faceVertices P := by
  cases v with
  | inl v =>
    obtain ⟨P, hP, hv⟩ := Seed.vertices_away_patch v
    exact ⟨.inl P, by simpa [faceVertices, face, hP] using hv⟩
  | inr j => exact ⟨.inr (j, 0), by simp [faceVertices, face]⟩

/-- No isolated unused vertices are added to the actual sphere complex
(X 1489–1504). -/
theorem singleton_mem_sphereComplex {n : ℕ} (v : Vertex n) :
    ({v} : Finset (Vertex n)) ∈ sphereComplex n := by
  obtain ⟨P, hP⟩ := vertex_mem_triangle v
  exact ⟨Finset.singleton_nonempty v, faceVertices P,
    Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩, Finset.singleton_subset_iff.mpr hP⟩

/-- The same sphere complex, bundled with all of its vertices
(X 1489–1504). -/
def sphereAbstractComplex (n : ℕ) : AbstractSimplicialComplex (Vertex n) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Vertex n)
    (sphereComplex n) singleton_mem_sphereComplex

/-- Intrinsic weak realization and the containing-simplex realization are
homeomorphic, without changing the complex (X 1489–1504). -/
def sphereIntrinsicHomeomorph (n : ℕ) :
    Realization (sphereAbstractComplex n) ≃ₜ SphereRealization n :=
  (((Homeomorph.Set.univ _).symm.trans
    (Homeomorph.setCongr (s := Set.univ)
      (t := {x : Realization (sphereAbstractComplex n) | x.val.support ∈ sphereComplex n})
      (Set.eq_univ_of_forall
      (fun x : Realization (sphereAbstractComplex n) => support_mem _ x)).symm)).trans
    ((sphereComplex n).topRealizationHomeomorph (A := sphereAbstractComplex n) le_rfl).symm)

/-- The vertex set of an original edge (X 1490–1496). -/
def edgeVertices {n : ℕ} (e : Edge n) : Finset (Vertex n) := {(edge e).1, (edge e).2}

/-- Each specified triangle is an actual face of the sphere (X 1489–1504). -/
theorem faceVertices_mem {n : ℕ} (P : Face n) : faceVertices P ∈ sphereComplex n :=
  ⟨by simp [faceVertices], faceVertices P,
    Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩, Finset.Subset.rfl⟩

/-- The side assigned to each leg is contained in its actual triangle
(X 1490–1496). -/
theorem edgeVertices_pants_subset {n : ℕ} (P : Face n) (r : Fin 3) :
    edgeVertices (pants P r) ⊆ faceVertices P := by
  obtain ⟨_, _, _, h₀, h₁, h₂⟩ := face_incidence P
  fin_cases r
  · rcases Sym2.eq_iff.mp h₀ with h | h <;>
      simp [edgeVertices, faceVertices, h.1, h.2, Finset.subset_iff]
  · rcases Sym2.eq_iff.mp h₁ with h | h <;>
      simp [edgeVertices, faceVertices, h.1, h.2, Finset.subset_iff]
  · rcases Sym2.eq_iff.mp h₂ with h | h <;>
      simp [edgeVertices, faceVertices, h.1, h.2, Finset.subset_iff]

/-- Every specified edge is a face of the actual sphere complex
(X 1490–1496). -/
theorem edgeVertices_mem {n : ℕ} (e : Edge n) : edgeVertices e ∈ sphereComplex n := by
  obtain ⟨r, hr⟩ := (mem_incident (incident e).1 e).mpr (Or.inl rfl)
  have hsub : edgeVertices e ⊆ faceVertices (incident e).1 := by
    simpa only [hr] using edgeVertices_pants_subset (incident e).1 r
  exact ((sphereComplex n).isRelLowerSet_faces (faceVertices_mem (incident e).1)).2
    hsub (by simp [edgeVertices])

/-- Triangle centres, as vertices of the barycentric subdivision
(X 1490–1496). -/
def dualVertex {n : ℕ} (P : Face n) : TauCeti.SetLike.Face (sphereAbstractComplex n) :=
  ⟨faceVertices P, faceVertices_mem P⟩

/-- Edge centres, as vertices of the barycentric subdivision
(X 1490–1496). -/
def dualEdgeCentre {n : ℕ} (e : Edge n) : TauCeti.SetLike.Face (sphereAbstractComplex n) :=
  ⟨edgeVertices e, edgeVertices_mem e⟩

/-- A dual half edge joins an edge centre to its incident triangle centre
(X 1490–1496). -/
def dualHalfEdge {n : ℕ} (p : Face n × Fin 3) :
    Finset (TauCeti.SetLike.Face (sphereAbstractComplex n)) :=
  {dualEdgeCentre (pants p.1 p.2), dualVertex p.1}

/-- The barycentric dual graph: the full subcomplex on the edge and
triangle centres, omitting the original vertices (X 1490–1496). -/
def dualGraphComplex (n : ℕ) :
    PreAbstractSimplicialComplex (TauCeti.SetLike.Face (sphereAbstractComplex n)) where
  faces := {τ | τ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex ∧
        ∀ σ ∈ τ, 2 ≤ σ.val.card}
  isRelLowerSet_faces := fun _ h =>
    ⟨((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex).isRelLowerSet_faces h.1).1,
      fun _ hsub hne =>
        ⟨((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          (sphereAbstractComplex n).toPreAbstractSimplicialComplex).isRelLowerSet_faces
            h.1).2 hsub hne, fun σ hσ => h.2 σ (hsub hσ)⟩⟩

/-- The dual graph is a subcomplex of the actual subdivision (X 1490–1496). -/
theorem dualGraphComplex_le (n : ℕ) :
    dualGraphComplex n ≤
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (sphereAbstractComplex n).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
  fun _ h => h.1

/-- The original edge of each pants leg has two distinct vertices
(X 1490–1496). -/
theorem card_edgeVertices_pants {n : ℕ} (P : Face n) (r : Fin 3) :
    (edgeVertices (pants P r)).card = 2 := by
  obtain ⟨ha, hb, hc, h₀, h₁, h₂⟩ := face_incidence P
  fin_cases r
  · rcases Sym2.eq_iff.mp h₀ with h | h <;> simp [edgeVertices, h.1, h.2, ha, ha.symm]
  · rcases Sym2.eq_iff.mp h₁ with h | h <;> simp [edgeVertices, h.1, h.2, hb, hb.symm]
  · rcases Sym2.eq_iff.mp h₂ with h | h <;> simp [edgeVertices, h.1, h.2, hc, hc.symm]

/-- Every specified dual half edge belongs to the embedded dual graph,
with exactly the original pants incidence (X 1490–1496). -/
theorem dualHalfEdge_mem {n : ℕ} (p : Face n × Fin 3) :
    dualHalfEdge p ∈ dualGraphComplex n := by
  constructor
  · exact (TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff _ _).mpr
      (Or.inl (edgeVertices_pants_subset p.1 p.2))
  · intro σ hσ
    simp only [dualHalfEdge, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · exact (card_edgeVertices_pants p.1 p.2).ge
    · exact (card_faceVertices p.1).ge.trans' (by decide)

/-- The actual weak geometric realization of the C7 dual graph
(X 1490–1496). -/
abbrev DualGraph (n : ℕ) :=
  {x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex) //
    x.val.support ∈ dualGraphComplex n}

/-- The barycentric subdivision of the actual triangulation is a sphere
(X 1490–1496). -/
def subdivisionSphereHomeomorph (n : ℕ) :
    Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (barycentricSubdivisionRealizationHomeomorph (sphereAbstractComplex n)).trans
    ((sphereIntrinsicHomeomorph n).trans (sphereHomeomorph n))

/-- The actual placement of the dual graph in the unit sphere
(X 1490–1496). -/
def dualGraphInSphere (n : ℕ) : DualGraph n →
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  subdivisionSphereHomeomorph n ∘ Subtype.val

/-- The constructed graph is a closed embedded subspace of the two-sphere
(X 1490–1496). This supplies neither a smooth regular neighborhood nor its exterior. -/
theorem isClosedEmbedding_dualGraphInSphere (n : ℕ) :
    Topology.IsClosedEmbedding (dualGraphInSphere n) :=
  (subdivisionSphereHomeomorph n).isClosedEmbedding.comp
    ((isClosed_setOf_support_mem (dualGraphComplex_le n)).isClosedEmbedding_subtypeVal)

/-- Every simplex of the actual sphere has at most three vertices
(X 1489–1504). -/
theorem card_le_three_of_mem_sphereComplex {n : ℕ} {σ : Finset (Vertex n)}
    (hσ : σ ∈ sphereComplex n) : σ.card ≤ 3 := by
  obtain ⟨_, τ, hτ, hστ⟩ := hσ
  obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hτ
  exact (Finset.card_le_card hστ).trans (card_faceVertices P).le

/-- The constructed dual subcomplex is a graph: every simplex has at most
two vertices (X 1490–1496). -/
theorem card_le_two_of_mem_dualGraphComplex {n : ℕ}
    {τ : Finset (TauCeti.SetLike.Face (sphereAbstractComplex n))}
    (hτ : τ ∈ dualGraphComplex n) : τ.card ≤ 2 := by
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff').mp hτ.1
  have hinj : Set.InjOn (fun σ : TauCeti.SetLike.Face (sphereAbstractComplex n) => σ.val.card)
      (τ : Set _) := by
    intro σ hσ ρ hρ he
    rcases hchain.2 σ hσ ρ hρ with h | h
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le h he.ge)
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le h he.le).symm
  have hsub : τ.image (fun σ => σ.val.card) ⊆ ({2, 3} : Finset ℕ) := by
    intro k hk
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hk
    have hlo := hτ.2 σ hσ
    have hhi := card_le_three_of_mem_sphereComplex σ.property
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    τ.card = (τ.image (fun σ => σ.val.card)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({2, 3} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 2 := by decide

end ExoticS4.KnotBar.Pants
