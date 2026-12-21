import ExoticS4.Paper.Manifold.KnotBarEdgeLinks
import ExoticS4.Paper.Manifold.KnotBarPantsCuffSides

/-!
# Original triangulation incidence on the C7 exterior boundary

The two actual transverse triangles at each edge are precisely its two
original labelled triangles. This identifies the annular boundary circles
with the legs of the truncated-triangle regions (X 1489–1496).
-/

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The first pants side retains its original two geometric vertices
(X 1493–1496). -/
theorem edgeVertices_pants_zero {n : ℕ} (P : Face n) :
    edgeVertices (pants P 0) = {face P 0, face P 1} := by
  simpa only [edgeVertices, Sym2.toFinset_mk_eq] using
    congrArg Sym2.toFinset (face_incidence P).2.2.2.1

/-- The second pants side retains its original two vertices (X 1493–1496). -/
theorem edgeVertices_pants_one {n : ℕ} (P : Face n) :
    edgeVertices (pants P 1) = {face P 1, face P 2} := by
  simpa only [edgeVertices, Sym2.toFinset_mk_eq] using
    congrArg Sym2.toFinset (face_incidence P).2.2.2.2.1

/-- The third pants side retains its original two vertices (X 1493–1496). -/
theorem edgeVertices_pants_two {n : ℕ} (P : Face n) :
    edgeVertices (pants P 2) = {face P 0, face P 2} := by
  simpa only [edgeVertices, Sym2.toFinset_mk_eq] using
    congrArg Sym2.toFinset (face_incidence P).2.2.2.2.2

/-- Geometric edge containment is exactly the original pants-side
incidence (X 1493–1496). -/
theorem edgeVertices_subset_faceVertices_iff {n : ℕ} (e : Edge n) (P : Face n) :
    edgeVertices e ⊆ faceVertices P ↔ ∃ r : Fin 3, pants P r = e := by
  constructor
  · intro h
    simp only [edgeVertices, faceVertices, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with ⟨h₁, h₂⟩
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
    · exact False.elim (edge_endpoints_ne e (h₁.trans h₂.symm))
    · exact ⟨0, edgeVertices_injective n ((edgeVertices_pants_zero P).trans
        (by simp only [edgeVertices, h₁, h₂]))⟩
    · exact ⟨2, edgeVertices_injective n ((edgeVertices_pants_two P).trans
        (by simp only [edgeVertices, h₁, h₂]))⟩
    · exact ⟨0, edgeVertices_injective n ((edgeVertices_pants_zero P).trans
        (by simp only [edgeVertices, h₁, h₂, Finset.pair_comm]))⟩
    · exact False.elim (edge_endpoints_ne e (h₁.trans h₂.symm))
    · exact ⟨1, edgeVertices_injective n ((edgeVertices_pants_one P).trans
        (by simp only [edgeVertices, h₁, h₂]))⟩
    · exact ⟨2, edgeVertices_injective n ((edgeVertices_pants_two P).trans
        (by simp only [edgeVertices, h₁, h₂, Finset.pair_comm]))⟩
    · exact ⟨1, edgeVertices_injective n ((edgeVertices_pants_one P).trans
        (by simp only [edgeVertices, h₁, h₂, Finset.pair_comm]))⟩
    · exact False.elim (edge_endpoints_ne e (h₁.trans h₂.symm))
  · rintro ⟨r, rfl⟩
    exact edgeVertices_pants_subset P r

/-- Each actual transverse triangle is incident to its original edge
(X 1493–1496). -/
theorem edgeLinkFace_incident {n : ℕ} (e : Edge n) (b : Bool) :
    edgeLinkFace e b = (incident e).1 ∨ edgeLinkFace e b = (incident e).2 :=
  (mem_incident _ e).mp ((edgeVertices_subset_faceVertices_iff e _).mp
    ((edgeLinkFace_vertices e b).symm ▸ Finset.subset_insert _ _))

/-- The two actual transverse triangles have different vertex sets
(X 1489–1496). -/
theorem edgeLinkFace_vertices_ne {n : ℕ} (e : Edge n) :
    faceVertices (edgeLinkFace e false) ≠ faceVertices (edgeLinkFace e true) :=
  fun h =>
    let hv := h ▸ ((edgeLinkFace_vertices e false).symm ▸ Finset.mem_insert_self
      (edgeLinkVertex e false) (edgeVertices e))
    let hc : edgeLinkVertex e false = edgeLinkVertex e true ∨
        edgeLinkVertex e false ∈ edgeVertices e := by
      simpa only [edgeLinkFace_vertices, Finset.mem_insert] using hv
    hc.elim (edgeLinkVertex_ne e) (edgeLinkVertex_notMem e false)

/-- Their original triangle labels are also different (X 1489–1496). -/
theorem edgeLinkFace_ne {n : ℕ} (e : Edge n) : edgeLinkFace e false ≠ edgeLinkFace e true :=
  fun h => edgeLinkFace_vertices_ne e (congrArg faceVertices h)

/-- Every originally incident triangle is one of the two actual
transverse triangles (X 1493–1496). -/
theorem exists_edgeLinkFace_eq {n : ℕ} (e : Edge n) (P : Face n)
    (hP : ∃ r : Fin 3, pants P r = e) : ∃ b : Bool, P = edgeLinkFace e b :=
  let hp := (mem_incident P e).mp hP
  let h₀ := edgeLinkFace_incident e false
  let h₁ := edgeLinkFace_incident e true
  let hn := edgeLinkFace_ne e
  if h : P = edgeLinkFace e false then ⟨false, h⟩ else ⟨true, by grind only⟩

private theorem edgeLinkFace_vertices_injective {n : ℕ} (e : Edge n) :
    Function.Injective (fun b => faceVertices (edgeLinkFace e b)) :=
  fun b c => match b, c with
    | false, false => fun _ => rfl
    | true, true => fun _ => rfl
    | false, true => fun h => False.elim (edgeLinkFace_vertices_ne e h)
    | true, false => fun h => False.elim (edgeLinkFace_vertices_ne e h.symm)

/-- Distinct original triangle labels give distinct actual triangles
of the specified sphere (X 1489–1496). -/
theorem faceVertices_injective (n : ℕ) : Function.Injective (faceVertices (n := n)) := by
  intro P Q h
  obtain ⟨b, hb⟩ := exists_edgeLinkFace_eq (pants P 0) P ⟨0, rfl⟩
  obtain ⟨c, hc⟩ := exists_edgeLinkFace_eq (pants P 0) Q
    ((edgeVertices_subset_faceVertices_iff _ _).mp (h ▸ edgeVertices_pants_subset P 0))
  exact hb.trans ((congrArg (edgeLinkFace (pants P 0))
    (edgeLinkFace_vertices_injective (pants P 0)
      (by simpa only [← hb, ← hc] using h))).trans hc.symm)

/-- The actual transverse side selected by each original pants leg.
This labels the two annulus boundary circles, without selecting a
positive peripheral orientation (X 1493–1496). -/
def edgeLinkSide {n : ℕ} (P : Face n) (r : Fin 3) : Bool :=
  Classical.choose (exists_edgeLinkFace_eq (pants P r) P ⟨r, rfl⟩)

/-- Every original leg lies on its own actual incident triangle
(X 1493–1496). -/
theorem edgeLinkSide_face {n : ℕ} (P : Face n) (r : Fin 3) :
    P = edgeLinkFace (pants P r) (edgeLinkSide P r) :=
  Classical.choose_spec (exists_edgeLinkFace_eq (pants P r) P ⟨r, rfl⟩)

/-- The actual third vertex and the two original endpoints are exactly
the given triangle vertices (X 1493–1496). -/
theorem edgeLinkSide_vertices {n : ℕ} (P : Face n) (r : Fin 3) :
    faceVertices P = insert (edgeLinkVertex (pants P r) (edgeLinkSide P r))
      (edgeVertices (pants P r)) :=
  (congrArg faceVertices (edgeLinkSide_face P r)).trans (edgeLinkFace_vertices _ _)

/-- The two actual side labels remain distinct (X 1493–1496). -/
theorem edgeLinkFace_injective {n : ℕ} (e : Edge n) : Function.Injective (edgeLinkFace e) :=
  fun b c => match b, c with
    | false, false => fun _ => rfl
    | true, true => fun _ => rfl
    | false, true => fun h => False.elim (edgeLinkFace_ne e h)
    | true, false => fun h => False.elim (edgeLinkFace_ne e h.symm)

/-- The actual annulus endpoints are in bijection with all original
triangle legs, preserving each specified edge (X 1493–1496). -/
def edgeLinkSideEquiv (n : ℕ) : (Face n × Fin 3) ≃ (Edge n × Bool) :=
  Equiv.ofBijective (fun p => (pants p.1 p.2, edgeLinkSide p.1 p.2)) (by
    constructor
    · rintro ⟨P, r⟩ ⟨Q, s⟩ h
      have he : pants P r = pants Q s := congrArg Prod.fst h
      have hb : edgeLinkSide P r = edgeLinkSide Q s := congrArg Prod.snd h
      have hf : P = Q := (show P = edgeLinkFace (pants Q s) (edgeLinkSide Q s) by
        simpa only [he, hb] using edgeLinkSide_face P r).trans (edgeLinkSide_face Q s).symm
      exact Prod.ext hf (pants_injective Q (by simpa only [hf] using he))
    · rintro ⟨e, b⟩
      let P := edgeLinkFace e b
      obtain ⟨r, hr⟩ := (edgeVertices_subset_faceVertices_iff e P).mp
        ((edgeLinkFace_vertices e b).symm ▸ Finset.subset_insert _ _)
      have hb : edgeLinkSide P r = b := edgeLinkFace_injective e
        (by simpa only [hr] using (edgeLinkSide_face P r).symm)
      exact ⟨(P, r), Prod.ext hr hb⟩)

/-- Change between the actual transverse-triangle order and the
original incident-face order at an edge (X 1493–1496). This is constant
along the whole edge annulus. -/
def edgeLinkIncidentReversed {n : ℕ} (e : Edge n) : Bool :=
  decide (edgeLinkFace e false = (incident e).2)

/-- The two possible transverse triangles differ by exactly one
incident-face reversal (X 1493–1496). -/
theorem edgeLinkFace_incident_side {n : ℕ} (e : Edge n) (b : Bool) :
    decide (edgeLinkFace e b = (incident e).2) = xor (edgeLinkIncidentReversed e) b := by
  have h₀ := edgeLinkFace_incident e false
  have h₁ := edgeLinkFace_incident e true
  have hn := edgeLinkFace_ne e
  have hi := incident_distinct e
  cases b <;> grind [edgeLinkIncidentReversed]

/-- The constant angular reversal that compares the actual annulus
coordinate with the oriented incidence convention (X 1493–1496). -/
def edgeLinkMeridianReversed {n : ℕ} (e : Edge n) : Bool :=
  xor (edgeReversed e) (edgeLinkIncidentReversed e)

/-- The signed leg convention and the actual transverse side differ
by one fixed angular reversal per cuff (X 1493–1496). This is a finite
incidence comparison, not a smooth positive-boundary assertion. -/
theorem cuffSide_eq_edgeLinkSide {n : ℕ} (P : Face n) (r : Fin 3) :
    cuffSide P r = xor (edgeLinkMeridianReversed (pants P r)) (edgeLinkSide P r) := by
  rw [cuffSide_eq_xor, edgeLinkMeridianReversed, Bool.xor_assoc]
  exact congrArg (xor (edgeReversed (pants P r)))
    (by simpa only [← edgeLinkSide_face P r] using
      edgeLinkFace_incident_side (pants P r) (edgeLinkSide P r))

end ExoticS4.KnotBar.Pants
