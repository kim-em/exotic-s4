import ExoticS4.Paper.Manifold.KnotBarAnnulusInverse

/-!
# The annuli and central regions cover the C7 exterior boundary

Every point of an original truncated triangle is either in its central
hexagon or in one of the three closed edge strips. Inverting the strip
coordinates proves exhaustion of the actual exterior frontier
(X 1489–1496).
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Each vertex of a triangle is opposite a unique geometric side;
the existence statement here retains the original side label
(X 1493–1496). -/
theorem exists_opposite_pants_edge {n : ℕ} (P : Face n) (v : Vertex n)
    (hv : v ∈ faceVertices P) :
    ∃ r : Fin 3, faceVertices P = insert v (edgeVertices (pants P r)) ∧
      v ∉ edgeVertices (pants P r) := by
  obtain ⟨h01, h12, h02, _⟩ := face_incidence P
  simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨1, by rw [edgeVertices_pants_one]; rfl, by
      simp [edgeVertices_pants_one, h01, h02]⟩
  · exact ⟨2, by
      rw [edgeVertices_pants_two]
      ext w
      simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton]
      tauto, by
      simp [edgeVertices_pants_two, Ne.symm h01, h12]⟩
  · exact ⟨0, by
      rw [edgeVertices_pants_zero]
      ext w
      simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton]
      tauto, by
      simp [edgeVertices_pants_zero, Ne.symm h02, Ne.symm h12]⟩

/-- A point outside the central hexagon has actual annular strip
coordinates for an original side of that same triangle (X 1489–1496). -/
theorem truncatedTriangle_exists_annulus {n : ℕ} (P : Face n)
    (x : truncatedTriangle P) (hx : x.val ∉ trimmedTriangle P) :
    ∃ (j : Fin 3) (s r : I), meridianAnnulusPoint (pants P j) s r = x.val := by
  have hv : ∃ v ∈ faceVertices P, x.val.val v < 1 / 16 := by
    simpa only [trimmedTriangle, mem_ofPred_eq, x.property, true_and,
      not_forall, not_le, exists_prop] using hx
  obtain ⟨v, hv, hsmall⟩ := hv
  obtain ⟨j, _hj, hnot⟩ := exists_opposite_pants_edge P v hv
  have hk : v = edgeLinkVertex (pants P j) (edgeLinkSide P j) := by
    have hm := (edgeLinkSide_vertices P j) ▸ hv
    exact (Finset.mem_insert.mp hm).resolve_right hnot
  have hp := exists_meridianAnnulusPoint (pants P j) (edgeLinkSide P j)
    ⟨x.val, (edgeLinkSide_face P j) ▸ x.property⟩ (by simpa only [← hk] using hsmall.le)
  exact hp.elim fun s hs => hs.elim fun r hr => ⟨j, s, r, hr⟩

/-- A face-disk equality in a meridian strip is exactly a vertical
side of its rectangle (X 1489–1496). -/
theorem meridianAnnulusPoint_disk_side {n : ℕ} (e : Edge n) (s r : I)
    (v : Vertex n) (hv : (meridianAnnulusPoint e s r).val v = 3 / 4) :
    s = 0 ∨ s = 1 := by
  have hd : 0 < 1 / 2 + meridianNormalRadius r := by
    linarith [(meridianNormalRadius_bounds r).1]
  by_cases hi : (edge e).1 = v
  · left
    have hf : 3 / 4 - (1 / 2 + meridianNormalRadius r) * s.val = 3 / 4 :=
      (meridianAnnulusPoint_fst e s r).symm.trans (hi.symm ▸ hv)
    exact Subtype.ext (show s.val = 0 by nlinarith)
  by_cases hj : (edge e).2 = v
  · right
    have hf : 1 / 4 - meridianNormalRadius r +
        (1 / 2 + meridianNormalRadius r) * s.val = 3 / 4 :=
      (meridianAnnulusPoint_snd e s r).symm.trans (hj.symm ▸ hv)
    exact Subtype.ext (show s.val = 1 by nlinarith)
  · exact False.elim (by linarith [meridianAnnulusPoint_not_endpoint_le e s r v hi hj])

/-- The smaller central double-hexagon regions and the actual closed
meridian annuli cover the entire actual exterior boundary, including
all seams and vertical sectors (X 1489–1496). -/
theorem exteriorMeridianAnnuli_regions_cover {n : ℕ}
    (z : frontier (closedFacePrismUnion n)) :
    (∃ P : Face n, z ∈ range (trimmedTriangleBoundaryParam P)) ∨
      ∃ e : Edge n, z ∈ range (exteriorMeridianAnnulus e) := by
  obtain ⟨P, p, hp⟩ := triangleBoundaryParam_cover z
  by_cases hx : p.val.1.val ∈ trimmedTriangle P
  · exact Or.inl ⟨P, ⟨⟨(⟨p.val.1.val, hx⟩, p.val.2), p.property⟩, hp⟩⟩
  · obtain ⟨j, s, r, hr⟩ := truncatedTriangle_exists_annulus P p.val.1 hx
    have hper : s = 0 ∨ s = 1 ∨ p.val.2 = 0 ∨ p.val.2 = 1 := by
      rcases p.property with h | h | ⟨v, hv⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact (meridianAnnulusPoint_disk_side (pants P j) s r v (hr.symm ▸ hv)).elim
          Or.inl (fun h => Or.inr (Or.inl h))
    obtain ⟨a, ha⟩ := RectangularCircle.exists_coord s p.val.2 hper
    exact Or.inr ⟨pants P j, (a, r), (Subtype.ext (by
      change sphereBand (_, _) = _
      simp only [ha, hr]
      exact congrArg Subtype.val hp))⟩

/-- Exact exhaustion as an equality of subsets of the actual boundary
(X 1489–1496). -/
theorem exteriorMeridianAnnuli_regions_union (n : ℕ) :
    (⋃ P : Face n, range (trimmedTriangleBoundaryParam P)) ∪
      (⋃ e : Edge n, range (exteriorMeridianAnnulus e)) = univ := by
  apply eq_univ_of_forall
  intro z
  exact (exteriorMeridianAnnuli_regions_cover z).elim
    (fun ⟨P, hP⟩ => Or.inl (mem_iUnion.mpr ⟨P, hP⟩))
    (fun ⟨e, he⟩ => Or.inr (mem_iUnion.mpr ⟨e, he⟩))

end ExoticS4.KnotBar.Pants
