import ExoticS4.Paper.Manifold.KnotBarExteriorDecomposition

/-!
# Exact intersections of C7 annuli and central regions

An annulus meets a central double-hexagon region precisely in the
prescribed whole leg circle when the original edge is incident to that
triangle. There are no other intersections, including at corners
(X 1489–1496).
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

private theorem normal_parameter_eq_end (b : Bool) (r : I)
    (h : 1 / 16 ≤ if b then meridianPositiveWeight r else meridianNegativeWeight r) :
    r = meridianAnnulusEnd b := by
  cases b
  · change 1 / 16 ≤ max (1 - 2 * r.val) 0 / 16 at h
    change r = 0
    apply Subtype.ext
    by_cases hr : 0 ≤ 1 - 2 * r.val
    · rw [max_eq_left hr] at h
      dsimp
      linarith [r.property.1]
    · rw [max_eq_right (not_le.mp hr).le] at h
      norm_num at h
  · change 1 / 16 ≤ max (2 * r.val - 1) 0 / 16 at h
    change r = 1
    apply Subtype.ext
    by_cases hr : 0 ≤ 2 * r.val - 1
    · rw [max_eq_left hr] at h
      dsimp
      linarith [r.property.2]
    · rw [max_eq_right (not_le.mp hr).le] at h
      norm_num at h

/-- A strip point in a central hexagon is on exactly the appropriate
annulus end, with the original triangle-side incidence (X 1493–1496). -/
theorem meridianAnnulusPoint_in_trimmedTriangle {n : ℕ} (e : Edge n) (s r : I)
    (P : Face n) (hx : meridianAnnulusPoint e s r ∈ trimmedTriangle P) :
    ∃ j : Fin 3, pants P j = e ∧ r = meridianAnnulusEnd (edgeLinkSide P j) := by
  have he : edgeVertices e ⊆ faceVertices P := by
    intro v hv
    exact hx.1.1 (Finsupp.mem_support_iff.mpr (ne_of_gt
      (lt_trans (by norm_num : (0 : ℝ) < 1 / 8)
        ((meridianAnnulusPoint_dominant_iff e s r v).mpr hv))))
  obtain ⟨j, rfl⟩ := (edgeVertices_subset_faceVertices_iff e P).mp he
  let b := edgeLinkSide P j
  have hk : edgeLinkVertex (pants P j) b ∈ faceVertices P := by
    rw [edgeLinkSide_vertices]
    exact Finset.mem_insert_self _ _
  have hl := hx.2 _ hk
  have hw : 1 / 16 ≤ if b then meridianPositiveWeight r else meridianNegativeWeight r := by
    cases hb : b
    · simpa only [hb, meridianAnnulusPoint_negative, Bool.false_eq_true, ↓reduceIte] using hl
    · simpa only [hb, meridianAnnulusPoint_positive, ↓reduceIte] using hl
  exact ⟨j, rfl, normal_parameter_eq_end b r hw⟩

/-- An actual annulus point belongs to a central region if and only if
it is on that triangle's specified annulus endpoint (X 1493–1496). -/
theorem exteriorMeridianAnnulus_mem_region_iff {n : ℕ} (e : Edge n)
    (a : RectangularCircle.Rim) (r : I) (P : Face n) :
    exteriorMeridianAnnulus e (a, r) ∈ range (trimmedTriangleBoundaryParam P) ↔
      ∃ j : Fin 3, pants P j = e ∧ r = meridianAnnulusEnd (edgeLinkSide P j) := by
  constructor
  · rintro ⟨p, hp⟩
    have hc := (sphereBand_eq_iff _ _).mp (congrArg Subtype.val hp)
    have hx : p.val.1.val = meridianAnnulusPoint e (RectangularCircle.coord a).1 r :=
      (originalSphereHomeomorph n).injective
        (hc.2 (facePrismTime_ne_zero p.val.2) (facePrismTime_ne_one p.val.2))
    exact meridianAnnulusPoint_in_trimmedTriangle e _ r P (hx ▸ p.val.1.property)
  · rintro ⟨j, rfl, rfl⟩
    exact exteriorTriangleLeg_mem_region P j a

/-- An incident annulus meets its original central region in exactly
the complete specified leg circle (X 1493–1496). -/
theorem exteriorMeridianAnnulus_inter_region {n : ℕ} (P : Face n) (j : Fin 3) :
    range (exteriorMeridianAnnulus (pants P j)) ∩
      range (trimmedTriangleBoundaryParam P) = range (exteriorTriangleLeg P j) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨⟨⟨a, r⟩, rfl⟩, hz⟩
    obtain ⟨k, hk, hr⟩ := (exteriorMeridianAnnulus_mem_region_iff _ a r P).mp hz
    have hj : k = j := pants_injective P hk
    subst k
    exact ⟨a, by simp only [exteriorTriangleLeg, ← hr]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨(a, meridianAnnulusEnd (edgeLinkSide P j)), rfl⟩,
      exteriorTriangleLeg_mem_region P j a⟩

/-- A nonincident annulus misses the whole central region, including
its boundary circles and corners (X 1493–1496). -/
theorem exteriorMeridianAnnulus_disjoint_region {n : ℕ} (e : Edge n) (P : Face n)
    (he : ∀ j : Fin 3, pants P j ≠ e) :
    Disjoint (range (exteriorMeridianAnnulus e)) (range (trimmedTriangleBoundaryParam P)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨a, r⟩, rfl⟩ hz
  obtain ⟨j, hj, _⟩ := (exteriorMeridianAnnulus_mem_region_iff e a r P).mp hz
  exact he j hj

end ExoticS4.KnotBar.Pants
