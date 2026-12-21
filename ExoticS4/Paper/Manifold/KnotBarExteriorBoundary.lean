import ExoticS4.Paper.Manifold.KnotBarFacePrismBoundary

/-!
# The whole boundary of the compact C7 exterior

The boundary at X 1489–1496 is exactly the two truncated sphere copies
joined by the face-disk boundary sectors. This identifies the actual
topological frontier, before smooth rounding.
-/

open AbstractSimplicialComplex Set Topology TauCeti
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Every point of the original realization is carried by one of the
specified triangles (X 1489–1504). -/
theorem exists_triangle_support {n : ℕ} (x : Realization (sphereAbstractComplex n)) :
    ∃ P : Face n, x.val.support ⊆ faceVertices P :=
  let ⟨_, _, hσ, hsub⟩ := support_mem (sphereAbstractComplex n) x
  let ⟨P, _, hP⟩ := Finset.mem_image.mp hσ
  ⟨P, hP ▸ hsub⟩

private def strictExteriorParameters (n : ℕ) : Set (C7Sphere × I) :=
  {p | p.2.val < 1 / 4 ∨ 3 / 4 < p.2.val ∨
    ∃ v : Vertex n, 3 / 4 < ((originalSphereHomeomorph n).symm p.1).val v}

private theorem isOpen_strictExteriorParameters (n : ℕ) :
    IsOpen (strictExteriorParameters n) := by
  simp only [strictExteriorParameters, ofPred_or, ofPred_exists]
  exact (isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const).union
    ((isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)).union
      (isOpen_iUnion fun v => isOpen_lt continuous_const
        ((continuous_apply v).comp ((continuous_realization_coe _).comp
          ((originalSphereHomeomorph n).symm.continuous.comp continuous_fst)))))

private theorem strictExteriorParameters_congr (n : ℕ) (p q : C7Sphere × I)
    (h : sphereBand p = sphereBand q) :
    p ∈ strictExteriorParameters n ↔ q ∈ strictExteriorParameters n :=
  let ht := ((sphereBand_eq_iff p q).mp h).1
  if hz : p.2 = 0 then by
    simp [strictExteriorParameters, ← ht, hz]
  else if ho : p.2 = 1 then by
    norm_num [strictExteriorParameters, ← ht, ho]
  else by
    rw [show p = q from Prod.ext (((sphereBand_eq_iff p q).mp h).2 hz ho) ht]

private theorem isQuotientMap_sphereBand : IsQuotientMap sphereBand :=
  (euclideanSphereUnreducedSuspensionHomeomorph 2).isQuotientMap.comp
    UnreducedSuspension.isQuotientMap_mk

private theorem preimage_image_strictExteriorParameters (n : ℕ) :
    sphereBand ⁻¹' (sphereBand '' strictExteriorParameters n) = strictExteriorParameters n :=
  Set.ext fun p => ⟨fun ⟨q, hq, he⟩ =>
    (strictExteriorParameters_congr n q p he).mp hq, fun hp => ⟨p, hp, rfl⟩⟩

private theorem isOpen_strictExteriorImage (n : ℕ) :
    IsOpen (sphereBand '' strictExteriorParameters n) :=
  isQuotientMap_sphereBand.isCoinducing.isOpen_preimage.mp
    ((preimage_image_strictExteriorParameters n).symm ▸ isOpen_strictExteriorParameters n)

private theorem strictExteriorImage_subset_interior (n : ℕ) :
    sphereBand '' strictExteriorParameters n ⊆ interior (closedFacePrismUnion n) :=
  interior_maximal (fun _ ⟨p, hp, he⟩ => he ▸
    (sphereBand_mem_closedFacePrismUnion_iff p.1 p.2).mpr
      (hp.elim (fun h => Or.inl h.le) (fun h => h.elim
        (fun h => Or.inr (Or.inl h.le))
        (fun ⟨v, hv⟩ => Or.inr (Or.inr ⟨v, hv.le⟩)))))
    (isOpen_strictExteriorImage n)

/-- A boundary point is not in any of the strict exterior regions
(X 1489–1496). -/
theorem frontier_not_strictExterior {n : ℕ} (x : C7Sphere) (t : I)
    (h : sphereBand (x, t) ∈ frontier (closedFacePrismUnion n)) :
    ¬(t.val < 1 / 4 ∨ 3 / 4 < t.val ∨
      ∃ v : Vertex n, 3 / 4 < ((originalSphereHomeomorph n).symm x).val v) :=
  fun hs => h.2 (strictExteriorImage_subset_interior n ⟨(x, t), hs, rfl⟩)

/-- All boundary coordinates lie in the closed middle band, outside the
interiors of every face disk; one defining inequality is an equality
(X 1489–1496). -/
theorem sphereBand_frontier_coordinates {n : ℕ} (x : C7Sphere) (t : I)
    (h : sphereBand (x, t) ∈ frontier (closedFacePrismUnion n)) :
    1 / 4 ≤ t.val ∧ t.val ≤ 3 / 4 ∧
      (∀ v : Vertex n, ((originalSphereHomeomorph n).symm x).val v ≤ 3 / 4) ∧
      (t.val = 1 / 4 ∨ t.val = 3 / 4 ∨
        ∃ v : Vertex n, ((originalSphereHomeomorph n).symm x).val v = 3 / 4) :=
  let hs := not_or.mp (frontier_not_strictExterior x t h)
  let hn := not_lt.mp hs.1
  let ht := not_lt.mp (not_or.mp hs.2).1
  let hv := fun v => not_lt.mp (not_exists.mp (not_or.mp hs.2).2 v)
  let hm := (sphereBand_mem_closedFacePrismUnion_iff x t).mp
    ((isCompact_closedFacePrismUnion n).isClosed.closure_eq ▸ h.1)
  ⟨hn, ht, hv, hm.elim (fun he => Or.inl (he.antisymm hn))
    (fun he => he.elim (fun he => Or.inr (Or.inl (ht.antisymm he)))
      (fun ⟨v, he⟩ => Or.inr (Or.inr ⟨v, (hv v).antisymm he⟩)))⟩

/-- Every actual boundary point has original sphere coordinates and a
unique middle-band height (X 1489–1496). -/
theorem frontier_exists_band {n : ℕ} (z : frontier (closedFacePrismUnion n)) :
    ∃ (x : Realization (sphereAbstractComplex n)) (s : I),
      (∀ v, x.val v ≤ 3 / 4) ∧
      (s = 0 ∨ s = 1 ∨ ∃ v : Vertex n, x.val v = 3 / 4) ∧
      sphereBand (originalSphereHomeomorph n x, facePrismTime s) = z.val := by
  obtain ⟨⟨x, t⟩, he⟩ := sphereBand_surjective z.val
  have hc := sphereBand_frontier_coordinates x t (he.symm ▸ z.property)
  exact let s : I := ⟨2 * t.val - 1 / 2, ⟨by linarith [hc.1], by linarith [hc.2.1]⟩⟩
    ⟨(originalSphereHomeomorph n).symm x, s, hc.2.2.1,
      hc.2.2.2.elim (fun ht => Or.inl (Subtype.ext (show 2 * t.val - 1 / 2 = 0 by linarith)))
        (fun h => h.elim (fun ht => Or.inr (Or.inl
          (Subtype.ext (show 2 * t.val - 1 / 2 = 1 by linarith))))
          (fun hv => Or.inr (Or.inr hv))),
      (congrArg sphereBand (Prod.ext ((originalSphereHomeomorph n).apply_symm_apply x)
        (Subtype.ext (show (1 + 2 * (2 * t.val - 1 / 2)) / 4 = t.val by ring)))).trans he⟩

/-- The original triangle pieces cover the entire actual exterior
boundary, including every seam and vertical face sector (X 1489–1496). -/
theorem triangleBoundaryParam_cover {n : ℕ} (z : frontier (closedFacePrismUnion n)) :
    ∃ (P : Face n) (p : triangleBoundary P), triangleBoundaryParam P p = z :=
  let ⟨x, s, hx, hs, he⟩ := frontier_exists_band z
  let ⟨P, hP⟩ := exists_triangle_support x
  ⟨P, ⟨(⟨x, hP, hx⟩, s), hs⟩, Subtype.ext he⟩

/-- Exact covering as an equality of subsets in the original ambient
three-sphere (X 1489–1496). -/
theorem frontier_closedFacePrismUnion_eq (n : ℕ) :
    frontier (closedFacePrismUnion n) =
      ⋃ P : Face n, range (fun p => (triangleBoundaryParam P p).val) :=
  Set.Subset.antisymm
    (fun z hz => let ⟨P, p, hp⟩ := triangleBoundaryParam_cover ⟨z, hz⟩
      mem_iUnion.mpr ⟨P, p, congrArg Subtype.val hp⟩)
    (fun _ hz => let ⟨P, p, hp⟩ := mem_iUnion.mp hz
      hp ▸ (triangleBoundaryParam P p).property)

end ExoticS4.KnotBar.Pants
