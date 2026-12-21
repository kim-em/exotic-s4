import ExoticS4.Paper.Manifold.KnotBarExteriorLegs

/-!
# Inverse barycentric coordinates for the C7 meridian strips

The third coordinate in either incident triangle is the transverse
distance from the original edge. The formulas below recover every point
of a closed strip of width `1/16`, including the disk-circle sides
(X 1489–1496).
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The three coordinates in an incident triangle sum to one
(X 1489–1496). -/
theorem edgeLinkFace_coordinate_sum {n : ℕ} (e : Edge n) (b : Bool)
    (x : Realization (sphereAbstractComplex n))
    (hx : x.val.support ⊆ faceVertices (edgeLinkFace e b)) :
    x.val (edge e).1 + x.val (edge e).2 + x.val (edgeLinkVertex e b) = 1 := by
  have h := Realization.sum_eq_one_of_support_subset (sphereAbstractComplex n) x hx
  simp [edgeLinkFace_vertices, edgeVertices, edgeLinkVertex_ne_fst,
    edgeLinkVertex_ne_snd, edge_endpoints_ne] at h
  linarith

private theorem exists_normal_parameter (b : Bool) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 16) :
    ∃ r : I, meridianNormalRadius r = ρ ∧
      meridianNegativeWeight r = (if b then 0 else ρ) ∧
      meridianPositiveWeight r = (if b then ρ else 0) := by
  cases b
  · let r : I := ⟨(1 - 16 * ρ) / 2, ⟨by linarith, by linarith⟩⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · dsimp [meridianNormalRadius, r]
      rw [abs_of_nonpos (by linarith)]
      ring
    · dsimp [meridianNegativeWeight, r]
      rw [max_eq_left (by linarith)]
      ring
    · dsimp [meridianPositiveWeight, r]
      rw [max_eq_right (by linarith)]
      norm_num
  · let r : I := ⟨(1 + 16 * ρ) / 2, ⟨by linarith, by linarith⟩⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · dsimp [meridianNormalRadius, r]
      rw [abs_of_nonneg (by linarith)]
      ring
    · dsimp [meridianNegativeWeight, r]
      rw [max_eq_right (by linarith)]
      norm_num
    · dsimp [meridianPositiveWeight, r]
      rw [max_eq_left (by linarith)]
      ring

/-- Every truncated-triangle point within the strip width has actual
annular coordinates. No part of either closed transverse strip is
omitted (X 1489–1496). -/
theorem exists_meridianAnnulusPoint {n : ℕ} (e : Edge n) (b : Bool)
    (x : truncatedTriangle (edgeLinkFace e b))
    (hρ : x.val.val (edgeLinkVertex e b) ≤ 1 / 16) :
    ∃ s r : I, meridianAnnulusPoint e s r = x.val := by
  let ρ := x.val.val (edgeLinkVertex e b)
  have hn : 0 ≤ ρ := Realization.nonneg _ x.val _
  have hsum := edgeLinkFace_coordinate_sum e b x.val x.property.1
  obtain ⟨r, hr, hneg, hpos⟩ := exists_normal_parameter b ρ hn hρ
  have hd : 0 < 1 / 2 + ρ := by linarith
  let s : I := ⟨(3 / 4 - x.val.val (edge e).1) / (1 / 2 + ρ),
    ⟨div_nonneg (by linarith [x.property.2 (edge e).1]) hd.le,
      (div_le_one hd).mpr (by linarith [x.property.2 (edge e).2])⟩⟩
  have hs : (1 / 2 + ρ) * s.val = 3 / 4 - x.val.val (edge e).1 := by
    dsimp only [s]
    exact mul_div_cancel₀ _ (ne_of_gt hd)
  have hf : meridianFirstWeight s r = x.val.val (edge e).1 := by
    dsimp only [meridianFirstWeight]
    rw [hr]
    linarith
  have hj : meridianSecondWeight s r = x.val.val (edge e).2 := by
    dsimp only [meridianSecondWeight]
    rw [hr]
    dsimp only [ρ] at hs ⊢
    linarith
  refine ⟨s, r, Subtype.ext (Finsupp.ext fun v => ?_)⟩
  change meridianAnnulusCoordinates e s r v = x.val.val v
  have hc : meridianAnnulusCoordinates e s r =
      Finsupp.single (edge e).1 (x.val.val (edge e).1) +
      Finsupp.single (edge e).2 (x.val.val (edge e).2) +
      Finsupp.single (edgeLinkVertex e b) ρ := by
    cases b <;> simp only [meridianAnnulusCoordinates, hf, hj, hneg, hpos,
      Bool.false_eq_true, ↓reduceIte, Finsupp.single_zero, add_zero]
  rw [hc]
  by_cases hi : (edge e).1 = v
  · subst v
    simp [ Ne.symm (edge_endpoints_ne e), edgeLinkVertex_ne_fst]
  by_cases hj : (edge e).2 = v
  · subst v
    simp [ edge_endpoints_ne e, edgeLinkVertex_ne_snd]
  by_cases hk : edgeLinkVertex e b = v
  · subst v
    simp [ Ne.symm (edgeLinkVertex_ne_fst e b),
      Ne.symm (edgeLinkVertex_ne_snd e b), ρ]
  · have hz : x.val.val v = 0 := Finsupp.notMem_support_iff.mp (fun hv => by
      have hv' := x.property.1 hv
      simp only [edgeLinkFace_vertices, edgeVertices, Finset.mem_insert,
        Finset.mem_singleton] at hv'
      exact hv'.elim (Ne.symm hk) (fun h => h.elim (Ne.symm hi) (Ne.symm hj)))
    simp [ hi, hj, hk, hz]

end ExoticS4.KnotBar.Pants
