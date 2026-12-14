module

public import ExoticS4.Lib.Movie.FoamZipRedDisk

/-!
# The marked chronological ends of the zip and unzip

The incoming end has the two original blue arcs. At the outgoing end
each of the two original blue arcs is cut at its midpoint, where the
red interval attaches. The four blue half arcs retain their original
endpoints at the radial side (BHPW l.458–487, 597–627, 1555–1563).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Set Function Topology
open scoped ContDiff Manifold

/-- Each outgoing blue half edge is smoothly embedded all the way from
its trivalent vertex to its marked radial endpoint (BHPW l.458–487). -/
def blueEndEdge (branch side : Bool) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  (MatchingChord.segmentEmbedding 0 !₂[branchSign branch * branchSign side, 0]
    (by
      intro h
      have he := congrArg (fun p : DiskPlane => p 0) h
      cases branch <;> cases side <;> norm_num [branchSign] at he)).transDiffeomorph
    (endDiffeomorph true branch)

theorem blueEndEdge_apply (branch side : Bool) (s : unitInterval) :
    blueEndEdge branch side s = endArc true branch (branchSign branch * branchSign side * s) := by
  rw [blueEndEdge, TauCeti.SmoothEmbedding.transDiffeomorph_apply,
    MatchingChord.segmentEmbedding_apply]
  have h : MatchingChord.segmentPoint 0 !₂[branchSign branch * branchSign side, 0] (s : ℝ) =
      !₂[branchSign branch * branchSign side * s, 0] := by
    ext i
    fin_cases i <;> simp [MatchingChord.segmentPoint, mul_comm]
  rw [h, endDiffeomorph_axis]

@[simp]
theorem blueEndEdge_zero (branch side : Bool) :
    blueEndEdge branch side 0 = endArc true branch 0 := by
  rw [blueEndEdge_apply, show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero]

/-- The signed difference distinguishes the two blue sides, and it
vanishes only at the trivalent endpoint of each half edge
(BHPW l.458–487, 597–620). -/
theorem blueEndEdge_difference (branch side : Bool) (s : unitInterval) :
    (blueEndEdge branch side s) 0 - (blueEndEdge branch side s) 1 =
      branchSign side * s := by
  rw [blueEndEdge_apply]
  have h := endArc_difference true branch (branchSign branch * branchSign side * s)
  have hs : branchSign branch * branchSign branch = 1 := by rw [← pow_two, branchSign_sq]
  simpa only [endSign, ↓reduceIte, one_mul, ← mul_assoc, hs] using h

/-- Every half edge lies in the corresponding blue cut facet
throughout the outgoing product collar (BHPW l.597–620). -/
theorem blueEndEdge_mem_facet (branch side : Bool) (s : unitInterval)
    {t : ℝ} (ht : t ∈ Icc (3 / 4 : ℝ) 1) : (blueEndEdge branch side s, t) ∈ blueFacet side := by
  have hs : (blueEndEdge branch side s, t) ∈ saddle := by
    change blueEndEdge branch side s ∈ DiskPlacement.sectionAt saddle t
    rw [sectionAt_upper ht, blueEndEdge_apply]
    apply endArc_mem_endSection
    have h : (branchSign branch * branchSign side * (s : ℝ)) ^ 2 = (s : ℝ) ^ 2 := by
      simp only [mul_pow, branchSign_sq, one_mul]
    rw [h]
    have hs := mul_nonneg (sub_nonneg.mpr s.property.2)
      (show 0 ≤ 1 + (s : ℝ) by linarith only [s.property.1])
    nlinarith only [hs]
  have hd := blueEndEdge_difference branch side s
  cases side
  · exact ⟨hs, by dsimp [branchSign] at hd; linarith only [hd, s.property.1]⟩
  · exact ⟨hs, by dsimp [branchSign] at hd; linarith only [hd, s.property.1]⟩

/-- The two indicated half edges exhaust each outgoing cut facet
throughout its product collar (BHPW l.597–620, 1555–1563). -/
theorem sectionAt_blueFacet_upper (side : Bool) {t : ℝ} (ht : t ∈ Icc (3 / 4 : ℝ) 1) :
    DiskPlacement.sectionAt (blueFacet side) t =
      range (blueEndEdge false side) ∪ range (blueEndEdge true side) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    have hf := blueFacet_subset_saddle side hp
    change p ∈ DiskPlacement.sectionAt saddle t at hf
    rw [sectionAt_upper ht] at hf
    obtain ⟨branch, u, hu, rfl⟩ := exists_endArc_of_mem hf
    have hd := endArc_difference true branch u
    simp only [endSign, ↓reduceIte, one_mul] at hd
    let v := branchSign branch * branchSign side * u
    have hv0 : 0 ≤ v := by
      change 0 ≤ branchSign branch * branchSign side * u
      cases side <;> cases branch <;> norm_num [branchSign] at hd ⊢
      all_goals exact (by linarith only [hd, hp.2])
    have hv2 : v ^ 2 ≤ 1 := by simpa only [v, mul_pow, branchSign_sq, one_mul] using hu
    let s : unitInterval := ⟨v, hv0, by nlinarith only [hv0, hv2, sq_nonneg (v - 1)]⟩
    have he : blueEndEdge branch side s = endArc true branch u := by
      rw [blueEndEdge_apply]
      congr 1
      change branchSign branch * branchSign side * (branchSign branch * branchSign side * u) = u
      rw [← mul_assoc, ← pow_two, mul_pow, branchSign_sq, branchSign_sq, one_mul, one_mul]
    cases branch
    · exact Or.inl ⟨s, he⟩
    · exact Or.inr ⟨s, he⟩
  · rintro p (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact blueEndEdge_mem_facet false side s ht
    · exact blueEndEdge_mem_facet true side s ht

/-- The red edge attaches precisely at the two marked blue vertices
and only there (BHPW l.458–487, 1555–1563). -/
theorem blueEndEdge_inter_redEnd (branch side : Bool) :
    range (blueEndEdge branch side) ∩ redEnd = {endArc true branch 0} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro p ⟨⟨s, rfl⟩, hp⟩
    have hd := blueEndEdge_difference branch side s
    rw [hp.2.1, sub_self, eq_comm, mul_eq_zero] at hd
    have hn : branchSign side ≠ 0 := by cases side <;> norm_num [branchSign]
    have hs : s = 0 := Subtype.ext (hd.resolve_left hn)
    rw [hs, blueEndEdge_zero]
    exact mem_singleton _
  · rintro p (rfl : p = endArc true branch 0)
    refine ⟨⟨0, blueEndEdge_zero _ _⟩, ?_⟩
    rw [← range_redEdge]
    cases branch
    · exact ⟨1, redEdge_endpoints.2⟩
    · exact ⟨0, redEdge_endpoints.1⟩

/-- The two differently ordered blue half edges on a given branch
meet only at their common marked vertex (BHPW l.458–487). -/
theorem blueEndEdge_inter_opposite (branch : Bool) :
    range (blueEndEdge branch false) ∩ range (blueEndEdge branch true) =
      {endArc true branch 0} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro p ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
    have hf := blueEndEdge_difference branch false s
    have hg := blueEndEdge_difference branch true r
    rw [hs] at hf
    rw [hr] at hg
    have hz : s = 0 := by
      apply Subtype.ext
      change (s : ℝ) = 0
      dsimp [branchSign] at hf hg
      linarith only [hf, hg, s.property.1, r.property.1]
    exact hs ▸ hz ▸ (show blueEndEdge branch false 0 ∈ {endArc true branch 0} by simp)
  · rintro p (rfl : p = endArc true branch 0)
    exact ⟨⟨0, blueEndEdge_zero _ _⟩, ⟨0, blueEndEdge_zero _ _⟩⟩

/-- Outgoing blue edges from distinct branches have no common point
(BHPW l.458–487, 597–620). -/
theorem disjoint_blueEndEdge_different_branches (s r : Bool) :
    Disjoint (range (blueEndEdge false s)) (range (blueEndEdge true r)) := by
  apply (disjoint_endArcs true).mono
  · rintro p ⟨u, rfl⟩
    exact ⟨_, (blueEndEdge_apply _ _ _).symm⟩
  · rintro p ⟨u, rfl⟩
    exact ⟨_, (blueEndEdge_apply _ _ _).symm⟩

/-- On each blue facet the incoming product end is the original full
arc on the same side (BHPW l.597–620, 1555–1563). -/
theorem sectionAt_blueFacet_lower (side : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    DiskPlacement.sectionAt (blueFacet side) t = range (arcEmbedding false side) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    have hf := blueFacet_subset_saddle side hp
    change p ∈ DiskPlacement.sectionAt saddle t at hf
    rw [sectionAt_lower ht] at hf
    obtain ⟨branch, u, hu, rfl⟩ := exists_endArc_of_mem hf
    have hd := endArc_sum false branch u
    have hs : branch = side := by
      cases side <;> cases branch <;> try rfl
      all_goals
        dsimp [branchSign, endSign] at hd
        linarith only [hd, hp.2, arcSum_pos u]
    subst branch
    have hu' := abs_le.mp ((sq_le_one_iff_abs_le_one u).mp hu)
    let s : unitInterval := ⟨(u + 1) / 2, by constructor <;> linarith only [hu'.1, hu'.2]⟩
    refine ⟨s, ?_⟩
    rw [arcEmbedding_apply, show 2 * (s : ℝ) - 1 = u by dsimp [s]; ring]
  · rintro p ⟨s, rfl⟩
    let u := 2 * (s : ℝ) - 1
    have hu' : |u| ≤ 1 := abs_le.mpr (by
      dsimp [u]
      constructor <;> linarith only [s.property.1, s.property.2])
    have hf : (arcEmbedding false side s, t) ∈ saddle := by
      change arcEmbedding false side s ∈ DiskPlacement.sectionAt saddle t
      rw [sectionAt_lower ht, arcEmbedding_apply]
      exact endArc_mem_endSection _ _ ((sq_le_one_iff_abs_le_one u).mpr hu')
    have hd := endArc_sum false side u
    rw [arcEmbedding_apply]
    rw [arcEmbedding_apply] at hf
    cases side <;> dsimp [branchSign, endSign] at hd
    all_goals exact ⟨hf, by linarith only [hd, arcSum_pos u]⟩

/-- Each actual cut blue facet carries its two marked product ends
with the same collar width as the entire zip (BHPW l.597–620). -/
theorem hasProductEnds_blueFacet (side : Bool) :
    DiskPlacement.HasProductEnds (blueFacet side) (range (arcEmbedding false side))
      (range (blueEndEdge false side) ∪ range (blueEndEdge true side)) (1 / 4) := by
  exact ⟨by norm_num, fun _ ht => sectionAt_blueFacet_lower side ht,
    fun _ ht => sectionAt_blueFacet_upper side ⟨by linarith only [ht.1], ht.2⟩⟩

/-- Reflection exchanges the prescribed bicolored chronological ends
on each blue facet of the unzip (BHPW (2.20), l.621–627, 1578–1581). -/
theorem hasProductEnds_unzipBlueFacet (side : Bool) :
    DiskPlacement.HasProductEnds (DiskPlacement.reflect '' blueFacet side)
      (range (blueEndEdge false side) ∪ range (blueEndEdge true side))
      (range (arcEmbedding false side)) (1 / 4) :=
  (hasProductEnds_blueFacet side).reflect

/-- The outer endpoint of each outgoing half edge is the actual
endpoint of the original marked blue arc (BHPW l.597–620). -/
theorem blueEndEdge_one (branch side : Bool) :
    blueEndEdge branch side 1 = arcEmbedding true branch (if branch == side then 1 else 0) := by
  rw [blueEndEdge_apply, arcEmbedding_apply]
  cases branch <;> cases side <;> norm_num [branchSign]

end ExoticS4.Movie.FoamZipModel
