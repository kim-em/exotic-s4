import ExoticS4.Paper.Manifold.SatelliteSeparatingSlit
import Mathlib.Analysis.Complex.Convex

/-!
# The two regions of the wound satellite boundary

Cutting on the vertical chord separates the zero strand from the one strand.
In each open half of an end pants a radial segment leads to the corresponding
inner circle. Its vertical annulus joins the two end pants without crossing the slit
(X l.652–656, 864–883).
-/

open Set Topology TopologicalSpace
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace SeparatingSlit

private def half : Bool → Set ℂ
  | false => {z | z.re < 1 / 2}
  | true => {z | 1 / 2 < z.re}

private def hole : Bool → ℂ
  | false => 0
  | true => 1

private def innerPoint (r : Bool) (w : Circle) : ℂ := hole r + (w : ℂ) / 4

private theorem inner_dist (r : Bool) (w : Circle) : ‖innerPoint r w - hole r‖ = 1 / 4 := by
  simp [innerPoint]

private theorem inner_mem_half (r : Bool) (w : Circle) : innerPoint r w ∈ half r := by
  have hw := Complex.abs_re_le_norm (innerPoint r w - hole r)
  rw [inner_dist, Complex.sub_re, abs_le] at hw
  cases r
  · change (innerPoint false w).re < 1 / 2
    simpa [hole] using (show (innerPoint false w).re - (hole false).re < 1 / 2 by linarith)
  · change 1 / 2 < (innerPoint true w).re
    simp [hole] at hw
    linarith

private theorem inner_outer_bound (r : Bool) (w : Circle) : ‖innerPoint r w‖ ≤ 2 := by
  have h := norm_add_le (hole r) ((w : ℂ) / 4)
  change ‖hole r + (w : ℂ) / 4‖ ≤ 2
  apply h.trans
  cases r <;> norm_num [hole]

private theorem pants_mem (r : Bool) {z : ℂ} (hh : z ∈ half r) (ho : ‖z‖ ≤ 2)
    (hi : 1 / 4 ≤ ‖z - hole r‖) : z ∈ StandardMarking.compactPants := by
  change 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ ∧ ‖z‖ ≤ 2
  cases r
  · have hre : z.re < 1 / 2 := hh
    have hc := (abs_le.mp (Complex.abs_re_le_norm (z - 1))).1
    rw [Complex.sub_re, Complex.one_re] at hc
    exact ⟨by simpa [hole] using hi, by linarith, ho⟩
  · have hre : 1 / 2 < z.re := hh
    have hc := (abs_le.mp (Complex.abs_re_le_norm z)).2
    exact ⟨by linarith, hi, ho⟩

private abbrev halfPants (r : Bool) := {z : Pants // (z : ℂ) ∈ half r}

private def roundInner (r : Bool) : C(Circle, halfPants r) :=
  ⟨fun w ↦ ⟨⟨innerPoint r w, pants_mem r (inner_mem_half r w) (inner_outer_bound r w)
    (inner_dist r w).ge⟩, inner_mem_half r w⟩, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold innerPoint
    fun_prop⟩

private theorem radial_joined (r : Bool) (z : halfPants r) :
    ∃ w : Circle, Joined (roundInner r w) z := by
  let c := hole r
  let v : ℂ := (z.val : ℂ) - c
  let w := Circle.exp v.arg
  have hv : (‖v‖ : ℂ) * (w : ℂ) = v := Complex.norm_mul_exp_arg_mul_I v
  have hz : (z.val : ℂ) = c + (‖v‖ : ℂ) * (w : ℂ) := by rw [hv]; dsimp only [v]; abel
  have hr : 1 / 4 ≤ ‖v‖ := by
    cases r
    · simpa [v, c, hole] using z.val.property.1
    · exact z.val.property.2.1
  let γ := Path.segment (innerPoint r w) (z.val : ℂ)
  have hc : Convex ℝ (half r) := by cases r <;> first | exact convex_halfSpace_re_lt _ | exact convex_halfSpace_re_gt _
  have seg (t : I) : γ t ∈ segment ℝ (innerPoint r w) (z.val : ℂ) :=
    (Path.range_segment (innerPoint r w) (z.val : ℂ)) ▸ mem_range_self t
  have hs (t : I) : γ t ∈ half r := hc.segment_subset (inner_mem_half r w) z.property (seg t)
  have hb (t : I) : ‖γ t‖ ≤ 2 := by
    have closed : Convex ℝ (Metric.closedBall (0 : ℂ) 2) := convex_closedBall _ _
    have hm : innerPoint r w ∈ Metric.closedBall (0 : ℂ) 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using inner_outer_bound r w
    have hn : (z.val : ℂ) ∈ Metric.closedBall (0 : ℂ) 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.val.property.2.2
    simpa only [Metric.mem_closedBall, dist_zero_right] using closed.segment_subset hm hn (seg t)
  have hd (t : I) : 1 / 4 ≤ ‖γ t - c‖ := by
    obtain ⟨a,b,ha,hb,hab,he⟩ := seg t
    have had : 1 / 4 ≤ a / 4 + b * ‖v‖ := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hr)]
    have heq : γ t - c = ((a / 4 + b * ‖v‖ : ℝ) : ℂ) * (w : ℂ) := by
      rw [← he, hz]
      change a • (c + (w : ℂ) / 4) + b • (c + (‖v‖ : ℂ) * (w : ℂ)) - c = _
      have hsum : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]
      push_cast
      linear_combination c * hsum
    rw [heq, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ a / 4 + b * ‖v‖)]
    exact had
  refine ⟨w, ⟨⟨⟨fun t ↦ ⟨⟨γ t, pants_mem r (hs t) (hb t) (hd t)⟩, hs t⟩,
    (γ.continuous.subtype_mk _).subtype_mk _⟩, ?_, ?_⟩⟩⟩
  · exact Subtype.ext (Subtype.ext γ.source)
  · exact Subtype.ext (Subtype.ext γ.target)

private theorem half_joined (r : Bool) (z : halfPants r) : Joined z (roundInner r 1) := by
  obtain ⟨w, hw⟩ := radial_joined r z
  exact hw.symm.trans ((PathConnectedSpace.joined w 1).map (roundInner r).continuous)

private def sourceHalf (r : Bool) : Set pantsProductBoundary := {q | (q.val.1 : ℂ) ∈ half r}

private def atEnd (r : Bool) (t : I) (ht : t = 0 ∨ t = 1) : C(halfPants r, sourceHalf r) :=
  ⟨fun z ↦ ⟨⟨(z.val, t), Or.inl (ht.imp_right Or.inl)⟩, z.property⟩,
    ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _).subtype_mk _⟩

private theorem round_wall (r : Bool) (w : Circle) (t : I) :
    ((roundInner r w).val, t) ∈ pantsProductBoundary := by
  apply Or.inl
  cases r
  · exact Or.inr (Or.inr (Or.inl (by change ‖innerPoint false w‖ = 1 / 4; simpa [hole] using inner_dist false w)))
  · exact Or.inr (Or.inr (Or.inr (inner_dist true w)))

private theorem modelHalf_pathConnected (r : Bool) : IsPathConnected (sourceHalf r) := by
  let base := atEnd r 0 (Or.inl rfl) (roundInner r 1)
  have down (z : halfPants r) (hz : ∀ s : I, (z.val,s) ∈ pantsProductBoundary) (s : I) :
      Joined (⟨⟨(z.val, s), hz s⟩, z.property⟩ : sourceHalf r)
        ⟨⟨(z.val, 0), hz 0⟩, z.property⟩ :=
    (PathConnectedSpace.joined s 0).map
      (((continuous_const (y := z.val)).prodMk continuous_id).subtype_mk hz |>.subtype_mk (fun _ ↦ z.property))
  have along (t : I) (ht : t = 0 ∨ t = 1) (z : halfPants r) : Joined (atEnd r t ht z) base :=
    ((half_joined r z).map (atEnd r t ht).continuous).trans
      (down (roundInner r 1) (round_wall r 1) t)
  have allJoined (q : sourceHalf r) : Joined q base := by
    obtain ⟨⟨⟨z,t⟩, h⟩, hs⟩ := q
    by_cases ht : t = 0 ∨ t = 1
    · exact along t ht ⟨z, hs⟩
    · have wall (s : I) : (z,s) ∈ pantsProductBoundary := by
        rcases h with he | ho
        · rcases he with h₀ | h₁ | hh
          · exact (ht (Or.inl h₀)).elim
          · exact (ht (Or.inr h₁)).elim
          · exact Or.inl (Or.inr (Or.inr hh))
        · exact Or.inr ((mem_outerWall _).mpr ((mem_outerWall (z,t)).mp ho))
      exact (down ⟨z, hs⟩ wall t).trans (along 0 (Or.inl rfl) ⟨z, hs⟩)
  exact isPathConnected_iff_pathConnectedSpace.mpr
    ⟨⟨base⟩, fun x y ↦ (allJoined x).trans (allJoined y).symm⟩

open DrilledTube
variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The wound placement as a homeomorphism onto the full physical boundary faces. -/
def placementHomeomorph : pantsProductBoundary ≃ₜ boundaryFaces p hp :=
  (placement_closed p hp n).isEmbedding.toHomeomorph.trans (.setCongr (placement_range p hp n))

/-- The two open strand regions of the physical boundary separated by the wound chord.
The false region contains the zero strand and the true region contains the one strand. -/
def strandRegion (r : Bool) : Opens (boundaryFaces p hp) :=
  ⟨(placementHomeomorph p hp n).symm ⁻¹' sourceHalf r, by
    apply IsOpen.preimage (placementHomeomorph p hp n).symm.continuous
    cases r
    · change IsOpen {q | realCoordinate q < 1 / 2}
      exact isOpen_lt realCoordinate.continuous continuous_const
    · change IsOpen {q | 1 / 2 < realCoordinate q}
      exact isOpen_lt continuous_const realCoordinate.continuous⟩

/-- Each physical region is path connected. -/
theorem strandRegion_pathConnected (r : Bool) : IsPathConnected (strandRegion p hp n r : Set (boundaryFaces p hp)) := by
  change IsPathConnected ((placementHomeomorph p hp n).symm ⁻¹' sourceHalf r)
  rw [← Homeomorph.image_eq_preimage_symm]
  exact (placementHomeomorph p hp n).isPathConnected_image.mpr (modelHalf_pathConnected r)

/-- The two physical strand regions are disjoint. -/
theorem strandRegion_disjoint :
    Disjoint (strandRegion p hp n false : Set (boundaryFaces p hp)) (strandRegion p hp n true : Set (boundaryFaces p hp)) := by
  apply disjoint_left.mpr
  intro q h₀ h₁
  exact lt_asymm (show realCoordinate ((placementHomeomorph p hp n).symm q) < 1 / 2 from h₀)
    (show 1 / 2 < realCoordinate ((placementHomeomorph p hp n).symm q) from h₁)

private theorem cuff_mem_iff (q : boundaryFaces p hp) :
    q.val ∈ range (cuff p hp n) ↔ realCoordinate ((placementHomeomorph p hp n).symm q) = 1 / 2 := by
  obtain ⟨a, rfl⟩ := (placementHomeomorph p hp n).surjective q
  rw [Homeomorph.symm_apply_apply]
  change placement p hp n a ∈ range (placement p hp n ∘ modelCuff) ↔ _
  rw [range_comp, (placement_closed p hp n).injective.mem_set_image, modelCuff_range]
  rfl

/-- The two regions exhaust precisely the complement of the embedded physical cuff. -/
theorem strandRegion_complement :
    ((Subtype.val : boundaryFaces p hp → _) ⁻¹' range (cuff p hp n))ᶜ =
      (strandRegion p hp n false : Set (boundaryFaces p hp)) ∪ (strandRegion p hp n true : Set (boundaryFaces p hp)) := by
  ext q
  change (q.val ∉ range (cuff p hp n)) ↔
    realCoordinate ((placementHomeomorph p hp n).symm q) < 1 / 2 ∨
    1 / 2 < realCoordinate ((placementHomeomorph p hp n).symm q)
  rw [cuff_mem_iff]
  exact ne_iff_lt_or_gt

/-- The compact physical surface with the wound external circle removed. -/
def cutBoundary : Set (boundaryFaces p hp) :=
  ((Subtype.val : boundaryFaces p hp → _) ⁻¹' range (cuff p hp n))ᶜ

private def cutSide (r : Bool) : Set (cutBoundary p hp n) :=
  Subtype.val ⁻¹' (strandRegion p hp n r : Set (boundaryFaces p hp))

private theorem side_covers (q : cutBoundary p hp n) :
    q ∈ cutSide p hp n false ∨ q ∈ cutSide p hp n true := by
  have h : q.val ∈ ((Subtype.val : boundaryFaces p hp → _) ⁻¹' range (cuff p hp n))ᶜ := q.property
  rw [strandRegion_complement] at h
  exact h

private theorem cutSide_disjoint :
    Disjoint (cutSide p hp n false) (cutSide p hp n true) :=
  (strandRegion_disjoint p hp n).preimage _

private theorem cutSide_clopen (r : Bool) : IsClopen (cutSide p hp n r) := by
  have ho (s : Bool) : IsOpen (cutSide p hp n s) := (strandRegion p hp n s).isOpen.preimage continuous_subtypeVal
  have hcomp (s : Bool) : (cutSide p hp n s)ᶜ = cutSide p hp n (!s) := by
    ext q
    have hc := side_covers p hp n q
    have hd : q ∈ cutSide p hp n false → q ∈ cutSide p hp n true → False :=
      fun ha hb ↦ (cutSide_disjoint p hp n).le_bot ⟨ha,hb⟩
    cases s <;> simp only [mem_compl_iff, Bool.not_false, Bool.not_true] <;> tauto
  exact ⟨isOpen_compl_iff.mp (hcomp r ▸ ho (!r)), ho r⟩

private theorem cutSide_connected (r : Bool) : IsConnected (cutSide p hp n r) := by
  apply (IsInducing.subtypeVal.isPathConnected_iff.mpr ?_).isConnected
  change IsPathConnected (Subtype.val '' (Subtype.val ⁻¹' (strandRegion p hp n r : Set (boundaryFaces p hp))) :
    Set (boundaryFaces p hp))
  rw [Subtype.image_preimage_val, inter_eq_right.mpr]
  · exact strandRegion_pathConnected p hp n r
  · rw [cutBoundary, strandRegion_complement]
    cases r
    · exact subset_union_left
    · exact subset_union_right

private theorem pairwise_cutSide : Pairwise fun i j ↦ Disjoint (cutSide p hp n i) (cutSide p hp n j) := by
  intro i j hij
  cases i <;> cases j <;> first | exact (hij rfl).elim | exact cutSide_disjoint p hp n | exact (cutSide_disjoint p hp n).symm

private theorem cutSide_union : (⋃ r, cutSide p hp n r) = univ := by
  apply iUnion_eq_univ_iff.mpr
  intro q
  exact (side_covers p hp n q).elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)

/-- The components of the cut physical surface are exactly the zero- and one-strand regions. -/
def strandComponents : ConnectedComponents (cutBoundary p hp n) ≃ Bool :=
  ConnectedComponents.equivOfIsClopenOfIsConnected (cutSide_clopen p hp n) (pairwise_cutSide p hp n)
    (cutSide_union p hp n) (cutSide_connected p hp n)

/-- The component index is the side of the separating plane containing the specified point. -/
theorem strandComponents_mk (q : cutBoundary p hp n) (r : Bool) (hq : q.val ∈ strandRegion p hp n r) :
    strandComponents p hp n (.mk q) = r :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk _ _ _ _ q (show q ∈ cutSide p hp n r from hq)

private theorem placement_retained (q : retainedFaces) :
    (placementHomeomorph p hp n ⟨q.val, Or.inl q.property⟩).val = physicalBar p hp (fromPants p hp q.val) := by
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
  rw [boundaryTwist_retained, boundarySurface_retained]

private theorem retained_mem (r : Bool) (q : retainedFaces) (hq : (q.val.1 : ℂ) ∈ half r) :
    physicalBar p hp (fromPants p hp q.val) ∈ Subtype.val '' (strandRegion p hp n r : Set (boundaryFaces p hp)) := by
  let a : pantsProductBoundary := ⟨q.val, Or.inl q.property⟩
  refine ⟨placementHomeomorph p hp n a, ?_, placement_retained p hp n q⟩
  change (placementHomeomorph p hp n).symm (placementHomeomorph p hp n a) ∈ sourceHalf r
  rw [Homeomorph.symm_apply_apply]
  exact hq

private theorem end_mem (r : Bool) (z : Pants) (hz : (z : ℂ) ∈ half r) (s : I) (hs : s = 0 ∨ s = 1) :
    endPantsOnBoundary p hp s hs z ∈ strandRegion p hp n r :=
  Subtype.val_injective.mem_set_image.mp (retained_mem p hp n r ⟨(z,s), hs.imp_right Or.inl⟩ hz)

private theorem zero_mem_half (t : I) : (zeroCuffLoop t : ℂ) ∈ half false := by
  change (zeroCuffLoop t : ℂ).re < 1 / 2
  rw [zeroCuffLoop_angle]
  let w := Circle.exp (-Real.arccos (1 / 6) + 2 * Real.pi * t)
  have h : (0 + (w : ℂ) / 4).re < 1 / 2 := inner_mem_half false w
  simpa only [zero_add] using h

private theorem one_mem_half (t : I) : (oneCuffLoop t : ℂ) ∈ half true := by
  change 1 / 2 < (oneCuffLoop t : ℂ).re
  rw [oneCuffLoop_apply]
  exact inner_mem_half true (Circle.expLoop t)

/-- On either physical end the published zero-strand meridian lies in the zero region. -/
theorem zeroCuffLoop_mem (s : I) (hs : s = 0 ∨ s = 1) (t : I) :
    endPantsOnBoundary p hp s hs (zeroCuffLoop t) ∈ strandRegion p hp n false :=
  end_mem p hp n false _ (zero_mem_half t) s hs

/-- On either physical end the published one-strand meridian lies in the one region. -/
theorem oneCuffLoop_mem (s : I) (hs : s = 0 ∨ s = 1) (t : I) :
    endPantsOnBoundary p hp s hs (oneCuffLoop t) ∈ strandRegion p hp n true :=
  end_mem p hp n true _ (one_mem_half t) s hs

/-- At every height the whole physical meridian on the zero inner wall lies in the zero region. -/
theorem zeroInnerWall_mem (s t : I) :
    physicalBar p hp (fromPants p hp (zeroCuffLoop t, s)) ∈
      Subtype.val '' (strandRegion p hp n false : Set (boundaryFaces p hp)) := by
  apply retained_mem p hp n false ⟨(zeroCuffLoop t, s), Or.inr (Or.inr (Or.inl ?_))⟩ (zero_mem_half t)
  rw [zeroCuffLoop_angle, norm_div, Circle.norm_coe]
  norm_num

/-- At every height the whole physical meridian on the one inner wall lies in the one region. -/
theorem oneInnerWall_mem (s t : I) :
    physicalBar p hp (fromPants p hp (oneCuffLoop t, s)) ∈
      Subtype.val '' (strandRegion p hp n true : Set (boundaryFaces p hp)) := by
  apply retained_mem p hp n true ⟨(oneCuffLoop t, s), Or.inr (Or.inr (Or.inr ?_))⟩ (one_mem_half t)
  rw [oneCuffLoop_apply, add_sub_cancel_left, norm_div, Circle.norm_coe]
  norm_num

end SeparatingSlit
end ExoticS4.KnotBar.Satellite.MarkedSatellite
