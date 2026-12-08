import ExoticS4.Paper.Manifold.SatelliteContourPieces
import ExoticS4.Paper.Manifold.SatelliteSeparatingSlit
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Path.Basic

/-!
# The oriented rectangular slit in the marked satellite boundary

The two vertical sides wind on the same complementary annulus. Sliding the upper
and lower meridian approaches over this annulus replaces the four sides by the
two opposite strand meridians and their outside transport (X l.868–883).
-/

open Set Topology
open scoped unitInterval commutatorElement

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace SeparatingSlit
open DrilledTube OneHoleContour

variable (p : ℕ) (hp : Odd p) (n : ℤ)

private def place (q : pantsProductBoundary) : boundaryFaces p hp :=
  ⟨placement p hp n q, placement_range p hp n ▸ mem_range_self q⟩

private theorem place_continuous : Continuous (place p hp n) :=
  (placement p hp n).continuous.subtype_mk _

private abbrev low := endPantsOnBoundary p hp 0 (Or.inl rfl)
private abbrev high := endPantsOnBoundary p hp 1 (Or.inr rfl)

private theorem place_end (q : Pants) (t : I) (ht : t = 0 ∨ t = 1) :
    place p hp n ⟨(q, t), Or.inl (ht.imp_right Or.inl)⟩ = endPantsOnBoundary p hp t ht q := by
  apply Subtype.ext
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
  rw [boundaryTwist_retained n ⟨(q, t), ht.imp_right Or.inl⟩,
    boundarySurface_retained p hp ⟨(q, t), ht.imp_right Or.inl⟩]
  rfl

private def onWall (z : Pants) (h : ‖(z : ℂ)‖ = 2) (t : I) : pantsProductBoundary :=
  ⟨(z, t), Or.inr ((mem_outerWall _).mpr h)⟩

/-- Ascend from the low pants to the high pants on the wound outside annulus at the
given outer-cuff point. -/
def ascend (z : Pants) (hz : ‖(z : ℂ)‖ = 2) : Path (low p hp z) (high p hp z) where
  toFun t := place p hp n (onWall z hz t)
  continuous_toFun := (place_continuous p hp n).comp
    ((continuous_const.prodMk continuous_id).subtype_mk _)
  source' := place_end p hp n z 0 (Or.inl rfl)
  target' := place_end p hp n z 1 (Or.inr rfl)

private theorem central_norm : ‖(outerCuff 1 : ℂ)‖ = 2 := by change ‖2 * ((1 : Circle) : ℂ)‖ = 2; simp

private theorem ascend_central : ascend p hp n (outerCuff 1) central_norm =
    (outsidePathOnBoundary p hp n).symm := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change placement p hp n ⟨pantsAnnulus (1, t), Or.inr ⟨_, rfl⟩⟩ = spanningArc p hp n (σ t)
  simpa only [unitInterval.symm_symm] using placement_spanningArc p hp n (σ t)

private theorem rim_square {a b : Pants} (γ : Path a b)
    (ha : ‖(a : ℂ)‖ = 2) (hb : ‖(b : ℂ)‖ = 2) (h : ∀ t, ‖(γ t : ℂ)‖ = 2) :
    ((γ.map (low p hp).continuous).trans (ascend p hp n b hb)).Homotopic
      ((ascend p hp n a ha).trans (γ.map (high p hp).continuous)) := by
  let H : C(I × I, boundaryFaces p hp) :=
    ⟨fun q ↦ place p hp n (onWall (γ q.1) (h q.1) q.2), (place_continuous p hp n).comp
      (((γ.continuous.comp continuous_fst).prodMk continuous_snd).subtype_mk _)⟩
  apply homotopic_of_square H
  · intro s
    exact (place_end p hp n (γ s) 0 (Or.inl rfl)).symm
  · intro t
    apply congrArg (place p hp n)
    apply Subtype.ext
    exact Prod.ext γ.target.symm rfl
  · intro t
    apply congrArg (place p hp n)
    apply Subtype.ext
    exact Prod.ext γ.source.symm rfl
  · intro s
    exact (place_end p hp n (γ s) 1 (Or.inr rfl)).symm

private theorem upperCorner_norm : ‖(loop upperCut : ℂ)‖ = 2 := by
  simpa only [upperApproach.target] using upperApproach_norm 1

private theorem lowerCorner_norm : ‖(loop lowerCut : ℂ)‖ = 2 := by
  simpa only [lowerReturn.source] using lowerReturn_norm 0

private abbrev upperRise := ascend p hp n (loop upperCut) upperCorner_norm
private abbrev lowerRise := ascend p hp n (loop lowerCut) lowerCorner_norm
/-- Access from the marked low outer basepoint to the upper corner of the perimeter. -/
abbrev perimeterAccess := upperApproach.map (low p hp).continuous
private abbrev upperHigh := upperApproach.map (high p hp).continuous
private abbrev chordLow := chordCrossing.map (low p hp).continuous
private abbrev chordHigh := chordCrossing.map (high p hp).continuous
private abbrev returnLow := lowerReturn.map (low p hp).continuous
private abbrev returnHigh := lowerReturn.map (high p hp).continuous

/-- Travel down the low chord, up the lower corner, back along the high chord, and
down the upper corner. This loop is based on the upper corner of the low pants. -/
def perimeter : Path (low p hp (loop upperCut)) (low p hp (loop upperCut)) :=
  (((chordLow p hp).trans (lowerRise p hp n)).trans (chordHigh p hp).symm).trans
    (upperRise p hp n).symm

private theorem place_on_cuff (q : pantsProductBoundary) (hq : realCoordinate q = 1 / 2) :
    (place p hp n q).val ∈ range (cuff p hp n) := by
  have h : q ∈ range modelCuff := modelCuff_range ▸ hq
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, rfl⟩

private theorem end_on_cuff (z : Pants) (hz : (z : ℂ).re = 1 / 2) (t : I) (ht : t = 0 ∨ t = 1) :
    (endPantsOnBoundary p hp t ht z).val ∈ range (cuff p hp n) := by
  rw [← place_end p hp n z t ht]
  exact place_on_cuff p hp n _ hz

private theorem upperCorner_re : (loop upperCut : ℂ).re = 1 / 2 := by
  simpa only [chordCrossing.source] using chordCrossing_re 0

private theorem lowerCorner_re : (loop lowerCut : ℂ).re = 1 / 2 := by
  simpa only [chordCrossing.target] using chordCrossing_re 1

/-- All four oriented sides of the actual perimeter lie on the single embedded separating
circle, before adding the access from the marked basepoint. -/
theorem perimeter_supported (t : I) : ((perimeter p hp n t).val) ∈ range (cuff p hp n) := by
  let s := {q : boundaryFaces p hp | q.val ∈ range (cuff p hp n)}
  have h₀ : range (chordLow p hp) ⊆ s := range_subset_iff.mpr fun t ↦
    end_on_cuff p hp n _ (chordCrossing_re t) 0 (Or.inl rfl)
  have h₁ : range (lowerRise p hp n) ⊆ s := range_subset_iff.mpr fun t ↦
    place_on_cuff p hp n _ lowerCorner_re
  have h₂ : range (chordHigh p hp) ⊆ s := range_subset_iff.mpr fun t ↦
    end_on_cuff p hp n _ (chordCrossing_re t) 1 (Or.inr rfl)
  have h₃ : range (upperRise p hp n) ⊆ s := range_subset_iff.mpr fun t ↦
    place_on_cuff p hp n _ upperCorner_re
  have hall : range (perimeter p hp n) ⊆ s := by
    simp only [perimeter, Path.trans_range, Path.symm_range, union_subset_iff]
    exact ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩
  exact hall (mem_range_self t)

private def coordinates : boundaryFaces p hp ≃ pantsProductBoundary := (Equiv.ofBijective
    (place p hp n) ⟨fun _ _ h ↦ (placement_closed p hp n).injective (congrArg Subtype.val h), by
      intro q
      obtain ⟨a, ha⟩ : q.val ∈ range (placement p hp n) := by
        rw [placement_range]
        exact q.property
      exact ⟨a, Subtype.ext ha⟩⟩).symm

private theorem coordinates_place (q : pantsProductBoundary) : coordinates p hp n (place p hp n q) = q :=
  (coordinates p hp n).apply_symm_apply q

private theorem coordinates_end (z : Pants) (t : I) (ht : t = 0 ∨ t = 1) :
    (coordinates p hp n (endPantsOnBoundary p hp t ht z)).val = (z, t) := by
  rw [← place_end p hp n z t ht, coordinates_place]

private theorem coordinates_ascend (z : Pants) (hz : ‖(z : ℂ)‖ = 2) (t : I) :
    (coordinates p hp n (ascend p hp n z hz t)).val = (z, t) :=
  congrArg Subtype.val (coordinates_place p hp n (onWall z hz t))

private abbrev across (t : I) (ht : t = 0 ∨ t = 1) :=
  chordCrossing.map (endPantsOnBoundary p hp t ht).continuous

private theorem across_injective (t : I) (ht : t = 0 ∨ t = 1) :
    Function.Injective (across p hp t ht) := by
  intro i j h
  have he := congrArg (fun q ↦ (coordinates p hp 0 q).val) h
  change (coordinates p hp 0 (endPantsOnBoundary p hp t ht (chordCrossing i))).val =
    (coordinates p hp 0 (endPantsOnBoundary p hp t ht (chordCrossing j))).val at he
  rw [coordinates_end, coordinates_end] at he
  exact chordCrossing_injective (congrArg Prod.fst he)

private theorem rise_injective (z : Pants) (hz : ‖(z : ℂ)‖ = 2) :
    Function.Injective (ascend p hp n z hz) := by
  intro i j h
  have he := congrArg (fun q ↦ (coordinates p hp n q).val) h
  rw [coordinates_ascend, coordinates_ascend] at he
  exact congrArg Prod.snd he

private theorem across_meets_rise (t : I) (ht : t = 0 ∨ t = 1)
    (z : Pants) (hz : ‖(z : ℂ)‖ = 2) (hr : (z : ℂ).re = 1 / 2) :
    range (across p hp t ht) ∩ range (ascend p hp n z hz) = {endPantsOnBoundary p hp t ht z} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨i, hi⟩, j, rfl⟩
    have he := congrArg (fun q ↦ (coordinates p hp n q).val) hi
    change (coordinates p hp n (endPantsOnBoundary p hp t ht (chordCrossing i))).val = _ at he
    rw [coordinates_end, coordinates_ascend] at he
    exact (coordinates p hp n).injective (Subtype.ext (by
      rw [coordinates_ascend, coordinates_end]
      exact Prod.ext rfl (congrArg Prod.snd he).symm))
  · refine singleton_subset_iff.mpr ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := (show z ∈ range chordCrossing from chordCrossing_range ▸ hr)
      exact ⟨i, congrArg (endPantsOnBoundary p hp t ht) hi⟩
    · exact ⟨t, place_end p hp n z t ht⟩

private theorem disjoint_ends : Disjoint (range (chordLow p hp)) (range (chordHigh p hp)) := by
  apply disjoint_left.mpr
  rintro _ ⟨i, hi⟩ ⟨j, rfl⟩
  have he := congrArg (fun q ↦ (coordinates p hp 0 q).val) hi
  change (coordinates p hp 0 (endPantsOnBoundary p hp 0 (Or.inl rfl) (chordCrossing i))).val =
    (coordinates p hp 0 (endPantsOnBoundary p hp 1 (Or.inr rfl) (chordCrossing j))).val at he
  rw [coordinates_end, coordinates_end] at he
  exact zero_ne_one (congrArg Prod.snd he)

private theorem disjoint_corners : Disjoint (range (lowerRise p hp n)) (range (upperRise p hp n)) := by
  apply disjoint_left.mpr
  rintro _ ⟨i, hi⟩ ⟨j, rfl⟩
  have he := congrArg (fun q ↦ (coordinates p hp n q).val) hi
  rw [coordinates_ascend, coordinates_ascend] at he
  have h := (congrArg Prod.fst he).symm
  exact zero_ne_one (chordCrossing_injective (chordCrossing.source.trans (h.trans chordCrossing.target.symm)))

private abbrev firstThree := ((chordLow p hp).trans (lowerRise p hp n)).trans (chordHigh p hp).symm

private theorem firstThree_injective : Function.Injective (firstThree p hp n) :=
  Path.injective_trans_trans (across_injective p hp 0 (Or.inl rfl)) (rise_injective p hp n _ _)
    (Path.injective_symm_iff.mpr (across_injective p hp 1 (Or.inr rfl)))
    (across_meets_rise p hp n 0 (Or.inl rfl) _ _ lowerCorner_re)
    (by rw [Path.symm_range, inter_comm]; exact across_meets_rise p hp n 1 (Or.inr rfl) _ _ lowerCorner_re)
    (by rw [Path.symm_range]; exact disjoint_ends p hp)

private theorem closing_intersection : range (firstThree p hp n) ∩ range (upperRise p hp n) =
    {low p hp (loop upperCut), high p hp (loop upperCut)} := by
  have h₀ := across_meets_rise p hp n 0 (Or.inl rfl) _ upperCorner_norm upperCorner_re
  have h₁ := across_meets_rise p hp n 1 (Or.inr rfl) _ upperCorner_norm upperCorner_re
  simp only [firstThree, Path.trans_range, Path.symm_range, union_inter_distrib_right,
    h₀, h₁, (disjoint_corners p hp n).inter_eq, union_empty, singleton_union]

private theorem circleOfTwoArcs_injective {X : Type*} [TopologicalSpace X] {x y : X}
    (a b : Path x y) (ha : Function.Injective a) (hb : Function.Injective b)
    (hi : range a ∩ range b = {x, y}) : Function.Injective (a.trans b.symm).toCircle := by
  have meet {i j : I} (h : a i = b j) : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by
    have hm : a i ∈ ({x,y} : Set X) := hi ▸ ⟨mem_range_self i, h ▸ mem_range_self j⟩
    rcases hm with he | he
    · exact Or.inl ⟨ha (he.trans a.source.symm), hb (h.symm.trans (he.trans b.source.symm))⟩
    · exact Or.inr ⟨ha (he.trans a.target.symm), hb (h.symm.trans (he.trans b.target.symm))⟩
  have ordered {s t : I} (hst : s < t) (ht : t < 1) : (a.trans b.symm) s ≠ (a.trans b.symm) t := by
    intro he
    have hst' : s.val < t.val := hst
    have ht' : t.val < 1 := ht
    rw [Path.trans_apply, Path.trans_apply] at he
    split_ifs at he with hs ht₂ ht₂
    · have h : (2 : ℝ) * s = 2 * t := congrArg Subtype.val (ha he)
      linarith
    · rcases meet he with ⟨_, hj⟩ | ⟨hi, hj⟩
      · have h : 1 - (2 * (t : ℝ) - 1) = 0 := congrArg Subtype.val hj
        linarith
      · have h₁ : (2 : ℝ) * s = 1 := congrArg Subtype.val hi
        have h₂ : 1 - (2 * (t : ℝ) - 1) = 1 := congrArg Subtype.val hj
        linarith
    · linarith
    · have h : 1 - (2 * (s : ℝ) - 1) = 1 - (2 * (t : ℝ) - 1) := congrArg Subtype.val (hb he)
      linarith
  have repr (z : Circle) : ∃ t : I, t < 1 ∧ TauCeti.unitToCircle t = z := by
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    rcases lt_or_eq_of_le (show t ≤ 1 from le_top) with ht | rfl
    · exact ⟨t, ht, rfl⟩
    · exact ⟨0, zero_lt_one, by simp⟩
  intro z w he
  obtain ⟨s, hs, rfl⟩ := repr z
  obtain ⟨t, ht, rfl⟩ := repr w
  rw [Path.toCircle_unitToCircle, Path.toCircle_unitToCircle] at he
  rcases lt_trichotomy s t with h | rfl | h
  · exact (ordered h ht he).elim
  · rfl
  · exact (ordered h hs he.symm).elim

/-- The oriented traversal of the chord rectangle in the drilled satellite exterior. -/
def orientedCuff : C(Circle, physicalExterior p hp) :=
  (ContinuousMap.subtypeVal _).comp (perimeter p hp n).toCircle

/-- The oriented circle follows the based perimeter with its specified interval parameter. -/
@[simp] theorem orientedCuff_unitToCircle (t : I) :
    orientedCuff p hp n (TauCeti.unitToCircle t) = (perimeter p hp n t).val :=
  congrArg Subtype.val (Path.toCircle_unitToCircle _ t)

/-- The four-edge traversal runs only once around its image, at every winding. -/
theorem orientedCuff_closed : IsClosedEmbedding (orientedCuff p hp n) := by
  apply (orientedCuff p hp n).continuous.isClosedEmbedding
  apply Subtype.val_injective.comp
  exact circleOfTwoArcs_injective (firstThree p hp n) (upperRise p hp n)
    (firstThree_injective p hp n) (rise_injective p hp n _ _) (closing_intersection p hp n)

private theorem level_on_perimeter (q : pantsProductBoundary) (hr : realCoordinate q = 1 / 2) :
    place p hp n q ∈ range (perimeter p hp n) := by
  obtain ⟨⟨z,t⟩, hq⟩ := q
  change (z : ℂ).re = 1 / 2 at hr
  change ((t = 0 ∨ t = 1 ∨ ‖(z : ℂ)‖ = 1 / 4 ∨ ‖(z : ℂ) - 1‖ = 1 / 4) ∨
    (z,t) ∈ range pantsAnnulus) at hq
  rw [mem_outerWall] at hq
  obtain ⟨i, hi⟩ := (show z ∈ range chordCrossing from chordCrossing_range ▸ hr)
  simp only [perimeter, Path.trans_range, Path.symm_range, mem_union]
  rcases hq with (rfl | rfl | h | h) | h
  · exact Or.inl (Or.inl (Or.inl ⟨i, (congrArg (low p hp) hi).trans
      (place_end p hp n z 0 (Or.inl rfl)).symm⟩))
  · exact Or.inl (Or.inr ⟨i, (congrArg (high p hp) hi).trans
      (place_end p hp n z 1 (Or.inr rfl)).symm⟩)
  · have hb := Complex.abs_re_le_norm (z : ℂ)
    rw [h, hr] at hb
    norm_num at hb
  · have hb := Complex.abs_re_le_norm ((z : ℂ) - 1)
    rw [h, Complex.sub_re, hr, Complex.one_re] at hb
    norm_num at hb
  · rcases eq_corner_of_outer_chord hr h with rfl | rfl
    · exact Or.inr ⟨t, rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨t, rfl⟩))

/-- The oriented based perimeter and the embedded separating circle have the same image. -/
theorem orientedCuff_range : range (orientedCuff p hp n) = range (cuff p hp n) := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    simpa only [orientedCuff, ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply,
      Path.toCircle_unitToCircle] using perimeter_supported p hp n t
  · rintro _ ⟨z, rfl⟩
    have hr : realCoordinate (modelCuff z) = 1 / 2 := by
      have hz := mem_range_self (f := modelCuff) z
      rwa [modelCuff_range] at hz
    obtain ⟨t, ht⟩ := level_on_perimeter p hp n _ hr
    refine ⟨TauCeti.unitToCircle t, ?_⟩
    change ((perimeter p hp n).toCircle (TauCeti.unitToCircle t)).val = _
    rw [Path.toCircle_unitToCircle]
    exact congrArg Subtype.val ht

/-- Removing the based oriented circle disconnects the compact physical boundary. -/
theorem orientedCuff_separates : ¬IsPreconnected (boundaryFaces p hp \ range (orientedCuff p hp n)) := by
  rw [orientedCuff_range]
  exact cuff_separates p hp n

private theorem rectangle_transport {X : Type*} [TopologicalSpace X] {l h a b A B : X}
    (u : Path l a) (U : Path h A) (c : Path a b) (C : Path A B)
    (r : Path b l) (R : Path B h) (v : Path l h) (s : Path a A) (t : Path b B)
    (hu : (u.trans s).Homotopic (v.trans U)) (hr : (r.trans v).Homotopic (t.trans R)) :
    PathGroup.conjPath u (pathClass (((c.trans t).trans C.symm).trans s.symm)) =
      pathClass ((u.trans c).trans r) *
        PathGroup.conjPath v (pathClass ((U.trans C).trans R))⁻¹ := by
  have reverse : (Path.Homotopic.Quotient.mk U.symm).trans (Path.Homotopic.Quotient.mk v.symm) =
      (Path.Homotopic.Quotient.mk s.symm).trans (Path.Homotopic.Quotient.mk u.symm) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.trans_symm, ← Path.trans_symm, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_symm]
    exact congrArg Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.eq.mpr hu).symm
  have slide {y : X} (d : Path.Homotopic.Quotient B y) :
      (Path.Homotopic.Quotient.mk r).trans ((Path.Homotopic.Quotient.mk v).trans ((Path.Homotopic.Quotient.mk R.symm).trans d)) =
        (Path.Homotopic.Quotient.mk t).trans d := by
    rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.mpr hr, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk R) (Path.Homotopic.Quotient.mk R.symm) d,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rw [← pathClass_symm, PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass, ← pathClass_trans]
  apply pathClass_eq
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [reverse, slide]

private theorem end_pieces (t : I) (ht : t = 0 ∨ t = 1) :
    let f := endPantsOnBoundary p hp t ht
    pathClass (((upperApproach.map f.continuous).trans (chordCrossing.map f.continuous)).trans
      (lowerReturn.map f.continuous)) = PathGroup.map f _ innerMeridianOne := by
  dsimp only
  rw [← three_pieces_class, PathGroup.map_pathClass, Path.map_trans, Path.map_trans]

/-- Basing the four geometric edges by the upper meridian approach gives precisely the
return with winding `n`, in the fundamental group of the actual boundary faces. -/
theorem perimeter_class (n : ℤ) :
    PathGroup.conjPath (perimeterAccess p hp) (pathClass (perimeter p hp n)) =
      PathGroup.map (low p hp) _ innerMeridianOne *
        PathGroup.conjPath (outsidePathOnBoundary p hp n).symm
          (PathGroup.map (high p hp) _ innerMeridianOne)⁻¹ := by
  have he := rectangle_transport (perimeterAccess p hp) (upperHigh p hp) (chordLow p hp) (chordHigh p hp)
    (returnLow p hp) (returnHigh p hp) (ascend p hp n (outerCuff 1) central_norm)
    (upperRise p hp n) (lowerRise p hp n)
    (rim_square p hp n upperApproach central_norm upperCorner_norm upperApproach_norm)
    (rim_square p hp n lowerReturn lowerCorner_norm central_norm lowerReturn_norm)
  rw [ascend_central] at he
  exact he.trans (congrArg₂ (· * ·) (end_pieces p hp 0 (Or.inl rfl))
    (congrArg (fun g ↦ PathGroup.conjPath (outsidePathOnBoundary p hp n).symm g⁻¹)
      (end_pieces p hp 1 (Or.inr rfl))))

/-- With the preferred longitude winding, the based slit word is the canonical external
boundary return of X l.876–883. -/
theorem perimeter_preferred :
    PathGroup.conjPath (perimeterAccess p hp) (pathClass (perimeter p hp longitudeWinding)) =
      boundaryReturn p hp innerMeridianOne :=
  perimeter_class p hp longitudeWinding

/-- Inclusion of the based slit perimeter in the drilled satellite bar gives the commutator
with the inverse preferred longitude. -/
theorem perimeter_preferred_commutator :
    PathGroup.map (ContinuousMap.subtypeVal _) _
      (PathGroup.conjPath (perimeterAccess p hp) (pathClass (perimeter p hp longitudeWinding))) =
        ⁅endWord p hp 0 innerMeridianOne,
          (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ := by
  rw [perimeter_preferred, boundaryReturn_preferred]

end SeparatingSlit
end ExoticS4.KnotBar.Satellite.MarkedSatellite
